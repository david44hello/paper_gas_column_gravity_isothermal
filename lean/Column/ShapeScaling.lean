-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.UnitGas
public import Column.CommonProfile

@[expose] public section
namespace Column.ReturnUnits
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Column.Units Versions WallDecay Slab Metric
variable {g b α p m q : ℝ} {f : Gas} {D : State}

theorem restore_local (hg : 0 < g) (hb : 0 < b) {u : ℝ → State}
    (h : onCompacts atTop u D) :
    onCompacts atTop (fun t => restore g b (u (g*t/b))) (restore g b D) := by
  intro R ε hε
  have ha : 0 < b^2/g := by positivity
  have hA : 0 < b^5/g := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((b^2/g)⁻¹*R) (b⁻¹*R))
  have hs : Tendsto (fun t => g*t/b) atTop atTop :=
    (tendsto_id.const_mul_atTop hg).atTop_div_const hb
  filter_upwards [hs.eventually (h N (ε*(b^5/g)) (mul_pos hε hA))] with t ht
  filter_upwards [(space_map (inv_pos.mpr ha) (inv_pos.mpr hb)).ae ht] with z hz hR
  rw [mem_closedBall,dist_zero_right,Prod.norm_def] at hR
  have hi : ((b^2/g)⁻¹*z.1,b⁻¹ • z.2) ∈ closedBall (0:Point) N := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,norm_mul,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ha).le,Real.norm_of_nonneg (inv_pos.mpr hb).le]
    obtain ⟨hx,hv⟩ := max_le_iff.mp hR
    exact (max_le (mul_le_mul_of_nonneg_left hx (inv_pos.mpr ha).le |>.trans
      (le_max_left _ _)) (mul_le_mul_of_nonneg_left hv (inv_pos.mpr hb).le |>.trans
      (le_max_right _ _))).trans hN.le
  rw [restore,restore,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hA),inv_mul_le_iff₀ hA,
    mul_comm (b^5/g) ε]
  exact hz hi

theorem restore_target (hg : 0 < g) (hb : 0 < b) (m : ℝ) :
    restore g b (fun z => -(1/(2*m)) * barometric m 1 1 (energy 1 z.1 z.2)) =
      (fun z => -(1/(2*m)) * barometric m g (b^2) (energy g z.1 z.2)) := by
  let D := fun z : Point => -(1/(2*m)) * barometric m g (b^2) (energy g z.1 z.2)
  have he : expand g b D =
      (fun z => -(1/(2*m)) * barometric m 1 1 (energy 1 z.1 z.2)) := by
    funext z
    unfold expand D
    rw [mul_left_comm,target_scale hg hb]
  rw [← he,restore_expand hg hb]

theorem restore_heavy (hg : 0 < g) (hb : 0 < b)
    (h : Tendsto (fun t => size (normed (errorAt (convertGas g b f) m 1 1 t) - D))
      atTop (𝓝 0)) :
    Tendsto (fun t => size (normed (errorAt f m g (b^2) t) - restore g b D))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun t => g*t/b) atTop atTop :=
    (tendsto_id.const_mul_atTop hg).atTop_div_const hb
  apply (h.comp hs).congr'
  filter_upwards with t
  simp only [Function.comp_apply]
  rw [← restore_size hg hb (normed (errorAt _ _ _ _ _) - D),
    restore_sub,restore_normed hg hb]

theorem PhysicalData.unit (h : PhysicalData f g b m α p q) (hb : 0 < b) :
    Ancient.GasData (convertGas g b f) m α p q := by
  have hf := h.global_bound
  have hg := hf.gravity
  obtain ⟨c,hc,h₀⟩ := h.floor
  refine ⟨global_scale hb hf,?_,convert_floor hg hb hc h₀,h.pointwise,h.lower,h.compact⟩
  rw [h.mass,initialMass,initialMass,convert_mass hb hf _ le_rfl,mul_zero]

end
end Column.ReturnUnits
