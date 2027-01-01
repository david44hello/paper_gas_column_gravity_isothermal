-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PairTotal
public import Column.PastSpace

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

def source (m : ℝ) (u : History) (t : ℝ) (z : Point) :=
  collision (background m z.1) (fun v => u t (z.1,v)) z.2

variable {m α q C : ℝ} {u : History}

theorem Linear.source_meas (hu : Linear m α u) :
    Measurable (Function.uncurry (source m u)) := by
  let M (x : ℝ × Point) := background m x.2.1
  let D (x : ℝ × Point) (v : V) := u x.1 (x.2.1,v)
  have hM : Measurable (Function.uncurry M) := by
    unfold Function.uncurry M background energy barometric
    fun_prop
  have hD : Measurable (Function.uncurry D) :=
    hu.measurable.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk measurable_snd))
  have h₁ := part_meas hM hD measurable_snd.snd
  have h₂ := part_meas hD hM measurable_snd.snd
  have he : Function.uncurry (source m u) =
      fun x : ℝ × Point => part (M x) (D x) x.2.2 + part (D x) (M x) x.2.2 := by
    funext x
    exact part_sum _ _ _
  rw [he]
  exact h₁.add h₂

theorem vertical_decay (hq : 5 < q) (hC : 0 ≤ C) (hm : 0 < m)
    (hu : Linear m α u) (hb : ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space,
      |u t z| ≤ C*(1+2*energy 1 z.1 z.2)^(-q/2)) :
    ∃ B : ℝ, ∀ t : ℝ, t ≤ 0 → ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      Integrable (fun v : V => source m u t (x,v)) ∧
      (∫ v : V, source m u t (x,v)) = 0 ∧
      (∫ v : V, ‖source m u t (x,v)‖) ≤ B * exp (-x) := by
  obtain ⟨A,hA,hM⟩ := background_moment hm
  let H := 2*C * ∫ v : V, (1+‖v‖^2)^(-(q-1)/2)
  refine ⟨4*A*H,fun t ht => ?_⟩
  have hh : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ v : V,
      |u t (x,v)| ≤ C*(1+2*energy 1 x v)^(-q/2) :=
    Measure.ae_ae_of_ae_prod (hb t ht)
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioi] with x hx hx'
  let D := fun v : V => u t (x,v)
  have hD : Measurable D := (hu.slice t).comp (measurable_const.prodMk measurable_id)
  have hD' : ∀ᵐ v : V, |D v| ≤ C * (1+‖v‖^2)^(-q/2) := by
    filter_upwards [hx] with v hv
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ hC)
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    change 0 < x at hx'
    unfold energy
    linarith
  obtain ⟨iD,hD''⟩ := decay_moment (by linarith : 4 < q) hC hD hD'
  obtain ⟨iM,he⟩ := hM x
  have hMx : Measurable (background m x) := by unfold background energy barometric; fun_prop
  obtain ⟨hi,hz,hl⟩ := both_sides hMx hD iM iD
  rw [he] at hl
  refine ⟨hi,hz,hl.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hD'' (by positivity : 0 ≤ 4*(A*exp (-x)))).trans_eq
    (by unfold H; ring)

end
end Column.Ancient
