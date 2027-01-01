-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandSup
public import Column.BandScale

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Versions Column.Units
variable {f : Gas} {g θ α p P m T : ℝ}

theorem interval_entropy (hf : Local T α p P f) (hT : 0 < T)
    (hp : 7 < p) (hm : 0 < m) : entropy f m 0 ≠ ⊤ := by
  obtain ⟨F,hF,he⟩ := hf.borel hT
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hp' : 6 < p := by linarith
  have hi := interval_sup_finite (hF.shorten hT.le (le_max_left P 0)) hp' le_rfl
    (le_max_right P 0) hm le_rfl
  have hbound : ∀ᵐ z ∂space, 0 ≤ val F 0 z ∧ val F 0 z ≤ P := by
    filter_upwards [heat_input_bound hF h₀ hp' (hF.at_time 0)] with z hz
    exact ⟨hF.nonneg _ _ _,hz⟩
  rw [← entropy_congr (he 0 h₀)]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hi.ne (finite_majorant m P hp))
    (entropy_le hm p hbound)

/-- The initial entropy hypothesis is automatic for p above seven. -/
theorem entropy_initial (hg : 0 < g) (hθ : 0 < θ) (hT : 0 < T)
    (hf : PhysicalLocal T g θ α p P f) (hp : 7 < p) (hm : 0 < m) :
    (∫⁻ z : Point, ENNReal.ofReal (relativeDensity (val f 0 z)
      (barometric m g θ (energy g z.1 z.2))) ∂space) ≠ ⊤ := by
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hθ
  have hs : b^2 = θ := Real.sq_sqrt hθ.le
  rw [← hs] at hf ⊢
  rw [← scale_entropy hg hb]
  exact interval_entropy (convert_local hg hb hf) (by positivity) hp hm

/-- Lower estimate in the light regime of Theorem 1.7.
The same bound holds at every mass. -/
theorem local_light (hg : 0 < g) (hθ : 0 < θ)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, PhysicalLocal T g θ α p P f)
    (hp : 7 < p) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c*(1+2*energy g x v/θ)^(-p/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-5)) ≤ comparison f g θ m t := by
  let b := sqrt θ
  have hb : 0 < b := Real.sqrt_pos.mpr hθ
  have hs : b^2 = θ := Real.sq_sqrt hθ.le
  rw [← hs] at hf h₀ ⊢
  have hF := local_scale hg hb hf
  obtain ⟨P,hP⟩ := hF 1 one_pos
  have hH := interval_entropy hP one_pos hp hm
  obtain ⟨a,ha',h⟩ := ReturnUnits.convert_floor hg hb hc h₀
  simp only [div_one] at h
  obtain ⟨C,hC,hc'⟩ := local_tail hF (by linarith) ha hm hH ha' (by linarith : 0 < p) h
  let L := max (1:ℝ) (g/b)
  have hL := zero_lt_one.trans_le (le_max_left (1:ℝ) (g/b))
  refine ⟨C*L^(5-p),by positivity,fun t ht => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨A,-,h₁,h₂⟩ := hc' (g*t/b) (by positivity)
  rw [scale_comparison hg hb] at h₂
  refine le_trans ?_ (h₁.trans h₂)
  rw [show -(p-5) = 5-p by ring,mul_assoc,← Real.mul_rpow hL.le ht'.le]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (le_max_left _ _)) _ (by linarith)
  apply max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) ht)
  rw [show g*t/b = g/b*t by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht'.le

end
end Column.HTheorem
