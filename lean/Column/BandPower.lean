-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Slow
public import Mathlib.MeasureTheory.Function.EssSup

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S m : ℝ}

/-- A pointwise estimate on a set of width comparable to R in both
flight variables. The horizontal square may have any side H up to R. -/
theorem power_band (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → g*t ≤ R →
      ∀ H : ℝ, H ≤ R → BandFloor f g H (fun E => c * (1+2*E)^(-q/2)) →
      ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ,
      Band R H a y z → u ∈ Ioo R (2*R) →
      D*R^(-q) ≤ onShell f g t a y z u - barometric m g θ (shell a y z) := by
  have hs : 0 < survival g p S := exp_pos _
  let D := survival g p S * c * (13:ℝ)^(-q/2)/2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), equilibrium_small hf.gravity hf.temp hm q hd]
    with R hR hM
  intro t ht htr H hH h₀
  apply band_pointwise hf h₀ (fun E hE => by positivity) ht hR hH 0 (by simp; linarith)
  intro E hE hE'
  rw [pow_zero, mul_one]
  apply le_sub_iff_add_le.mpr
  calc
    _ ≤ D*R^(-q)+D*R^(-q) := add_le_add le_rfl (hM E hE)
    _ = survival g p S * (c*((13:ℝ)^(-q/2)*R^(-q))) := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (power_on_band hq hR hE hE') hc.le) hs.le

theorem choose_interior {P : ℝ → Prop} {l r : ℝ} (h : l < r) (hp : ∀ᵐ x : ℝ, P x) :
    ∃ x ∈ Ioo l r, P x :=
  Measure.exists_mem_of_measure_ne_zero_of_ae
    (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne')
    (ae_restrict_of_ae hp)



theorem supError_ae (hf : BoundedSolution f g θ α p S) (m t q : ℝ) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ, u ∈ Ioo 0 (2*a) →
      ENNReal.ofReal (weightedError f g θ m t q (height g a u) (vel a y z u)) ≤
        supError f g θ m t q := by
  refine ae_physical (P := fun x v => ENNReal.ofReal (weightedError f g θ m t q x v) ≤
    supError f g θ m t q) hf.gravity ?_ ?_
  · have h := slice_meas hf t
    apply measurableSet_le _ measurable_const
    unfold weightedError barometric energy
    fun_prop
  · apply (ae_restrict_iff' measurableSet_Ioi).mp
    exact Measure.ae_ae_of_ae_prod (ENNReal.ae_le_essSup
      (μ := ((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure V)))
      (fun z : ℝ × V => ENNReal.ofReal (weightedError f g θ m t q z.1 z.2)))

theorem sup_on_band (hf : BoundedSolution f g θ α p S)
    {R H B t q : ℝ} (hR : 1 ≤ R) (hH : 0 < H) (hHR : H ≤ R) (hB : 0 ≤ B)
    (hq : 0 ≤ q)
    (h : ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ,
      Band R H a y z → u ∈ Ioo R (2*R) →
      B ≤ onShell f g t a y z u - barometric m g θ (shell a y z)) :
    ENNReal.ofReal ((1/θ)^(q/2)*R^q * B) ≤ supError f g θ m t q := by
  have hr : 0 < R := by linarith
  have ht := hf.temp
  obtain ⟨a,ha,ha₁,ha₂⟩ := choose_interior (by linarith : 2*R < 3*R)
    (h.and (supError_ae hf m t q))
  have hap : 0 < a := by linarith [ha.1]
  obtain ⟨y,hy,hy₁,hy₂⟩ := choose_interior hH (ha₁.and (ha₂ hap))
  obtain ⟨z,hz,hz₁,hz₂⟩ := choose_interior hH (hy₁.and hy₂)
  obtain ⟨u,hu,hu₁,hu₂⟩ := choose_interior (by linarith : R < 2*R) (hz₁.and hz₂)
  have hb : Band R H a y z := ⟨ha,hy,hz⟩
  have he := (band_bounds hR hHR hb).2.2.1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (hu₂ ⟨by linarith [hu.1],by linarith [hu.2,ha.1]⟩)
  rw [weightedError,energy_flight hf.gravity]
  have hE : 0 ≤ shell a y z := by nlinarith
  apply mul_le_mul _ ((hu₁ hb hu).trans (le_abs_self _)) hB (by positivity)
  calc
    _ = (1/θ*R^2)^(q/2) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hr.le,
        show (↑(2:ℕ):ℝ)*(q/2) = q by push_cast; ring]
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      rw [div_mul_eq_mul_div,one_mul]
      exact le_trans (div_le_div_of_nonneg_right (by nlinarith : R^2 ≤ 2*shell a y z)
        ht.le) (le_add_of_nonneg_left zero_le_one)

end
end Column
