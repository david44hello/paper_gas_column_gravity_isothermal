-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Paths

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- A band with a comparable to R, an interval of flight length R, and a
square of horizontal velocities. -/
def Band (R H a y z : ℝ) : Prop :=
  a ∈ Ioo (2*R) (3*R) ∧ y ∈ Ioo 0 H ∧ z ∈ Ioo 0 H

theorem band_bounds {R H a y z : ℝ} (hR : 1 ≤ R) (hH : H ≤ R)
    (hb : Band R H a y z) :
    1 ≤ a ∧ y^2+z^2 ≤ a^2 ∧ 2*R^2 ≤ shell a y z ∧ shell a y z ≤ 6*R^2 := by
  rcases hb with ⟨⟨ha,ha'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩⟩
  have ha₁ : (2*R)^2 ≤ a^2 := by gcongr
  have ha₂ : a^2 ≤ (3*R)^2 := by gcongr; linarith
  have hy₁ : y^2 ≤ R^2 := by gcongr; linarith
  have hz₁ : z^2 ≤ R^2 := by gcongr; linarith
  unfold shell
  refine ⟨by linarith, by nlinarith, by nlinarith [sq_nonneg y,sq_nonneg z], by nlinarith⟩

theorem integrate_interval {l r B : ℝ} (_hlr : l ≤ r) (hB : 0 ≤ B)
    {F : ℝ → ℝ≥0∞} (h : ∀ᵐ x : ℝ, x ∈ Ioo l r → ENNReal.ofReal B ≤ F x) :
    ENNReal.ofReal (B * (r-l)) ≤ ∫⁻ x in Ioo l r, F x := by
  rw [ENNReal.ofReal_mul hB, ← Real.volume_Ioo, ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr h)

theorem integrate_band {F : ℝ → ℝ → ℝ → ℝ → ℝ} {g R H B : ℝ} (hg : 0 < g) (hR : 1 ≤ R)
    (hH : 0 < H) (hB : 0 ≤ B)
    (h : ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ,
      Band R H a y z → u ∈ Ioo R (2*R) →
      B ≤ F a y z u) :
    ENNReal.ofReal (B * R^3 * H^2 / g) ≤ ∫⁻ a in Ioi (0:ℝ), ∫⁻ y : ℝ, ∫⁻ z : ℝ,
      ∫⁻ u in Ioo 0 (2*a), ENNReal.ofReal (a/g*|F a y z u|) := by
  have hpos : 0 < R := by linarith
  have hEq : B * R^3 * H^2 / g =
      R/g * B * (2*R-R) * (H-0) * (H-0) * (3*R-2*R) := by ring
  rw [hEq]
  refine le_trans ?_ (lintegral_mono_set (show Ioo (2*R) (3*R) ⊆ Ioi (0:ℝ) from
    fun a ha => lt_trans (by positivity) ha.1))
  have hL : 0 ≤ 2*R-R := by linarith
  have hZ : 0 ≤ H-0 := by linarith
  apply integrate_interval (by linarith) (by positivity)
  filter_upwards [h] with a ha aI
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioo 0 H) _)
  apply integrate_interval hH.le (by positivity)
  filter_upwards [ha] with y hy yI
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioo 0 H) _)
  apply integrate_interval hH.le (by positivity)
  filter_upwards [hy] with z hz zI
  refine le_trans ?_ (lintegral_mono_set (show Ioo R (2*R) ⊆ Ioo 0 (2*a) from
    fun u hu => ⟨lt_trans hpos hu.1, by linarith [aI.1, hu.2]⟩))
  apply integrate_interval (by linarith) (by positivity)
  filter_upwards [hz] with u hu uI
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (div_le_div_of_nonneg_right (by linarith [aI.1]) hg.le)
    ((hu ⟨aI,yI,zI⟩ uI).trans (le_abs_self _)) hB
    (div_nonneg (by linarith [aI.1]) hg.le)

theorem integrate_box {f : Gas} {g θ m t R H B : ℝ} (hg : 0 < g) (hR : 1 ≤ R)
    (hH : 0 < H) (hB : 0 ≤ B)
    (h : ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ,
      Band R H a y z → u ∈ Ioo R (2*R) →
      B ≤ onShell f g t a y z u - barometric m g θ (shell a y z)) :
    ENNReal.ofReal (B * R^3 * H^2 / g) ≤ distance f g θ m t := by
  exact integrate_band (F := fun a y z u =>
    onShell f g t a y z u - barometric m g θ (shell a y z)) hg hR hH hB h

variable {f : Gas} {g θ α p S m : ℝ}

def BandFloor (f : Gas) (g H : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ,
    y ∈ Ioo 0 H → z ∈ Ioo 0 H → FloorAt f g a y z (b (shell a y z))

theorem InitialFloor.band {H : ℝ} {b : ℝ → ℝ} (hi : InitialFloor f g b) :
    BandFloor f g H b := by
  filter_upwards [hi] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  exact fun _ _ => hz

/-- All estimates on a band reduce to its geometry, a contact budget and a
pointwise comparison with equilibrium. -/
theorem band_pointwise (hf : BoundedSolution f g θ α p S) {b : ℝ → ℝ}
    {H : ℝ} (hi : BandFloor f g H b) (hb : ∀ E, 0 ≤ E → 0 ≤ b E)
    {t R B : ℝ} (ht : 0 ≤ t) (hR : 1 ≤ R) (hHR : H ≤ R)
    (n : ℕ) (hn : g*t-R ≤ n*(4*R))
    (hm : ∀ E : ℝ, 2*R^2 ≤ E → E ≤ 6*R^2 →
      B ≤ survival g p S * bounce g α p S ^ n * b E - barometric m g θ E) :
    ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ,
      Band R H a y z → u ∈ Ioo R (2*R) →
      B ≤ onShell f g t a y z u - barometric m g θ (shell a y z) := by
  filter_upwards [regular hf, hi] with a ha h₀
  by_cases hA : a ∈ Ioo (2*R) (3*R)
  · have ha' : 0 < a := by linarith [hA.1]
    filter_upwards [ha ha', h₀ ha'] with y hy h₁
    filter_upwards [hy,h₁] with z hz h₂
    by_cases hband : Band R H a y z
    · obtain ⟨ha₁,hh,hlo,hhi⟩ := band_bounds hR hHR hband
      filter_upwards [at_time hf ha₁ hh hz (hb _ (by nlinarith)) (h₂ hband.2.1 hband.2.2) n ht] with u hu _ huI
      have hn' : (n:ℝ)*(4*R) ≤ n*(2*a) :=
        mul_le_mul_of_nonneg_left (by linarith [hA.1]) (Nat.cast_nonneg n)
      exact (hm _ hlo hhi).trans (sub_le_sub
        (hu ⟨by linarith [huI.1], by linarith [hA.1,huI.2]⟩ (by linarith [huI.1])) le_rfl)
    · exact Eventually.of_forall fun _ h => (hband h).elim
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ h => (hA h.1).elim

theorem band_lower (hf : BoundedSolution f g θ α p S) {b : ℝ → ℝ}
    {H : ℝ} (hi : BandFloor f g H b) (hb : ∀ E, 0 ≤ E → 0 ≤ b E)
    {t R B : ℝ} (ht : 0 ≤ t) (hR : 1 ≤ R) (hH : 0 < H) (hHR : H ≤ R) (hB : 0 ≤ B)
    (n : ℕ) (hn : g*t-R ≤ n*(4*R))
    (hm : ∀ E : ℝ, 2*R^2 ≤ E → E ≤ 6*R^2 →
      B ≤ survival g p S * bounce g α p S ^ n * b E - barometric m g θ E) :
    ENNReal.ofReal (B * R^3 * H^2 / g) ≤ distance f g θ m t := by
  apply integrate_box hf.gravity hR hH hB
  exact band_pointwise hf hi hb ht hR hHR n hn hm

end
end Column
