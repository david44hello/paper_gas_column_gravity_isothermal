-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Spatial

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {T α p P E L r : ℝ} {f g : Gas}

theorem compare_test (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hp : 6 < p) (hT : 0 < T) (hE : 0 ≤ E) (hL : 0 ≤ L) (hr : 1 ≤ r) :
    (∫ z, field f g E L 1 T z ∂space) ≤ ∫ z, field f g E L r T z ∂space := by
  apply integral_mono_ae
    (field_int hf hg hp ⟨hT.le,le_rfl⟩ hE hL le_rfl)
    (field_int hf hg hp ⟨hT.le,le_rfl⟩ hE hL hr)
  have hx : ∀ᵐ z ∂space, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hx] with z hz
  unfold field damping
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (psi_pos hE _).le
  apply Real.exp_le_exp.mpr
  rw [div_one]
  exact sub_le_sub le_rfl (div_le_self hz.le hr)

theorem from_zero (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hp : 6 < p) (hP : 0 ≤ P) (hT : 0 < T) (hα : α ∈ Icc (0:ℝ) 1)
    (hi : val f 0 =ᵐ[space] val g 0)
    (hE : 0 ≤ E) (hemit : Integrable (fun q => rate q * psi E (plus q)) rays)
    (havg : (∫ q, rate q * psi E (plus q) ∂rays) ≤ 1+E/2) (hr : 1 ≤ r) :
    (∫ z, field f g E (growth E p P) 1 T z ∂space) ≤
      T*(errorSize E p P * residual p r) := by
  let L := growth E p P
  have hL : 0 ≤ L := (growth_pos hE p P).le
  have h := transported hf hg hT hp hP hE hL hr
  have hb := boundary hf hg hT hp hP hE hL r hα hemit havg
  have h₀ : (∫ z, field f g E L r 0 z ∂space) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hi] with z hz
    simp [field,diff,hz]
  have hG := h.green
  rw [h₀,sub_zero] at hG
  have hm : (∫ t, ∫ z, forcing f g E L r t z ∂space ∂times T) ≤
      T*(errorSize E p P * residual p r) := by
    let B := errorSize E p P * residual p r
    have hB : Integrable (fun _ : ℝ => B) (times T) := by unfold times; exact integrable_const _
    refine (integral_mono_ae h.forcing.integral_prod_left hB ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact forcing_small hf hg hp ⟨ht.1.le,ht.2⟩ hE hr
    · unfold times B
      rw [setIntegral_const,Real.volume_real_Ioc_of_le hT.le,sub_zero,smul_eq_mul]
  exact (compare_test hf hg hp hT hE hL hr).trans (hG.le.trans
    ((add_le_of_nonpos_left (sub_nonpos.mpr hb)).trans hm))

/-- Uniqueness in Theorem 2.1 for nonnegative jointly Borel representatives
with the stated flight traces. Here the two local bounds coincide. -/
theorem unique (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hp : 6 < p) (hP : 0 ≤ P) (hT : 0 ≤ T) (hα : α ∈ Icc (0:ℝ) 1)
    (hi : val f 0 =ᵐ[space] val g 0) :
    val f T =ᵐ[space] val g T := by
  rcases hT.eq_or_lt with hT|hT
  · subst T
    exact hi
  obtain ⟨E,hE,hemit,havg⟩ := exists_wall_weight
  let L := growth E p P
  have hL : 0 ≤ L := (growth_pos hE p P).le
  have hbound : (∫ z, field f g E L 1 T z ∂space) ≤ 0 := by
    have ht : Tendsto (fun r => T*(errorSize E p P * residual p r)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((residual_tends hp).const_mul (errorSize E p P)).const_mul T
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    exact from_zero hf hg hp hP hT hα hi hE hemit havg hr
  have hn : 0 ≤ᵐ[space] field f g E L 1 T := Eventually.of_forall fun z =>
    mul_nonneg (mul_nonneg (exp_pos _).le (psi_pos hE _).le) (abs_nonneg _)
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn
    (field_int hf hg hp ⟨hT.le,le_rfl⟩ hE hL le_rfl)).mp
      (le_antisymm hbound (integral_nonneg_of_ae hn))
  filter_upwards [hh] with z hz
  have hpos : 0 < damping L 1 T z.1 * psi E z.2 := mul_pos (exp_pos _) (psi_pos hE _)
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne'))

theorem OnInterval.shorten (hf : OnInterval T α p P f) {s W : ℝ}
    (hs : s ≤ T) (hW : P ≤ W) : OnInterval s α p W f := by
  refine ⟨hf.measurable,hf.nonneg,?_,?_⟩
  · intro t ht
    filter_upwards [hf.bound t ⟨ht.1,ht.2.trans hs⟩] with x hx hx'
    filter_upwards [hx hx'] with v hv
    exact hv.trans hW
  filter_upwards [hf.flights] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  exact ⟨fun h => hd.1 (h.trans hs),
    fun l b hl hlb hb hdl hdb => hd.2 l b hl hlb hb hdl (hdb.trans hs)⟩

/-- Uniqueness in Theorems 2.1 and 10.1 for nonnegative jointly Borel
representatives with the stated flight traces. The two local bounds may
differ. The mirror case also holds in this bounded class. -/
theorem uniqueness {B : ℝ} (hf : OnInterval T α p P f) (hg : OnInterval T α p B g)
    (hp : 6 < p) (hα : α ∈ Icc (0:ℝ) 1) (hi : val f 0 =ᵐ[space] val g 0) :
    ∀ t ∈ Icc (0:ℝ) T, val f t =ᵐ[space] val g t := by
  intro t ht
  let W := max 0 (max P B)
  have hf' : P ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hg' : B ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  exact unique (hf.shorten ht.2 hf') (hg.shorten ht.2 hg') hp
    (le_max_left _ _) ht.1 hα hi

end
end Column.Stability
