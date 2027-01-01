-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandMoment

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

open Versions
variable {f : Gas} {α p P m T q A l : ℝ}

theorem interval_sup_finite (hf : OnInterval T α p P f) (hp : 6 < p) (hT : 0 ≤ T)
    (hP : 0 ≤ P) (hm : 0 < m) (hqp : q ≤ p) :
    supError f 1 1 m T q < ⊤ := by
  obtain ⟨C,hC,hb⟩ := local_error_bound hf hp hT hP hm
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
  refine essSup_le_of_ae_le _ ?_
  have hv := hf.at_time T
  have hw : Measurable (fun z : Point => weightedError f 1 1 m T q z.1 z.2) := by
    change Measurable (fun z : Point => (1+2*energy 1 z.1 z.2/1)^(q/2) *
      |val f T z - barometric m 1 1 (energy 1 z.1 z.2)|)
    unfold barometric energy
    fun_prop
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hw.ennreal_ofReal measurable_const)).mpr
  filter_upwards [ae_restrict_of_ae hb,ae_restrict_mem measurableSet_Ioi] with x hx hx'
  filter_upwards [hx hx'] with v hv'
  have hx0 : 0 < x := hx'
  have he : 0 ≤ energy 1 x v := by unfold energy; positivity
  apply ENNReal.ofReal_le_ofReal
  simp only [weightedError,div_one]
  refine (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ (1+2*energy 1 x v)^(q/2))).trans ?_
  rw [mul_left_comm,← Real.rpow_add (by positivity)]
  exact mul_le_of_le_one_right hC.le (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith) (by linarith))

theorem peak_integral (hf : OnInterval T α p P f) (hp : 6 < p) (hT : 0 ≤ T)
    (hP : 0 ≤ P) (hA : 1 ≤ A) (hq : 0 ≤ q)
    (hfin : supError f 1 1 m T q < ⊤) :
    A^q * bandNorm A 1 f m T ≤ (supError f 1 1 m T q).toReal * (24*(A^3*1^2)) := by
  obtain ⟨hi,-,hu⟩ := band_volume hA (show (1:ℝ) ∈ Ioc 0 A from ⟨zero_lt_one,hA⟩)
  have hd := error_int hf hT hp hP A 1 m
  have hs : ∀ᵐ z ∂space, ENNReal.ofReal (weightedError f 1 1 m T q z.1 z.2) ≤
      supError f 1 1 m T q := ae_le_essSup (by isBoundedDefault)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu ENNReal.toReal_nonneg)
  rw [bandNorm,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (hd.const_mul _) (hi.const_mul _)
  filter_upwards [hs] with z hz
  by_cases he : z ∈ strip A 1
  · rw [bandError,bandMark,indicator_of_mem he,indicator_of_mem he,mul_one]
    have hpos : 0 ≤ A := zero_le_one.trans hA
    apply le_trans _ (ENNReal.toReal_mono hfin.ne hz)
    have hx : 0 ≤ energy 1 z.1 z.2 := (sq_nonneg _).trans he.1.1
    rw [weightedError,div_one,ENNReal.toReal_ofReal (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine le_trans ?_ (Real.rpow_le_rpow (sq_nonneg A)
      (show A^2 ≤ 1+2*energy 1 z.1 z.2 by linarith only [he.1.1,hx]) (by positivity : 0 ≤ q/2))
    rw [← Real.rpow_natCast_mul hpos,show (↑(2:ℕ):ℝ)*(q/2) = q by push_cast; ring]
  simp only [bandError,bandMark,indicator_of_notMem he,mul_zero,le_refl]

theorem local_peak_norm (hf : ∀ S : ℝ, 0 < S → ∃ P, Local S α p P f)
    (hp : 6 < p) (hT : 0 ≤ T) (hm : 0 < m) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hA : 1 ≤ A) (hl : l*(A^3*1^2) ≤ bandNorm A 1 f m T) :
    A^q*l ≤ 24*(supError f 1 1 m T q).toReal ∧ supError f 1 1 m T q < ⊤ := by
  have hs := zero_lt_one.trans_le (le_max_left (1:ℝ) T)
  obtain ⟨P,hP'⟩ := hf (max 1 T) hs
  obtain ⟨F,hF,he⟩ := hP'.borel hs
  have hF' := hF.shorten (le_max_right _ _) (le_max_left P 0)
  have hP := le_max_right P 0
  have heT := he T ⟨hT,le_max_right _ _⟩
  rw [← sup_eq heT]
  rw [← norm_congr (H := 1) heT] at hl
  have hfin := interval_sup_finite hF' hp hT hP hm hqp
  have h := peak_integral hF' hp hT hP hA hq hfin
  have hpos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨le_of_mul_le_mul_right ?_ (by positivity : 0 < A^3*(1:ℝ)^2),hfin⟩
  exact (le_of_eq (mul_assoc _ _ _)).trans
    (((mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hpos q).le).trans h).trans_eq
      (by ring))

end
end Column.HTheorem
