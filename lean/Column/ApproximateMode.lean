-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ApproxLimit
public import Column.PositiveAction
public import Column.SmallPower
public import Column.FiniteNeumann
public import Column.RowSuper

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {A : Action Site} {k : Site → Draw → ℝ}

private theorem real_estimate {x t M e : ℝ} (ht : 0 < t) (hM : 1 ≤ M) (hx : x ≤ M)
    (he : e ≤ 1/2) : t*(x-1+e) ≤ (t-t/(2*M))*x := by
  have hm : 0 < M := by linarith
  have h : t/(2*M)*x ≤ t/2 := by
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ t/(2*M))).trans_eq
      (by field_simp)
  linarith [mul_le_mul_of_nonneg_left he ht.le]

private theorem normalized_error {f e : C(Site,ℂ)} {t : ℝ} (ht : 0 < t)
    (hf : 1 ≤ ‖f‖) (he : ‖e‖ ≤ 1/2) (heq : A f = (t:ℂ) • (f-1+e))
    (hc : rad A ≤ t-t/(2*‖f‖)) :
    ‖A ((‖f‖:ℂ)⁻¹ • f) - (t:ℂ) • ((‖f‖:ℂ)⁻¹ • f)‖ ≤ 3*(t-rad A) := by
  have hpos : 0 < ‖f‖ := by linarith
  have hdiff : A ((‖f‖:ℂ)⁻¹ • f) - (t:ℂ) • ((‖f‖:ℂ)⁻¹ • f) =
      (‖f‖:ℂ)⁻¹ • (t:ℂ) • (e-1) := by
    rw [map_smul,heq]
    ext x : 1
    change (‖f‖:ℂ)⁻¹ * ((t:ℂ) * (f x-1+e x)) - (t:ℂ)*((‖f‖:ℂ)⁻¹*f x) =
      (‖f‖:ℂ)⁻¹ * ((t:ℂ)*(e x-1))
    ring
  rw [hdiff,norm_smul,norm_smul,norm_inv,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hpos.le,Real.norm_of_nonneg ht.le]
  have hb : ‖e-1‖ ≤ 3/2 := by
    have h := norm_sub_le e 1
    rw [norm_one] at h
    linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ht.le)
    (inv_nonneg.mpr hpos.le)).trans ?_
  rw [show ‖f‖⁻¹ * (t*(3/2)) = 3*(t/(2*‖f‖)) by ring]
  linarith

theorem approximate_mode (h : Represents drawMeasure previous k A)
    {t : ℝ} (ht : rad A < t) :
    ∃ F : C(Site,ℂ), ‖F‖ = 1 ∧ (∀ x, 0 ≤ (F x).re ∧ (F x).im = 0) ∧
      ‖A F - (t:ℂ) • F‖ ≤ 3*(t-rad A) := by
  obtain ⟨n,hn⟩ := small_scaled_power ht
  have hn' : 0 < n := Nat.pos_of_ne_zero fun he => by
    subst n
    rw [pow_zero,pow_zero,one_smul] at hn
    change ‖(1:C(Site,ℂ))‖ ≤ (1:ℝ)/2 at hn
    rw [norm_one] at hn
    norm_num at hn
  have ht' := (rad_nonneg A).trans_lt ht
  let f := partialSum A t n
  let e := (t:ℂ)⁻¹ ^ n • ((A^n) (1 : C(Site,ℂ)))
  have hf (x : Site) : 1 ≤ (f x).re ∧ (f x).im = 0 :=
    partial_positive ht' hn' (positive_power h) x
  have hh (x : Site) : (f x).re ≤ ‖f‖ :=
    (Complex.re_le_norm _).trans (f.norm_coe_le_norm x)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Site)
  have hM : 1 ≤ ‖f‖ := (hf x₀).1.trans (hh x₀)
  have hpos : 0 < ‖f‖ := by linarith
  have heq : A f = (t:ℂ) • (f-1+e) := partial_shift A ht' n
  have hc : rad A ≤ t-t/(2*‖f‖) := by
    apply upper_by_weight h (f := f) (fun x => (hf x).1)
    · exact sub_nonneg.mpr (div_le_self ht'.le (by linarith))
    intro x
    rw [heq]
    change ((t:ℂ) * (f x-1+e x)).re ≤ _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.add_re,Complex.sub_re,Complex.one_re]
    exact real_estimate ht' hM (hh x) ((Complex.re_le_norm _).trans
      ((e.norm_coe_le_norm x).trans hn))
  refine ⟨(‖f‖:ℂ)⁻¹ • f,?_,?_,normalized_error ht' hM hn heq hc⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hpos.le,inv_mul_cancel₀ hpos.ne']
  · intro x
    change 0 ≤ ((‖f‖:ℂ)⁻¹*f x).re ∧ ((‖f‖:ℂ)⁻¹*f x).im = 0
    rw [← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.mul_im,(hf x).2,mul_zero,add_zero,and_true]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (zero_le_one.trans (hf x).1)

end
end Column.Slab
