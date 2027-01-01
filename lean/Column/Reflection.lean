-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.WallWeight

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-! # The boundary estimate for a difference of two solutions -/

def flux (k : V → ℝ) := ∫ q, q.1 * k (minus q) ∂rays

def reconciled (k : V → ℝ) (α : ℝ) (q : Ray) : Prop :=
  k (plus q) = (1-α)*k (minus q) + α * wallGas q * flux k

theorem OnInterval.wall {T α p P : ℝ} {f : Gas} (hf : OnInterval T α p P f) :
    ∀ᵐ t ∂times T, ∀ᵐ q ∂rays, reconciled (f t 0) α q := by
  have hm : Measurable (fun q : Ray × ℝ => f q.2 0 (minus q.1)) :=
    hf.measurable.comp ((measurable_snd.prodMk measurable_const).prodMk
      (minus_meas.comp measurable_fst))
  have hplus : Measurable (fun q : Ray × ℝ => f q.2 0 (plus q.1)) :=
    hf.measurable.comp ((measurable_snd.prodMk measurable_const).prodMk
      (plus_meas.comp measurable_fst))
  have hflux : Measurable (fun t => flux (f t 0)) :=
    (((measurable_fst.fst.mul hm).comp measurable_swap).stronglyMeasurable.integral_prod_right'
      (ν := rays)).measurable
  have hset : MeasurableSet {z : Ray × ℝ | reconciled (f z.2 0) α z.1} := by
    unfold reconciled
    apply measurableSet_eq_fun hplus
    have hgas : Measurable wallGas := by unfold wallGas; fun_prop
    exact (measurable_const.mul hm).add ((measurable_const.mul (hgas.comp measurable_fst)).mul
      (hflux.comp measurable_snd))
  apply (Measure.ae_ae_comm (μ := rays) (ν := times T)
    (p := fun q t => reconciled (f t 0) α q) hset).mp
  apply ae_ray
  case hm =>
    simp only [ae_iff]
    exact measurableSet_eq_fun
      (measurable_measure_prodMk_left (ν := times T) hset.compl) measurable_const
  filter_upwards [hf.flights] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [hz] with t ht ht'
  have hw := ht.1 ht'.2 ht'.1
  simp only [traceVal,slice,height,sub_self,mul_zero,zero_mul,zero_div,
    sub_add_cancel,add_zero,div_one,outgoing,one_pow,mul_one] at hw
  rw [incoming_flux (hf.at_slice t 0)] at hw
  unfold reconciled plus minus wallSpeed duration wallGas flux
  dsimp only [plus,wallSpeed]
  rw [hw]
  ring_nf

def face (E : ℝ) (v : Ray → V) (k l : V → ℝ) (q : Ray) :=
  q.1 * psi E (v q) * |k (v q)-l (v q)|

def inDiff (k l : V → ℝ) (q : Ray) := q.1 * |k (minus q)-l (minus q)|

theorem reflection {E α : ℝ} (hE : 0 ≤ E) (hα : α ∈ Icc (0:ℝ) 1)
    (hemit : Integrable (fun q => rate q * psi E (plus q)) rays)
    (havg : (∫ q, rate q * psi E (plus q) ∂rays) ≤ 1+E/2)
    {k l : V → ℝ} (hk : ∀ᵐ q ∂rays, reconciled k α q)
    (hl : ∀ᵐ q ∂rays, reconciled l α q)
    (hk' : Integrable (fun q => q.1 * k (minus q)) rays)
    (hl' : Integrable (fun q => q.1 * l (minus q)) rays)
    (h₁ : Integrable (face E plus k l) rays) (h₂ : Integrable (face E minus k l) rays) :
    (∫ q, face E plus k l q ∂rays) ≤ ∫ q, face E minus k l q ∂rays := by
  have hD : Integrable (inDiff k l) rays := by
    apply (hk'.sub hl').abs.congr
    filter_upwards [a_pos] with q hq
    simp only [inDiff,Pi.sub_apply,← mul_sub,abs_mul,abs_of_pos hq]
  have hJ : |flux k - flux l| ≤ ∫ q, inDiff k l q ∂rays := by
    rw [flux,flux,← integral_sub hk' hl']
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    apply integral_congr_ae
    filter_upwards [a_pos] with q hq
    rw [inDiff,← mul_sub,abs_mul,abs_of_pos hq]
  have hJ' : (1+E/2)* |flux k - flux l| ≤ ∫ q, face E minus k l q ∂rays := by
    refine (mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 1+E/2)).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae (hD.const_mul _) h₂
    filter_upwards [a_pos] with q hq
    unfold inDiff face
    rw [← mul_assoc,mul_comm (1+E/2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (psi_reflect hE q hq).2 hq.le) (abs_nonneg _)
  let C := α * |flux k - flux l|
  have ha := hα.1
  have ha' := sub_nonneg.mpr hα.2
  have hmajor : (∫ q, face E plus k l q ∂rays) ≤
      ∫ q, (1-α) * face E minus k l q + C*(rate q * psi E (plus q)) ∂rays := by
    apply integral_mono_ae h₁ ((h₂.const_mul _).add (hemit.const_mul _))
    filter_upwards [a_pos,hk,hl] with q hq h₃ h₄
    have hgas : 0 < wallGas q := by unfold wallGas; positivity
    have hh : |k (plus q)-l (plus q)| ≤ (1-α)* |k (minus q)-l (minus q)| +
        α*wallGas q* |flux k - flux l| := by
      have h5 : k (plus q)-l (plus q) = (1-α)*(k (minus q)-l (minus q)) +
          α*wallGas q*(flux k - flux l) := by
        unfold reconciled at h₃ h₄
        rw [h₃,h₄]
        ring
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ha',abs_of_nonneg (mul_nonneg ha hgas.le)]
    refine (mul_le_mul_of_nonneg_left hh
      (mul_nonneg hq.le (psi_pos hE (plus q)).le)).trans ?_
    unfold face rate C
    have h6 := mul_le_mul_of_nonneg_left (psi_reflect hE q hq).1
      (show 0 ≤ (1-α)*q.1* |k (minus q)-l (minus q)| by positivity)
    simp only [Pi.add_apply]
    linarith only [h6]
  rw [integral_add (h₂.const_mul _) (hemit.const_mul _), integral_const_mul, integral_const_mul] at hmajor
  have hh := mul_le_mul_of_nonneg_left havg (by unfold C; positivity : 0 ≤ C)
  unfold C at hh hmajor
  linarith only [hmajor,hh,mul_le_mul_of_nonneg_left hJ' ha]

end
end Column.Stability
