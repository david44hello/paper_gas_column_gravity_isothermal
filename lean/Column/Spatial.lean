-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Error

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f g : Gas} {T α p P t E L r : ℝ}

theorem integrate_scaled {K : V → ℝ} {A u : ℝ} (hu : 0 ≤ u)
    (h : Integrable K ∧ (∫ v, ‖K v‖) ≤ A) :
    Integrable (fun v => u*K v) ∧ (∫ v, ‖u*K v‖) ≤ u*A := by
  refine ⟨h.1.const_mul _,?_⟩
  simp_rw [norm_mul,Real.norm_of_nonneg hu]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 hu

theorem field_int (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hp : 6 < p) (ht : t ∈ Icc (0:ℝ) T) (hE : 0 ≤ E) (hL : 0 ≤ L) (hr : 1 ≤ r) :
    Integrable (field f g E L r t) space := by
  have hM := uqM_nonneg p P
  have hm : Measurable (field f g E L r t) :=
    (field_meas hf hg E L r).comp (measurable_const.prodMk measurable_id)
  refine (strip_bound hm hr hL ht.1 (by positivity : 0 ≤ (1+E)*(2*uqM p P)) ?_).1
  filter_upwards [hf.fiber ht,hg.fiber ht,ae_restrict_mem measurableSet_Ioi] with x ha hb hx
  have h := integrate_scaled (u := damping L r t x) (exp_pos _).le (ms_control ha hb hp hx hE)
  simpa only [field,damping,massTest,diff,val,mul_assoc] using h

theorem forcing_bound (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hp : 6 < p) (ht : t ∈ Icc (0:ℝ) T) (hE : 0 ≤ E) (hL : 0 ≤ L) (hr : 1 ≤ r) :
    Integrable (forcing f g E L r t) space ∧
      (∫ z, ‖forcing f g E L r t z‖ ∂space) ≤ r*boundForce E L p P := by
  have hm : Measurable (forcing f g E L r t) :=
    (forcing_meas hf hg E L r).comp (measurable_const.prodMk measurable_id)
  have hM := uqM_nonneg p P
  apply strip_bound hm hr hL ht.1 (by unfold boundForce boundSlope; positivity)
  filter_upwards [hf.fiber ht,hg.fiber ht,ae_restrict_mem measurableSet_Ioi] with x ha hb hx
  exact integrate_scaled (u := damping L r t x) (exp_pos _).le (force_int ha hb hp hx hE hL hr)

theorem forcing_int (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hp : 6 < p) (hE : 0 ≤ E) (hL : 0 ≤ L) (hr : 1 ≤ r) :
    Integrable (Function.uncurry (forcing f g E L r)) ((times T).prod space) := by
  have hm := forcing_meas hf hg E L r
  have ha : ∀ᵐ t ∂times T, t ∈ Icc (0:ℝ) T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ha.mono fun _ ht => (forcing_bound hf hg hp ht hE hL hr).1
  have hi : Integrable (fun _ : ℝ => r*boundForce E L p P) (times T) := by
    unfold times
    exact integrable_const _
  apply hi.mono' (hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  filter_upwards [ha] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (forcing_bound hf hg hp ht hE hL hr).2

theorem transported (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hT : 0 < T) (hp : 6 < p) (hP : 0 ≤ P) (hE : 0 ≤ E) (hL : 0 ≤ L) (hr : 1 ≤ r) :
    Transport (field f g E L r) (forcing f g E L r) T := by
  obtain ⟨he,hh⟩ := edge_integrals hf hg hT hp hP hE hL r
  exact ⟨hT.le,field_meas hf hg E L r,forcing_meas hf hg E L r,
    field_int hf hg hp ⟨le_rfl,hT.le⟩ hE hL hr,
    field_int hf hg hp ⟨hT.le,le_rfl⟩ hE hL hr,
    he,hh,forcing_int hf hg hp hE hL hr,evolution hf hg E L r⟩

def errorSize (E p P : ℝ) := (1+E)*(2*uqM (lowPower p) P)

theorem forcing_small (hf : OnInterval T α p P f) (hg : OnInterval T α p P g)
    (hp : 6 < p) (ht : t ∈ Icc (0:ℝ) T) (hE : 0 ≤ E) (hr : 1 ≤ r) :
    (∫ z, forcing f g E (growth E p P) r t z ∂space) ≤
      errorSize E p P * residual p r := by
  have hL := (growth_pos hE p P).le
  have hr' : 0 < r := by linarith
  have hi := (forcing_bound hf hg hp ht hE hL hr).1
  have hc := (res_int hp hr).const_mul (errorSize E p P/r)
  unfold space at hi ⊢
  rw [integral_prod _ hi]
  refine le_trans (integral_mono_ae hi.integral_prod_left hc ?_) ?_
  · filter_upwards [hf.fiber ht,hg.fiber ht,ae_restrict_mem measurableSet_Ioi] with x ha hb hx
    let L := growth E p P
    have ht₁ := ht.1
    have hD : damping L r t x ≤ exp (-(1/r)*x) := by
      apply exp_le_exp.mpr
      rw [neg_mul,neg_mul,one_div,← div_eq_inv_mul]
      linarith [mul_nonneg (show 0 ≤ L from hL) ht₁]
    change (∫ v : V, damping L r t x * (action E (f t x) (g t x) v +
      drift E L r (f t x) (g t x) v)) ≤ _
    rw [integral_const_mul]
    have hM := uqM_nonneg (lowPower p) P
    have htail := (tail_range p hp (le_of_lt hx)).1
    refine (mul_le_mul_of_nonneg_left (signed_control ha hb hp hx hE hr)
      (exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_right hD (by positivity)).trans ?_
    unfold errorSize
    exact le_of_eq (by ring)
  · rw [integral_const_mul,residual_change hr]
    exact le_of_eq (by field_simp)

end
end Column.Stability
