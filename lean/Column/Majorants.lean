-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Cost
public import Column.Profiles

@[expose] public section
namespace Column.Rates
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def weighted (g k : ℝ) (H : ℝ → ℝ) (x : ℝ) (v : V) :=
  ENNReal.ofReal (momentWeight k (energy g x v) * H (energy g x v))

def integralWeight (g k : ℝ) (H : ℝ → ℝ) :=
  ∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, weighted g k H x v

structure Majorant (g k : ℝ) (H : ℝ → ℝ) (a : ℝ) : Prop where
  meas : Measurable H
  pos : ∀ E : ℝ, 0 ≤ E → 0 ≤ H E
  nonneg : 0 ≤ a
  estimate : integralWeight g k H ≤ ENNReal.ofReal a

variable {g k a b θ m q r t : ℝ} {f : Gas} {H K : ℝ → ℝ}

theorem weighted_meas (g k : ℝ) (h : Measurable H) :
    Measurable (Function.uncurry (weighted g k H)) := by
  unfold Function.uncurry weighted momentWeight energy
  fun_prop

private theorem sum_bound (F G J : ℝ → V → ℝ≥0∞) (hm : Measurable (Function.uncurry F))
    (he : ∀ x : ℝ, 0 < x → ∀ v : V, J x v = F x v + G x v) :
    (∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, J x v) ≤
      (∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, F x v) + ∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, G x v := by
  have h₂ : Measurable (fun x => ∫⁻ v : V, F x v) :=
    hm.lintegral_prod_right' (ν := (volume : Measure V))
  rw [← lintegral_add_left h₂]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hv : Measurable (F x) :=
    hm.comp ((measurable_const (a := x)).prodMk measurable_id)
  rw [← lintegral_add_left hv]
  exact lintegral_mono (fun v => (he x hx v).le)

theorem Majorant.add (hg : 0 < g) (h : Majorant g k H a) (h' : Majorant g k K b) :
    Majorant g k (fun E => H E + K E) (a+b) := by
  refine ⟨h.meas.add h'.meas,fun E he => add_nonneg (h.pos E he) (h'.pos E he),
    add_nonneg h.nonneg h'.nonneg,?_⟩
  rw [ENNReal.ofReal_add h.nonneg h'.nonneg]
  refine le_trans ?_ (add_le_add h.estimate h'.estimate)
  refine sum_bound (weighted g k H) (weighted g k K) (weighted g k (fun E => H E + K E))
    (weighted_meas g k h.meas) ?_
  intro x hx v
  have he : 0 ≤ energy g x v := by unfold energy; positivity
  have hp : 0 ≤ momentWeight k (energy g x v) := by unfold momentWeight; positivity
  unfold weighted
  rw [mul_add,ENNReal.ofReal_add (mul_nonneg hp (h.pos _ he)) (mul_nonneg hp (h'.pos _ he))]

theorem Majorant.mul {c : ℝ} (h : Majorant g k H a) (hc : 0 ≤ c) :
    Majorant g k (fun E => c*H E) (c*a) := by
  refine ⟨measurable_const.mul h.meas,fun E he => mul_nonneg hc (h.pos E he),
    mul_nonneg hc h.nonneg,?_⟩
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right h.estimate _)
  unfold integralWeight
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  unfold weighted
  rw [mul_left_comm,ENNReal.ofReal_mul hc]

theorem Majorant.bound_enn (hg : 0 < g) (h : Majorant g k H a) (hd : dominated f g θ m t H) :
    moment f g θ m t (momentWeight k) ≤ ENNReal.ofReal a := by
    refine le_trans ?_ h.estimate
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hd] with x hx hx'
    have hxp : 0 < x := hx
    apply lintegral_mono_ae
    filter_upwards [hx' hx] with v hv
    have he : 0 ≤ energy g x v := by unfold energy; positivity
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hv (by unfold momentWeight; positivity))

theorem profile_integral (hg : 0 < g) (hθ : 0 < θ) (hq : 0 ≤ q) (hr : 0 < r)
    (hj : 5+k-q < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      Majorant g k (profile θ q r t) (C * scale (5+k-q) r t) := by
  obtain ⟨A,hA,ha⟩ := cost_bound hg hr hj
  let B := (max 1 θ)^(q/2)*(max 1 θ)^r
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*A,by positivity,fun t ht => ?_⟩
  have ht' : 0 ≤ t := by linarith
  refine ⟨by unfold profile kernel; fun_prop,
    fun E he => by unfold profile kernel; positivity,
    mul_nonneg (by positivity) (scale_pos ht _ _).le,?_⟩
  rw [mul_assoc, ENNReal.ofReal_mul hB.le]
  refine le_trans ?_ (mul_le_mul_right (ha t ht) _)
  unfold cost integralWeight
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  have he : 0 ≤ energy g x v := by unfold energy; positivity
  have hp : 0 ≤ momentWeight k (energy g x v) := by unfold momentWeight; positivity
  unfold weighted
  rw [← ENNReal.ofReal_mul hB.le,mul_left_comm B]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rescale hθ hq hr.le ht' he) hp)

end
end Column.Rates
