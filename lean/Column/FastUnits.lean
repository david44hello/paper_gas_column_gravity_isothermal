-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FastClosure
public import Column.GlobalScale

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Column.Units Stability WallDecay
variable {f : Gas} {m l b c g a θ : ℝ}

theorem scale_error (hg : 0 < g) (ha : 0 < a) (m t : ℝ) (f : Gas) (z : Point) :
    error (convertGas g a f) m (g*t/a) z =
      a^5/g * |f t ((a^2/g)*z.1) (a • z.2) -
        barometric m g (a^2) (energy g ((a^2/g)*z.1) (a • z.2))| := by
  unfold error val convertGas velocity
  rw [time_eq hg ha, ← target_scale hg ha, ← mul_sub,abs_mul,abs_of_pos
    (by positivity : 0 < a^5/g)]

theorem power_convert (hg : 0 < g) (ha : 0 < a) (hl : 0 < l)
    {t : ℝ} (ht : 0 ≤ t) {z : Point} (hz : 1 ≤ radius z) :
    min ((1/a^2)^(l/2)) ((g/a)^(l/(1+l))) *
      ((energy g (a^2/g*z.1) (a • z.2))^(l/2) + t^(l/(1+l))) ≤
        radius z^l+(g*t/a)^(l/(1+l)) := by
  let E := energy g (a^2/g*z.1) (a • z.2)
  have hE : 0 ≤ energy 1 z.1 z.2 := by
    linarith [Real.one_le_sqrt.mp hz]
  have he : 0 ≤ E := by
    have he' : 0 ≤ E/a^2 := (energy_scale hg ha _ _).trans_ge hE
    simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_pos ha)).mp he'
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg he (l/2))).trans ?_
    rw [← Real.mul_rpow (by positivity) he,one_div,inv_mul_eq_div]
    unfold E
    rw [energy_scale hg ha,radius,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
      show (1:ℝ)/2*l = l/2 by ring]
    exact Real.rpow_le_rpow hE (by linarith) (by positivity)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (Real.rpow_nonneg ht (l/(1+l)))).trans_eq ?_
  rw [← Real.mul_rpow (by positivity) ht,div_mul_eq_mul_div]

theorem fast_units (hg : 0 < g) (ha : 0 < a) (hl : 0 < l)
    (hb : 0 < b) (hc : c ∈ Ioc (0:ℝ) 1)
    (htail : tailBound (convertGas g a f) m l (8*b))
    (hh : high (convertGas g a f) m (fastWeight l b c))
    (hs : low (convertGas g a f) m 7) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ᵐ z ∂space,
      |val f t z - barometric m g (a^2) (energy g z.1 z.2)| ≤
        C * exp (-B*((energy g z.1 z.2)^(l/2)+t^(l/(1+l)))) := by
  obtain ⟨B,C,hB,hC,h⟩ := fast_profile hl hb hc htail hh hs
  let D := min ((1/a^2)^(l/2)) ((g/a)^(l/(1+l)))
  let A := a^5/g
  have hA : 0 < A := by unfold A; positivity
  have hx : 0 < a^2/g := by positivity
  refine ⟨B*D,C/A,by unfold D; positivity,by positivity,fun t ht => ?_⟩
  have hi := (h (g*t/a) (by positivity)).and radius_ge
  filter_upwards [(space_map (inv_pos.mpr hx) (inv_pos.mpr ha)).ae hi] with z hz
  obtain ⟨h1,h2⟩ := hz
  have he := power_convert hg ha hl ht h2
  rw [scale_error hg ha,mul_inv_cancel_left₀ hx.ne',smul_inv_smul₀ ha.ne'] at h1
  rw [mul_inv_cancel_left₀ hx.ne',smul_inv_smul₀ ha.ne'] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hA,mul_comm]
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  rw [← neg_mul, mul_assoc]
  exact mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hB.le)

/-- Theorem 1.4(i) from the inputs of 6.2(i) on the normalized gas. -/
theorem fast_physical (hg : 0 < g) (hθ : 0 < θ) (hl : 0 < l)
    (hb : 0 < b) (hc : c ∈ Ioc (0:ℝ) 1)
    (htail : tailBound (convertGas g (sqrt θ) f) m l (8*b))
    (hh : high (convertGas g (sqrt θ) f) m (fastWeight l b c))
    (hs : low (convertGas g (sqrt θ) f) m 7) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ᵐ z ∂space,
      |val f t z - barometric m g θ (energy g z.1 z.2)| ≤
        C * exp (-B*((energy g z.1 z.2)^(l/2)+t^(l/(1+l)))) := by
  simpa only [Real.sq_sqrt hθ.le] using
    fast_units hg (Real.sqrt_pos.mpr hθ) hl hb hc htail hh hs

end
end Column.Weights
