-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PowerUnits
public import Column.WallLimit
public import Column.Versions
public import Column.LocalOrder

@[expose] public section
namespace Column.Weights
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Column.Units Stability Rates Versions WallDecay
variable {f : Gas} {m q p c g θ α : ℝ}

theorem bound_until {P T : ℝ} (hP : OnInterval T α p P f)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂space, (1+2*energy 1 z.1 z.2)^(p/2) * val f t z ≤ P := by
  have hm := hP.at_time t
  have h : MeasurableSet {z : Point | (1+2*energy 1 z.1 z.2)^(p/2) * val f t z ≤ P} :=
    measurableSet_le (Measurable.mul (by unfold energy; fun_prop) hm) measurable_const
  refine (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioi (0:ℝ)))
    (ν := volume) (p := fun z : Point => (1+2*energy 1 z.1 z.2)^(p/2) * val f t z ≤ P)
    h).mpr ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact hP.bound t ht

theorem interval_error (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hp : 6 < p) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Icc (0:ℝ) T,
      ∀ᵐ z ∂space, radius z ^ p * error f m s z ≤ B := by
  obtain ⟨P,hP⟩ := hf T hT
  obtain ⟨F,hF,hv⟩ := hP.borel hT
  have hM := equilibrium_solution one_pos one_pos hm ha hp
  obtain ⟨Q,hQ,hJ⟩ := all_intervals hM
  refine ⟨max P 0+Q,by positivity,fun t ht => ?_⟩
  filter_upwards [bound_until (hF.shorten (le_refl T) (le_max_left P 0)) ht,unit_bound hJ ht.1,radius_ge,hv t ht]
    with z hz hz' hr he
  have hi : |val F t z - val (equilibrium m 1 1) t z| ≤
      val F t z + val (equilibrium m 1 1) t z := by
    refine (abs_sub_le _ 0 _).trans ?_
    unfold val
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hF.nonneg t z.1 z.2),
      abs_of_nonneg (hM.nonneg t z.1 z.2)]
  have hX := Real.one_le_sqrt.mp hr
  have hw := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg
    (show 0 ≤ 1+2*energy 1 z.1 z.2 by linarith) (p/2))
  rw [mul_add] at hw
  rw [radius,Real.sqrt_eq_rpow,← Real.rpow_mul (by linarith),
    show (1:ℝ)/2*p = p/2 by ring,error,← he]
  exact hw.trans (add_le_add hz hz')

theorem finite_local (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hp : 6 < p) (hqp : q < p) (hc : 0 < c) :
    finiteOn f m (powerWeight p q c) := by
  intro T hT
  obtain ⟨B,hB,hb⟩ := interval_error hf ha hm hp (show 0 < T+1 by linarith)
  let F : Gas := fun s => f (min s T)
  have hh : ∃ b : ℝ, 0 < b ∧ ∀ s : ℝ, 0 ≤ s →
      ∀ᵐ z ∂space, radius z ^ p * error F m s z ≤ b :=
    ⟨B,hB,fun s hs => hb (min s T) ⟨le_min hs hT,(min_le_right _ _).trans (by linarith)⟩⟩
  obtain ⟨K,hK,hk⟩ := power_finite hc hqp hh T hT
  refine ⟨K,hK,fun s hs => ?_⟩
  simpa only [error,val,F,min_eq_left hs.2] using hk s hs

/-- Theorem 6.1(i) with just the two energy inputs for a locally bounded solution. -/
theorem power_rate (hf : ∀ T : ℝ, 0 < T → ∃ P, Local T α p P f)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hq : 6 < q) (hp : q < p) (hc : c ∈ Ioc (0:ℝ) 1)
    (hh : high f m (powerWeight p q c)) (hl : low f m q) :
    powerProfile f 1 1 m p q := by
  exact power_profile hq hp hc (finite_local hf ha hm (hq.trans hp) hp hc.1) hh hl

/-- The same result in the physical variables of Theorem 1.3. -/
theorem normalized_rate (hg : 0 < g) (hθ : 0 < θ)
    (hf : ∀ T : ℝ, 0 < T → ∃ P, PhysicalLocal T g θ α p P f)
    (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hq : 6 < q) (hp : q < p) (hc : c ∈ Ioc (0:ℝ) 1)
    (hh : high (convertGas g (sqrt θ) f) m (powerWeight p q c))
    (hl : low (convertGas g (sqrt θ) f) m q) :
    powerProfile f g θ m p q := by
  have hb := Real.sqrt_pos.mpr hθ
  have hF := HTheorem.local_scale hg hb (f := f) (p := p) (α := α) (by rwa [Real.sq_sqrt hθ.le])
  simpa only [Real.sq_sqrt hθ.le] using
    scaled_power hg hb hp (power_rate hF ha hm hq hp hc hh hl)

end
end Column.Weights
