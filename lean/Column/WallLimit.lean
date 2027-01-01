-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FluxUniform
public import Column.LateFlights
public import Column.EntropyBound
public import Column.LiftBack
public import Column.PowerCut

@[expose] public section
namespace Column.WallDecay
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability
variable {f : Gas} {m α p q : ℝ}

theorem unit_bound {P : ℝ} (hP : ∀ t : ℝ, OnInterval t α p P f)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z ∂space, (1+2*energy 1 z.1 z.2)^(p/2) * val f t z ≤ P := by
  have hm := (hP t).at_time t
  have h : MeasurableSet {z : Point | (1+2*energy 1 z.1 z.2)^(p/2) * val f t z ≤ P} :=
    measurableSet_le (Measurable.mul (by unfold energy; fun_prop) hm) measurable_const
  refine (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioi (0:ℝ)))
    (ν := volume) (p := fun z : Point => (1+2*energy 1 z.1 z.2)^(p/2) * val f t z ≤ P)
    h).mpr ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact (hP t).bound t ⟨ht,le_rfl⟩

theorem band (hf : Solution f 1 1 α p) (hm : 0 < m)
    (h : flightGrowth f m) (hj : lateFlux f m)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) :
    ∀ᶠ t : ℝ in atTop, ∀ᵐ z ∂space, 1+2*energy 1 z.1 z.2 ≤ R^2 →
      |val f t z - barometric m 1 1 (energy 1 z.1 z.2)| ≤ δ := by
  filter_upwards [late_flights hf hm h hj hδ hR] with t ht
  refine lift_back (P := fun z => 1+2*energy 1 z.1 z.2 ≤ R^2 →
    |val f t z - barometric m 1 1 (energy 1 z.1 z.2)| ≤ δ) ?_ ?_
  · obtain ⟨_,_,hi⟩ := Solution_local hf t
    have hmeas := hi.at_time t
    unfold barometric energy
    apply MeasurableSet.imp (measurableSet_le (by fun_prop) measurable_const)
    exact measurableSet_le (by fun_prop) measurable_const
  simpa only [val,energy_flight one_pos] using ht

theorem sup_zero (hf : Solution f 1 1 α p) (hm : 0 < m)
    (h : flightGrowth f m) (hj : lateFlux f m) (hq : q < p) :
    Tendsto (fun t => supError f 1 1 m t q) atTop (𝓝 0) := by
  obtain ⟨P,_,hI⟩ := all_intervals hf
  have hM := equilibrium_solution one_pos one_pos hm hf.accommodation hf.power
  obtain ⟨Q,_,hJ⟩ := all_intervals hM
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases ht : ε = ⊤
  · exact Eventually.of_forall fun _ => ht.symm ▸ le_top
  obtain ⟨R,δ,hR,hδ,hb⟩ := power_cut (C := P+Q) hq
    (ENNReal.toReal_pos hε.ne' ht)
  filter_upwards [eventually_ge_atTop 0,band hf hm h hj hδ hR] with t ht' htR
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [unit_bound hI ht',unit_bound hJ ht',Isolated.positive one_pos,htR]
    with z hz hz' he hr
  let X := 1+2*energy 1 z.1 z.2
  have hX : 1 ≤ X := le_add_of_nonneg_right (mul_nonneg two_pos.le he)
  have hXp : 0 < X := one_pos.trans_le hX
  have hi : |val f t z - val (equilibrium m 1 1) t z| ≤
      val f t z + val (equilibrium m 1 1) t z := by
    refine (abs_sub_le _ 0 _).trans ?_
    unfold val
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hf.nonneg t z.1 z.2),
      abs_of_nonneg (hM.nonneg t z.1 z.2)]
  have hw := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hXp.le (p/2))
  rw [mul_add] at hw
  have hc := hb X _ hX (abs_nonneg _) (hw.trans (add_le_add hz hz')) hr
  unfold weightedError
  rw [div_one]
  exact (ENNReal.ofReal_le_ofReal hc).trans_eq (ENNReal.ofReal_toReal ht)

/-- Convergence at every subcritical weight, and relative entropy for
p greater than seven, given the global bound and two late-time estimates. -/
theorem wall_limit (hf : Solution f 1 1 α p) (hm : 0 < m)
    (h : flightGrowth f m) (ha : meanFlux f m) :
    (∀ q : ℝ, q < p → Tendsto (fun t => supError f 1 1 m t q) atTop (𝓝 0)) ∧
      (7 < p → Tendsto (entropy f m) atTop (𝓝 0)) := by
  have hs := fun q : ℝ => sup_zero hf hm h (flux_uniform hf hm h ha) (q := q)
  refine ⟨hs,fun hp => ?_⟩
  obtain ⟨q,hq,hqp⟩ := exists_between hp
  obtain ⟨P,_,hI⟩ := all_intervals hf
  apply entropy_zero (S := P) hm hq _ (hs q hqp)
  intro t ht
  filter_upwards [unit_bound hI ht,Isolated.positive one_pos] with z hz he
  have hn := hf.nonneg t z.1 z.2
  exact ⟨hn,(le_mul_of_one_le_left hn (Real.one_le_rpow
    (le_add_of_nonneg_right (mul_nonneg two_pos.le he)) (by linarith))).trans hz⟩

end
end Column.WallDecay
