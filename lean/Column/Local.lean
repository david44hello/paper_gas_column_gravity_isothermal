-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Balance
public import Column.Equation

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {T α p P : ℝ} {f : Gas}

theorem Solution_local (hf : Solution f 1 1 α p) (T : ℝ) :
    ∃ P : ℝ, 0 < P ∧ OnInterval T α p P f := by
  obtain ⟨M,hM,hb⟩ := hf.uniform
  refine ⟨M,hM,hf.measurable,hf.nonneg,?_,?_⟩
  · intro t ht
    filter_upwards [hb t ht.1] with x hx hx'
    filter_upwards [hx hx'] with v hv
    simpa only [div_one,abs_of_nonneg (hf.nonneg _ _ _)] using hv
  filter_upwards [hf.equation] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [hz] with d hd
  refine ⟨fun _ => hd.2,?_⟩
  intro l r hl hlr hr ht _
  simpa only [div_one] using hd.1 l r hl hlr hr ht

theorem OnInterval.meas (hf : OnInterval T α p P f) :
    Measurable (Function.uncurry (val f)) :=
  hf.measurable.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

theorem OnInterval.at_time (hf : OnInterval T α p P f) (t : ℝ) :
    Measurable (val f t) := hf.meas.comp (measurable_const.prodMk measurable_id)

theorem OnInterval.at_slice (hf : OnInterval T α p P f) (t x : ℝ) :
    Measurable (f t x) :=
  (hf.at_time t).comp (measurable_const.prodMk measurable_id)

theorem ae_ray_ext {P : Ray → ℝ → Prop}
    (hm : MeasurableSet {p : Ray × ℝ | P p.1 p.2})
    (ha : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ, P (a,y,z) u) :
    ∀ᵐ p ∂rays.prod volume, P p.1 p.2 := by
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  refine ae_ray ha ?_
  simp only [ae_iff]
  exact measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν := volume) hm.compl) measurable_const

def traceBound (f : Gas) (T p P t : ℝ) (q : Ray) (u : ℝ) : Prop :=
  t ∈ Icc 0 T → u ∈ Ioo 0 (duration q) →
    (1+2*shell q.1 q.2.1 q.2.2)^(p/2) * val f t (point q u) ≤ P

theorem traceBound_meas (hf : OnInterval T α p P f) :
    MeasurableSet {z : ℝ × Ray × ℝ | traceBound f T p P z.1 z.2.1 z.2.2} := by
  unfold traceBound
  apply MeasurableSet.imp (measurable_fst measurableSet_Icc)
  apply MeasurableSet.imp
    ((measurableSet_lt measurable_const measurable_snd.snd).inter
      (measurableSet_lt measurable_snd.snd (measurable_const.mul measurable_snd.fst.fst)))
  apply measurableSet_le _ measurable_const
  apply Measurable.mul (by unfold shell; fun_prop)
  exact hf.meas.comp (measurable_fst.prodMk (point_meas.comp measurable_snd))

theorem OnInterval.swept_bound (hf : OnInterval T α p P f) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ, ∀ᵐ u : ℝ,
      traceBound f T p P (d+u) (a,y,z) u := by
  have hm := traceBound_meas hf
  have h : ∀ᵐ t : ℝ, ∀ᵐ q ∂rays.prod (volume : Measure ℝ),
      traceBound f T p P t q.1 q.2 := by
    apply Eventually.of_forall
    intro t
    refine ae_ray_ext (P := traceBound f T p P t)
      (hm.preimage ((measurable_const (a := t)).prodMk measurable_id)) ?_
    by_cases ht : t ∈ Icc (0:ℝ) T
    · have h₀ : MeasurableSet {q : Point | (1+2*energy 1 q.1 q.2)^(p/2)*f t q.1 q.2 ≤ P} :=
        measurableSet_le (Measurable.mul (by unfold energy; fun_prop)
          (hf.at_time t)) measurable_const
      filter_upwards [ae_physical zero_lt_one h₀ (hf.bound t ht)] with a ha ha'
      filter_upwards [ha ha'] with y hy
      filter_upwards [hy] with z hz
      filter_upwards [hz] with u hu _ hu'
      simpa only [energy_flight zero_lt_one, val, point] using hu hu'
    · exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ => Eventually.of_forall fun _ ht' => (ht ht').elim
  have hs := (Measure.ae_ae_comm (p := fun t (q : Ray × ℝ) =>
    traceBound f T p P t q.1 q.2) hm).mp h
  have hr := Measure.ae_ae_of_ae_prod hs
  filter_upwards [on_rays hr] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  apply (Measure.ae_ae_comm (p := fun d u => traceBound f T p P (d+u) (a,y,z) u)
    (hm.preimage (show Measurable (fun z' : ℝ × ℝ => (z'.1+z'.2,(a,y,z),z'.2))
      by fun_prop))).mpr
  filter_upwards [hz] with u hu
  exact (measurePreserving_add_right volume u).quasiMeasurePreserving.ae hu

end
end Column.Stability
