-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Model
public import Column.LogRecovery

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

/-- A measurable family of cells can be extracted even though localLaw
only asks for a Maxwellian separately on almost every velocity slice. -/
theorem cell_version {f : Gas} (hm : AEMeasurable (sample f) volume)
    (hl : ∀ᵐ t ∂clock, ∀ᵐ z ∂inAir t, localLaw (f t z)) :
    ∃ F : ℝ → ℝ → Cell, frameMeas F ∧ agrees f F := by
  let B := hm.mk (sample f)
  let k (q : ℝ × ℝ) (v : V) := B (q.1,q.2,v)
  have hk : Measurable (Function.uncurry k) :=
    hm.measurable_mk.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  choose L hL hlog using recover_log k hk
  refine ⟨fun t z => recover (fun v => L v (t,z)),recover_meas hL,?_⟩
  have he : ∀ᵐ t : ℝ, ∀ᵐ q : Label, sample f (t,q) = B (t,q) :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) hm.ae_eq_mk
  unfold agrees
  filter_upwards [hl, ae_restrict_of_ae (s := Ioo (0:ℝ) 1) he,
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht ht' hti
  have he' : ∀ᵐ z : ℝ, ∀ᵐ v : V, sample f (t,z,v) = B (t,z,v) :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) ht'
  filter_upwards [ht,ae_restrict_of_ae (s := domain t) he',
    ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t^2/2))] with z hz hz' hzi
  obtain ⟨M,hM⟩ := cell_of_local hz
  have hK : ∀ᵐ v : V, k (t,z) v = value M v := by
    filter_upwards [hz',hM] with v hv hv'
    change B (t,z,v) = _
    rw [← hv]
    simp [sample,hti,show t^2/2 < z from hzi,hv']
  have hLL : (fun v => L v (t,z)) = (fun v => log (value M v)) :=
    funext fun v => hlog v (t,z) M hK
  rw [hLL,recover_value]
  exact hM

end
end Column.Falling
