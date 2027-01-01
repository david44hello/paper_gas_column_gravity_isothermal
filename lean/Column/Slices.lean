-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Definitions

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

theorem ae_affine {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, P x)
    {b : ℝ} (hb : b ≠ 0) (c : ℝ) : ∀ᵐ u : ℝ, P (b*u+c) :=
  (Measure.quasiMeasurePreserving_smul volume hb).ae
    ((measurePreserving_add_right volume c).quasiMeasurePreserving.ae h)

theorem ae_reflect {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, P x)
    (c : ℝ) : ∀ᵐ u : ℝ, P (c-u) := by
  filter_upwards [ae_affine h (by norm_num : (-1 : ℝ) ≠ 0) c] with u hu
  convert hu using 1
  ring

/-- A spacetime null set has zero length on almost every flight. For fixed
nonzero u the dependence of time on d and of height on a is affine. -/
theorem ae_flights {P : ℝ → ℝ → Prop} {g : ℝ} (hg : 0 < g)
    (hmeas : MeasurableSet {q : ℝ × ℝ | P q.1 q.2})
    (hp : ∀ᵐ t : ℝ, ∀ᵐ x : ℝ, P t x) :
    ∀ᵐ a : ℝ, ∀ᵐ d : ℝ, ∀ᵐ u : ℝ, P ((d+u)/g) (height g a u) := by
  let R (u : ℝ) (q : ℝ × ℝ) := P ((q.2+u)/g) (height g q.1 u)
  have hR : MeasurableSet {z : ℝ × (ℝ × ℝ) | R z.1 z.2} := by
    exact hmeas.preimage (f := fun z : ℝ × (ℝ × ℝ) =>
      ((z.2.2+z.1)/g, height g z.2.1 z.1)) (by unfold height; fun_prop)
  have hswap := (Measure.ae_ae_comm hmeas).mp hp
  have main : ∀ᵐ u : ℝ, ∀ᵐ q : ℝ × ℝ, R u q := by
    filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff]] with u hu
    apply (Measure.ae_prod_iff_ae_ae (p := R u)
      (hR.preimage (measurable_const.prodMk measurable_id : Measurable
        (fun q : ℝ × ℝ => (u,q))))).mpr
    filter_upwards [ae_affine hswap (div_ne_zero hu hg.ne') (-u^2/(2*g))] with a ha
    filter_upwards [ae_affine ha (inv_ne_zero hg.ne') (u/g)] with d hd
    unfold R height
    convert hd using 1 <;> ring
  exact Measure.ae_ae_of_ae_prod ((Measure.ae_ae_comm (p := R) hR).mp main)

def GoodSlice (f : Gas) (g p S t x : ℝ) : Prop :=
  0 ≤ t → 0 < x → ∀ᵐ w : V, f t x w ≤ S * (1 + 2*g*x + ‖w‖^2)^(-p/2)

theorem goodSlice_meas {f : Gas} {g p S : ℝ}
    (hf : Measurable (fun q : (ℝ × ℝ) × V => f q.1.1 q.1.2 q.2)) :
    MeasurableSet {q : ℝ × ℝ | GoodSlice f g p S q.1 q.2} := by
  unfold GoodSlice
  apply MeasurableSet.imp (measurableSet_le measurable_const measurable_fst)
  apply MeasurableSet.imp (measurableSet_lt measurable_const measurable_snd)
  have bad : MeasurableSet {q : (ℝ × ℝ) × V |
      ¬ f q.1.1 q.1.2 q.2 ≤ S * (1+2*g*q.1.2+‖q.2‖^2)^(-p/2)} :=
    (measurableSet_le hf (by fun_prop)).compl
  simp only [ae_iff]
  exact measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν := volume) bad) measurable_const

theorem Envelope.along {f : Gas} {g p S : ℝ} (h : Envelope f g p S)
    (hg : 0 < g) (hf : Measurable (fun q : (ℝ × ℝ) × V => f q.1.1 q.1.2 q.2)) :
    ∀ᵐ a : ℝ, ∀ᵐ d : ℝ, ∀ᵐ u : ℝ,
      GoodSlice f g p S ((d+u)/g) (height g a u) := by
  apply ae_flights hg (goodSlice_meas (f := f) (g := g) (p := p) (S := S) hf)
  refine Eventually.of_forall fun t => ?_
  by_cases ht : 0 ≤ t
  · filter_upwards [h t ht] with x hx
    exact fun _ => hx
  · exact Eventually.of_forall fun x h => (ht h).elim

theorem regular_slices {f : Gas} {g θ α p S : ℝ}
    (hf : BoundedSolution f g θ α p S) :
    ∀ᵐ a : ℝ, ∀ᵐ d : ℝ, ∀ᵐ u : ℝ,
      GoodSlice f g p S ((d+u)/g) (height g a u) :=
  hf.bound.along hf.gravity hf.measurable

end
end Column
