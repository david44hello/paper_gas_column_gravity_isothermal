-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CutEstimate
public import Column.PlaneAngle
public import Column.AngularCap

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {b : Factor} {g : ℝ}

theorem cap_ineq (h : Admissible f b) (hg : 0 < g) (κ : ℝ) (q : Cell)
    (hx : 0 < q.2) (p : Pair) (σ : Direction) (hs : σ ∈ cap) (hp : 0 < speed p) :
    let z := record (q,p,σ)
    first g κ f b z ≤ 2*directed g (κ/4) f (turn z) + changes g κ f b z := by
  let z := record (q,p,σ)
  change first g κ f b z ≤ _
  by_cases hh : κ ≤ vertical g z.1 z.2.1
  · have he : κ ≤ highest g z := hh.trans (le_max_left _ _)
    have he' : κ/4 ≤ vertical g (turn z).1 (turn z).2.1 :=
      (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 4)).trans
        (angle_high (p := p) hs hg hx)
    have hgap : 1/2 ≤ gap (turn z).2.1 := angle_gap hs hp
    have hm := nonneg_pair h (turn z).1 (turn z).2.1
    change first g κ f b z ≤ 2*directed g (κ/4) f (turn z) + changes g κ f b z
    unfold first directed changes cut
    rw [ite_eq_left hh, ite_eq_left he', ite_eq_left he]
    refine (switch_bound h z).trans (add_le_add_left ?_ _)
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    exact (intensity_le h _).trans (by linarith only [mul_le_mul_of_nonneg_right hgap hm])
  simp [first,cut,hh]

theorem angles (h : Admissible f b) (hg : 0 < g) (κ : ℝ) (q : Cell)
    (hx : 0 < q.2) (p : Pair) :
    angular cap * (∫⁻ σ, ENNReal.ofReal (speed p) * first g κ f b (record (q,p,σ)) ∂angular)
    ≤ ∫⁻ σ, ENNReal.ofReal (speed p) *
      (2*directed g (κ/4) f (turn (record (q,p,σ))) +
        changes g κ f b (record (q,p,σ))) ∂angular := by
  let a := ENNReal.ofReal (speed p) * cut κ (vertical g q p)
    (ENNReal.ofReal (b q (speed p)*pairMass f q p))
  change angular cap * (∫⁻ _ : Direction, a ∂angular) ≤ _
  rw [lintegral_const,measure_univ,mul_one,mul_comm (angular cap),
    ← setLIntegral_const]
  refine le_trans (setLIntegral_mono' cap_measurable ?_) (setLIntegral_le_lintegral _ _)
  intro σ hσ
  rcases (norm_nonneg (p.1-p.2)).eq_or_lt with h0|hp
  · have hzero : speed p = 0 := h0.symm
    simp [a,hzero]
  exact mul_le_mul_right (cap_ineq h hg κ q hx p σ hσ hp) _

theorem by_pair (F : History → ℝ≥0∞) (hF : Measurable F) (q : Cell) :
    atCell F q = ∫⁻ p : Pair, ∫⁻ σ, ENNReal.ofReal (speed p) * F (record (q,p,σ)) ∂angular := by
  have hm : Measurable (fun u : Shots => ENNReal.ofReal (speed u.1) * F (record (q,u))) :=
    (ENNReal.measurable_ofReal.comp (speed_meas.comp measurable_fst)).mul
      (hF.comp (record_meas.comp (measurable_const.prodMk measurable_id)))
  exact lintegral_prod _ hm.aemeasurable

theorem zone_height (I : Set ℝ) : ∀ᵐ q ∂zone I, 0 < q.2 := by
  exact (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))

theorem cone_bound (h : Admissible f b) (hg : 0 < g) (I : Set ℝ) (κ : ℝ) :
    angular cap * before I f b g κ ≤
      2 * passing I f g (κ/4) + variation I f b g κ := by
  let F := first g κ f b
  let J := directed g (κ/4) f
  let G := fun z => 2*J (turn z) + changes g κ f b z
  have hf : Measurable F := first_meas g κ h
  have hj : Measurable J := directed_meas _ _ h
  have ht : Measurable (fun z => J (turn z)) := hj.comp turn_meas
  have hm : Measurable (fun z => 2*J (turn z)) := measurable_const.mul ht
  have hG : Measurable G := hm.add (changes_meas g κ h)
  calc
    angular cap * before I f b g κ ≤ ∫⁻ z, G z ∂collisions I := by
      unfold before
      rw [cells I _ hf, cells I _ hG, ← lintegral_const_mul _ (atCell_meas hf)]
      apply lintegral_mono_ae
      filter_upwards [zone_height I] with q hq
      rw [by_pair F hf,by_pair G hG,
        ← lintegral_const_mul' _ _ (measure_ne_top angular cap)]
      exact lintegral_mono (angles h hg κ q hq)
    _ = _ := by
      unfold G
      rw [lintegral_add_left hm, lintegral_const_mul _ ht, ← exchange I J hj]
      rfl

end
end Column.Mirror
