-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearSource
public import Column.NetBalance

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {m α q T : ℝ} {u : History}

private theorem bound_in_space {F : State} {B : ℝ} (hm : Measurable F)
    (hn : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      Integrable (fun v : V => F (x,v)) ∧ (∫ v : V, F (x,v)) = 0 ∧
        (∫ v : V, ‖F (x,v)‖) ≤ B * exp (-x)) :
    Integrable F space ∧ (∫ z, F z ∂space) = 0 ∧
      (∫ z, ‖F z‖ ∂space) ≤ ∫ x in Ioi (0:ℝ), B * exp (-x) := by
  have hb : IntegrableOn (fun x => B * exp (-x)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_neg_Ioi 0).const_mul B
  have hinner : IntegrableOn (fun x => ∫ v : V, ‖F (x,v)‖) (Ioi (0:ℝ)) := by
    apply Integrable.mono' hb hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hn] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hx.2.2
  have hF : Integrable F space :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hn.mono (fun _ hx => hx.1),hinner⟩
  refine ⟨hF,?_,?_⟩
  · rw [space,integral_prod F hF]
    exact (integral_congr_ae (hn.mono fun _ hx => hx.2.1)).trans (integral_zero _ _)
  rw [space,integral_prod (fun z => ‖F z‖) hF.norm]
  exact integral_mono_ae hinner hb (hn.mono fun _ hx => hx.2.2)

theorem source_bound (hm : 0 < m) (hq : 5 < q) (hu : Linear m α u) (hd : decayBound q u) :
    ∃ B : ℝ, ∀ t : ℝ, t ≤ 0 →
      Integrable (source m u t) space ∧ (∫ z, source m u t z ∂space) = 0 ∧
      (∫ z, ‖source m u t z‖ ∂space) ≤ B := by
  obtain ⟨C,hC,hb⟩ := hd
  obtain ⟨A,hA⟩ := vertical_decay hq hC hm hu hb
  refine ⟨∫ x in Ioi (0:ℝ), A * exp (-x),fun t ht => ?_⟩
  have hat (F : History) (hF : Measurable (Function.uncurry F)) : Measurable (F t) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact bound_in_space (hat _ hu.source_meas) (hA t ht)

def endShift (T : ℝ) (u : History) : History := fun s => u (s-T)

theorem meas_endShift (T : ℝ) (h : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (endShift T u)) :=
  h.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)

theorem source_interval (hm : 0 < m) (hq : 5 < q)
    (hu : Linear m α u) (hd : decayBound q u) (T : ℝ) :
    Integrable (Function.uncurry (endShift T (source m u))) ((times T).prod space) ∧
    (∫ s, ∫ z, endShift T (source m u) s z ∂space ∂times T) = 0 := by
  obtain ⟨B,hB⟩ := source_bound hm hq hu hd
  have hs : ∀ᵐ s ∂times T, s - T ≤ 0 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => sub_nonpos.mpr h.2
  have hmeas := meas_endShift T hu.source_meas
  constructor
  · refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨hs.mono (fun _ ht => (hB _ ht).1),?_⟩
    have hi : Integrable (fun _ : ℝ => B) (times T) := by
      unfold times
      exact integrable_const _
    apply hi.mono' hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hs] with s h
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hB _ h).2.2
  exact (integral_congr_ae (hs.mono fun _ ht => (hB _ ht).2.1)).trans (integral_zero _ _)

end
end Column.Ancient
