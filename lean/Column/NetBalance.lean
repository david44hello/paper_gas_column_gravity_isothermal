-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.NonlinearEdges
public import Column.NonlinearIncrement
public import Column.NonlinearCancel
public import Column.NonlinearMoment

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {T α p P t : ℝ} {f : Gas}

def boundQ (p P : ℝ) :=
  2 * uqM p P * (2*P * ∫ z, Shape.weight 1 1 (p-1) z ∂space)

private theorem fiber_balance {F M : Point → ℝ} {B : ℝ}
    (hm : Measurable F) (hi : Integrable M space)
    (hn : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      Integrable (fun v : V => F (x,v)) ∧
        (∫ v : V, F (x,v)) = 0 ∧
        (∫ v : V, ‖F (x,v)‖) ≤ B * ∫ v : V, M (x,v)) :
    Integrable F space ∧ (∫ z, F z ∂space) = 0 ∧
      (∫ z, ‖F z‖ ∂space) ≤ B * ∫ z, M z ∂space := by
  let A := (volume : Measure ℝ).restrict (Ioi 0)
  have hbound : Integrable (fun x => B * ∫ v : V, M (x,v)) A :=
    hi.integral_prod_left.const_mul B
  have hinner : Integrable (fun x => ∫ v : V, ‖F (x,v)‖) A := by
    apply hbound.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hn] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hx.2.2
  have hF : Integrable F space :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hn.mono (fun _ hx => hx.1),hinner⟩
  refine ⟨hF,?_,?_⟩
  · rw [space,integral_prod F hF]
    exact (integral_congr_ae (hn.mono fun _ hx => hx.2.1)).trans (integral_zero _ _)
  rw [space,integral_prod (fun z => ‖F z‖) hF.norm,integral_prod M hi,← integral_const_mul]
  exact integral_mono_ae hinner hbound (hn.mono fun _ hx => hx.2.2)

private theorem at_time {F : ℝ → Point → ℝ} (hf : Measurable (Function.uncurry F)) (t : ℝ) :
    Measurable (F t) :=
  hf.comp ((measurable_const (a := t)).prodMk measurable_id)

private theorem velocity_balance (hf : OnInterval T α p P f) (ht : t ∈ Icc (0:ℝ) T)
    (hp : 6 < p) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), Integrable (fun v : V => net f t (x,v)) ∧
      (∫ v : V, net f t (x,v)) = 0 ∧
      (∫ v : V, ‖net f t (x,v)‖) ≤ 2 * uqM p P * ∫ v : V, (1+‖v‖)*val f t (x,v) := by
  unfold net val
  filter_upwards [hf.fiber ht,ae_restrict_mem measurableSet_Ioi] with x hx hx'
  exact collision_zero hx hp hx'

theorem net_balance (hf : OnInterval T α p P f) (ht : t ∈ Icc (0:ℝ) T)
    (hp : 6 < p) (hP : 0 ≤ P) :
    Integrable (net f t) space ∧ (∫ z, net f t z ∂space) = 0 ∧
      (∫ z, ‖net f t z‖ ∂space) ≤ boundQ p P := by
  let M (z : Point) := (1+‖z.2‖) * val f t z
  obtain ⟨_,hi,hb⟩ := first_moment_control hf ht hp hP
  have hm := at_time (F := net f) (net_meas hf) t
  have hn := velocity_balance hf ht hp
  obtain ⟨hQ,hz,hle⟩ := fiber_balance (F := net f t) (M := M) (B := 2*uqM p P) hm hi hn
  exact ⟨hQ,hz,hle.trans (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (uqM_nonneg p P)))⟩

theorem net_int (hf : OnInterval T α p P f) (hp : 6 < p) (hP : 0 ≤ P) :
    Integrable (Function.uncurry (net f)) ((times T).prod space) := by
  have hm := net_meas hf
  have ha : ∀ᵐ s ∂times T, s ∈ Icc (0:ℝ) T :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ha.mono fun _ ht => (net_balance hf ht hp hP).1,?_⟩
  have hi : Integrable (fun _ : ℝ => boundQ p P) (times T) := by
    unfold times
    exact integrable_const _
  apply hi.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ha] with s hs
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (net_balance hf hs hp hP).2.2

theorem density_transport (hf : OnInterval T α p P f) (hT : 0 < T)
    (hp : 6 < p) (hP : 0 ≤ P) : Transport (val f) (net f) T := by
  refine ⟨hT.le,hf.meas,net_meas hf,
    (first_moment_control hf ⟨le_rfl,hT.le⟩ hp hP).1,
    (first_moment_control hf ⟨hT.le,le_rfl⟩ hp hP).1,?_,?_,net_int hf hp hP,
    density_increment hf⟩
  · apply (trace_int hf hT hp hP (Or.inl rfl)).congr
    exact Eventually.of_forall fun z => (edge_formula f z.1 z.2).1.symm
  · apply (trace_int hf hT hp hP (Or.inr rfl)).congr
    exact Eventually.of_forall fun z => (edge_formula f z.1 z.2).2.symm

theorem interval_conservation (hf : OnInterval T α p P f) (hT : 0 < T)
    (hp : 6 < p) (hP : 0 ≤ P) :
    (∫ z, val f T z ∂space) = ∫ z, val f 0 z ∂space := by
  have he := (density_transport hf hT hp hP).green
  have heq : ∀ᵐ s ∂times T, (∫ r, edge (val f) (fun _ => 0) (s,r) ∂rays) =
      ∫ r, edge (val f) duration (s,r) ∂rays := by
    filter_upwards [hf.wall,(trace_int hf hT hp hP (Or.inr rfl)).prod_right_ae] with s hs hi
    simp_rw [(edge_formula f s _).1,(edge_formula f s _).2]
    exact wall_cancels hs hi
  have hz : ∀ᵐ s ∂times T, (∫ z, net f s z ∂space) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (net_balance hf (Ioc_subset_Icc_self hs) hp hP).2.1
  rw [integral_congr_ae heq,sub_self,integral_congr_ae hz,integral_zero,zero_add] at he
  exact sub_eq_zero.mp he

end
end Column.Ancient
