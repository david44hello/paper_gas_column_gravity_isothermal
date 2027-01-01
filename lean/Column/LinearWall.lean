-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearTrace

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {u : History} {m α q : ℝ}

theorem wall_integrable (hu : Linear m α u) (hq : 5 < q) (hd : decayBound q u)
    (T : ℝ) {v : Ray → V} (hv : v = plus ∨ v = minus) :
    Integrable (fun z : ℝ × Ray => z.2.1 * u (z.1-T) (0,v z.2)) ((times T).prod rays) := by
  obtain ⟨C,hC,hb⟩ := hd
  let D : V → ℝ := fun w => C*(1+‖w‖^2)^(-q/2)
  have hm : Measurable D := by unfold D; fun_prop
  have hn (w : V) : 0 ≤ D w := by unfold D; positivity
  have hi := (decay_moment (q := q) (by linarith) hC hm
    (Eventually.of_forall fun w => (abs_of_nonneg (hn w)).le)).1
  have hr : Integrable (fun r => momentOne D (plus r)) rays :=
    (full_plus.integrable_comp_of_integrable hi).mono_measure rays_le
  have ht : Integrable (fun _ : ℝ => (1:ℝ)) (times T) := by unfold times; exact integrable_const _
  have hv' : Measurable v := by rcases hv with rfl|rfl <;> fun_prop
  refine (ht.mul_prod hr).mono'
    (measurable_snd.fst.mul (wallValue_meas hu hv' T)).aestronglyMeasurable ?_
  filter_upwards [wall_decay hu hb hv T,Measure.quasiMeasurePreserving_snd.ae a_pos] with z hz ha
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos ha,one_mul,momentOne,abs_of_nonneg (hn _)]
  exact mul_le_mul ((speed_le _).trans (le_add_of_nonneg_left zero_le_one))
    hz (abs_nonneg _) (by positivity)

theorem signed_wall (hu : Linear m α u) (T : ℝ) :
    ∀ᵐ t ∂times T, ∀ᵐ r ∂rays, reconciled (fun v => u (t-T) (0,v)) α r := by
  let k (t : ℝ) (v : V) := u (t-T) (0,v)
  have hm : Measurable (fun z : Ray × ℝ => k z.2 (minus z.1)) :=
    (wallValue_meas hu minus_meas T).comp measurable_swap
  have hp : Measurable (fun z : Ray × ℝ => k z.2 (plus z.1)) :=
    (wallValue_meas hu plus_meas T).comp measurable_swap
  have hflux : Measurable (fun t => flux (k t)) :=
    (((measurable_fst.fst.mul hm).comp measurable_swap).stronglyMeasurable.integral_prod_right'
      (ν := rays)).measurable
  have hset : MeasurableSet {z : Ray × ℝ | reconciled (k z.2) α z.1} := by
    unfold reconciled
    apply measurableSet_eq_fun hp
    have hgas : Measurable wallGas := by unfold wallGas; fun_prop
    exact (measurable_const.mul hm).add ((measurable_const.mul (hgas.comp measurable_fst)).mul
      (hflux.comp measurable_snd))
  apply (Measure.ae_ae_comm (μ := rays) (ν := times T)
    (p := fun r t => reconciled (k t) α r) hset).mp
  apply ae_ray
  case hm =>
    simp only [ae_iff]
    exact measurableSet_eq_fun
      (measurable_measure_prodMk_left (ν := times T) hset.compl) measurable_const
  filter_upwards [hu.paths] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  unfold times
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae ((measurePreserving_sub_right volume T).quasiMeasurePreserving.ae hz)]
    with t ht hd
  have hw := (hd.1 (sub_neg.mpr ht.2)).2
  have hk : Measurable (fun v => u (t-T) (0,v)) :=
    hu.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  simp only [outgoing,one_pow,mul_one] at hw
  rw [incoming_flux hk] at hw
  unfold reconciled k plus minus wallSpeed duration wallGas flux
  dsimp only [plus,wallSpeed]
  rw [hw]
  ring_nf

end
end Column.Ancient
