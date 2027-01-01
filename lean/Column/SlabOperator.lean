-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.RawModulus
public import Column.FlightTranslation
public import Column.CompactTransfer

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {α m q C : ℝ} {F : Site → ℂ}

theorem Source.height_bound (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (x z : Site) (w : Direction) (hw : w.val 0 ≠ 0) :
    ‖along α m F z w - along α m F x w‖ ≤
      (1-exp (-m*(|z.1.val-x.1.val|/|w.val 0|)))*(2*C/m) := by
  have aux (u v : Site) (hd : 0 ≤ (u.1.val-v.1.val)/w.val 0) :
      ‖along α m F u w - along α m F v w‖ ≤
        (1-exp (-m*((u.1.val-v.1.val)/w.val 0)))*(2*C/m) :=
    translated_flight hd hm (h.int_leg ha hm u w) (h.int_leg ha hm v w)
      (fun s _ => h.norm_leg ha m u w s) (fun s _ => h.norm_leg ha m v w s)
      fun s _ => leg_shift α m F u v hw s
  rw [← abs_div]
  rcases le_total 0 ((z.1.val-x.1.val)/w.val 0) with hd|hd
  · rw [abs_of_nonneg hd]
    exact aux z x hd
  · rw [norm_sub_rev,abs_of_nonpos hd,← neg_div,neg_sub]
    exact aux x z (by rw [← neg_sub z.1.val,neg_div]; exact neg_nonneg.mpr hd)

theorem Source.variation_bound (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1)
    (hm : 0 < m) (hq : 2 < q) (x z : Site) :
    ‖raw α m q F z - raw α m q F x‖ ≤ variation m q C x z :=
  h.var_bound ha hm hq x z (h.height_bound ha hm x z)

theorem Source.continuous (h : Source F C) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q) :
    Continuous (raw α m q F) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(variation_limit hm hq C x).eventually (gt_mem_nhds hε)] with z hz
  rw [dist_eq_norm]
  exact (h.variation_bound ha hm hq _ _).trans_lt hz

theorem normalized_realizes : realizes slabNormalized := by
  intro α ha m hm q hq
  exact Classical.epsilon_spec (operator_from_integral ha hm hq
    (fun F => (as_source F).continuous ha hm hq) fun F => (as_source F).norm_raw ha hm hq)

theorem normalized_compact (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q) :
    IsCompactOperator (slabNormalized α m q) := by
  apply compact_from_modulus
  intro x ε hε
  filter_upwards [(variation_limit hm hq 1 x).eventually (gt_mem_nhds hε)] with z hz F hF
  have hf : Source F 1 :=
    ⟨F.continuous.measurable,zero_le_one,fun y => (F.norm_coe_le_norm y).trans hF⟩
  rw [(normalized_realizes α ha m hm q hq).apply,(normalized_realizes α ha m hm q hq).apply]
  exact (hf.variation_bound ha hm hq x z).trans_lt hz

theorem transfer_compact (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q) :
    IsCompactOperator (transfer α m q) := by
  exact (normalized_compact ha hm hq).smul (m:ℂ)

theorem transfer_apply (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q) (G : C(Site,ℂ)) (x : Site) :
    transfer α m q G x = (m:ℂ) * raw α m q G x := by
  change (m:ℂ) * slabNormalized α m q G x = _
  rw [(normalized_realizes α ha m hm q hq).apply]
  rfl

end
end Column.Slab
