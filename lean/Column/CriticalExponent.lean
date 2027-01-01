-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SlabOperator
public import Column.GrazingFive
public import Column.SlabBounds
public import Column.SlabLimits

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {a m q : ℝ}

/-- Action in normalized coordinates x = τ/m and s = ℓ/m.
The operator includes the Jacobian m. -/
theorem slab_operator (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : 2 < q) :
    IsCompactOperator (transfer a m q) ∧
    (∀ G : C(Site,ℂ), ∀ x, transfer a m q G x = (m:ℂ) * raw a m q G x) ∧
    (∀ F : Site → ℂ, Measurable F → (∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C) →
      Continuous (fun x => (m:ℂ) * raw a m q F x)) ∧
    slabRadius a m q = (spectralRadius ℂ (transfer a m q)).toReal := by
  refine ⟨transfer_compact ha hm hq,transfer_apply ha hm hq,?_,rfl⟩
  rintro F hf ⟨C,hc,hb⟩
  exact continuous_const.mul ((show Source F C from ⟨hf,hc,hb⟩).continuous ha hm hq)

/-- Every scalar input for Proposition 11.1 follows from the flight integral. -/
theorem radius_laws : RadiusLaws slabRadius := by
  have h := normalized_realizes
  exact ⟨fun _ ha _ hm => h.curve ha hm,
    fun _ hm _ hq => h.order hm hq,
    fun _ ha _ hm _ hq => h.lower ha hm hq,
    fun _ ha _ hs => h.angular_bound ha hs,
    fun _ hq => (h.thick hq).mono fun _ ht => ht 1 (by norm_num),
    fun _ ha _ hq => h.small ha hq,
    fun _ ha _ hq _ hm => h.mass_cont ha hq hm⟩

theorem critical_exponent (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    let r := slabRadius a m
    qStar r ∈ Ioo (2:ℝ) 6 ∧ r (qStar r) = 1 ∧
      ∀ u, 2 < u → (u < qStar r ↔ 1 < r u) ∧ (qStar r < u ↔ r u < 1) ∧
        (u = qStar r ↔ r u = 1) := by
  exact exponent (radius_laws.curve a ha m hm)

private theorem grazing_increasing {s t : ℝ} (hst : s ≤ t) (z : ℝ) :
    grazingBound s z ≤ grazingBound t z := by
  unfold grazingBound
  split
  · exact le_rfl
  · exact min_le_min le_rfl (div_le_div_of_nonneg_right hst (abs_nonneg _))

private theorem thin_actual (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hm' : m ≤ a/8) :
    slabRadius a m 5 < 1 := by
  have ha' := ha.1
  let s := (1:ℝ)/4
  have hs : 2*m/a ≤ s := (div_le_iff₀ ha').mpr (by unfold s; linarith)
  have hs' : s ∈ Ioc (0:ℝ) 1 := by norm_num [s]
  let M := max (2*s-2/3*s^3) (s+2*s*log (1/s)+1/3*s^3)
  have hM : M < 1 := by
    have he : log (1/s) = 2 * log 2 := by
      rw [show 1/s = 2^2 by norm_num [s],Real.log_pow]
      norm_num
    unfold M
    rw [he]
    unfold s
    exact max_lt (by norm_num) (by linarith [Real.log_two_lt_d9])
  have hq : (2:ℝ)<5 := by norm_num
  refine lt_of_le_of_lt (normalized_realizes.grazing_le ha hm hq ?_) hM
  intro v
  have hi (u : ℝ) (hu : 0 ≤ u) :
      Integrable (fun w => scattering 5 v w * grazingBound u (w.val 0)) angular :=
    weighted_scattering hq ((grazing_meas _).comp
      (show Measurable (fun w : Direction => w.val 0) by fun_prop)) fun _ => grazing_bounds hu _
  refine (integral_mono (hi _ (by positivity)) (hi _ hs'.1.le)
    (fun w => mul_le_mul_of_nonneg_left (grazing_increasing hs _) (scattering_nonneg _ _ _))).trans ?_
  rw [grazing_five hs']
  have hv : 0 ≤ 1-(v.val 0)^2 := by
    have hl := abs_le.mp (vertical_le v)
    nlinarith [hl.1,hl.2]
  have hl : 2*s-2/3*s^3 ≤ M := le_max_left _ _
  have hr : s+2*s*log (1/s)+1/3*s^3 ≤ M := le_max_right _ _
  refine (add_le_add (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hr hv)).trans_eq ?_
  ring

theorem critical_bounds (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    6-4*a/(1-exp (-2*m)) ≤ qStar (slabRadius a m) ∧
    (a < (1-exp (-2*m))/4 → 5 < qStar (slabRadius a m)) ∧
    (m ≤ a/8 → qStar (slabRadius a m) < 5) := by
  have hl := lower_exponent radius_laws ha hm
  refine ⟨hl,?_,fun hm' => (((radius_laws.curve a ha m hm).compare
    (by norm_num : (2:ℝ)<5)).2.1.mpr (thin_actual ha hm hm'))⟩
  intro h
  have hp : 0 < 1-exp (-2*m) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h' : 4*a/(1-exp (-2*m)) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  linarith

theorem critical_order (hm : 0 < m) :
    AntitoneOn (fun a => qStar (slabRadius a m)) (Ioc 0 1) := by
  exact order_exponent radius_laws hm

theorem critical_small (ha : a ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun t => qStar (slabRadius a t)) (𝓝[>] 0) (𝓝 2) := by
  exact small_limit radius_laws ha

theorem critical_large :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ u ∈ Ioc (0:ℝ) 1, |qStar (slabRadius u t) - 6| < ε := by
  exact large_limit radius_laws

theorem critical_continuous (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) :
    ContinuousAt (fun x => qStar (slabRadius a x)) m := by
  exact continuous_power radius_laws ha hm

theorem critical_mass_exists (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ t : ℝ, a/8 < t ∧ qStar (slabRadius a t) = 5 := by
  obtain ⟨ht,he⟩ := radius_laws.at_crit ha
  have he' := ((radius_laws.curve _ ha _ ht).compare (by norm_num : (2:ℝ) < 5)).2.2.mpr he
  exact ⟨_,lt_of_not_ge fun hn => ((critical_bounds ha ht).2.2 hn).ne he'.symm,he'.symm⟩

end
end Column.Slab
