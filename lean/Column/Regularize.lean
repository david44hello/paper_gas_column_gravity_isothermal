-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ShrinkLimit
public import Column.ShrinkEq
public import Column.SmoothMeas
public import Column.PullNull

@[expose] public section
namespace Column.Versions
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

/-- Make a single Borel exceptional set cover all failures of a property. -/
theorem full_set {X : Type} [MeasureSpace X] {P : X → Prop} (h : ∀ᵐ x, P x) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x, x ∈ S) ∧ ∀ x ∈ S, P x := by
  obtain ⟨N,hN,hN',hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨Nᶜ,hN'.compl,?_,?_⟩
  · simpa [ae_iff] using hz
  · intro x hx
    exact not_not.mp (fun h => hx (hN h))

/-- On almost every launch label we can reconstruct the continuous trace
at every point of the closed time interval, including both ends. -/
def traces (f F : Gas) (g : ℝ) (R : Launch → ℝ) (q : Launch) :=
  0 < q.1.1 → ∀ u ∈ Icc (start q) (R q),
    state F (forward g q u) = state f (forward g q u)

theorem smooth_agreement {q : Launch} {R : Launch → ℝ} {B : Launch → ℝ → ℝ}
    {F : ℝ → ℝ} (hlr : start q < R q) (hc : ContinuousOn F (Icc (start q) (R q)))
    (he : ∀ᵐ u : ℝ, u ∈ Ioo (start q) (R q) → B q u = F u ∧ 0 ≤ F u) :
    ∀ u ∈ Icc (start q) (R q), max 0 (smoothValue B R q u) = F u := by
  have heq : (fun u => max 0 (F u)) =ᵐ[volume.restrict (Icc (start q) (R q))] F := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae he] with u hu hu'
    exact max_eq_right (hu' hu).2
  have hnon := Measure.eqOn_Icc_of_ae_eq volume hlr.ne heq (continuousOn_const.sup hc) hc
  intro u hu
  have hlim : Tendsto (fun n : ℕ => ∫ s in Ioo (0:ℝ) 1,
      B q (shrink (start q) (R q) u n s)) atTop (𝓝 (F u)) := by
    refine (shrink_limit hlr hu hc).congr' (Eventually.of_forall fun n => ?_)
    exact (shrink_congr hlr hu (he.mono fun _ h h' => (h h').1) n).symm
  rw [smoothValue,hlim.limsup_eq]
  exact hnon hu

def reconstruct (B : Launch → ℝ → ℝ) (R : Launch → ℝ) (g : ℝ) : Gas :=
  fun t x v => max 0 (smoothValue B R (launch g ((t,x),v)) (phaseTime g ((t,x),v)))

theorem reconstruct_meas {B : Launch → ℝ → ℝ} {R : Launch → ℝ}
    (hb : Measurable (Function.uncurry B)) (hr : Measurable R) (g : ℝ) :
    Measurable (state (reconstruct B R g)) := by
  have h := (smoothValue_meas (B := B) hb hr).comp
    ((launch_meas g).prodMk (phaseTime_meas g))
  exact (measurable_const (a := (0 : ℝ))).max h

theorem reconstruct_traces {B : Launch → ℝ → ℝ} {R : Launch → ℝ}
    {g : ℝ} (hg : 0 < g) (q : Launch) (ha : 0 < q.1.1) (u : ℝ) :
    state (reconstruct B R g) (forward g q u) = max 0 (smoothValue B R q u) := by
  obtain ⟨h₁,h₂⟩ := lift_inverse hg q ha u
  change max 0 (smoothValue B R (launch g (forward g q u)) (phaseTime g (forward g q u))) = _
  rw [h₁,h₂]

theorem regularize {f : Gas} {g : ℝ} {R : Launch → ℝ} (hg : 0 < g)
    (hr : Measurable R) (hle : ∀ q, R q ≤ 2*q.1.1)
    (hm : AEMeasurable (state f) volume) (hn : ∀ᵐ p, 0 ≤ state f p)
    (hne : ∀ᵐ q : Launch, 0 < q.1.1 → start q ≠ R q)
    (hc : ∀ᵐ q : Launch, 0 < q.1.1 → start q < R q →
      ContinuousOn (fun u => state f (forward g q u)) (Icc (start q) (R q))) :
    ∃ F : Gas, Measurable (state F) ∧ (∀ t x v, 0 ≤ F t x v) ∧
      ∀ᵐ q : Launch, traces f F g R q := by
  let H := hm.mk (state f)
  let B (q : Launch) (u : ℝ) := H (forward g q u)
  have hB : Measurable (Function.uncurry B) := hm.measurable_mk.comp (forward_meas g)
  refine ⟨reconstruct B R g, reconstruct_meas hB hr g, ?_, ?_⟩
  · intro t x v
    unfold reconstruct
    exact le_max_left _ _
  have hgood : ∀ᵐ p : Phase, H p = state f p ∧ 0 ≤ state f p := hm.ae_eq_mk.symm.and hn
  obtain ⟨D,hD,hd,hcover⟩ := full_set hgood
  filter_upwards [pull_null hg hD hd,hne,hc] with q hq hne' hc' ha u hu
  have hlr := lt_of_le_of_ne (hu.1.trans hu.2) (hne' ha)
  have he : ∀ᵐ v : ℝ, v ∈ Ioo (start q) (R q) →
      B q v = state f (forward g q v) ∧ 0 ≤ state f (forward g q v) := by
    filter_upwards [hq ha] with v hv hvr
    exact hcover _ (hv ⟨lt_of_le_of_lt (le_max_left _ _) hvr.1,hvr.2.trans_le (hle q)⟩)
  rw [reconstruct_traces hg q ha u]
  exact smooth_agreement (B := B) (R := R) hlr (hc' ha hlr) he u hu

end
end Column.Versions
