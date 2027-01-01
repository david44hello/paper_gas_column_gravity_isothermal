-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatIntegrate

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

def clippedField (b : ℝ) (F : ℝ → Point → ℝ) (t : ℝ) (z : Point) :=
  if energy 1 z.1 z.2 ≤ b then F t z else 0

def clipReal (b : ℝ) {X : Type} (E f : X → ℝ) (x : X) :=
  if E x ≤ b then f x else 0

theorem along_clip (b : ℝ) (F : ℝ → Point → ℝ) (t : ℝ) (q : Ray) (u : ℝ) :
    along (clippedField b F t) q u =
      if shell q.1 q.2.1 q.2.2 ≤ b then along (F t) q u else 0 := by
  unfold along clippedField point
  simp only [energy_flight one_pos]
  split <;> simp

theorem clip_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {E f : X → ℝ} (hE : Measurable E) (hf : Integrable f μ) (b : ℝ) :
    Integrable (clipReal b E f) μ :=
  hf.indicator (measurableSet_le hE measurable_const)

theorem clip_tendsto {X : Type} [MeasurableSpace X] {μ : Measure X}
    {E f : X → ℝ} (hE : Measurable E) (hf : Integrable f μ) :
    Tendsto (fun b : ℕ => ∫ x, clipReal b E f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun b => (clip_integrable hE hf b).aestronglyMeasurable)
    ?_ hf.norm ?_
  · refine Eventually.of_forall fun b => Eventually.of_forall fun x => ?_
    unfold clipReal
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (E x))] with n hn
    exact (ite_eq_left hn).symm

theorem clipped_green {T : ℝ} {F R : ℝ → Point → ℝ} (b : ℝ)
    (h : Transport (clippedField b F) (clippedField b R) T) :
    (∫ z, clippedField b F T z ∂space) =
      (∫ z, clippedField b F 0 z ∂space) +
        ((∫ p, edge (clippedField b F) (fun _ => 0) p ∂(times T).prod rays) -
         (∫ p, edge (clippedField b F) duration p ∂(times T).prod rays)) +
        (∫ p, clippedField b R p.1 p.2 ∂(times T).prod space) := by
  rw [integral_prod _ h.emits,integral_prod _ h.hits,integral_prod (fun p : ℝ × Point => clippedField b R p.1 p.2) h.forcing]
  linarith [h.green]

end
end Column.HTheorem
