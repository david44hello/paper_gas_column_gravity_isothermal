-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MixedLimit

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {F G : ℕ → V → ℝ} {D : V → ℝ} {m x r C B : ℝ} {v : V} {N : ℕ}

theorem background_control (hm : 0 < m) (hr : 4 < r) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ C ≤ B ∧ ∀ x, 0 < x → ∀ (N : ℕ) (v : V),
      ControlledLimit (fun _ => background m x) (background m x) r B N v := by
  obtain ⟨A,hA,ha⟩ := gaussian_envelope zero_lt_one zero_lt_one hm
    (show 0 < r by linarith)
  refine ⟨max A C,lt_of_lt_of_le hA (le_max_left _ _),le_max_right _ _,fun x hx n v => ?_⟩
  have hM : Measurable (background m x) := by unfold background barometric energy; fun_prop
  have h (w : V) : controlled (fun _ => background m x) (background m x) r (max A C) n w := by
    refine ⟨tendsto_const_nhds,fun _ _ => ?_⟩
    rw [abs_of_nonneg (show 0 ≤ background m x w by unfold background barometric; positivity)]
    apply (ha x hx w).trans
    refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (hA.le.trans (le_max_left _ _))
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  exact ⟨fun _ => hM,hM,h _,Eventually.of_forall h,Eventually.of_forall fun _ => ⟨h _,h _⟩⟩

theorem ControlledLimit.enlarge (h : ControlledLimit F D r C N v) (hB : C ≤ B) :
    ControlledLimit F D r B N v := by
  refine ⟨h.meas,h.limit_meas,h.bounds.mono fun w hw => ⟨hw.1,fun n hn => ?_⟩⟩
  exact (hw.2 n hn).trans (mul_le_mul_of_nonneg_right hB (by unfold shellWeight; positivity))

def scaledNet (g : V → ℝ) (c : ℝ) (v : V) :=
  (gain g v - frequency g v * g v) / c

theorem scaledNet_limit {c : ℕ → ℝ} (hr : 4 < r) (hC : 0 ≤ C)
    (hM : ControlledLimit (fun _ => background m x) (background m x) r C N v)
    (hF : ControlledLimit F D r C N v)
    (hc : Tendsto c atTop (𝓝 0)) (hc' : ∀ᶠ n in atTop, c n ≠ 0)
    (he : ∀ n, c n ≠ 0 → ∀ w, G n w = background m x w + c n * F n w) :
    FiniteTerms (background m x) D v ∧
    Tendsto (fun n => scaledNet (G n) (c n) v) atTop (𝓝 (collision (background m x) D v)) ∧
    ∀ n ≥ N, c n ≠ 0 → |c n| ≤ 1 → |scaledNet (G n) (c n) v| ≤ 6 * cost r C v := by
  have h₁ := hM.at_limit
  have heq (n : ℕ) (hn : N ≤ n) (hn' : c n ≠ 0) :
      scaledNet (G n) (c n) v =
        collision (background m x) (F n) v + c n * part (F n) (F n) v := by
    have h₂ := hF.at_index hn
    exact scaled_collision hn' (he n hn') (h₁.loss_bound h₁ hr hC).1
      (h₁.finite h₂ hr hC) (h₂.gain_bound h₂ hr hC).1
  refine ⟨h₁.finite hF.at_limit hr hC,?_,fun n hn hn' hn'' => ?_⟩
  · apply (hM.source_tendsto hF hr hC hc).congr'
    filter_upwards [eventually_ge_atTop N,hc'] with n hn hn'
    exact (heq n hn hn').symm
  rw [heq n hn hn']
  exact h₁.source_bound (hF.at_index hn) hr hC hn''

/-- The velocity cost is bounded on a whole flight, uniformly in
the number of the approximant and in the subinterval. -/
theorem flight_cost (r C a y z : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Icc (0:ℝ) (2*a), 6 * cost r C (vel a y z s) ≤ B := by
  have h : Continuous (fun s => 6 * cost r C (vel a y z s)) := by
    unfold cost vel
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc.image h).bddAbove
  exact ⟨B,fun s hs => hB ⟨s,hs,rfl⟩⟩

end
end Column.Ancient
