-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.CascadeClass

@[expose] public section
namespace Column.Cascade
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {X : Type} {S : Submodule ℝ (X → ℝ)} {P Z : X → ℝ}
  {B : ℕ → (X → ℝ) →ₗ[ℝ] ℝ} {u v : X → ℝ} {a b k r : ℝ}

/-- Comparison of the error with the faster power. -/
def remainder (P Z u : X → ℝ) (ε a : ℝ) : Prop :=
  ∀ x, |u x - P x| ≤ ε * P x + a * Z x

/-- The last flight bound. At large energies the gain in the error
coefficient dominates a fixed cost times Z. The bounded energy range
is covered separately by K. -/
def lastFlight (P Z u : X → ℝ) (K δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ a : ℝ, 0 ≤ a → remainder P Z u ε a →
    ∀ x, |u x-P x| ≤ K*Z x ∨
      |u x-P x| ≤ ε*P x + ((1-δ)*a+K)*Z x

theorem Estimates.best_error (h : Estimates S P Z B) (hu : u ∈ S)
    (he : amplitude P Z u = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, 0 ≤ a ∧ remainder P Z u ε a ∧
      ∀ b, 0 ≤ b → remainder P Z u ε b → a ≤ b := by
  let A := {a : ℝ | 0 ≤ a ∧ remainder P Z u ε a}
  have hn : A.Nonempty := by
    obtain ⟨a,ha,hh⟩ := h.enclose hu hε
    simp only [he,one_mul] at hh
    exact ⟨a,ha,hh⟩
  have hb : BddBelow A := ⟨0,fun _ ha => ha.1⟩
  have hcl : IsClosed A := by
    have hr : IsClosed {a : ℝ | remainder P Z u ε a} := by
      unfold remainder
      rw [ofPred_forall]
      exact isClosed_iInter (fun x => isClosed_le continuous_const (by fun_prop))
    exact isClosed_Ici.inter hr
  have hh := hcl.csInf_mem hn hb
  exact ⟨_,hh.1,hh.2,fun b hp hr => csInf_le hb ⟨hp,hr⟩⟩

theorem Estimates.sharp (h : Estimates S P Z B) (hu : u ∈ S)
    (he : amplitude P Z u = 1) {K δ : ℝ} (hK : 0 ≤ K) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hf : lastFlight P Z u K δ) : ∀ x, |u x - P x| ≤ K/δ*Z x := by
  have hstep (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) : remainder P Z u ε (K/δ) := by
    obtain ⟨a,ha,hr,hmin⟩ := h.best_error hu he hε
    have hl : a ≤ (1-δ)*a+K := by
      have hpos := mul_nonneg (sub_nonneg.mpr hd') ha
      refine hmin _ (add_nonneg hpos hK) (fun y => ?_)
      rcases hf ε hε hε' a ha hr y with ht|ht
      · apply ht.trans
        apply le_add_of_nonneg_of_le (mul_nonneg hε.le (h.main _))
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hpos) (h.error y)
      exact ht
    have ha' : a ≤ K/δ := (le_div_iff₀ hd).mpr (by nlinarith)
    exact fun x => (hr x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha' (h.error _)))
  intro x
  have hlim : Tendsto (fun ε : ℝ => ε * P x + K/δ*Z x) (𝓝[>] 0) (𝓝 (K/δ*Z x)) := by
    simpa only [zero_mul,zero_add] using
      (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (P x)
        |>.add_const (K/δ*Z x)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε hx hx'
  exact hstep ε hx hx' x

end
end Column.Cascade
