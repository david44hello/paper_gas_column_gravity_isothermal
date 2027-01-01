-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.BandData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma band_wall_edge (A H K : ℝ) (b : ℝ → ℝ) (f : Gas)
    (t : ℝ) (q : Ray) (r : Ray → ℝ) :
    edge (bandField A H K b f) r (t,q) =
      gate A H q * bandLog (b (shell q.1 q.2.1 q.2.2)) K
        (val f t (point q (r q))) := by
  change q.1 * bandField A H K b f t (point q (r q)) = _
  unfold bandField gate
  rw [bandMark_point A H q (r q), shell_point q (r q), mul_assoc]

private lemma band_wall_compare {α B K W : ℝ} {k : V → ℝ} {q : Ray}
    (hn : ∀ v, 0 ≤ k v) (ha : α ∈ Ioc (0:ℝ) 1)
    (hb : 0 < B) (hK : 0 ≤ K)
    (hw : W = K ∨ (α < 1 ∧ W = -log (1-α)))
    (hq : reconciled k α q) :
    bandLog B K (k (minus q)) ≤ bandLog B K (k (plus q)) + W := by
  rcases hw with hW | ⟨hlt,hW⟩
  · rw [hW]
    have h₁ := (band_values hb hK (hn (minus q))).2.1
    have h₂ := (band_values hb hK (hn (plus q))).1
    linarith only [h₁,h₂]
  · rw [hW]
    have hα : 0 < α := ha.1
    have hc : 1-α ∈ Ioc (0:ℝ) 1 :=
      ⟨sub_pos.mpr hlt, sub_le_self _ hα.le⟩
    have hflux : 0 ≤ flux k := by
      unfold flux
      apply integral_nonneg_of_ae
      filter_upwards [a_pos] with r hr
      exact mul_nonneg hr.le (hn (minus r))
    have hz : (1-α) * k (minus q) ≤ k (plus q) := by
      unfold reconciled at hq
      rw [hq]
      apply le_add_of_nonneg_right
      have hgas : 0 < wallGas q := by unfold wallGas; positivity
      exact mul_nonneg (mul_pos hα hgas).le hflux
    have href := band_reflect hb hK (hn (minus q)) hc hz
    linarith only [href]

theorem band_wall {T α p P A H K W : ℝ} {f : Gas} {b : ℝ → ℝ}
    (hf : OnInterval T α p P f) (ha : α ∈ Ioc (0:ℝ) 1)
    (hb : ∀ e, 0 < b e) (hK : 0 ≤ K) (hw : W = K ∨ (α < 1 ∧ W = -log (1-α))) :
    ∀ᵐ t ∂times T, ∀ᵐ q ∂rays,
      edge (bandField A H K b f) duration (t,q) ≤
        edge (bandField A H K b f) (fun _ => 0) (t,q) + W * gate A H q := by
  filter_upwards [hf.wall] with t ht
  filter_upwards [ht, a_pos] with q hq hpos
  have hg : 0 ≤ gate A H q :=
    mul_nonneg hpos.le (bandMark_nonneg A H (point q 0))
  have hout : val f t (point q 0) = f t 0 (plus q) := by
    simp [val, point, height, vel, plus_cart]
  have hin : val f t (point q (duration q)) = f t 0 (minus q) := by
    have he : q.1 - 2*q.1 = -q.1 := by ring
    simp [val, point, height, vel, duration, minus_cart, he]
  have hlog := band_wall_compare (hf.nonneg t 0) ha
    (hb (shell q.1 q.2.1 q.2.2)) hK hw hq
  rw [band_wall_edge, band_wall_edge, hin, hout]
  calc
    _ ≤ gate A H q * (bandLog (b (shell q.1 q.2.1 q.2.2)) K
          (f t 0 (plus q)) + W) :=
      mul_le_mul_of_nonneg_left hlog hg
    _ = _ := by rw [mul_add, mul_comm (gate A H q) W]

end
end Column.HTheorem
