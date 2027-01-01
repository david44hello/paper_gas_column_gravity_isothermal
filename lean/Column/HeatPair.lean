-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ThermalData

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

private lemma log_ratio_cost {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : 0 < b) (hc : 0 < c) :
    a * log (c / b) ≤ c - a := by
  calc
    a * log (c / b) ≤ a * (c / b - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hc hb)) ha
    _ = a * (c / b) - a := by rw [mul_sub, mul_one]
    _ ≤ b * (c / b) - a :=
      sub_le_sub (mul_le_mul_of_nonneg_right hab (div_pos hc hb).le) le_rfl
    _ = c - a := by rw [mul_comm b, div_mul_cancel₀ _ hb.ne']

private lemma log_pair_velocity {δ : ℝ} {k : V → ℝ}
    (hd : 0 < δ) (hk : ∀ v, 0 ≤ k v) (x : ℝ) (v w : V) (σ : Direction) :
    ‖v-w‖ * (k v * k w *
      (testLog δ x k (vPost v w σ.val) + testLog δ x k (wPost v w σ.val) -
        testLog δ x k v - testLog δ x k w)) ≤
    ‖v-w‖ *
      (shifted δ (energy 1 x (vPost v w σ.val)) (k (vPost v w σ.val)) *
        shifted δ (energy 1 x (wPost v w σ.val)) (k (wPost v w σ.val)) -
        k v * k w) := by
  let v' := vPost v w σ.val
  let w' := wPost v w σ.val
  let s (u : V) := shifted δ (energy 1 x u) (k u)
  have hs (u : V) : 0 < s u := shifted_pos hd (hk u) _
  have hle (u : V) : k u ≤ s u := by
    unfold s shifted
    exact le_add_of_nonneg_right (mul_nonneg hd.le (ref_pos _).le)
  have hf (u : V) : testLog δ x k u = log (s u) + energy 1 x u :=
    slope_form hd (hk u) _
  have he : ‖v'‖^2 + ‖w'‖^2 = ‖v‖^2 + ‖w‖^2 := by
    exact collision_energy v w σ
  have henergy : energy 1 x v' + energy 1 x w' =
      energy 1 x v + energy 1 x w := by
    unfold energy
    linarith only [he]
  have hid :
      testLog δ x k v' + testLog δ x k w' -
        testLog δ x k v - testLog δ x k w =
      log (s v' * s w' / (s v * s w)) := by
    rw [hf v', hf w', hf v, hf w,
      Real.log_div (mul_pos (hs v') (hs w')).ne' (mul_pos (hs v) (hs w)).ne',
      Real.log_mul (hs v').ne' (hs w').ne',
      Real.log_mul (hs v).ne' (hs w).ne']
    linarith only [henergy]
  change ‖v-w‖ * (k v * k w *
    (testLog δ x k v' + testLog δ x k w' -
      testLog δ x k v - testLog δ x k w)) ≤
    ‖v-w‖ * (s v' * s w' - k v * k w)
  rw [hid]
  exact mul_le_mul_of_nonneg_left
    (log_ratio_cost (mul_nonneg (hk v) (hk w))
      (mul_le_mul (hle v) (hle w) (hk w) (hs v).le)
      (mul_pos (hs v) (hs w)) (mul_pos (hs v') (hs w')))
    (norm_nonneg _)

theorem log_pair_cost {δ x : ℝ} {k : V → ℝ} (hd : 0 < δ) (hk : ∀ v, 0 ≤ k v)
    (p : UqConfig) :
    uqPair (testLog δ x k) k p ≤
      (uqGain (fun _ _ => 1) (fun v => shifted δ (energy 1 x v) (k v)) p -
        uqPost (fun _ _ => 1) k p) / 2 := by
  have h := log_pair_velocity hd hk x p.1.1 p.1.2 p.2
  simp only [uqPair, uqGain, uqPost]
  linear_combination h / 2

end
end Column.HTheorem
