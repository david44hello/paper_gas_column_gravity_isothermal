-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.SpreadStep

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {G : Grid} {P Z : State} {m α q σ ε a : ℝ} {u v : History}

def envelope (P Z : State) (k a : ℝ) : History := k • fixed P + a • fixed Z

namespace Comparison

theorem regular_env (h : Comparison G P Z m α q σ) (k a : ℝ) :
    Regular (envelope P Z k a) :=
  ((regular_fixed h.leading).scale k).add ((regular_fixed h.error).scale a)

theorem observe_env (h : Comparison G P Z m α q σ) (k a : ℝ) :
    observe (envelope P Z k a) =
      k • observe (fixed P) + a • observe (fixed Z) := by
  rw [envelope,observe_add ((regular_fixed h.leading).scale _)
    ((regular_fixed h.error).scale _),observe_scale,observe_scale]

theorem within_iff (h : Comparison G P Z m α q σ) (hu : Regular u) (k a : ℝ) :
    within u P Z k a ↔ ∀ x, |observe u x| ≤
      k * observe (fixed P) x + a * observe (fixed Z) x := by
  have he := observe_abs hu (h.regular_env k a)
  rw [h.observe_env] at he
  exact he.symm

theorem gap (h : Comparison G P Z m α q σ) (hq : 5 < q)
    (hu : Member m α q u) {k a : ℝ} (ha : 0 ≤ a)
    (hc : Cascade.upper (observe (fixed P)) (observe (fixed Z)) (observe u) k a) :
    testGap m α q P Z (envelope P Z k a - u) := by
  have hr := hu.regular hq
  refine ⟨?_,u,k,a,hu,ha,rfl⟩
  apply (observe_nonneg ((h.regular_env k a).sub hr)).mp
  rw [observe_sub (h.regular_env k a) hr,h.observe_env]
  exact fun x => sub_nonneg.mpr (hc x)

theorem uniform_obs (h : Comparison G P Z m α q σ) (hq : 5 < q) (x : Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, Member m α q u → ∀ a : ℝ, 0 ≤ a →
      within u P Z 1 a → |observe u x| ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.uniform
  let v := C • fixed (Shape.weight 1 1 q)
  have hv : Regular v := (regular_fixed
    (Shape.weight_integrable zero_lt_one zero_lt_one hq)).scale C
  refine ⟨|observe v x| + 1,by positivity,fun u hu a _ ha => ?_⟩
  have hmax : within u P Z 1 (max 1 a) := by
    intro t ht
    filter_upwards [ha t ht,h.error_nonneg] with z hz hz'
    exact hz.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right 1 a) hz'))
  have hs := hb u hu (max 1 a) (le_max_left _ _) hmax
  have he := (observe_abs (hu.regular hq) hv).mpr hs x
  exact he.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end Comparison

end
end Column.Ancient
