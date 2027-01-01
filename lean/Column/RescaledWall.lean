-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LocalCauchy
public import Column.PastWall
public import Column.ThermalWall

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem fluxFinite_add_scaled {u v : History} {d : ℝ}
    (hu : fluxFinite u d) (hv : fluxFinite v d) (c : ℝ) :
    fluxFinite (u + c • v) d := by
  unfold fluxFinite IntegrableOn at hu hv ⊢
  have he : (fun w : V => |w 0| * (u + c • v) d (0,w)) =
      (fun w : V => |w 0| * u d (0,w) + c * (|w 0| * v d (0,w))) := by
    funext w
    change |w 0| * (u d (0,w) + c * v d (0,w)) = _
    ring
  rw [he]
  exact hu.add (hv.const_mul c)

theorem rescaled_reflect {m α p q a y z d : ℝ} {τ : ℕ → ℝ} {F : Gas} {n : ℕ}
    (hm : 0 < m) (ht : 2 ≤ τ n) (hd : 0 < τ n + d)
    (hw : Wall F 1 1 α a y z (τ n + d))
    (hf : fluxFinite (rescaled F m p q τ n) d) :
    reflection α (rescaled F m p q τ n) a y z d := by
  let M : History := fixed (cloud m 1 1 0)
  let H : History := rescaled F m p q τ n
  let G : History := fun s => val F (τ n + s)
  let c : ℝ := Shape.massScale p q (τ n)
  have hc : c ≠ 0 := (Shape.scale_pos p q ht).ne'
  have hsplit : G = M + c • H := by
    funext s x
    change F (τ n + s) x.1 x.2 =
      cloud m 1 1 0 x +
        c * ((F (τ n + s) x.1 x.2 - cloud m 1 1 0 x) / c)
    rw [div_eq_mul_inv, mul_left_comm c, mul_inv_cancel₀ hc, mul_one]
    ring
  have hM : reflection α M a y z d := thermal_wall hm α a y z d
  have hG : reflection α G a y z d := by
    intro hneg
    constructor
    · rw [hsplit]
      exact fluxFinite_add_scaled (hM hneg).1 hf c
    · have h := hw hd
      simp only [traceVal, slice, height, add_zero, sub_add_cancel, div_one,
        sub_self, zero_mul, mul_zero, zero_div] at h
      exact h
  have hdiff := reflection_add hG (reflection_scale hM (-1))
  rw [hsplit, neg_one_smul, add_comm M, add_assoc, add_neg_cancel,
    add_zero] at hdiff
  have hr := reflection_scale hdiff c⁻¹
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hr
  exact hr

end
end Column.Ancient
