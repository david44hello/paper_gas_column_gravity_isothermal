-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.HeatConvex

@[expose] public section
namespace Column.HTheorem
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open WallDecay Ancient

def wallHeat (δ : ℝ) (v : Ray → V) (k : V → ℝ) (q : Ray) :=
  q.1 * heat δ (energy 1 0 (v q)) (k (v q))

theorem wall_heat_mono {k : V → ℝ} {δ α : ℝ} (hd : 0 < δ)
    (ha : α ∈ Ioc (0:ℝ) 1) (hk : ∀ v, 0 ≤ k v) (hw : ∀ᵐ q ∂rays, reconciled k α q)
    (hi : Integrable (fun q => q.1*k (minus q)) rays)
    (hp : Integrable (wallHeat δ plus k) rays) (hm : Integrable (wallHeat δ minus k) rays) :
    (∫ q, wallHeat δ plus k q ∂rays) ≤ ∫ q, wallHeat δ minus k q ∂rays := by
  let j := (1/(2*π))*flux k
  let b := α * log (j+δ)
  let L := fun q => rate q * flux k - q.1*k (minus q)
  have hL : Integrable L rays := (rate_integrable.mul_const _).sub hi
  have h0 : (∫ q, L q ∂rays) = 0 := by
    unfold L
    rw [integral_sub (rate_integrable.mul_const _) hi,integral_mul_const,rate_integral,one_mul]
    exact sub_self _
  have hflux : 0 ≤ flux k :=
    integral_nonneg_of_ae (a_pos.mono fun q hq => mul_nonneg hq.le (hk _))
  have hj : 0 ≤ j := by unfold j; positivity
  have hI : Integrable (fun q => wallHeat δ minus k q + b*L q) rays :=
    hm.add (hL.const_mul _)
  refine (integral_mono_ae hp hI ?_).trans_eq ?_
  · filter_upwards [hw,a_pos] with q hq hq'
    have heq : energy 1 0 (plus q) = energy 1 0 (minus q) := by
      unfold energy
      rw [norm_eq]
    have hwall : reference (energy 1 0 (plus q))*j = wallGas q*flux k := by
      simp only [reference,energy,mul_zero,add_zero,wallGas,j,mul_one,neg_div]
      ring
    have he := heat_wall_step (E := energy 1 0 (plus q)) hd (Ioc_subset_Icc_self ha) (hk (minus q)) hj
    rw [mul_assoc α (reference _) _,hwall,← mul_assoc,← hq] at he
    refine (mul_le_mul_of_nonneg_left he hq'.le).trans_eq ?_
    unfold wallHeat L rate b
    rw [← heq]
    ring
  · rw [integral_add hm (hL.const_mul _),integral_const_mul,h0,mul_zero,add_zero]

end
end Column.HTheorem
