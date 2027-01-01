-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.ReflectedSequence
public import Column.ScaledLimit
public import Column.LimitDerivative

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Versions

variable {τ : ℕ → ℝ} {m α p q r C a y z d l b s : ℝ} {F : Gas}

def rescaledSource (F : Gas) (p q : ℝ) (τ : ℕ → ℝ) (a y z d : ℝ) (n : ℕ) (s : ℝ) :=
  scaledNet (slice F 1 a (τ n+d) s) (massScale p q (τ n)) (vel a y z s)

def raySource (m : ℝ) (u : History) (a y z d s : ℝ) :=
  collision (background m (height 1 a s)) (value u a d s) (vel a y z s)

theorem rescaled_flight (ht : Tendsto τ atTop atTop)
    (hf : ∀ n, ACFlight F 1 a y z (τ n+d)) (hl : 0 ≤ l) (hlb : l ≤ b) (hb : b ≤ 2*a)
    (m p q : ℝ) : ∀ᶠ n in atTop,
      AbsolutelyContinuousOnInterval (ray (rescaled F m p q τ n) a y z d) l b ∧
      ∀ᵐ s : ℝ, s ∈ Icc l b → HasDerivAt (ray (rescaled F m p q τ n) a y z d)
        (rescaledSource F p q τ a y z d n s) s := by
  filter_upwards [ht.eventually (eventually_ge_atTop (-d))] with n hn
  obtain ⟨hac,hder⟩ := hf n l b hl hlb hb (by linarith)
  let M := barometric m 1 1 (shell a y z)
  let c := massScale p q (τ n)
  have he : ray (rescaled F m p q τ n) a y z d =
      fun s => c⁻¹ * (traceVal F 1 a y z (τ n+d) s - M) := by
    funext s
    rw [mul_comm,← div_eq_mul_inv]
    simp only [ray,rescaled,value,errorAt,cloud,sub_zero,traceVal,slice,div_one,M,c,
      energy_flight zero_lt_one,add_assoc]
  rw [he]
  have hM : AbsolutelyContinuousOnInterval (fun _ => M) l b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  refine ⟨(hac.sub hM).const_mul c⁻¹,?_⟩
  filter_upwards [hder] with s hs hmem
  rw [uIcc_of_le hlb] at hs
  have h := ((hs hmem).sub_const M).const_mul c⁻¹
  rw [div_one] at h
  unfold rescaledSource scaledNet
  rw [div_eq_mul_inv,mul_comm]
  exact h

theorem value_meas {u : History} (h : Measurable (Function.uncurry u)) (a d s : ℝ) :
    Measurable (value u a d s) :=
  h.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem slice_split {n : ℕ} (hc : massScale p q (τ n) ≠ 0) (m a d s : ℝ) (w : V) :
    slice F 1 a (τ n+d) s w = background m (height 1 a s) w +
      massScale p q (τ n) * value (rescaled F m p q τ n) a d s w := by
  simp only [slice,div_one,add_assoc,background,value,rescaled,errorAt,cloud,sub_zero]
  rw [mul_div_cancel₀ _ hc,add_sub_cancel]

theorem sample_source {B : ℝ} {N : ℕ} (hB : 0 ≤ B) (hCB : C ≤ B)
    (hM : ControlledLimit (fun _ => background m (height 1 a s))
      (background m (height 1 a s)) r B N (vel a y z s))
    (h : BoundedSequence (rescaled F m p q τ) r C)
    (hc : Tendsto (fun n => massScale p q (τ n)) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, massScale p q (τ n) ≠ 0)
    (hw : Samples (controlled (fun n => value (rescaled F m p q τ n) a d s)
      (value (pointLimit (rescaled F m p q τ)) a d s) r C N) (vel a y z s)) :
    let D := pointLimit (rescaled F m p q τ)
    FiniteTerms (background m (height 1 a s)) (value D a d s) (vel a y z s) ∧
    Tendsto (fun n => rescaledSource F p q τ a y z d n s) atTop (𝓝 (raySource m D a y z d s)) ∧
    ∀ n ≥ N, massScale p q (τ n) ≠ 0 → |massScale p q (τ n)| ≤ 1 →
      |rescaledSource F p q τ a y z d n s| ≤ 6 * cost r B (vel a y z s) := by
  have h₁ : ControlledLimit (fun n => value (rescaled F m p q τ n) a d s)
      (value (pointLimit (rescaled F m p q τ)) a d s) r C N (vel a y z s) :=
    ⟨fun n => value_meas (h.meas n) _ _ _,
      value_meas h.toSequenceRegular.pointLimit_meas _ _ _,hw⟩
  exact scaledNet_limit (G := fun n => slice F 1 a (τ n+d) s) h.power hB hM
    (h₁.enlarge hCB) hc hp fun _ he => slice_split he m a d s

end
end Column.Ancient
