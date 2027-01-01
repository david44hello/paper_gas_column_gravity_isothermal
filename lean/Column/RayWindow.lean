-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.StripBound

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {u : History} {q T C : ℝ}

private def excess (u : History) (q C : ℝ) : History :=
  fun t z => max (|u t z| - C*(1+2*energy 1 z.1 z.2)^(-q/2)) 0

/-- The decay bound holds up to both ends of a flight segment
in the strip. Its departure is allowed to precede the strip. -/
theorem window_decay (hp : 0 < T) (hm₀ : Measurable (Function.uncurry u)) (hf : regularFlights u T)
    (hb : ∀ t ∈ Ioo (-T) 0, ∀ᵐ z ∂space,
      |u t z| ≤ C*(1+2*energy 1 z.1 z.2)^(-q/2)) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ, d < 0 → -T < d+2*a →
      ∀ s ∈ Icc (0:ℝ) (2*a), d+s ∈ Icc (-T) 0 →
        |ray u a y z d s| ≤ C*(1+2*shell a y z)^(-q/2) := by
  have hm : Measurable (Function.uncurry (excess u q C)) := by
    apply Measurable.max _ measurable_const
    apply Measurable.sub (continuous_abs.measurable.comp hm₀)
    unfold energy
    fun_prop
  have h (n : ℕ) : openBound (excess u q C) T n 0 := by
    apply strip hm
    filter_upwards with t ht
    filter_upwards [hb t ht] with z hz _
    simp only [excess,max_eq_right (sub_nonpos.mpr hz),abs_zero,le_refl]
  filter_upwards [hf,ae_all_iff.mpr fun n => sweep hm (h n)] with a ha ha' ha₀
  filter_upwards [ha ha₀,ae_all_iff.mpr fun n => ha' n ha₀] with y hy hy'
  filter_upwards [hy,ae_all_iff.mpr hy'] with z hz hz'
  filter_upwards [hz,ae_all_iff.mpr hz'] with d hd hd' hd₀ hd₁
  let l := max 0 (-T-d)
  let r := min (2*a) (-d)
  have hl : 0 ≤ l := le_max_left _ _
  have hl' : -T-d ≤ l := le_max_right _ _
  have hr₁ : r ≤ 2*a := min_le_left _ _
  have hr₂ : r ≤ -d := min_le_right _ _
  intro s hs ht
  have hsl : l ≤ s := max_le hs.1 (by linarith [ht.1])
  have hsr : s ≤ r := le_min hs.2 (by linarith [ht.2])
  have hlr : l < r := max_lt (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))
  have hc := hd l r hl hlr.le hr₁ (by linarith) (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (shell a y z)
  have hbound : ∀ᵐ w : ℝ, w ∈ Ioo l r →
      |ray u a y z d w| ≤ C*(1+2*shell a y z)^(-q/2) := by
    filter_upwards [hd' n] with w hw hi
    have he := hw ⟨hl.trans_lt hi.1,hi.2.trans_le hr₁⟩
      ⟨by linarith [hi.1],by linarith [hi.2]⟩ hn.le
    simp only [ray,value,excess,energy_flight zero_lt_one] at he
    exact sub_nonpos.mp ((le_max_left _ _).trans ((le_abs_self _).trans he))
  exact closed_bound hlr hc.abs hbound s ⟨hsl,hsr⟩

end
end Column.Ancient
