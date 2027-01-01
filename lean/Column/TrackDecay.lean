-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.StationaryTrace
public import Column.LocalEverywhere
public import Column.HeavyEnvelope
public import Column.LightEnvelope
public import Column.BorderEnvelope

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Rates Versions
variable {u D : History} {p q m α : ℝ} {t : ℕ → ℝ} {f : Gas}

theorem ae_late {P : ℕ → Point → Prop} (h : ∀ᶠ n in atTop, ∀ᵐ z ∂space, P n z) :
    ∀ᵐ z ∂space, ∀ᶠ n in atTop, P n z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => hN (k+N) (by omega))] with z hz
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [Nat.sub_add_cancel hn] using hz (n-N)

theorem tracks.bound (h : tracks u p q t D) {C r : ℝ} (hC : 0 ≤ C)
    (V : ℕ → State) (hV : ∀ z, Tendsto (fun n => V n z) atTop (𝓝 (C*weight 1 1 r z)))
    (hb : ∀ s : ℝ, s ≤ 0 → ∀ᶠ n in atTop, ∀ᵐ z ∂space,
      |u (t n+s) z / massScale p q (t n)| ≤ V n z) :
    decayBound r D := by
  refine ⟨C,hC,fun s hs => ?_⟩
  filter_upwards [compact_ae (h s hs),ae_late (hb s hs)] with z hz hz'
  have he := le_of_tendsto_of_tendsto hz.abs (hV z) hz'
  simpa only [weight,div_one] using he

theorem light_decay (hf : Global f 1 1 α p) (hu : Pointwise f 1 1 m p q)
    (hq : q ≤ 5) (ht : Tendsto t atTop atTop)
    (h : tracks (errorAt f m 1 1) p q t D) : ∃ r : ℝ, 5 < r ∧ decayBound r D := by
  rcases hq.eq_or_lt with hq'|hq'
  · subst q
    obtain ⟨r,B,C,hr,hB,hC,hb⟩ := critical_envelope hf hu
    refine ⟨r,hr,h.bound hC.le
      (fun n z => B / log (t n) * weight 1 1 5 z + C * weight 1 1 r z) ?_ ?_⟩
    · intro z
      have ht' := tendsto_const_nhds (x := B) |>.div_atTop (Real.tendsto_log_atTop.comp ht)
      simpa only [Function.comp_apply,zero_mul,zero_add] using
        (ht'.mul_const (weight 1 1 5 z)).add_const (C * weight 1 1 r z)
    · intro s hs
      filter_upwards [late_shift ht s] with n hn
      exact hb (t n) hn.1 s hn.2 hs
  obtain ⟨a,r,B,C,_,ha,hr,_,hC,hb⟩ := light_envelope hf hq' hu
  refine ⟨r,hr,h.bound hC.le
    (fun n z => B * t n ^ (-(5-a)) * weight 1 1 a z + C * weight 1 1 r z) ?_ ?_⟩
  · intro z
    have ht' := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp ht).const_mul B
    simpa only [Function.comp_apply,mul_zero,zero_mul,zero_add] using
      (ht'.mul_const (weight 1 1 a z)).add_const (C * weight 1 1 r z)
  intro s _
  filter_upwards [late_shift ht s] with n hn
  exact hb (t n) hn.1 s hn.2

theorem heavy_member (hf : Global f 1 1 α p) (hu : Pointwise f 1 1 m p q)
    (hq : 5 < q) (ht : Tendsto t atTop atTop) (hb : Balanced (errorAt f m 1 1))
    (hD : Linear m α D) (h : tracks (errorAt f m 1 1) p q t D) : Member m α q D := by
  obtain ⟨C,hC,hv⟩ := heavy_envelope hf hq hu
  let W := fun z => C * weight 1 1 q z
  let F := fun s n z => errorAt f m 1 1 (t n+s) z / massScale p q (t n)
  have hh (s : ℝ) : ∀ᶠ n in atTop, ∀ᵐ z ∂space, |F s n z| ≤ W z := by
    filter_upwards [late_shift ht s] with n hn
    exact hv _ hn.1 _ hn.2
  refine ⟨hD,h.bound hC.le (fun _ => W) (fun _ => tendsto_const_nhds) (fun s _ => hh s),?_⟩
  filter_upwards with s
  intro hs
  have htt : Tendsto (fun n => t n+s) atTop atTop :=
    tendsto_atTop_add_const_right _ s ht
  have lim : Tendsto (fun n => ∫ z, F s n z ∂space) atTop (𝓝 (∫ z, D s z ∂space)) := by
    refine tendsto_integral_filter_of_dominated_convergence W ?_ ?_
      ((weight_integrable zero_lt_one zero_lt_one hq).const_mul C)
      (compact_ae (h s hs.le))
    · filter_upwards [htt.eventually hb.finite] with n hn
      exact (hn.div_const _).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hh s
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [htt.eventually hb.zero] with n hn
  simp only [F,integral_div,hn,zero_div]

end
end Column.Ancient
