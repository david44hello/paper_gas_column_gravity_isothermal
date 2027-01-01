-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.FlightSequence

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Shape Rates Versions

variable {τ : ℕ → ℝ} {m α p q r C a y z d T : ℝ} {F : Gas}

def flight_samples (U : ℕ → History) (r C a y z d T : ℝ) (N : ℕ) :=
  ∀ᵐ s : ℝ, s ∈ Ioo 0 (2*a) → d+s ∈ Ioo (-T) 0 →
    Samples (controlled (fun n => value (U n) a d s)
      (value (pointLimit U) a d s) r C N) (vel a y z s)

theorem pass_flight {N : ℕ} (hm : 0 < m) (ht : Tendsto τ atTop atTop)
    (hc : Tendsto (fun n => massScale p q (τ n)) atTop (𝓝 0))
    (h : BoundedSequence (rescaled F m p q τ) r C)
    (hf : ∀ n, ACFlight F 1 a y z (τ n+d))
    (hlim : ∀ s ∈ Icc (0:ℝ) (2*a), d+s ≤ 0 →
      Tendsto (fun n => ray (rescaled F m p q τ n) a y z d s) atTop
        (𝓝 (ray (pointLimit (rescaled F m p q τ)) a y z d s)))
    (hT : -T < d) (hs : flight_samples (rescaled F m p q τ) r C a y z d T N) :
    onFlight m (pointLimit (rescaled F m p q τ)) a y z d := by
  intro l b hl hlb hb hd
  let D := pointLimit (rescaled F m p q τ)
  let g := rescaledSource F p q τ a y z d
  let G := raySource m D a y z d
  obtain ⟨B,hB,hCB,hM⟩ := background_control hm h.power C
  obtain ⟨K,hK⟩ := flight_cost r B a y z
  have hpos : ∀ᶠ n in atTop, massScale p q (τ n) ≠ 0 := by
    filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
    exact (scale_pos p q hn).ne'
  have good : ∀ᵐ s : ℝ, s ∈ Icc l b →
      FiniteTerms (background m (height 1 a s)) (value D a d s) (vel a y z s) ∧
      Tendsto (fun n => g n s) atTop (𝓝 (G s)) ∧
      ∀ n ≥ N, massScale p q (τ n) ≠ 0 → |massScale p q (τ n)| ≤ 1 → |g n s| ≤ K := by
    have hne (w : ℝ) : ∀ᵐ s : ℝ, s ≠ w := by simp [ae_iff]
    filter_upwards [hs,hne l,hne b] with s hw hsl hsb hmem
    have h₁ := hmem.1.lt_of_ne hsl.symm
    have h₂ := hmem.2.lt_of_ne hsb
    have hi : s ∈ Ioo 0 (2*a) := ⟨hl.trans_lt h₁,h₂.trans_le hb⟩
    have hx : 0 < height 1 a s := by
      have ha₁ := hi.1
      have ha₂ := sub_pos.mpr hi.2
      unfold height
      positivity
    obtain ⟨hfin,hconv,hbnd⟩ := sample_source hB.le hCB (hM _ hx N _) h hc hpos
      (hw hi ⟨by linarith,by linarith⟩)
    exact ⟨hfin,hconv,fun n hn hp ha =>
      (hbnd n hn hp ha).trans (hK s (Ioo_subset_Icc_self hi))⟩
  have hsmall : ∀ᶠ n in atTop, |massScale p q (τ n)| ≤ 1 :=
    hc.abs.eventually (ge_mem_nhds (by norm_num))
  have hdom : ∀ᶠ n in atTop, ∀ᵐ s : ℝ, s ∈ Icc l b → |g n s| ≤ K := by
    filter_upwards [eventually_ge_atTop N,hpos,hsmall] with n hn hp hs'
    filter_upwards [good] with s hgood hmem
    exact (hgood hmem).2.2 n hn hp hs'
  have ha := rescaled_flight ht hf hl hlb hb m p q
  obtain ⟨hac,hder⟩ := closed_derivative (F := ray D a y z d) (G := G) hlb ha
    (fun s hmem => hlim s (Icc_subset_Icc hl hb hmem) (by linarith [hmem.2]))
    (good.mono fun _ hgood hmem => (hgood hmem).2.1) hdom
  refine ⟨hac,?_⟩
  filter_upwards [good,hder] with s hgood hder' hmem
  exact ⟨(hgood hmem).1,hder' hmem⟩

theorem linear_limit (hm : 0 < m) (hf : Solution F 1 1 α p)
    (hq : q < p) (ht : Tendsto τ atTop atTop)
    (h : BoundedSequence (rescaled F m p q τ) r C) :
    Linear m α (pointLimit (rescaled F m p q τ)) := by
  have hw := reflection_limit hm hf ht h
  have hl := h.cauchy.flight_limit h.toSequenceRegular
  have hc : Tendsto (fun n => massScale p q (τ n)) atTop (𝓝 0) :=
    (massScale_zero hf.power hq).comp ht
  have hs (k : ℕ) : ∃ N : ℕ, alongAE (fun a y z d =>
      flight_samples (rescaled F m p q τ) r C a y z d (k+1) N) :=
    h.samples (by positivity)
  choose N hN using hs
  refine ⟨h.toSequenceRegular.pointLimit_meas,?_⟩
  filter_upwards [hw,hl,shifted_paths hf τ,alongAE.all hN] with a ha ha' ha₁ ha₂ ha₀
  filter_upwards [ha ha₀,ha' ha₀,ha₁ ha₀,ha₂ ha₀] with y hy hy' hy₁ hy₂
  filter_upwards [hy,hy',hy₁,hy₂] with z hz hz' hz₁ hz₂
  have hne : ∀ᵐ d : ℝ, d ≠ 0 := by simp [ae_iff]
  filter_upwards [hz,hz',hz₁,hz₂,hne] with d hd hd' hd₁ hd₂ hd₀
  refine ⟨hd,?_⟩
  rcases hd₀.lt_or_gt with hneg|hpos
  · obtain ⟨k,hk⟩ := exists_nat_gt (-d)
    exact pass_flight hm ht hc h (fun n => (hd₁ n).1) (hd' hneg) (by linarith) (hd₂ k)
  intro l b hl hlb _ ht'
  linarith

end
end Column.Ancient
