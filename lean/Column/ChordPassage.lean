-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.MirrorChord

@[expose] public section
namespace Column.Isolated
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

open Mirror Falling
variable {s t m M H κ : ℝ} {f G : Gas} {w : V} {T : ℕ → ℝ}

def reachesSlice (f G : Gas) (T : ℕ → ℝ) (s : ℝ) :=
  Tendsto (fun n => discrepancy (val f (T n-1+s)) (original G s)) atTop (𝓝 0)

theorem chord_vanish (h : MirrorBounds f m M H w) (hi : increments f)
    (hT : Tendsto T atTop atTop)
    (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2))
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hst : s ≤ t)
    (hs' : reachesSlice f G T s) (ht' : reachesSlice f G T t)
    (hk : κ ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ z ∂space, 0 < (drift (t-s) z).1 → κ ≤ verticalEnergy z →
      original G s z = original G t (drift (t-s) z) := by
  let L := chordCost κ (t-s) (original G s) (original G t)
  have hzero : (∫⁻ z, L z ∂space) = 0 := by
    unfold reachesSlice at hs' ht'
    have hv := (variation_zero h hk).comp hT
    have hlim := hs'.add (ht'.add hv)
    simp only [add_zero,Function.comp_apply] at hlim
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto hlim
    filter_upwards [hT.eventually (eventually_ge_atTop (1:ℝ))] with n hn
    have h₁ : 0 ≤ T n-1+s := by linarith [hs.1]
    have h₂ : T n-1+s ≤ T n-1+t := by linarith
    have h₃ : Icc (T n-1+s) (T n-1+t) ⊆ Icc (T n-1) (T n) :=
      Icc_subset_Icc (by linarith [hs.1]) (by linarith [ht.2])
    have hb := chord_bound h hi h₁ h₂ h₃ (original_m hG s) (original_m hG t) κ
    rwa [show T n-1+t-(T n-1+s) = t-s by ring] at hb
  have hm : Measurable L := chordCost_meas (original_m hG s) (original_m hG t) _ _
  filter_upwards [(lintegral_eq_zero_iff hm).mp hzero] with z hz hp hk'
  simp only [L,chordCost,cut,ite_eq_left hp,ite_eq_left hk',Pi.zero_apply,ENNReal.ofReal_eq_zero] at hz
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

theorem space_imp {P : Point → Prop} (h : ∀ᵐ z ∂space, P z) :
    ∀ᵐ z : Point, 0 < z.1 → P z := by
  unfold space at h
  rw [Measure.restrict_prod_eq_prod_univ,
    ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)] at h
  exact h.mono fun _ hz hpos => hz ⟨hpos,mem_univ _⟩

theorem ray_equal_of_le (h : MirrorBounds f m M H w) (hi : increments f)
    (hT : Tendsto T atTop atTop)
    (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2))
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hst : s ≤ t)
    (hs' : reachesSlice f G T s) (ht' : reachesSlice f G T t) :
    ∀ᵐ z : Falling.Label, active s z → active t z →
      G s (z.1+s*z.2 0) z.2 = G t (z.1+t*z.2 0) z.2 := by
  have hk (k : ℕ) : 1/((k:ℝ)+1) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num)
      (show (1:ℝ) ≤ k+1 by simp) |>.trans_eq (by norm_num)⟩
  have hh (k : ℕ) := space_imp (chord_vanish h hi hT hG hs ht hst hs' ht' (hk k))
  filter_upwards [(drift_preserving s).quasiMeasurePreserving.ae (ae_all_iff.mpr hh)]
    with z hz hs₀ ht₀
  have hp := drift_active hs₀
  have he : 0 < verticalEnergy (drift s z) := by unfold verticalEnergy; positivity
  obtain ⟨k,hk'⟩ := exists_nat_one_div_lt he
  have hstep : drift (t-s) (drift s z) = drift t z := by
    rw [drift_add,show s+(t-s) = t by ring]
  have h₁ := hz k hp (by rw [hstep]; exact drift_active ht₀) hk'.le
  rwa [hstep,drift_original,drift_original] at h₁

theorem ray_equal (h : MirrorBounds f m M H w) (hi : increments f)
    (hT : Tendsto T atTop atTop)
    (hG : Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2))
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hs' : reachesSlice f G T s) (ht' : reachesSlice f G T t) :
    ∀ᵐ z : Falling.Label, active s z → active t z →
      G s (z.1+s*z.2 0) z.2 = G t (z.1+t*z.2 0) z.2 := by
  rcases le_total s t with hst|hts
  · exact ray_equal_of_le h hi hT hG hs ht hst hs' ht'
  filter_upwards [ray_equal_of_le h hi hT hG ht hs hts ht' hs'] with z hz h₁ h₂
  exact (hz h₂ h₁).symm

end
end Column.Isolated
