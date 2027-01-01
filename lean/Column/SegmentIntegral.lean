-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.TransportData

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

private theorem translate_open (f : ℝ → ℝ) (d : ℝ) :
    (∫ s in Ioi (0:ℝ), f s) = ∫ s in Ioi (-d), f (s+d) := by
  have he : (fun s : ℝ => (Ioi (0:ℝ)).indicator f (s+d)) =
      (Ioi (-d)).indicator (fun s => f (s+d)) := by
    funext s
    simp only [Set.indicator,mem_Ioi,show 0 < s+d ↔ -d < s by constructor <;> intro h <;> linarith]
  rw [← integral_indicator measurableSet_Ioi,← integral_add_right_eq_self _ d,he,
    integral_indicator measurableSet_Ioi]

private theorem split_back {d : ℝ} (hd : 0 < d) {f g r : ℝ → ℝ} (c : ℝ)
    (hg : IntegrableOn g (Ioi 0)) (hr : Continuous r)
    (hi : ∀ t ∈ Ioo (-d) 0, f (t+d) = c*r t)
    (ho : ∀ t : ℝ, 0 < t → f (t+d) = c*g t) :
    (∫ s in Ioi (0:ℝ), f s) =
      c*((∫ s in Ioi (0:ℝ), g s)+(∫ t in (-d)..0, r t)) := by
  have hu : Ioc (-d) 0 ∪ Ioi 0 = Ioi (-d) := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      exact (le_or_gt t 0).imp (fun h' => ⟨h,h'⟩) id
  have hdi : Disjoint (Ioc (-d) 0) (Ioi 0) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hri : Integrable r (volume.restrict (Ioc (-d) 0)) :=
    hr.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ha : (fun t => f (t+d)) =ᵐ[volume.restrict (Ioc (-d) 0)] (fun t => c*r t) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono hi
  have hb : (fun t => f (t+d)) =ᵐ[volume.restrict (Ioi 0)] (fun t => c*g t) :=
    (ae_restrict_mem measurableSet_Ioi).mono ho
  rw [translate_open f d,← hu,setIntegral_union hdi measurableSet_Ioi
    ((hri.const_mul c).congr ha.symm) ((Integrable.const_mul hg c).congr hb.symm),
    integral_congr_ae ha,integral_congr_ae hb,integral_const_mul,integral_const_mul,
    intervalIntegral.integral_of_le (by linarith : -d ≤ 0),mul_add,add_comm]

def legStart (w : Direction) : ℝ := if 0 < w.val 0 then 0 else 1

theorem segment_between {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (w : Direction) (hw : w.val 0 ≠ 0) :
    let b := legStart w
    let d := (x-b)/w.val 0
    b ∈ Icc (0:ℝ) 1 ∧ 0 < d ∧ ∀ t ∈ Ioo (-d) 0, b-t*w.val 0 ∈ Ioo (0:ℝ) 1 := by
  intro b d
  have he : d*w.val 0 = x-b := div_mul_cancel₀ _ hw
  rcases lt_or_gt_of_ne hw with hn|hp
  · have hb : b = 1 := ite_eq_right hn.not_gt
    have hd : 0 < d := div_pos_of_neg_of_neg (by rw [hb]; exact sub_neg.mpr hx.2) hn
    refine ⟨by rw [hb]; exact ⟨zero_le_one,le_rfl⟩,hd,fun t ht => ?_⟩
    have hl := mul_lt_mul_of_neg_right ht.1 hn
    have hu := mul_pos_of_neg_of_neg ht.2 hn
    constructor <;> linarith only [he,hl,hu,hb,hx.1]
  · have hb : b = 0 := ite_eq_left hp
    have hd : 0 < d := div_pos (by rw [hb]; exact sub_pos.mpr hx.1) hp
    refine ⟨by rw [hb]; exact ⟨le_rfl,zero_le_one⟩,hd,fun t ht => ?_⟩
    have hl := mul_lt_mul_of_pos_right ht.1 hp
    have hu := mul_neg_of_neg_of_pos ht.2 hp
    constructor <;> linarith only [he,hl,hu,hb,hx.2]

def realLeg (a m : ℝ) (F : C(Site,ℝ)) (x : ℝ) (w : Direction) (s : ℝ) :=
  flightWeight a m (clipped x,w) w s * F (previous (clipped x,w) (w,s))

theorem realLeg_int {a m : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (F : C(Site,ℝ)) (x : ℝ) (w : Direction) :
    IntegrableOn (realLeg a m F x w) (Ioi 0) := by
  have hi := (liftSource_source F).int_leg ha hm (clipped x,w) w
  unfold realLeg
  simpa [IntegrableOn,leg,liftSource] using Integrable.re hi

theorem segment_integral {a m : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (F : C(Site,ℝ)) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (w : Direction) (hw : w.val 0 ≠ 0) :
    let b := legStart w
    let d := (x-b)/w.val 0
    transport a m F x w = exp (-m*d) * (transport a m F b w+
      m*∫ t in (-d)..0, exp (-m*t)*sourceAt F (b-t*w.val 0) w) := by
  intro b d
  obtain ⟨hb,hd,hi⟩ := segment_between hx w hw
  have hcx : (clipped x).val = x := clip_eq (Ioo_subset_Icc_self hx)
  have hcb : (clipped b).val = b := clip_eq hb
  have he := split_back (f := realLeg a m F x w)
    (r := fun t => exp (-m*t)*sourceAt F (b-t*w.val 0) w)
    hd (exp (-m*d)) (realLeg_int ha hm F b w)
    (Continuous.mul (by fun_prop) ((sourceAt_cont F w).comp (by fun_prop :
      Continuous (fun t : ℝ => b-t*w.val 0))))
  change m*(∫ s in Ioi (0:ℝ), realLeg a m F x w s) =
    exp (-m*d)*(m*(∫ s in Ioi (0:ℝ), realLeg a m F b w s)+_)
  rw [he]
  · ring
  · intro t ht
    have hs : 0 < t+d := by linarith [show -d < t from ht.1]
    have hx' : (clipped x).val-(t+d)*w.val 0 = b-t*w.val 0 := by
      rw [hcx,add_mul,show d*w.val 0 = x-b from div_mul_cancel₀ _ hw]
      ring
    obtain ⟨hc,hp,hv⟩ := previous_straight (clipped x,w) w hs (by rw [hx']; exact hi t ht)
    have hz : previous (clipped x,w) (w,t+d) = (clipped (b-t*w.val 0),w) :=
      Prod.ext (Subtype.ext (hp.trans (hx'.trans (clip_eq (Ioo_subset_Icc_self (hi t ht))).symm))) hv
    rw [realLeg,flightWeight,hc,pow_zero,one_mul,hz,mul_add,exp_add,sourceAt]
    ring
  · intro t _
    have eq := leg_shift a m (liftSource F) (clipped x,w) (clipped b,w) hw t
    dsimp only at eq
    rw [hcx,hcb] at eq
    simpa [leg,realLeg,liftSource,d,b,-Complex.ofReal_exp] using congrArg Complex.re eq

end
end Column.Slab
