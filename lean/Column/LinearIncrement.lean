-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearTotal

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {u : History} {m α q T : ℝ}

theorem linear_increment (hu : Linear m α u) (T : ℝ) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l → d+r ≤ T →
      along (endShift T u (d+r)) (a,y,z) r - along (endShift T u (d+l)) (a,y,z) l =
        ∫ s in l..r, along (endShift T (source m u) (d+s)) (a,y,z) s := by
  filter_upwards [hu.paths] with a ha ha'
  filter_upwards [ha ha'] with y hy
  filter_upwards [hy] with z hz
  filter_upwards [(measurePreserving_add_right volume (-T)).quasiMeasurePreserving.ae hz]
    with d hd l r hl hlr hr _ ht
  obtain ⟨hac,hder⟩ := hd.2 l r hl hlr hr (by linarith)
  have hI : ray u a y z (d + -T) r - ray u a y z (d + -T) l =
      ∫ s in l..r, source m u (d+s-T) (point (a,y,z) s) := by
    rw [← hac.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with s hs hs'
    have hi := uIoc_subset_uIcc hs'
    rw [uIcc_of_le hlr] at hi
    rw [(hs hi).2.deriv]
    unfold value
    simp only [point,source,sub_eq_add_neg,add_right_comm d (-T)]
  unfold along
  rw [← mul_sub,intervalIntegral.integral_const_mul]
  simpa only [endShift,ray,value,point,sub_eq_add_neg,add_right_comm d (-T)] using
    congrArg (fun x : ℝ => a*x) hI

theorem edge_to_wall (u : History) (T t : ℝ) (r : Ray) :
    edge (endShift T u) (fun _ => 0) (t,r) = r.1 * u (t-T) (0,plus r) ∧
    edge (endShift T u) duration (t,r) = r.1 * u (t-T) (0,minus r) := by
  simp [edge,along,endShift,point,duration,plus,minus,wallSpeed,height]

end
end Column.Ancient
