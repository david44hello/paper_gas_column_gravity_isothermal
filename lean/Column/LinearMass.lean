-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LinearWall

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {u : History} {m α q T : ℝ}

theorem linear_transport (hm : 0 < m) (hq : 5 < q) (hu : Linear m α u)
    (hd : decayBound q u) (hT : 0 ≤ T) :
    Transport (endShift T u) (endShift T (source m u)) T := by
  have hr := hu.regular hq hd
  refine ⟨hT,meas_endShift T hu.measurable,meas_endShift T hu.source_meas,
    hr.slice _ (sub_nonpos.mpr hT),hr.slice _ (sub_nonpos.mpr le_rfl),?_,?_,
    (source_interval hm hq hu hd T).1,linear_increment hu T⟩
  · apply (wall_integrable hu hq hd T (Or.inl rfl)).congr
    exact Eventually.of_forall fun z => (edge_to_wall u T z.1 z.2).1.symm
  · apply (wall_integrable hu hq hd T (Or.inr rfl)).congr
    exact Eventually.of_forall fun z => (edge_to_wall u T z.1 z.2).2.symm

/-- Conservation of the signed integral, including at the terminal
slice. The first velocity moment is needed at the wall and locally in
height for collisions. The density itself only needs exponent above five. -/
theorem linear_mass (hm : 0 < m) (hq : 5 < q) (hu : Linear m α u)
    (hd : decayBound q u) (t : ℝ) (ht : t ≤ 0) :
    (∫ z, u t z ∂space) = ∫ z, u 0 z ∂space := by
  let T := -t
  have he := (linear_transport hm hq hu hd (show 0 ≤ T from neg_nonneg.mpr ht)).green
  have heq : ∀ᵐ s ∂times T, (∫ r, edge (endShift T u) (fun _ => 0) (s,r) ∂rays) =
      ∫ r, edge (endShift T u) duration (s,r) ∂rays := by
    filter_upwards [signed_wall hu T,(wall_integrable hu hq hd T (Or.inr rfl)).prod_right_ae]
      with s hs hi
    simp_rw [(edge_to_wall u T s _).1,(edge_to_wall u T s _).2]
    exact wall_cancels hs hi
  rw [integral_congr_ae heq,sub_self,(source_interval hm hq hu hd T).2,zero_add] at he
  simpa only [endShift,T,sub_self,zero_sub,neg_neg] using (sub_eq_zero.mp he).symm

theorem linear_conserves (hm : 0 < m) : conserves m α := by
  intro u hu q hq hd
  exact ⟨∫ z, u 0 z ∂space,Eventually.of_forall fun t ht => linear_mass hm hq hu hd t ht.le⟩

end
end Column.Ancient
