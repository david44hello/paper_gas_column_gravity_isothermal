-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.KernelOrder
public import Column.Radius

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {B : Operators} {α m q : ℝ}

theorem realizes.log_curve (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hm : 0 < m)
    (hp : ∀ u ∈ Ioi (2:ℝ), 0 < rad (B α m u)) :
    ConvexOn ℝ (Ioi 2) (fun u => log (physicalRadius B α m u)) := by
  have hh : ConvexOn ℝ (Ioi 2) (fun u => log (rad (B α m u))) :=
    kernel_convex (convex_Ioi 2) (K := density α m) (B := B α m)
      (fun u hu => h _ ha m hm u hu) hp fun u _ v _ _ _ ha' hb' hab x =>
        Eventually.of_forall fun y => (density_geom_q ha.2 m u v ha' hb' hab x y).le
  apply ((convexOn_const (log m) (convex_Ioi _)).add hh).congr
  intro u hu
  simp only [Pi.add_apply,physicalRadius_eq _ _ _ hm,Real.log_mul hm.ne' (hp u hu).ne']

theorem realizes.log_mass (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hq : 2 < q)
    (hp : ∀ t ∈ Ioi (0:ℝ), 0 < rad (B α t q)) :
    ConvexOn ℝ (Ioi 0) (fun t => log (rad (B α t q))) :=
  kernel_convex (convex_Ioi 0) (K := fun t => density α t q) (B := fun t => B α t q)
    (fun t ht => h _ ha t ht q hq) hp fun u _ v _ _ _ ha' hb' hab x =>
      Eventually.of_forall fun y => (density_geom_m ha.2 q u v ha' hb' hab x y).le

theorem realizes.cont_mass (h : realizes B) (ha : α ∈ Ioc (0:ℝ) 1) (hq : 2 < q)
    (hp : ∀ t ∈ Ioi (0:ℝ), 0 < rad (B α t q)) (hm : 0 < m) :
    ContinuousAt (fun t => physicalRadius B α t q) m := by
  have hc := (h.log_mass ha hq hp).continuousOn isOpen_Ioi
  have hR : ContinuousOn (fun t => rad (B α t q)) (Ioi 0) := by
    refine (Real.continuous_exp.comp_continuousOn hc).congr ?_
    intro t ht
    exact (Real.exp_log (hp _ ht)).symm
  have he : ContinuousOn (fun t => physicalRadius B α t q) (Ioi 0) := by
    exact (continuousOn_id.mul hR).congr fun t ht => physicalRadius_eq _ _ _ ht
  exact he.continuousAt (isOpen_Ioi.mem_nhds hm)

end
end Column.Slab
