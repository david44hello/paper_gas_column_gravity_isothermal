-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Velocity
public import Column.Traces

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

/-- Velocity as a particle leaves the wall. -/
def plus (q : Ray) : V := wallSpeed q 0
/-- Velocity just before the next wall contact. -/
def minus (q : Ray) : V := wallSpeed q (duration q)

@[simp] theorem plus_first (q : Ray) : plus q 0 = q.1 := sub_zero _
@[simp] theorem minus_first (q : Ray) : minus q 0 = -q.1 := by
  change q.1 - 2*q.1 = -q.1
  ring

theorem plus_cart : plus = fun q : Ray => !₂[q.1,q.2.1,q.2.2] := by
  funext q
  simp [plus,wallSpeed,vel]

theorem minus_cart : minus = fun q : Ray => !₂[-q.1,q.2.1,q.2.2] := by
  funext q
  simp [minus,wallSpeed,vel,duration,show q.1-2*q.1 = -q.1 by ring]

@[fun_prop] theorem plus_meas : Measurable plus := by rw [plus_cart]; exact velocity_map.measurable
@[fun_prop] theorem minus_meas : Measurable minus := by
  rw [minus_cart]
  exact velocity_map.measurable.comp (measurable_fst.neg.prodMk measurable_snd)

theorem plus_norm (q : Ray) : ‖plus q‖^2 = 2*shell q.1 q.2.1 q.2.2 := by
  rw [plus,wallSpeed,vel_sq]
  unfold shell
  ring

theorem minus_norm (q : Ray) : ‖minus q‖^2 = 2*shell q.1 q.2.1 q.2.2 := by
  rw [minus,wallSpeed,vel_sq,duration]
  unfold shell
  ring

theorem norm_eq (q : Ray) : ‖minus q‖ = ‖plus q‖ := by
  nlinarith [plus_norm q,minus_norm q,norm_nonneg (minus q),norm_nonneg (plus q)]

theorem full_plus : MeasurePreserving plus := by
  rw [plus_cart]
  exact velocity_map

theorem full_minus : MeasurePreserving minus := by
  rw [minus_cart]
  exact velocity_map.comp ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure (ℝ × ℝ))))

theorem measure_in :
    MeasurePreserving minus rays (volume.restrict {v : V | v 0 < 0}) := by
  have h := full_minus.restrict_preimage
    (show MeasurableSet {v : V | v 0 < 0} from measurableSet_lt (by fun_prop) measurable_const)
  have he : minus ⁻¹' {v : V | v 0 < 0} = Ioi (0:ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext q
    simp
  rw [he] at h
  change MeasurePreserving minus ((volume.restrict (Ioi (0:ℝ))).prod
    (volume : Measure (ℝ × ℝ))) _
  rw [Measure.restrict_prod_eq_prod_univ]
  exact h

theorem rays_le : rays ≤ (volume : Measure Ray) := by
  change (volume.restrict (Ioi (0:ℝ))).prod (volume : Measure (ℝ × ℝ)) ≤ _
  rw [Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_le_self

theorem incoming_flux {k : V → ℝ} (hm : Measurable k) :
    (∫ v in {v : V | v 0 < 0}, |v 0| * k v) =
    ∫ q, q.1 * k (minus q) ∂rays := by
  have h := integral_map (μ := rays) measure_in.measurable.aemeasurable
    (f := fun v => |v 0| * k v) (by fun_prop)
  rw [measure_in.map_eq] at h
  apply h.trans
  apply integral_congr_ae
  filter_upwards [a_pos] with q hq
  rw [minus_first,abs_neg,abs_of_pos hq]

theorem weight_angles (p : ℝ) (q : Ray) :
    surfaceWeight p q = ang (plus q)^p ∧ surfaceWeight p q = ang (minus q)^p := by
  simp only [uq_ang,surfaceWeight,plus_norm,minus_norm,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (show 0 ≤ 1+2*shell q.1 q.2.1 q.2.2 by unfold shell; positivity),
    show (1:ℝ)/2*p=p/2 by ring,and_self]

theorem speed_le (q : Ray) : q.1 ≤ ‖plus q‖ := by
  simpa only [plus_first] using
    ((le_abs_self ((plus q) 0)).trans (uq_first (plus q)))

theorem ray_dom_int {p : ℝ} (hp : 6 < p) :
    Integrable (fun q => (1+‖plus q‖)^3*ang (plus q)^(-p)) rays :=
  (full_plus.integrable_comp_of_integrable (uq_moment hp)).mono_measure rays_le

def diff (f g : Gas) (t : ℝ) (z : Point) : ℝ := |val f t z - val g t z|

theorem edge_velocity (f : Gas) (t : ℝ) (q : Ray) :
    traceAt f (fun _ => 0) (t,q) = f t 0 (plus q) ∧
    traceAt f duration (t,q) = f t 0 (minus q) := ⟨rfl,rfl⟩

end
end Column.Stability
