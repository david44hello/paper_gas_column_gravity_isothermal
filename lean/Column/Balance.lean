-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Field

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {T : ℝ} {F R : ℝ → Point → ℝ}

def edge (F : ℝ → Point → ℝ) (r : Ray → ℝ) (z : ℝ × Ray) : ℝ :=
  along (F z.1) z.2 (r z.2)

def projected (R : ℝ → Point → ℝ) (z : ℝ × Ray) := sectionMass (R z.1) z.2

def timeSum (T : ℝ) (G : ℝ × Ray → ℝ) (q : Ray) :=
  ∫ t, G (t,q) ∂times T

theorem timeSum_meas {G : ℝ × Ray → ℝ} (T : ℝ) (hG : Measurable G) :
    Measurable (timeSum T G) :=
  ((hG.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := times T)).measurable

theorem timeSum_int {G : ℝ × Ray → ℝ} (hG : Integrable G ((times T).prod rays)) :
    Integrable (timeSum T G) rays := hG.integral_prod_right

theorem timeSum_integral {G : ℝ × Ray → ℝ} (hG : Integrable G ((times T).prod rays)) :
    (∫ q, timeSum T G q ∂rays) = ∫ t, ∫ q, G (t,q) ∂rays ∂times T :=
  (integral_prod_symm G hG).symm.trans (integral_prod G hG)

theorem on_rays {P : Ray → Prop} (h : ∀ᵐ q ∂rays, P q) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, P (a,y,z) := by
  unfold rays at h
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (Measure.ae_ae_of_ae_prod h)]
    with a ha ha'
  exact Measure.ae_ae_of_ae_prod (ha ha')

theorem edge_meas (hf : Measurable (Function.uncurry F)) {r : Ray → ℝ}
    (hr : Measurable r) : Measurable (edge F r) := by
  unfold edge along
  exact measurable_snd.fst.mul (hf.comp (measurable_fst.prodMk
    (point_meas.comp (measurable_snd.prodMk (hr.comp measurable_snd)))))

theorem edges_int {r : Ray → ℝ} (ht : 0 ≤ T)
    (hi : Integrable (edge F r) ((times T).prod rays)) :
    ∀ᵐ q ∂rays, IntervalIntegrable (fun t => along (F t) q (r q)) volume 0 T := by
  filter_upwards [hi.prod_left_ae] with q hq
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hq

/-- Data for the integral form of the transport identity. The flight
increment uses the actual source, without a sign condition. -/
structure Transport (F R : ℝ → Point → ℝ) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  field : Measurable (Function.uncurry F)
  source : Measurable (Function.uncurry R)
  initial : Integrable (F 0) space
  final : Integrable (F T) space
  emits : Integrable (edge F (fun _ => 0)) ((times T).prod rays)
  hits : Integrable (edge F duration) ((times T).prod rays)
  forcing : Integrable (Function.uncurry R) ((times T).prod space)
  path : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l → d+r ≤ T →
      along (F (d+r)) (a,y,z) r - along (F (d+l)) (a,y,z) l =
        ∫ u in l..r, along (R (d+u)) (a,y,z) u

theorem Transport.meas (h : Transport F R T) (t : ℝ) : Measurable (F t) :=
  h.field.comp (measurable_const.prodMk measurable_id)

theorem Transport.sum_eq (h : Transport F R T) :
    ∀ᵐ q ∂rays, sectionMass (F T) q - sectionMass (F 0) q =
      (timeSum T (edge F (fun _ => 0)) q - timeSum T (edge F duration) q) +
      timeSum T (projected R) q := by
  refine ae_ray ?_ (measurableSet_eq_fun
    ((section_meas (h.meas T)).sub (section_meas (h.meas 0)))
    (((timeSum_meas T (edge_meas h.field measurable_const)).sub
      (timeSum_meas T (edge_meas h.field (by unfold duration; fun_prop)))).add
        (timeSum_meas T (time_section_meas h.source))))
  have hgood := on_rays ((along_int (h.meas 0) h.initial).and
    ((along_int (h.meas T) h.final).and
    ((edges_int h.nonneg h.emits).and
    ((edges_int h.nonneg h.hits).and (source_int h.source h.forcing)))))
  filter_upwards [hgood,h.path] with a ha hd ha'
  filter_upwards [ha ha',hd ha'] with y hy hy'
  filter_upwards [hy,hy'] with z hz hz'
  obtain ⟨h₀,hT,h₁,h₂,hR⟩ := hz
  exact ray_formula (F := fun t u => along (F t) (a,y,z) u)
    (R := fun t u => along (R t) (a,y,z) u)
    h.nonneg (mul_pos two_pos ha') h₀ hT h₁ h₂ hR hz'

/-- Integrated transport with the boundary contribution in flux measure.
Positive wall velocity leaves the wall. Negative velocity hits it. -/
theorem Transport.green (h : Transport F R T) :
    (∫ z, F T z ∂space) - (∫ z, F 0 z ∂space) =
      ((∫ t, ∫ q, edge F (fun _ => 0) (t,q) ∂rays ∂times T) -
       (∫ t, ∫ q, edge F duration (t,q) ∂rays ∂times T)) +
        ∫ t, ∫ z, R t z ∂space ∂times T := by
  have hR : Integrable (projected R) ((times T).prod rays) :=
    time_section_int h.source h.forcing
  have hsum := integral_congr_ae h.sum_eq
  have h₁ := timeSum_int h.emits
  have h₂ := timeSum_int h.hits
  rw [integral_sub (section_int (h.meas T) h.final) (section_int (h.meas 0) h.initial),
    section_integral (h.meas T) h.final, section_integral (h.meas 0) h.initial,
    integral_add (show Integrable (fun a => timeSum T (edge F (fun _ => 0)) a -
      timeSum T (edge F duration) a) rays from h₁.sub h₂) (timeSum_int hR), integral_sub h₁ h₂,
    timeSum_integral h.emits,timeSum_integral h.hits,timeSum_integral hR] at hsum
  rw [hsum]
  congr 1
  apply integral_congr_ae
  filter_upwards [h.forcing.prod_right_ae] with t ht
  exact section_integral (F := R t) (h.source.comp (measurable_const.prodMk measurable_id)) ht

end
end Column.Stability
