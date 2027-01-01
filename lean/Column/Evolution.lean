-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Test

@[expose] public section
namespace Column.Stability
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

def net (f : Gas) (t : ℝ) (z : Point) := Q (f t z.1) z.2

def collisionDiff (f g : Gas) (t : ℝ) (z : Point) :=
  uqSign (val f t z - val g t z) * (net f t z - net g t z)

def forcing (f g : Gas) (E L r t : ℝ) (z : Point) :=
  damping L r t z.1 * (psi E z.2 * collisionDiff f g t z + slope E L r z.2 * diff f g t z)

variable {f g : Gas} {T α p P l b : ℝ}

theorem net_meas (hf : OnInterval T α p P f) :
    Measurable (Function.uncurry (net f)) :=
  production_meas (k := fun q : ℝ × Point => f q.1 q.2.1)
    (hf.measurable.comp ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd))
    measurable_snd.snd

theorem forcing_meas (hf : OnInterval T α p P f) (hg : OnInterval T α p P g) (E L r : ℝ) :
    Measurable (Function.uncurry (forcing f g E L r)) := by
  have he : Measurable (fun z : ℝ × Point => val f z.1 z.2 - val g z.1 z.2) :=
    hf.meas.sub hg.meas
  have hq : Measurable (Function.uncurry (collisionDiff f g)) :=
    (uqSign_meas.comp he).mul ((net_meas hf).sub (net_meas hg))
  unfold Function.uncurry forcing damping diff
  exact (by fun_prop : Measurable (fun z : ℝ × Point => exp (-L*z.1-z.2.1/r))).mul
    ((((psi_meas E).comp measurable_snd.snd).mul hq).add
      (((slope_meas E L r).comp measurable_snd.snd).mul (continuous_abs.measurable.comp he)))

/-- The choice of sign at a zero is harmless. At points of differentiability
of both h and |h| the derivative of |h|−h vanishes when h is zero. -/
theorem abs_derivative {h : ℝ → ℝ} {x y : ℝ} (hd : HasDerivAt h y x)
    (ha : DifferentiableAt ℝ (fun t => |h t|) x) :
    deriv (fun t => |h t|) x = uqSign (h x)*y := by
  rcases lt_trichotomy (h x) 0 with hn|hz|hp
  · have h' : HasDerivAt (fun t => |h t|) (-y) x := by
      apply hd.neg.congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.eventually (Iio_mem_nhds hn)] with t ht
      exact abs_of_neg ht
    rw [h'.deriv,uqSign,ite_eq_left hn,neg_one_mul]
  · have hmin : IsLocalMin (fun t => |h t| - h t) x := by
      refine Eventually.of_forall fun t => ?_
      simp only [hz, abs_zero,sub_zero]
      exact sub_nonneg.mpr (le_abs_self _)
    have h' : deriv (fun t => |h t| - h t) x = deriv (fun t => |h t|) x - y :=
      (ha.hasDerivAt.sub hd).deriv
    rw [hmin.deriv_eq_zero] at h'
    simp only [uqSign,hz,lt_self_iff_false,ite_false,one_mul]
    linarith
  · have h' : HasDerivAt (fun t => |h t|) y x := by
      apply hd.congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds hp)] with t ht
      exact abs_of_pos ht
    rw [h'.deriv,uqSign,ite_eq_right (not_lt.mpr hp.le),one_mul]

theorem test_increment {A h J : ℝ → ℝ}
    (hA : AbsolutelyContinuousOnInterval A l b)
    (hh : AbsolutelyContinuousOnInterval h l b)
    (hd : ∀ᵐ u : ℝ, u ∈ uIcc l b → HasDerivAt h (J u) u) :
    A b* |h b| - A l* |h l| =
      ∫ u in l..b, deriv A u * |h u| + A u * (uqSign (h u)*J u) := by
  have hab : LipschitzWith 1 (fun y : ℝ => |y|) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq,Real.norm_eq_abs] using abs_norm_sub_norm_le x y
  have h₁ : AbsolutelyContinuousOnInterval (fun u => |h u|) l b :=
    hab.comp_absolutelyContinuousOnInterval hh
  rw [← hA.integral_deriv_mul_eq_sub h₁]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd,h₁.ae_differentiableAt] with u hu hdu hui
  rw [abs_derivative (hu (uIoc_subset_uIcc hui)) (hdu (uIoc_subset_uIcc hui))]

theorem evolution (hf : OnInterval T α p P f) (hg : OnInterval T α p P g) (E L r : ℝ) :
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    ∀ l b : ℝ, 0 ≤ l → l ≤ b → b ≤ 2*a → 0 ≤ d+l → d+b ≤ T →
      along (field f g E L r (d+b)) (a,y,z) b -
      along (field f g E L r (d+l)) (a,y,z) l =
        ∫ u in l..b, along (forcing f g E L r (d+u)) (a,y,z) u := by
  filter_upwards [hf.flights,hg.flights] with a ha ha' hap
  filter_upwards [ha hap,ha' hap] with y hy hy'
  filter_upwards [hy,hy'] with z hz hz'
  filter_upwards [hz,hz'] with d hd hd' l b hl h h₂ h₃ h₄
  obtain ⟨hf₁,hf₂⟩ := hd.2 l b hl h h₂ h₃ h₄
  obtain ⟨hg₁,hg₂⟩ := hd'.2 l b hl h h₂ h₃ h₄
  let q : Ray := (a,y,z)
  let J (u : ℝ) := net f (d+u) (point q u) - net g (d+u) (point q u)
  let D (u : ℝ) := traceVal f 1 a y z d u - traceVal g 1 a y z d u
  have hD : ∀ᵐ u : ℝ, u ∈ uIcc l b → HasDerivAt D (J u) u := by
    filter_upwards [hf₂,hg₂] with u hu hv hui
    apply ((hu hui).sub (hv hui)).congr_deriv
    simp only [J,net,point,q,Q_eq,loss,slice,traceVal,div_one]
  have hI := test_increment (test_ac E L r d q l b)
    (show AbsolutelyContinuousOnInterval D l b from hf₁.sub hg₁) hD
  rw [along,along,← mul_sub]
  change a * (multiplier E L r (d+b) (point q b) * diff f g (d+b) (point q b) -
    multiplier E L r (d+l) (point q l) * diff f g (d+l) (point q l)) = _
  have he (u : ℝ) : diff f g (d+u) (point q u) = |D u| := by
    simp only [q,diff,point,D,val,traceVal,slice,div_one]
  rw [he,he,hI,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [(test_deriv E L r d q u).deriv]
  change _ = a * forcing f g E L r (d+u) (point q u)
  rw [forcing,he]
  have hC : collisionDiff f g (d+u) (point q u) = uqSign (D u) * J u := by
    simp only [collisionDiff,J,D,traceVal,slice,val,div_one,point,q]
  rw [hC,multiplier]
  ring

end
end Column.Stability
