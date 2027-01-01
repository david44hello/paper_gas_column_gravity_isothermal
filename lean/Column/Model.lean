-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Transport

@[expose] public section
namespace Column.Falling
open MeasureTheory Real Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

/-- Every isotropic Gaussian has a quadratic logarithm. The zero density
uses the zero cell. Both choices allow changes on a null set of velocities. -/
theorem cell_of_local {k : V → ℝ} (h : localLaw k) :
    ∃ M : Cell, ∀ᵐ v : V, k v = value M v := by
  rcases h with h|⟨A,θ,u,hA,hθ,h⟩
  · exact ⟨⟨0,0,0,0,0⟩, by simpa [value] using h⟩
  let M : Cell := ⟨log A - ‖u‖^2/(2*θ), u 0/θ, 1/(2*θ), u 1/θ, u 2/θ⟩
  have hc : 0 < M.c := by dsimp [M]; positivity
  refine ⟨M,?_⟩
  filter_upwards [h] with v hv
  rw [hv,value,ite_eq_left hc,← Real.exp_log hA,← exp_add,exp_eq_exp]
  simp only [polynomial,M,realV_sq,PiLp.sub_apply]
  field_simp
  ring

/-- Recover a quadratic of the required form from five values. -/
def recover (L : V → ℝ) : Cell :=
  let a := L 0
  let p := L !₂[1,0,0]
  let n := L !₂[-1,0,0]
  let c := a - (p+n)/2
  ⟨a,(p-n)/2,c,L !₂[0,1,0]-a+c,L !₂[0,0,1]-a+c⟩

theorem recover_value (M : Cell) :
    value (recover (fun v => log (value M v))) = value M := by
  by_cases h : 0 < M.c
  · have hL : (fun v => log (value M v)) = polynomial M := by
      ext v
      rw [value,ite_eq_left h,log_exp]
    rw [hL]
    suffices recover (polynomial M) = M by rw [this]
    have hpoly (a b c : ℝ) :
        polynomial M !₂[a,b,c] =
          M.a + M.b*a + M.d*b + M.e*c - M.c*(a^2+b^2+c^2) := by
      rw [polynomial,realV_sq]
      rfl
    have hzero : polynomial M 0 = M.a := by simp [polynomial]
    cases M
    simp only [recover,hpoly,hzero,Cell.mk.injEq]
    repeat' first | constructor | ring
  · funext v
    simp [recover,value,h]

theorem recover_meas {L : V → ℝ × ℝ → ℝ} (hL : ∀ v, Measurable (L v)) :
    frameMeas (fun t z => recover (fun v => L v (t,z))) := by
  let q (p : Event) := (p.1,p.2.1)
  have h (v : V) : Measurable (fun p : Event => L v (q p)) :=
    (hL v).comp (measurable_fst.prodMk measurable_snd.fst)
  change Measurable (fun p : Event => value (recover (fun v => L v (q p))) p.2.2)
  unfold value recover polynomial
  dsimp only
  refine Measurable.ite (measurableSet_lt measurable_const ?_) ?_ measurable_const
  · exact (h _).sub (((h _).add (h _)).div_const _)
  · have hq : Measurable q := measurable_fst.prodMk measurable_snd.fst
    fun_prop

def agrees (f : Gas) (F : ℝ → ℝ → Cell) :=
  ∀ᵐ t ∂clock, ∀ᵐ z ∂inAir t, ∀ᵐ v : V, f t z v = value (F t z) v

def cellGas (F : ℝ → ℝ → Cell) : Gas := fun t z => value (F t z)

theorem agrees_mass {f : Gas} {F : ℝ → ℝ → Cell} (h : agrees f F) :
    ∀ᵐ t ∂clock, frameMass t (F t) = massAt f t := by
  filter_upwards [h] with t ht
  apply lintegral_congr_ae
  filter_upwards [ht] with z hz
  apply lintegral_congr_ae
  filter_upwards [hz] with v hv
  rw [hv]

theorem agrees_sample {f : Gas} {F : ℝ → ℝ → Cell}
    (hm : AEMeasurable (sample f) volume) (hF : frameMeas F)
    (h : agrees f F) :
    sample f =ᵐ[volume] sample (cellGas F) := by
  let B := hm.mk (sample f)
  have hs : MeasurableSet region :=
    (measurable_fst measurableSet_Ioo).inter
      (measurableSet_lt (by fun_prop) measurable_snd.fst)
  have hc : Measurable (sample (cellGas F)) :=
    Measurable.ite hs hF measurable_const
  have he : MeasurableSet {p : Event | B p = sample (cellGas F) p} :=
    measurableSet_eq_fun hm.measurable_mk hc
  have h₁ : ∀ᵐ t : ℝ, ∀ᵐ q : Label, sample f (t,q) = B (t,q) :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) hm.ae_eq_mk
  refine hm.ae_eq_mk.trans ?_
  refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
    (p := fun p : Event => B p = sample (cellGas F) p) he).mpr ?_
  rw [agrees,clock,ae_restrict_iff' measurableSet_Ioo] at h
  filter_upwards [h,h₁] with t ht ht'
  have h₂ : ∀ᵐ z : ℝ, ∀ᵐ v : V, sample f (t,z,v) = B (t,z,v) :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) ht'
  refine (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := volume)
    (p := fun q : Label => B (t,q) = sample (cellGas F) (t,q))
    (he.preimage (measurable_const.prodMk measurable_id :
       Measurable (fun q : Label => (t,q))))).mpr ?_
  by_cases hi : t ∈ Ioo (0:ℝ) 1
  · have hx := ht hi
    rw [inAir,domain,ae_restrict_iff' measurableSet_Ioi] at hx
    filter_upwards [h₂,hx] with z hz hz'
    by_cases ha : t^2/2 < z
    · filter_upwards [hz,hz' ha] with v hv hv'
      rw [← hv]
      simp [sample,cellGas,hi,ha,hv']
    filter_upwards [hz] with v hv
    rw [← hv]
    simp [sample,ha]
  filter_upwards [h₂] with z hz
  filter_upwards [hz] with v hv
  rw [← hv]
  simp [sample,hi]

end
end Column.Falling
