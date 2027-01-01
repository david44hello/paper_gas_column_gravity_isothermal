-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PhysicalLimit
public import Column.Versions
public import Column.Equation
public import Column.Mass
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Column.Temperature
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
open Stability Versions
noncomputable section

def maxwell (g θ m x : ℝ) : V → ℝ := equilibrium m g θ 0 x

/-- Differentiate the Gaussian integral through its supporting line at zero. -/
theorem mean_from_tilt {u r : V → ℝ} {m θ : ℝ} (ht : 0 < θ)
    (hu : Integrable u) (hm : (∫ z, u z) = m)
    (hpos : ∀ᵐ z, 0 ≤ u z ∧ 0 ≤ r z)
    (hr : Measurable r)
    (htilt : ∀ s : ℝ, s < 1 →
      Integrable (fun z => exp (s*r z/θ)*u z) ∧
      (∫ z, exp (s*r z/θ)*u z) = m*(1-s)^(-(3:ℝ)/2)) :
    Integrable (fun z => r z*u z) ∧
    (∫ z, r z*u z) = m*(3/2*θ) := by
  have hru : Integrable (fun z => r z*u z) := by
    refine ((htilt (1/2) (by norm_num)).1.const_mul (2*θ)).mono'
      (hr.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    filter_upwards [hpos] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg hz.2 hz.1),← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hz.1
    have he : 1/2 * r z/θ ≤ exp (1/2*r z/θ) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have he' := (div_le_iff₀ ht).mp he
    linarith
  refine ⟨hru,?_⟩
  let K := ∫ z, r z*u z
  let A := fun s : ℝ => m*(1-s)^(-(3:ℝ)/2) - (m+s/θ*K)
  have hmin : IsLocalMin A 0 := by
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1)] with s hs
    have hineq : (∫ z, u z + s/θ*(r z*u z)) ≤
        (∫ z, exp (s*r z/θ)*u z) := by
      refine integral_mono_ae (hu.add (hru.const_mul _)) (htilt s hs).1 ?_
      filter_upwards [hpos] with z hz
      have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s*r z/θ)) hz.1
      rw [show (s*r z/θ+1)*u z = u z + s/θ*(r z*u z) by ring] at hl
      exact hl
    rw [integral_add hu (hru.const_mul _),integral_const_mul,hm,(htilt s hs).2] at hineq
    simpa [A,K] using sub_nonneg.mpr hineq
  have h₁ := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ))).rpow_const
    (p := -(3:ℝ)/2) (by norm_num)
  have h₂ := (((hasDerivAt_id' (0:ℝ)).div_const θ).mul_const K).const_add m
  have hz := hmin.hasDerivAt_eq_zero ((h₁.const_mul m).sub h₂)
  simp [Pi.sub_apply] at hz
  change K = _
  field_simp at hz
  linarith


variable {g θ m S p x : ℝ}

theorem gaussian_real {A : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    let G := fun v : V => A * exp (-‖v‖^2/(2*θ))
    Integrable G ∧ (∫ v, G v) = A * (2*π*θ)^((3:ℝ)/2) := by
  intro G
  have hn : ∀ᵐ v : V, 0 ≤ G v := Eventually.of_forall fun v => by unfold G; positivity
  have hi : Integrable G := by
    refine ⟨(show Measurable G by unfold G; fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
    exact lt_of_eq_of_lt (velocity_gaussian hθ hA) ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  rw [show (∫⁻ v, ENNReal.ofReal (G v)) = _ from velocity_gaussian hθ hA] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn) (by positivity)).mp he

theorem gaussian_second {A : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    let G := fun v : V => A * exp (-‖v‖^2/(2*θ))
    (∫ v : V, ‖v‖^2 * G v) = (A * (2*π*θ)^((3:ℝ)/2)) * (3*θ) := by
  intro G
  obtain ⟨hi,he⟩ := gaussian_real hθ hA
  let r := fun v : V => ‖v‖^2/2
  have hn : ∀ᵐ v : V, 0 ≤ G v ∧ 0 ≤ r v :=
    Eventually.of_forall fun v => by unfold G r; constructor <;> positivity
  have hm := mean_from_tilt hθ hi he hn (by unfold r; fun_prop)
  have ht (s : ℝ) (hs : s < 1) :
      Integrable (fun v => exp (s*r v/θ)*G v) ∧
      (∫ v, exp (s*r v/θ)*G v) = A * (2*π*θ)^((3:ℝ)/2)*(1-s)^(-(3:ℝ)/2) := by
    have hp := sub_pos.mpr hs
    have hv := gaussian_real (div_pos hθ hp) hA
    have eq : (fun v => exp (s*r v/θ)*G v) =
        fun v : V => A*exp (-‖v‖^2/(2*(θ/(1-s)))) := by
      funext v
      dsimp [r,G]
      rw [mul_left_comm,← exp_add]
      congr 2
      field_simp
      ring
    rw [eq]
    refine ⟨hv.1,hv.2.trans ?_⟩
    rw [← mul_div_assoc,Real.div_rpow (by positivity) hp.le,
      show -(3:ℝ)/2 = -(3/2:ℝ) by ring,Real.rpow_neg hp.le]
    ring
  have hk := (hm ht).2
  calc
    _ = ∫ v, 2*(r v*G v) := by congr 1; ext v; unfold r; ring
    _ = _ := by rw [integral_const_mul,hk]; ring

theorem moments (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m) (x : ℝ) :
    rho (maxwell g θ m x) = law g θ m x ∧
    (∫ v : V, maxwell g θ m x v • v) = 0 ∧
    (∫ v : V, ‖v‖^2 * maxwell g θ m x v) = law g θ m x * (3*θ) := by
  let A := m*g/θ*(2*π*θ)^(-(3:ℝ)/2)*exp (-(g/θ)*x)
  have hA : 0 < A := by unfold A; positivity
  have heq : maxwell g θ m x = fun v : V => A*exp (-‖v‖^2/(2*θ)) := by
    funext v
    unfold maxwell equilibrium barometric energy A
    rw [mul_assoc _ (exp _),← exp_add]
    congr 2
    ring
  have hv : A*(2*π*θ)^((3:ℝ)/2) = law g θ m x := by
    unfold A law
    rw [show -(3:ℝ)/2 = -(3/2:ℝ) by ring,Real.rpow_neg (by positivity : 0 ≤ 2*π*θ)]
    field_simp
  rw [heq,← hv]
  refine ⟨(gaussian_real hθ hA).2,?_,gaussian_second hθ hA⟩
  have hn := integral_neg_eq_self (fun v : V => (A*exp (-‖v‖^2/(2*θ))) • v) volume
  simp only [norm_neg,smul_neg,integral_neg] at hn
  have aux (z : V) (hz : -z = z) : z = 0 := by
    have he : (2:ℝ) • z = 0 := by
      rw [two_smul]
      exact (congrArg (fun v : V => v + z) hz.symm).trans (neg_add_cancel z)
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  exact aux _ hn

def cap (S p : ℝ) (v : V) : ℝ := 2*S * (1+‖v‖^2)^(-(p-2)/2)

theorem cap_int (S : ℝ) (hp : 5 < p) : Integrable (cap S p) := by
  have hd : (Module.finrank ℝ V : ℝ) < p-2 := by
    simpa [V] using (show (3:ℝ) < p-2 by linarith)
  exact (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure V)) hd).const_mul _

structure Good (F : V → ℝ) (S p : ℝ) : Prop where
  meas : AEMeasurable F volume
  bound : ∀ᵐ v : V, |F v| ≤ S*(1+‖v‖^2)^(-p/2)

variable {F : V → ℝ}
theorem Good.all (hf : Good F S p) {u : V} (hu : ‖u‖ ≤ 1) :
    ∀ᵐ v : V, ‖F v‖ ≤ cap S p v ∧ ‖F v • v‖ ≤ cap S p v ∧
      ‖‖v-u‖^2*F v‖ ≤ cap S p v := by
  filter_upwards [hf.bound] with v hv
  have hn : 0 < 1+‖v‖^2 := by positivity
  have h₂ : 2*(1+‖v‖^2)*|F v| ≤ cap S p v := by
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(1+‖v‖^2))).trans_eq ?_
    unfold cap
    rw [show -(p-2)/2 = 1 + -p/2 by ring,Real.rpow_add hn,Real.rpow_one]
    ring
  have hh : ‖v-u‖^2 ≤ 2*(1+‖v‖^2) := by
    have ha := (norm_sub_le v u).trans (add_le_add_right hu _)
    nlinarith [sq_nonneg (‖v‖ - 1),norm_nonneg (v-u)]
  rw [norm_smul,Real.norm_eq_abs,norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  refine ⟨le_trans (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg ‖v‖])) h₂,
    ?_,(mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans h₂⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖v‖-1)])
    (abs_nonneg _)).trans h₂

def regular (F : V → ℝ) :=
  0 < rho F ∧ Integrable F ∧ Integrable (fun v : V => F v • v) ∧
    Integrable (fun v : V => ‖v-drift F‖^2*F v)

/-- Passage of the hydrodynamic fields along almost everywhere convergent velocity slices. -/
theorem slice_limit {U : ℕ → V → ℝ} (hg : 0 < g) (ht : 0 < θ) (hm : 0 < m)
    (hp : 5 < p) (hb : ∀ n, Good (U n) S p)
    (hl : ∀ᵐ v : V, Tendsto (fun n => U n v) atTop (𝓝 (maxwell g θ m x v))) :
    Tendsto (fun n => rho (U n)) atTop (𝓝 (law g θ m x)) ∧
    Tendsto (fun n => drift (U n)) atTop (𝓝 0) ∧
    Tendsto (fun n => thermal (U n)) atTop (𝓝 θ) ∧
    ∀ᶠ n in atTop, regular (U n) := by
  have h0 : ‖(0:V)‖ ≤ 1 := by simp
  have hD : 0 < law g θ m x := by unfold law; positivity
  obtain ⟨he,hv,hK⟩ := moments hg ht hm x
  have hρ : Tendsto (fun n => rho (U n)) atTop (𝓝 (law g θ m x)) := by
    rw [← he]
    exact tendsto_integral_of_dominated_convergence (cap S p)
      (fun n => (hb n).meas.aestronglyMeasurable) (cap_int S hp)
      (fun n => ((hb n).all h0).mono fun _ h => h.1) hl
  have hmv (n : ℕ) : AEStronglyMeasurable (fun v : V => U n v • v) volume :=
    ((hb n).meas.smul aemeasurable_id).aestronglyMeasurable
  have hv' : Tendsto (fun n => ∫ v : V, U n v • v) atTop (𝓝 (0:V)) := by
    rw [← hv]
    refine tendsto_integral_of_dominated_convergence (cap S p) hmv (cap_int S hp)
      (fun n => ((hb n).all h0).mono fun _ h => h.2.1) ?_
    filter_upwards [hl] with v h
    exact h.smul tendsto_const_nhds
  have hu : Tendsto (fun n => drift (U n)) atTop (𝓝 0) := by
    simpa [drift] using (hρ.inv₀ hD.ne').smul hv'
  have hsmall := (tendsto_order.1 hu.norm).2 1 (by simp)
  have hmk (n : ℕ) : AEStronglyMeasurable (fun v : V => ‖v-drift (U n)‖^2*U n v) volume :=
    ((show Measurable (fun v : V => ‖v-drift (U n)‖^2) by fun_prop).aemeasurable.mul
      (hb n).meas).aestronglyMeasurable
  have hk : Tendsto (fun n => ∫ v : V, ‖v-drift (U n)‖^2*U n v) atTop
      (𝓝 (law g θ m x * (3*θ))) := by
    rw [← hK]
    refine tendsto_integral_filter_of_dominated_convergence (cap S p)
      (Eventually.of_forall hmk) ?_ (cap_int S hp) ?_
    · filter_upwards [hsmall] with n hn
      exact ((hb n).all hn.le).mono fun _ h => h.2.2
    filter_upwards [hl] with v h
    simpa using (((tendsto_const_nhds (x := v)).sub hu).norm.pow 2).mul h
  refine ⟨hρ,hu,?_,?_⟩
  · have hh := hk.div (hρ.const_mul 3) (by positivity)
    rwa [show law g θ m x * (3*θ)/(3*law g θ m x) = θ by field_simp] at hh
  filter_upwards [hsmall,(tendsto_order.1 hρ).1 _ hD] with n hn hr
  have he' := (hb n).all hn.le
  refine ⟨hr,(cap_int S hp).mono' (hb n).meas.aestronglyMeasurable ?_,
    (cap_int S hp).mono' (hmv n) ?_,(cap_int S hp).mono' (hmk n) ?_⟩
  · exact he'.mono fun _ h => h.1
  · exact he'.mono fun _ h => h.2.1
  exact he'.mono fun _ h => h.2.2

variable {f : Gas} {α X : ℝ}

theorem good_slices (hf : Global f g θ α p) :
    ∃ S : ℝ, 0 < S ∧ ∀ t : ℝ, 0 ≤ t → ∀ᵐ x : ℝ, 0 < x → Good (f t x) S p := by
  obtain ⟨F,hF,he⟩ := hf.borel
  obtain ⟨B,hB,hb⟩ := hF.envelope
  refine ⟨B,hB,fun t ht => ?_⟩
  filter_upwards [pointwise_ae (he t ht),hb t ht] with x hx h x0
  have hm : Measurable (F t x) := hF.measurable.comp ((measurable_const (a := (t,x))).prodMk measurable_id)
  refine ⟨hm.aemeasurable.congr (hx x0),?_⟩
  filter_upwards [hx x0,h x0] with v hv hv'
  rw [← hv,abs_of_nonneg (hF.nonneg _ _ _)]
  refine hv'.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  have hg := hf.gravity
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
  · linarith [mul_pos hg x0]
  linarith [hf.power]

theorem close_slices {δ : ℝ} (hδ : 0 ≤ δ) {t : ℝ}
    (he : supError f g θ m t 0 ≤ ENNReal.ofReal δ) :
    ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, |f t x v - maxwell g θ m x v| ≤ δ := by
  have h : ∀ᵐ z ∂space, ENNReal.ofReal (weightedError f g θ m t 0 z.1 z.2) ≤
      supError f g θ m t 0 := ae_le_essSup (by isBoundedDefault)
  refine (ae_restrict_iff' (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))).mp ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  filter_upwards [hx] with v hv
  simpa only [maxwell,equilibrium,weightedError,zero_div,Real.rpow_zero,one_mul] using
    (ENNReal.ofReal_le_ofReal_iff hδ).mp (hv.trans he)

def target (g θ m x ε : ℝ) (F : V → ℝ) :=
  regular F ∧ |rho F - law g θ m x| + ‖drift F‖ + |thermal F-θ| < ε

/-- Compactness in height and a common velocity majorant turn a pointwise
error bound into uniform control of the density, drift and temperature. -/
theorem uniform_slice (hg : 0 < g) (ht : 0 < θ) (hm : 0 < m) (hp : 5 < p)
    (S X : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (0:ℝ) X, ∀ F : V → ℝ, Good F S p →
      (∀ᵐ v : V, |F v - maxwell g θ m x v| ≤ δ) → target g θ m x ε F := by
  by_contra! h
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x hx F hF hf hbad using fun n : ℕ => h (δ n) (by unfold δ; positivity)
  obtain ⟨y,hy,j,hj,hx'⟩ := isCompact_Icc.tendsto_subseq hx
  have hlim : ∀ᵐ v : V, Tendsto (fun n => F (j n) v) atTop (𝓝 (maxwell g θ m y v)) := by
    filter_upwards [ae_all_iff.mpr hf] with v hv
    have hu : Continuous (fun b => maxwell g θ m b v) := by
      unfold maxwell equilibrium barometric energy
      fun_prop
    have hc := (hu.tendsto y).comp hx'
    have hd : Tendsto (fun n => F (j n) v - maxwell g θ m (x (j n)) v) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (hδ.comp hj.tendsto_atTop)
      exact hv (j n)
    simpa [Function.comp_def] using hd.add hc
  obtain ⟨hρ,hu,hT,hR⟩ := slice_limit hg ht hm hp (fun n => hF (j n)) hlim
  have hd : Continuous (law g θ m) := by unfold law; fun_prop
  have hz := (((hρ.sub ((hd.tendsto y).comp hx')).abs).add hu.norm).add
    (hT.sub (tendsto_const_nhds (x := θ))).abs
  have he := (tendsto_order.1 hz).2 ε (by simpa using hε)
  obtain ⟨n,hn,hs⟩ := (hR.and he).exists
  exact hbad (j n) ⟨hn,hs⟩

theorem fields (hf : Global f g θ α p) (hm : 0 < m)
    (hlim : Tendsto (fun t : ℝ => supError f g θ m t 0) atTop (𝓝 0))
    (X : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ᵐ x : ℝ, x ∈ Ioo 0 X → target g θ m x ε (f t x) := by
  obtain ⟨S,_,hs⟩ := good_slices hf
  obtain ⟨δ,hδ,hh⟩ := uniform_slice hf.gravity hf.temp hm
    (show 5 < p by linarith [hf.power]) S X hε
  filter_upwards [eventually_ge_atTop (0:ℝ),ENNReal.tendsto_nhds_zero.mp hlim
    _ (ENNReal.ofReal_pos.mpr hδ)] with t ht hd
  filter_upwards [hs t ht,close_slices hδ.le hd] with x hx hu h
  exact hh x ⟨h.1.le,h.2.le⟩ _ (hx h.1) (hu h.1)

/-- The isothermal conclusion after Theorem 1.1 on every bounded
height interval, given a uniformly bounded solution and the two late
estimates on every agreeing normalized Borel version. -/
theorem isothermal (hf : Global f g θ α p) (hm : 0 < m)
    (h : ∀ F : Gas, Solution F 1 1 α p →
      (∀ t : ℝ, 0 ≤ t → val F t =ᵐ[space] val (Column.Units.convertGas g (sqrt θ) f) t) →
      WallDecay.flightGrowth F m ∧ WallDecay.meanFlux F m)
    (X : ℝ) (_hX : 0 < X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ᵐ x : ℝ, x ∈ Ioo 0 X →
      law g θ m X / 2 ≤ rho (f t x) ∧ 0 < rho (f t x) ∧ Integrable (f t x) ∧
      Integrable (fun v : V => f t x v • v) ∧
      Integrable (fun v : V => ‖v-drift (f t x)‖^2*f t x v) ∧
      |rho (f t x) - law g θ m x| + ‖drift (f t x)‖ + |thermal (f t x)-θ| < ε := by
  have hs := WallDecay.physical_limit hf hm h 0 (by linarith [hf.power])
  have hg := hf.gravity
  have hθ := hf.temp
  have hX : 0 < law g θ m X / 2 := by unfold law; positivity
  filter_upwards [fields hf hm hs X (lt_min hε hX)] with t ht
  filter_upwards [ht] with x hx hxx
  obtain ⟨⟨hρ,hi,hv,hT⟩,he⟩ := hx hxx
  have hle : law g θ m X ≤ law g θ m x := by
    unfold law
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxx.2.le (by
      exact neg_nonpos.mpr (by positivity)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  refine ⟨?_,hρ,hi,hv,hT,h₁⟩
  linarith [neg_le_abs (rho (f t x)-law g θ m x), norm_nonneg (drift (f t x)),
    abs_nonneg (thermal (f t x)-θ)]

end
end Column.Temperature
