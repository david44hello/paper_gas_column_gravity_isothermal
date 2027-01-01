-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Integrable
public import Column.BandPower

@[expose] public section
namespace Column
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {g θ α p S m k t : ℝ} {W : ℝ → ℝ}

theorem moment_eq (hf : BoundedSolution f g θ α p S) (hW : Measurable W)
    (hw : ∀ E : ℝ, 0 ≤ E → 0 ≤ W E) (m t : ℝ) :
    moment f g θ m t W =
      ∫⁻ a in Ioi (0:ℝ), ∫⁻ y : ℝ, ∫⁻ z : ℝ, ∫⁻ u in Ioo 0 (2*a),
        ENNReal.ofReal (a/g * |W (shell a y z) *
          (onShell f g t a y z u - barometric m g θ (shell a y z))|) := by
  let F (q : ℝ × V) := ENNReal.ofReal (W (energy g q.1 q.2) *
    |f t q.1 q.2 - barometric m g θ (energy g q.1 q.2)|)
  have hF : Measurable F := by
    have h := slice_meas hf t
    unfold F barometric energy
    fun_prop
  refine (flight_integral hf.gravity hF).symm.trans ?_
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  have ha' : 0 < a := ha
  refine lintegral_congr fun y => lintegral_congr fun z => lintegral_congr fun u => ?_
  have h₁ := hw (shell a y z) (by unfold shell; positivity)
  simp only [lift,F,energy_flight hf.gravity, onShell, abs_mul,abs_of_nonneg h₁,
    ENNReal.ofReal_mul (div_pos ha' hf.gravity).le]

/-- The case W(E)=E and the whole family of powers of the energy bracket
follow from the same estimate on the band. -/
theorem moment_rate (hf : BoundedSolution f g θ α p S) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) (h₀ : InitialFloor f g (fun E => c*(1+2*E)^(-p/2)))
    (hk : k < p-5) (hW : Measurable W)
    (hw : ∀ E : ℝ, 0 ≤ E → 0 ≤ W E ∧ W E ≤ momentWeight k E)
    (hl : ∀ R : ℝ, 1 ≤ R → ∀ E : ℝ, 2*R^2 ≤ E → R^k ≤ W E) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-5-k)) ≤ (moment f g θ m t W).toReal := by
  have hg := hf.gravity
  obtain ⟨D,hD,h⟩ := power_band hf hm hc (show 0 < p by linarith [hf.power])
  obtain ⟨R₀,h₀'⟩ := eventually_atTop.1 h
  let L := max (g+1) R₀
  have hL : g+1 ≤ L := le_max_left _ _
  have hL' : 0 < L := by linarith
  refine ⟨D/g*L^(-(p-5-k)), by positivity, ?_⟩
  intro t ht
  have ht' : 0 < t := by linarith
  let R := L*t
  have hLR : L ≤ R := le_mul_of_one_le_right hL'.le ht
  have hband := h₀' R ((le_max_right _ _).trans hLR)
  have hR : 1 ≤ R := by linarith
  have hR' : 0 < R := by linarith
  have htr : g*t ≤ R := mul_le_mul_of_nonneg_right (by linarith : g ≤ L) ht'.le
  have hpoint := hband t ht'.le htr R le_rfl h₀.band
  have hfin := moment_finite hf hm ht'.le hk (fun E hE => (hw E hE).2)
  rw [mul_assoc, ← Real.mul_rpow hL'.le ht'.le]
  apply le_trans _ (ENNReal.toReal_mono hfin.ne
    (a := ENNReal.ofReal (R^k * (D*R^(-p)) * R^3 * R^2/g)) ?_)
  · rw [ENNReal.toReal_ofReal (by positivity)]
    have hx : R^k * (D*R^(-p)) * R^3 * R^2/g = D/g * R^(-(p-5-k)) := by
      rw [show -(p-5-k) = k + -p + 5 by ring,Real.rpow_add hR',
        Real.rpow_add hR',show R^(5:ℝ) = R^(5:ℕ) by norm_cast]
      ring
    exact hx.symm.le
  · rw [moment_eq hf hW (fun E hE => (hw E hE).1)]
    apply integrate_band (F := fun a y z u => W (shell a y z) *
       (onShell f g t a y z u - barometric m g θ (shell a y z))) hg hR hR' (by positivity)
    filter_upwards [hpoint] with a ha
    filter_upwards [ha] with y hy
    filter_upwards [hy] with z hz
    filter_upwards [hz] with u hu hb hu'
    have he := (band_bounds hR le_rfl hb).2.2.1
    exact mul_le_mul (hl _ hR _ he) (hu hb hu') (by positivity)
      (hw _ (by nlinarith)).1

/-- Theorem 6.1(ii), moment lower bounds. -/
theorem moments (hf : Solution f g θ α p) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v)^(-p/2) ≤ f 0 x v)
    (hk : 0 ≤ k) (hk' : k < p-5) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-5-k)) ≤ (moment f g θ m t (momentWeight k)).toReal := by
  obtain ⟨S,hS⟩ := hf.bounded
  have hi : InitialFloor f g (fun E => c*(1+2*E)^(-p/2)) :=
    physical_floor hS (by fun_prop) h₀
  apply moment_rate hS hm hc hi hk' (by unfold momentWeight; fun_prop)
    (fun E hE => ⟨by unfold momentWeight; positivity,le_rfl⟩)
  intro R hR E hE
  have hr : 0 ≤ R := by linarith
  have h := Real.rpow_le_rpow (sq_nonneg R) (by nlinarith : R^2 ≤ 1+2*E)
    (by positivity : 0 ≤ k/2)
  rw [← Real.rpow_natCast_mul hr, show (↑(2:ℕ):ℝ)*(k/2) = k by push_cast; ring] at h
  exact h

/-- Theorem 1.3, lower bound with the physical energy. -/
theorem energy_lower (hf : Solution f g θ α p) (hm : 0 < m) (hp : 7 < p)
    {c : ℝ} (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+‖v‖^2+x)^(-p/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-7)) ≤ (moment f g θ m t id).toReal := by
  obtain ⟨S,hS⟩ := hf.bounded
  obtain ⟨d,hd,h⟩ := change_weight hS hp hc h₀
  have hi : InitialFloor f g (fun E => d*(1+2*E)^(-p/2)) :=
    physical_floor hS (by fun_prop) h
  rw [show p-7 = p-5-2 by ring]
  apply moment_rate hS hm hd hi (by linarith : (2:ℝ) < p-5) measurable_id
  · intro E he
    norm_num [momentWeight]
    constructor <;> linarith
  · intro R hR E he
    simp only [id_eq,Real.rpow_two]
    nlinarith

end
end Column
