-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Versions
public import Column.Slow
public import Column.Supremum
public import Column.Moments
public import Column.Mass

@[expose] public section
namespace Column.Versions
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

open Stability

variable {f F : Gas} {g θ α p m q k t : ℝ}

theorem equilibrium_global (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m)
    (hα : α ∈ Ioc (0:ℝ) 1) (hp : 6 < p) :
    Global (equilibrium m g θ) g θ α p ∧
    (∀ t, totalMass (equilibrium m g θ) t = ENNReal.ofReal m) ∧
    (∀ t, density (equilibrium m g θ) t = fun s =>
       ENNReal.ofReal (m*g/θ * exp (-(g/θ)*s))) := by
  obtain ⟨hs,hM,hD⟩ := equilibrium_example hg hθ hm hα hp
  refine ⟨⟨⟨hs.measurable.aemeasurable,?_,?_⟩,hg,hθ,hα,hp,hs.uniform⟩,hM,hD⟩
  · exact Eventually.of_forall fun _ => hs.nonneg _ _ _
  refine Eventually.of_forall fun b _ =>
    ⟨fun _ => equilibrium_wall hg hθ hm α _ _ _ _,?_⟩
  intro l r hl hlr hr hdl _
  exact equilibrium_flight hg m θ _ _ _ _ l r hl hlr hr hdl

theorem comparison_eq (he : val F t =ᵐ[space] val f t) :
    comparison F g θ m t = comparison f g θ m t := by
  unfold comparison physicalDistance
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (pointwise_ae he)]
    with x hx hx'
  apply lintegral_congr_ae
  filter_upwards [hx' hx] with v hv
  rw [hv]

theorem moment_eq {W : ℝ → ℝ} (he : val F t =ᵐ[space] val f t) :
    moment F g θ m t W = moment f g θ m t W := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (pointwise_ae he)]
    with x hx hx'
  apply lintegral_congr_ae
  filter_upwards [hx' hx] with v hv
  rw [hv]

theorem sup_eq (he : val F t =ᵐ[space] val f t) :
    supError F g θ m t q = supError f g θ m t q := by
  apply essSup_congr_ae
  filter_upwards [he] with z hz
  unfold weightedError
  unfold val at hz
  rw [hz]

/-- Transfer an initial tail hypothesis unchanged to the Borel solution. -/
theorem initial {A : ℝ → V → ℝ → Prop} (he : val F 0 =ᵐ[space] val f 0)
    (h : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, A x v (f 0 x v)) :
    ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, A x v (F 0 x v) := by
  filter_upwards [pointwise_ae he,h] with x hx h' hpos
  filter_upwards [hx hpos,h' hpos] with v hv hv'
  rwa [hv]

theorem slow_hot (hf : Global f g θ α p) (hm : 0 < m)
    (ha : α < 1) {c θ₀ : ℝ} (hc : 0 < c) (hhot : θ < θ₀)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * exp (-energy g x v / θ₀) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t ^ ((2:ℝ)/3)) ≤ comparison f g θ m t := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => c * exp (-energy g x v / θ₀) ≤ z)
    (he 0 le_rfl) h₀
  obtain ⟨C,hC,h⟩ := Column.slow_hot hG hm ha hc hhot hi'
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hh
  rwa [← comparison_eq (he t ht)]

theorem slow_power (hf : Global f g θ α p) (hm : 0 < m)
    {q c : ℝ} (hq : 7 < q) (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+‖v‖^2+x)^(-q/2) ≤ f 0 x v) :
    p ≤ q ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(5-q) ≤ comparison f g θ m t := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => c * (1+‖v‖^2+x)^(-q/2) ≤ z)
    (he 0 le_rfl) h₀
  obtain ⟨hpq,C,hC,h⟩ := Column.slow_power hG hm hq hc hi'
  refine ⟨hpq,C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hh
  rwa [← comparison_eq (he t ht)]

theorem unit_hot (hf : Global f 1 1 α p) (hm : 0 < m)
    (ha : α < 1) {c β : ℝ} (hc : 0 < c) (hb : 0 < β) (hhot : β < 1)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * exp (-β * energy 1 x v) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t ^ ((2:ℝ)/3)) ≤ comparison f 1 1 m t := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => c * exp (-β * energy 1 x v) ≤ z)
    (he 0 le_rfl) h₀
  obtain ⟨C,hC,h⟩ := Column.unit_hot hG hm ha hc hb hhot hi'
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hh
  rwa [← comparison_eq (he t ht)]

theorem unit_power (hf : Global f 1 1 α p) (hm : 0 < m)
    {q c : ℝ} (hq : 7 < q) (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy 1 x v)^(-q/2) ≤ f 0 x v) :
    p ≤ q ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      C*t^(5-q) ≤ comparison f 1 1 m t := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => c * (1+2*energy 1 x v)^(-q/2) ≤ z)
    (he 0 le_rfl) h₀
  obtain ⟨hpq,C,hC,h⟩ := Column.unit_power hG hm hq hc hi'
  refine ⟨hpq,C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hh
  rwa [← comparison_eq (he t ht)]

theorem cylinder (hf : Global f g θ α p) (hm : 0 < m)
    (ha : α < 1) {c b k : ℝ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hk' : k < 2)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1 ^ 2 + v 2 ^ 2 ≤ 1 →
      c * exp (-(b*(1+2*energy g x v)^(k/2))) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t^(k/(1+k))) ≤ comparison f g θ m t := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => v 1 ^ 2 + v 2 ^ 2 ≤ 1 →
      c * exp (-(b*(1+2*energy g x v)^(k/2))) ≤ z)
    (he 0 le_rfl) h₀
  obtain ⟨C,hC,h⟩ := Column.cylinder hG hm ha hc hb hk hk' hi'
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hh
  rwa [← comparison_eq (he t ht)]

theorem stretched (hf : Global f g θ α p) (hm : 0 < m)
    (ha : α < 1) {c b k : ℝ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hk' : k < 2)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * exp (-b*(energy g x v)^(k/2)) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      exp (-C * t^(k/(1+k))) ≤ comparison f g θ m t := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => c * exp (-b*(energy g x v)^(k/2)) ≤ z)
    (he 0 le_rfl) h₀
  obtain ⟨C,hC,h⟩ := Column.stretched hG hm ha hc hb hk hk' hi'
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hh
  rwa [← comparison_eq (he t ht)]

theorem peak (hf : Global f g θ α p) (hm : 0 < m)
    {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c)
    (hi : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2 + v 2^2 ≤ θ →
      c * (1+2*energy g x v)^(-p/2) ≤ f 0 x v) :
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in atTop,
      ENNReal.ofReal (D*t^(-(p-q))) ≤ supError f g θ m t q) ∧
    (∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal D ≤ supError f g θ m t p) := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => v 1^2 + v 2^2 ≤ θ →
      c * (1+2*energy g x v)^(-p/2) ≤ z)
    (he 0 le_rfl) hi
  obtain ⟨⟨D,hD,h⟩,⟨E,hE,h'⟩⟩ := Column.peak hG hm hq hc hi'
  refine ⟨⟨D,hD,?_⟩,⟨E,hE,?_⟩⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hh
    rwa [← sup_eq (he t ht)]
  intro t ht
  rw [← sup_eq (he t ht)]
  exact h' t ht

theorem peak_physical (hf : Global f g θ α p) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) (hq : 6 < q) (hqp : q < p)
    (hi : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V, v 1^2+v 2^2 ≤ θ →
      c*(1+‖v‖^2+x)^(-p/2) ≤ f 0 x v) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in atTop,
      D*t^(-(p-q)) ≤ (supError f g θ m t q).toReal := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => v 1^2+v 2^2 ≤ θ →
      c*(1+‖v‖^2+x)^(-p/2) ≤ z)
    (he 0 le_rfl) hi
  obtain ⟨C,hC,h⟩ := Column.peak_physical hG hm hc hq hqp hi'
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),h] with t ht hh
  rwa [← sup_eq (he t ht)]

theorem moments (hf : Global f g θ α p) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v)^(-p/2) ≤ f 0 x v)
    (hk : 0 ≤ k) (hk' : k < p-5) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-5-k)) ≤ (moment f g θ m t (momentWeight k)).toReal := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => c * (1+2*energy g x v)^(-p/2) ≤ z)
    (he 0 le_rfl) h₀
  obtain ⟨C,hC,h⟩ := Column.moments hG hm hc hi' hk hk'
  refine ⟨C,hC,fun t ht => ?_⟩
  rw [← moment_eq (he t (zero_le_one.trans ht))]
  exact h t ht

theorem energy_lower (hf : Global f g θ α p) (hm : 0 < m) (hp : 7 < p)
    {c : ℝ} (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+‖v‖^2+x)^(-p/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-7)) ≤ (moment f g θ m t id).toReal := by
  obtain ⟨G,hG,he⟩ := hf.borel
  have hi' := initial (A := fun x v z => c * (1+‖v‖^2+x)^(-p/2) ≤ z)
    (he 0 le_rfl) h₀
  obtain ⟨C,hC,h⟩ := Column.energy_lower hG hm hp hc hi'
  refine ⟨C,hC,fun t ht => ?_⟩
  rw [← moment_eq (he t (zero_le_one.trans ht))]
  exact h t ht

/-- The light-column lower bound of Theorem 1.7(i). This direction holds
at every positive mass. Here the initial weight includes the physical
temperature. -/
theorem light_lower (hf : Global f g θ α p) (hm : 0 < m) {c : ℝ} (hc : 0 < c)
    (h₀ : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c * (1+2*energy g x v/θ)^(-p/2) ≤ f 0 x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C*t^(-(p-5)) ≤ comparison f g θ m t := by
  let B := max 1 (1/θ)
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hp := hf.power
  have hg := hf.gravity
  have hd : 0 < c*B^(-p/2) := by positivity
  have hi : ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      c*B^(-p/2)*(1+2*energy g x v)^(-p/2) ≤ f 0 x v := by
    filter_upwards [h₀] with x hx hpos
    filter_upwards [hx hpos] with v hv
    have he : 0 ≤ energy g x v := by unfold energy; positivity
    have ht := hf.temp
    have hb : 1 + 2*energy g x v/θ ≤ B*(1+2*energy g x v) := by
      rw [div_eq_mul_one_div, mul_add, mul_one, mul_comm B]
      exact add_le_add hB (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    rw [mul_assoc, ← Real.mul_rpow hB'.le (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hb (by linarith : -p/2 ≤ 0)) hc.le).trans hv
  obtain ⟨C,hC,h⟩ := moments hf hm hd hi le_rfl (by linarith : (0:ℝ) < p-5)
  refine ⟨C,hC,fun t ht => ?_⟩
  simpa [moment,momentWeight,comparison,physicalDistance] using h t ht

end
end Column.Versions
