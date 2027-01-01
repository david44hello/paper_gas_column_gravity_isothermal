-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.PastSpace
public import Column.BoxMeans

@[expose] public section
namespace Column.Ancient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {G : Grid} {ρ : ℝ} {X : History} {n : ℕ}

theorem reaches.weaken {A B : ℝ} (h : reaches G ρ X n B) (hle : A ≤ B) :
    reaches G ρ X n A := by
  intro t ht
  filter_upwards [h t ht] with z hz
  exact fun hx hv => hle.trans (hz hx hv)

/-- No selection of a common exceptional set for uncountably many
times is needed. Only the scale is sent to infinity. -/
theorem descend {P Z : State} {γ A q δ τ σ R b C : ℝ}
    (hl : 0 < δ) (ht : 0 < τ) (hs : 0 < σ)
    (hf : ∃ᶠ n in atTop, reaches G ρ X n (A * G.scale n ^ (-q)))
    (hd : ∀ᶠ n in atTop, reaches G ρ X n (A * G.scale n ^ (-q)) →
        ∀ t ∈ Icc (-τ * G.scale n) 0, ∀ᵐ z ∂space,
          R ≤ radius z → radius z ≤ δ * G.scale n →
          γ*A*P z - b*Z z - C * radius z ^ (σ-q) * G.scale n ^ (-σ) ≤ X t z)
    (t : ℝ) (ht' : t ≤ 0) :
    ∀ᵐ z ∂space, R ≤ radius z → γ*A*P z - b*Z z ≤ X t z := by
  have htime := (G.large.const_mul_atTop ht).eventually (eventually_ge_atTop (-t))
  have he : ∀ᶠ n in atTop, ∀ᵐ z ∂space,
      reaches G ρ X n (A * G.scale n ^ (-q)) → R ≤ radius z → radius z ≤ δ * G.scale n →
      γ*A*P z - b*Z z - C * radius z ^ (σ-q) * G.scale n ^ (-σ) ≤ X t z := by
    filter_upwards [hd,htime] with n hn hn'
    by_cases hy : reaches G ρ X n (A * G.scale n ^ (-q))
    · have hm : -τ * G.scale n ≤ t := by rw [neg_mul]; linarith
      filter_upwards [hn hy t ⟨hm,ht'⟩] with z hz
      exact fun _ => hz
    exact Eventually.of_forall fun _ h => (hy h).elim
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have hall := ae_all_iff.mpr (fun n : ℕ => hN (n+N) (by omega))
  filter_upwards [hall] with z hz hR
  have hrad := (G.large.const_mul_atTop hl).eventually (eventually_ge_atTop (radius z))
  have lim : Tendsto (fun n => γ*A*P z - b*Z z -
      C * radius z ^ (σ-q) * G.scale n ^ (-σ)) atTop (𝓝 (γ*A*P z - b*Z z)) := by
    simpa only [Function.comp_apply,mul_zero,sub_zero] using
      (tendsto_const_nhds (x := γ*A*P z - b*Z z)).sub
        (((tendsto_rpow_neg_atTop hs).comp G.large).const_mul (C * radius z ^ (σ-q)))
  by_contra! hlt
  apply hf
  filter_upwards [lim.eventually (lt_mem_nhds hlt),hrad,eventually_ge_atTop N]
    with n hn hr hn' h
  have hz' := hz (n-N)
  rw [Nat.sub_add_cancel hn'] at hz'
  exact (not_lt_of_ge (hz' h hR hr)) hn

end
end Column.Ancient
