-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.LimitMode
public import Column.CriticalExponent

@[expose] public section
namespace Column.Slab
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
open Stability Isolated

variable {a m q : ℝ}

/-- A sequence violating strict crossing yields a limiting critical mode.
Pair only with that mode, so uniqueness of eigenfunctions is unnecessary. -/
theorem actual_crossing (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : q ∈ Ico (5:ℝ) 6)
    (he : slabRadius a m q = 1) :
    ∀ᶠ n in 𝓝 m, n ≠ m → 0 < (n-m)*(slabRadius a n q-1) := by
  have hq' : 2 < q := by linarith [hq.1]
  by_contra hbad
  obtain ⟨n,ht,h⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hbad).and_eventually (Ioi_mem_nhds hm))
  have hn (i : ℕ) : 0 < n i := (h i).2
  choose G hg using fun i => mode_exists ha (hn i) hq'
  obtain ⟨F,hf,φ,hφ,hlim⟩ := limit_mode ha hm hq' hn ht hg
  rw [he] at hf
  have hd := defect_limit ha hm (fun i => hn (φ i)) (ht.comp hφ.tendsto_atTop) hf
    (G := G ∘ φ) (fun i => hg (φ i)) hlim
  have hp : 0 < defect a m m F F := hf.pair_pos ha hm hq
  obtain ⟨i,hi⟩ := (hd.eventually (lt_mem_nhds hp)).exists
  exact (h (φ i)).1 (mass_sign ha hm (hn (φ i)) hq.1 hf (hg (φ i)) hi)

theorem actual_sides (ha : a ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hq : q ∈ Ico (5:ℝ) 6)
    (he : slabRadius a m q = 1) :
    (∀ᶠ n in 𝓝[<] m, slabRadius a n q < 1) ∧
    (∀ᶠ n in 𝓝[>] m, 1 < slabRadius a n q) := by
  have h := actual_crossing ha hm hq he
  constructor
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,eventually_mem_nhdsWithin]
      with n hn (hl : n < m)
    exact lt_of_not_ge fun H => (hn hl.ne).not_ge
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) (sub_nonneg.mpr H))
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,eventually_mem_nhdsWithin]
      with n hn (hl : m < n)
    exact lt_of_not_ge fun H => (hn hl.ne').not_ge
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr H))

end
end Column.Slab
