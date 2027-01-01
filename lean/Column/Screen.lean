-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Frequency

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {κ g : ℝ}

def screen (l h : ℝ) := min 1 (max 0 ((h - l)/l))
def gate (n : ℕ) (r : ℝ) := min 1 (max 0 ((n:ℝ)+1-r))

def probe (q : Cell) (g κ : ℝ) (n : ℕ) (u : Shots) :=
  speed u.1 * gate n (speed u.1) *
    screen (κ/2) (highest g (record (q,u)))

theorem probe_cont (q : Cell) (g κ : ℝ) (n : ℕ) : Continuous (probe q g κ n) := by
  unfold probe highest record vertical after gate screen speed
  fun_prop

theorem probe_zero (q : Cell) (g κ : ℝ) (n : ℕ) (u : Shots)
    (hu : (n:ℝ)+1 ≤ speed u.1) : probe q g κ n u = 0 := by
  simp [probe,gate,max_eq_left (sub_nonpos.mpr hu)]

theorem probe_le (q : Cell) (g κ : ℝ) (n : ℕ) (u : Shots) :
    probe q g κ n u ≤ speed u.1 := by
  have hr : 0 ≤ speed u.1 := norm_nonneg _
  have ht : 0 ≤ gate n (speed u.1) := by unfold gate; positivity
  exact (mul_le_of_le_one_right (mul_nonneg hr ht) (min_le_left _ _)).trans
    (mul_le_of_le_one_right hr (min_le_left _ _))

theorem probe_bound (q : Cell) (g κ : ℝ) (n : ℕ) :
    ∃ M : ℝ, ∀ u, probe q g κ n u ∈ Icc (0:ℝ) M := by
  refine ⟨(n:ℝ)+1,fun u => ⟨?_,?_⟩⟩
  · unfold probe gate screen speed
    positivity
  rcases le_total (speed u.1) ((n:ℝ)+1) with hr|hr
  · exact (probe_le _ _ _ _ _).trans hr
  rw [probe_zero _ _ _ _ _ hr]
  positivity

theorem probe_covers (q : Cell) (hκ : 0 < κ) (u : Shots)
    (hu : κ ≤ highest g (record (q,u))) :
    ∀ᶠ n in atTop, probe q g κ n u = speed u.1 := by
  have hh : 1 ≤ (highest g (record (q,u)) - κ/2)/(κ/2) :=
    (le_div_iff₀ (by positivity : 0 < κ/2)).mpr (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (speed u.1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 1 ≤ (n:ℝ)+1-speed u.1 := by linarith
  simp only [probe,gate,screen,min_eq_left (le_max_of_le_right hh),
    min_eq_left (le_max_of_le_right hr),mul_one]

theorem probe_below (q : Cell) (hκ : 0 < κ) (n : ℕ) (u : Shots)
    (hu : highest g (record (q,u)) < κ/2) :
    probe q g κ n u = 0 := by
  have hh : (highest g (record (q,u))-κ/2)/(κ/2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.le) (by positivity)
  simp [probe,screen,max_eq_left hh]

end
end Column.Mirror
