-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Column.Turn

@[expose] public section
namespace Column.Mirror
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

variable {f : Gas} {b : Factor}

def first (g κ : ℝ) (f : Gas) (b : Factor) (z : History) :=
  cut κ (vertical g z.1 z.2.1) (ENNReal.ofReal (intensity f b z))

def counted (g κ : ℝ) (f : Gas) (b : Factor) (z : History) :=
  cut κ (highest g z) (ENNReal.ofReal (intensity f b z))

def changes (g κ : ℝ) (f : Gas) (b : Factor) (z : History) :=
  cut κ (highest g z) (ENNReal.ofReal |intensity f b z - intensity f b (turn z)|)

def directed (g κ : ℝ) (f : Gas) (z : History) :=
  cut κ (vertical g z.1 z.2.1)
    (ENNReal.ofReal (gap z.2.1 * pairMass f z.1 z.2.1))

theorem mass_meas (h : Admissible f b) :
    Measurable (fun z : History => pairMass f z.1 z.2.1) :=
  (h.gas.comp (measurable_fst.prodMk measurable_snd.fst.fst)).mul
    (h.gas.comp (measurable_fst.prodMk measurable_snd.fst.snd))

theorem intensity_meas (h : Admissible f b) : Measurable (intensity f b) :=
  (h.factor.comp (measurable_fst.prodMk (speed_meas.comp measurable_snd.fst))).mul
    (mass_meas h)

theorem cut_meas {α : Type*} [MeasurableSpace α] {a : α → ℝ} {d : α → ℝ≥0∞}
    (κ : ℝ) (ha : Measurable a) (hd : Measurable d) :
    Measurable (fun z => cut κ (a z) (d z)) :=
  Measurable.ite (measurableSet_le measurable_const ha) hd measurable_const

theorem highest_meas (g : ℝ) : Measurable (highest g) := by
  unfold highest vertical
  fun_prop

theorem first_meas (g κ : ℝ) (h : Admissible f b) : Measurable (first g κ f b) :=
  cut_meas κ (a := fun z : History => vertical g z.1 z.2.1)
    (by unfold vertical; fun_prop) (ENNReal.measurable_ofReal.comp (intensity_meas h))

theorem counted_meas (g κ : ℝ) (h : Admissible f b) : Measurable (counted g κ f b) :=
  cut_meas κ (highest_meas g) (ENNReal.measurable_ofReal.comp (intensity_meas h))

theorem changes_meas (g κ : ℝ) (h : Admissible f b) : Measurable (changes g κ f b) :=
  cut_meas κ (highest_meas g) (ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp ((intensity_meas h).sub ((intensity_meas h).comp turn_meas))))

theorem directed_meas (g κ : ℝ) (h : Admissible f b) : Measurable (directed g κ f) :=
  cut_meas κ (a := fun z : History => vertical g z.1 z.2.1)
    (by unfold vertical; fun_prop) (ENNReal.measurable_ofReal.comp
      ((show Measurable (fun z : History => gap z.2.1) by unfold gap speed; fun_prop).mul
        (mass_meas h)))

theorem nonneg_pair (h : Admissible f b) (q : Cell) (p : Pair) : 0 ≤ pairMass f q p :=
  mul_nonneg (h.nonneg _ _ _) (h.nonneg _ _ _)

theorem intensity_nn (h : Admissible f b) (z : History) : 0 ≤ intensity f b z :=
  mul_nonneg (h.bounds _ _).1 (nonneg_pair h _ _)

theorem intensity_le (h : Admissible f b) (z : History) :
    intensity f b z ≤ pairMass f z.1 z.2.1 :=
  mul_le_of_le_one_left (nonneg_pair h _ _) (h.bounds _ _).2

end
end Column.Mirror
