-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Flights in a gas column
The vertical speed at takeoff is a. We use the decrease u of the vertical
velocity as the flight parameter. Thus u runs from 0 to 2a. At u the height
is u(2a-u)/(2g), the vertical velocity is a-u and the time is (d+u)/g,
where d is g times the time of departure. A negative d allows an initial
point inside a flight.
-/
namespace Column

open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Gas := ℝ → ℝ → V → ℝ

def height (g a u : ℝ) : ℝ := u * (2 * a - u) / (2 * g)

def vel (a y z u : ℝ) : V := !₂[a-u, y, z]

def energy (g x : ℝ) (v : V) : ℝ := ‖v‖ ^ 2 / 2 + g * x

def shell (a y z : ℝ) : ℝ := (a ^ 2 + y ^ 2 + z ^ 2) / 2

def slice (f : Gas) (g a d u : ℝ) : V → ℝ := f ((d+u)/g) (height g a u)

def traceVal (f : Gas) (g a y z d u : ℝ) : ℝ :=
  slice f g a d u (vel a y z u)

/-- The hard-sphere collision frequency. -/
def frequency (k : V → ℝ) (v : V) : ℝ := ∫ w : V, ‖v - w‖ * k w

def loss (f : Gas) (g a y z d u : ℝ) : ℝ :=
  frequency (slice f g a d u) (vel a y z u)

/-- The probability measure for the outgoing relative direction. -/
abbrev Direction := Metric.sphere (0 : V) 1
def angular : Measure Direction :=
  (((volume : Measure V).toSphere) univ)⁻¹ • (volume : Measure V).toSphere

def gain (k : V → ℝ) (v : V) : ℝ :=
  ∫ w : V, ∫ σ : Direction,
    ‖v-w‖ * k ((1/2 : ℝ) • (v+w) + (‖v-w‖/2) • σ.val) *
      k ((1/2 : ℝ) • (v+w) - (‖v-w‖/2) • σ.val) ∂angular

def outgoing (θ : ℝ) (k : V → ℝ) (v : V) : ℝ :=
  exp (-(‖v‖ ^ 2)/(2*θ)) / (2 * π * θ ^ 2) *
    ∫ w in {w : V | w 0 < 0}, |w 0| * k w

def Wall (f : Gas) (g θ α a y z d : ℝ) : Prop :=
  0 < d → traceVal f g a y z d 0 =
    (1-α) * traceVal f g a y z (d - 2*a) (2*a) +
    α * outgoing θ (f (d/g) 0) (vel a y z 0)

/-- The equilibrium as a function of the single particle energy. -/
def barometric (m g θ E : ℝ) : ℝ :=
  m * g / θ * (2 * π * θ) ^ (-(3:ℝ)/2) * exp (-E/θ)

/-- The equation in the parameter u, which increases at speed g. -/
def ACFlight (f : Gas) (g a y z d : ℝ) : Prop :=
  ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l →
    AbsolutelyContinuousOnInterval (traceVal f g a y z d) l r ∧
    ∀ᵐ u : ℝ, u ∈ uIcc l r →
      HasDerivAt (traceVal f g a y z d)
        ((gain (slice f g a d u) (vel a y z u) -
          loss f g a y z d u * traceVal f g a y z d u)/g) u

/-- The Borel solution class. Use a nonnegative measurable
representative with the traces at the wall and the initial slice. The
global bound is explicit and separate from the differential equation. -/
structure Solution (f : Gas) (g θ α p : ℝ) : Prop where
  gravity : 0 < g
  temp : 0 < θ
  accommodation : α ∈ Ioc (0:ℝ) 1
  power : 6 < p
  measurable : Measurable (fun q : (ℝ × ℝ) × V => f q.1.1 q.1.2 q.2)
  nonneg : ∀ t x v, 0 ≤ f t x v
  uniform : ∃ S : ℝ, 0 < S ∧ ∀ t : ℝ, 0 ≤ t → ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
    (1 + 2*energy g x v / θ)^(p/2) * |f t x v| ≤ S
  equation : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    ACFlight f g a y z d ∧ Wall f g θ α a y z d

/-- L¹ in the original height and velocity variables. -/
def physicalDistance (f : Gas) (g θ m t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V, ENNReal.ofReal |f t x v - barometric m g θ (energy g x v)|

def comparison (f : Gas) (g θ m t : ℝ) : ℝ :=
  (physicalDistance f g θ m t).toReal

/-- The physical weighted size of the perturbation at a point. -/
def weightedError (f : Gas) (g θ m t q x : ℝ) (v : V) : ℝ :=
  (1+2*energy g x v/θ)^(q/2) * |f t x v - barometric m g θ (energy g x v)|

def supError (f : Gas) (g θ m t q : ℝ) : ℝ≥0∞ :=
  essSup (fun z : ℝ × V => ENNReal.ofReal (weightedError f g θ m t q z.1 z.2))
    ((volume.restrict (Ioi 0)).prod volume)

def moment (f : Gas) (g θ m t : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0:ℝ), ∫⁻ v : V,
    ENNReal.ofReal (W (energy g x v) * |f t x v - barometric m g θ (energy g x v)|)

def momentWeight (k E : ℝ) := (1+2*E)^(k/2)

/-- The state in thermal equilibrium with the wall. -/
def equilibrium (m g θ : ℝ) : Gas :=
  fun _ x v => barometric m g θ (energy g x v)

/-- Density at height x and time t. -/
def density (f : Gas) (t x : ℝ) : ℝ≥0∞ := ∫⁻ v : V, ENNReal.ofReal (f t x v)

def totalMass (f : Gas) (t : ℝ) : ℝ≥0∞ := ∫⁻ x in Ioi (0:ℝ), density f t x

namespace Stability

abbrev Point := ℝ × V
abbrev Ray := ℝ × ℝ × ℝ
def rays : Measure Ray :=
  (volume.restrict (Ioi (0:ℝ))).prod (volume.prod volume)
def duration (q : Ray) : ℝ := 2*q.1
def point (q : Ray) (u : ℝ) : Point :=
  (height 1 q.1 u, vel q.1 q.2.1 q.2.2 u)
def space : Measure Point :=
  (volume.restrict (Ioi (0:ℝ))).prod volume

/-- A representative of a solution up to time T. The parameters are in
units of unit gravity and unit wall temperature. A bound is required
only on this finite time interval. -/
structure OnInterval (T α p P : ℝ) (f : Gas) : Prop where
  measurable : Measurable (fun q : (ℝ × ℝ) × V => f q.1.1 q.1.2 q.2)
  nonneg : ∀ t x v, 0 ≤ f t x v
  bound : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
    (1+2*energy 1 x v)^(p/2) * f t x v ≤ P
  flights : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    (d ≤ T → Wall f 1 1 α a y z d) ∧
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l → d+r ≤ T →
      AbsolutelyContinuousOnInterval (traceVal f 1 a y z d) l r ∧
      ∀ᵐ u : ℝ, u ∈ uIcc l r →
       HasDerivAt (traceVal f 1 a y z d)
         (gain (slice f 1 a d u) (vel a y z u) -
           loss f 1 a y z d u * traceVal f 1 a y z d u) u

def val (f : Gas) (t : ℝ) (z : Point) := f t z.1 z.2

end Stability

namespace Falling
open scoped ContDiff

def domain (t : ℝ) := Ioi (t^2/2)

def inAir (t : ℝ) : Measure ℝ := volume.restrict (domain t)

def clock : Measure ℝ := volume.restrict (Ioo 0 1)

def fallingVelocity (t : ℝ) (v : V) : V := !₂[v 0+t,v 1,v 2]

abbrev Label := ℝ × V

abbrev Event := ℝ × Label

def region : Set Event :=
  {p | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.1^2/2 < p.2.1}

def sample (f : Gas) (p : Event) :=
  if p.1 ∈ Ioo (0:ℝ) 1 ∧ p.1^2/2 < p.2.1 then f p.1 p.2.1 p.2.2 else 0

/-- Transport derivative of a test function in the falling frame, in the
direction (1, v₁, 0). -/
def along (η : Event → ℝ) (p : Event) :=
  deriv (fun s : ℝ => η (s,p.2.1+(s-p.1)*p.2.2 0,p.2.2)) p.1

def distributional (f : Gas) :=
  ∀ η : Event → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
    tsupport η ⊆ region → (∫ p : Event, along η p * sample f p) = 0

/-- Local Maxwellian, with an arbitrary positive prefactor, or vacuum.
Exceptional velocities do not affect this condition. -/
def localLaw (k : V → ℝ) : Prop :=
  (∀ᵐ v : V, k v = 0) ∨ ∃ (A θ : ℝ) (u : V), 0 < A ∧ 0 < θ ∧
    ∀ᵐ v : V, k v = A * exp (-‖v-u‖^2/(2*θ))

def massAt (f : Gas) (t : ℝ) :=
  ∫⁻ z, (∫⁻ v : V, ENNReal.ofReal (f t z v)) ∂inAir t

end Falling

namespace Versions

abbrev Launch := (ℝ × ℝ × ℝ) × ℝ
abbrev Phase := (ℝ × ℝ) × V

def state (f : Gas) (p : Phase) := f p.1.1 p.1.2 p.2

/-- On an interval of the path parameter u the time is (d+u)/g. -/
def segment (f : Gas) (g : ℝ) (q : Launch) (l r : ℝ) : Prop :=
  let a := q.1.1
  let y := q.1.2.1
  let z := q.1.2.2
  let d := q.2
  AbsolutelyContinuousOnInterval (traceVal f g a y z d) l r ∧
  ∀ᵐ u : ℝ, u ∈ uIcc l r →
    HasDerivAt (traceVal f g a y z d)
      ((gain (slice f g a d u) (vel a y z u) -
        loss f g a y z d u * traceVal f g a y z d u)/g) u

/-- I is the time interval in units of g times physical time. The wall
and initial values are traces on the closed pieces of almost every
flight. The exceptional set is measured in all four path coordinates. -/
def pathLaw (f : Gas) (g θ α : ℝ) (I : Set ℝ) (q : Launch) :=
  0 < q.1.1 →
    (q.2 ∈ I → Wall f g θ α q.1.1 q.1.2.1 q.1.2.2 q.2) ∧
    ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*q.1.1 →
      q.2+l ∈ I → q.2+r ∈ I → segment f g q l r

structure Flow (f : Gas) (g θ α : ℝ) (I : Set ℝ) : Prop where
  measurable : AEMeasurable (state f) volume
  nonneg : ∀ᵐ p, 0 ≤ state f p
  paths : ∀ᵐ q : Launch, pathLaw f g θ α I q

/-- The common local solution class, in units with gravity and wall
temperature equal to one. -/
structure Local (T α p P : ℝ) (f : Gas) : Prop extends Flow f 1 1 α (Icc 0 T) where
  bound : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
    (1+2*energy 1 x v)^(p/2) * f t x v ≤ P

/-- Global solutions in the flight sense. A single finite weighted bound
is assumed, without the quantitative dependence in Theorem 2.1. -/
structure Global (f : Gas) (g θ α p : ℝ) : Prop extends Flow f g θ α (Ici 0) where
  gravity : 0 < g
  temp : 0 < θ
  accommodation : α ∈ Ioc (0:ℝ) 1
  power : 6 < p
  uniform : ∃ S : ℝ, 0 < S ∧ ∀ t : ℝ, 0 ≤ t → ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
    (1 + 2*energy g x v / θ)^(p/2) * |f t x v| ≤ S

end Versions

namespace Rates
open Stability

/-- Energy variable s = e². The exponent r is the power of the time factor. -/
def kernel (q r s t : ℝ) := s^(-q/2) * (sqrt s+t)^(-r)

def profile (θ q r t E : ℝ) := kernel q r (1+2*E/θ) t

def dominated (f : Gas) (g θ m t : ℝ) (H : ℝ → ℝ) :=
  ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
    |f t x v - barometric m g θ (energy g x v)| ≤ H (energy g x v)

def correction (Q t : ℝ) := if Q = 5 then 1 + log (1+t) else 1

/-- The three pointwise bounds in Theorem 12.1(i)–(iii), restricted to
the times needed for its moment estimate. Q denotes the critical exponent. -/
structure Pointwise (f : Gas) (g θ m p Q : ℝ) : Prop where
  single : ∀ q : ℝ, max 5 Q < q → q < p → ∃ C : ℝ, 0 < C ∧
    ∀ t : ℝ, 2 ≤ t → dominated f g θ m t (fun E => C * profile θ q (p-q) t E)
  light : Q < 5 → ∀ q q' : ℝ, max 4 Q < q → q < 5 → 5 < q' → q' < p →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → dominated f g θ m t
      (fun E => C * (profile θ q (p-q) t E + profile θ q' (p-5) t E))
  heavy : 5 ≤ Q → ∃ q' : ℝ, Q < q' ∧ q' < p ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → dominated f g θ m t
      (fun E => C * (profile θ Q (p-Q) t E + correction Q t * profile θ q' (p-Q) t E))

def powerProfile (f : Gas) (g θ m p q : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ᵐ z ∂space,
    |f t z.1 z.2 - barometric m g θ (energy g z.1 z.2)| ≤
      C * profile θ q (p-q) t (energy g z.1 z.2)

end Rates

namespace Units
open Versions

def velocity (b A : ℝ) (k : V → ℝ) (v : V) := A*k (b • v)

def convertGas (g b : ℝ) (f : Gas) : Gas :=
  fun t x => velocity b (b^5/g) (f ((b/g)*t) ((b^2/g)*x))

/-- Finite-time solution in physical units. The departure coordinate d is
gravity times the departure time. -/
structure PhysicalLocal (T g θ α p P : ℝ) (f : Gas) : Prop
    extends Flow f g θ α (Icc 0 (g*T)) where
  bound : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
    (1+2*energy g x v/θ)^(p/2) * f t x v ≤ P

end Units

namespace Mirror

abbrev Pair := V × V
abbrev Cell := ℝ × ℝ
abbrev Shots := Pair × Direction
abbrev History := Cell × Pair × Pair
abbrev Factor := Cell → ℝ → ℝ

def speed (p : Pair) := ‖p.1 - p.2‖

def after (p : Pair) (σ : Direction) : Pair :=
  ((1/2 : ℝ) • (p.1+p.2) + (speed p/2) • σ.val,
   (1/2 : ℝ) • (p.1+p.2) - (speed p/2) • σ.val)

def turn (z : History) : History := (z.1,z.2.2,z.2.1)

def record (p : Cell × Shots) : History :=
  (p.1,p.2.1,after p.2.1 p.2.2)

def zone (I : Set ℝ) : Measure Cell :=
  (volume.restrict I).prod (volume.restrict (Ioi 0))

def shots : Measure Shots := (volume : Measure Pair).prod angular

/-- The measure on time, height and the two pairs of velocities.
The collision kernel is relative speed times a factor in [0,1]. -/
def collisions (I : Set ℝ) : Measure History :=
  (((zone I).prod shots).withDensity
    (fun p => ENNReal.ofReal (speed p.2.1))).map record

def vertical (g : ℝ) (q : Cell) (p : Pair) : ℝ :=
  max |p.1 0| |p.2 0| ^ 2 / 2 + g*q.2

def highest (g : ℝ) (z : History) :=
  max (vertical g z.1 z.2.1) (vertical g z.1 z.2.2)

def pairMass (f : Gas) (q : Cell) (p : Pair) :=
  f q.1 q.2 p.1 * f q.1 q.2 p.2

def intensity (f : Gas) (b : Factor) (z : History) :=
  b z.1 (speed z.2.1) * pairMass f z.1 z.2.1

/-- At coincident velocities the quotient is defined to be zero. -/
def gap (p : Pair) := |p.1 0 - p.2 0| / speed p

def cut (κ h : ℝ) (a : ℝ≥0∞) := if κ ≤ h then a else 0

def production (x y : ℝ) : ℝ≥0∞ :=
  if x = y then 0 else if 0 < x ∧ 0 < y then
    ENNReal.ofReal (|x-y| * |log x - log y|) else ⊤

def number (I : Set ℝ) (f : Gas) (b : Factor) (g κ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, cut κ (highest g z) (ENNReal.ofReal (intensity f b z)) ∂collisions I

def allRate (I : Set ℝ) (f : Gas) (b : Factor) :=
  ∫⁻ z, ENNReal.ofReal (intensity f b z) ∂collisions I

def variation (I : Set ℝ) (f : Gas) (b : Factor) (g κ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, cut κ (highest g z)
    (ENNReal.ofReal |intensity f b z - intensity f b (turn z)|) ∂collisions I

/-- Four times the entropy dissipation in Section 8. -/
def entropyLoss (I : Set ℝ) (f : Gas) (b : Factor) : ℝ≥0∞ :=
  ∫⁻ z, production (intensity f b z) (intensity f b (turn z)) ∂collisions I

/-- The factor gap cancels the relative speed, leaving the absolute
difference of vertical velocities. -/
def passing (I : Set ℝ) (f : Gas) (g κ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, cut κ (vertical g z.1 z.2.1)
    (ENNReal.ofReal (gap z.2.1 * pairMass f z.1 z.2.1)) ∂collisions I

structure Admissible (f : Gas) (b : Factor) : Prop where
  gas : Measurable (fun z : Cell × V => f z.1.1 z.1.2 z.2)
  nonneg : ∀ t x v, 0 ≤ f t x v
  factor : Measurable (fun z : Cell × ℝ => b z.1 z.2)
  bounds : ∀ q r, b q r ∈ Icc (0:ℝ) 1

/-- The estimate for vertical crossings from the first two steps of
Lemma 8.1, together with a bound on the entropy dissipation. -/
structure Control (I : Set ℝ) (f : Gas) (b : Factor) (g L C H : ℝ) : Prop
    extends Admissible f b where
  finite : allRate I f b ≠ ⊤
  entropy : entropyLoss I f b ≤ ENNReal.ofReal H
  crossings : ∀ κ ∈ Ioc (0:ℝ) 1, passing I f g κ ≤
    ENNReal.ofReal C * (ENNReal.ofReal (L / sqrt κ) + variation I f b g κ)

def full : Factor := fun _ _ => 1

/-- A test of the product of the two velocity distributions and the
uniform angular probability, at a fixed time and height. -/
def testPair (f : Gas) (q : Cell) (φ : Shots → ℝ) :=
  ∫⁻ u, ENNReal.ofReal (φ u * pairMass f q u.1) ∂shots

def narrowAt (q : Cell) (f : Gas) (fs : ℕ → Gas) :=
  ∀ φ : Shots → ℝ, Continuous φ → (∃ M : ℝ, ∀ u, φ u ∈ Icc (0:ℝ) M) →
    Tendsto (fun i => testPair (fs i) q φ) atTop (𝓝 (testPair f q φ))

/-- On each bounded range of relative speeds the approximating
kernel eventually dominates half the hard-sphere kernel. -/
def recovers (q : Cell) (bs : ℕ → Factor) :=
  ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, ∀ r ∈ Ioc (0:ℝ) R, 1/2 ≤ bs i q r

structure Approximated (I : Set ℝ) (f : Gas) (g C H : ℝ)
    (fs : ℕ → Gas) (bs : ℕ → Factor) : Prop where
  limitGas : Admissible f full
  bounds : ∀ i, Control I (fs i) (bs i) g (1 + volume.real I) C H
  averages : ∀ᵐ q ∂zone I, narrowAt q f fs
  kernels : ∀ᵐ q ∂zone I, recovers q bs

/-- The high vertical energy part of the loss and the gain. Both are
nonnegative integrals. The relative speed is included in collisions. -/
def highLoss (I : Set ℝ) (f : Gas) (g κ : ℝ) :=
  ∫⁻ z, cut κ ((z.2.1.1 0)^2/2 + g*z.1.2)
    (ENNReal.ofReal (pairMass f z.1 z.2.1)) ∂collisions I

def highGain (I : Set ℝ) (f : Gas) (g κ : ℝ) :=
  ∫⁻ z, cut κ ((z.2.1.1 0)^2/2 + g*z.1.2)
    (ENNReal.ofReal (pairMass f z.1 z.2.2)) ∂collisions I

end Mirror

namespace Isolated
open Stability

abbrev State := Point → ℝ

def E (g : ℝ) (z : Point) := energy g z.1 z.2

def cloud (m g θ : ℝ) (w : V) (z : Point) : ℝ :=
  barometric m g θ (energy g z.1 (z.2-w))

def mass (u : State) := ∫⁻ z, ENNReal.ofReal (u z) ∂space

def amount (g : ℝ) (u : State) :=
  ∫⁻ z, ENNReal.ofReal (E g z * u z) ∂space

def discrepancy (u v : State) :=
  ∫⁻ z, ENNReal.ofReal |u z - v z| ∂space

def weighted (g : ℝ) (u v : State) :=
  ∫⁻ z, ENNReal.ofReal ((1 + E g z) * |u z - v z|) ∂space

def tail (g R : ℝ) (u : State) :=
  ∫⁻ z, (if R ≤ 1 + E g z then ENNReal.ofReal (E g z * u z) else 0) ∂space

def tight (f : Gas) (g : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 2 ≤ R ∧
    ∀ t : ℝ, 0 ≤ t → tail g R (val f t) ≤ ENNReal.ofReal ε

def noConcentration (f : Gas) (g : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s : Set Point, MeasurableSet s → space s ≤ ENNReal.ofReal δ →
      ∀ t : ℝ, 0 ≤ t →
        (∫⁻ z in s, ENNReal.ofReal (E g z * val f t z) ∂space) ≤ ENNReal.ofReal ε

def reachesFamily (f : Gas) (m g : ℝ) (w : V) :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ (ι : ℕ → ℕ) (θ : ℝ), StrictMono ι ∧ 0 < θ ∧
      Tendsto (fun n => discrepancy (val f (t (ι n))) (cloud m g θ w)) atTop (𝓝 0)

def soft (g R : ℝ) (u : State) :=
  ∫⁻ z, ENNReal.ofReal ((1 + E g z) *
    min 1 (((1+E g z)/R)^((3:ℝ)/4)) * u z) ∂space

/-- Continuity in the integral of the absolute difference. Finiteness of
mass is a separate condition, supplied by Data in the application. -/
def continuousMass (f : Gas) :=
  ∀ t : ℝ, 0 ≤ t → Tendsto (fun s => discrepancy (val f s) (val f t))
    (𝓝[Ici 0] t) (𝓝 0)

/-- Conservation of mass and energy, a uniform absolute entropy
bound and the time continuity in the definition of mild solution. -/
structure Data (f : Gas) (g m e₀ : ℝ) : Prop where
  measurable : ∀ t : ℝ, 0 ≤ t → Measurable (val f t)
  nonneg : ∀ t : ℝ, 0 ≤ t → ∀ᵐ z ∂space, 0 ≤ val f t z
  mass_eq : ∀ t : ℝ, 0 ≤ t → mass (val f t) = ENNReal.ofReal m
  conserved : ∀ t : ℝ, 0 ≤ t → amount g (val f t) = ENNReal.ofReal e₀
  entropy : ∃ H : ℝ, 0 < H ∧ ∀ t : ℝ, 0 ≤ t →
    (∫⁻ z, ENNReal.ofReal (val f t z * |log (val f t z)|) ∂space) ≤ ENNReal.ofReal H
  continuous : continuousMass f

/-- Proposition 9.16 with the time shifts in the proof of Theorem 9.17.
R here is the threshold on 1+E, the paper's R to the power 5/3.
The vanishing error d models the dissipation tail at the earlier integer. -/
def propagation (f : Gas) (g : ℝ) :=
  ∃ (C : ℝ) (h : ℝ → ℝ) (d : ℕ → ℝ), 0 < C ∧ Tendsto h atTop (𝓝 0) ∧
    Tendsto d atTop (𝓝 0) ∧ ∀ i j : ℕ, i < j → ∀ δ ∈ Ico (0:ℝ) 1, ∀ R : ℝ, C ≤ R →
      tail g R (val f (j+δ)) ≤ ENNReal.ofReal C * soft g R (val f (i+δ)) +
        ENNReal.ofReal (C*d i) + ENNReal.ofReal (h R)

end Isolated

namespace Isolated
open Stability Falling

def relative (u : State) (a : V) :=
  ∫⁻ z, ENNReal.ofReal (energy 1 z.1 (z.2-a) * u z) ∂space

def entropySize (u : State) :=
  ∫⁻ z, ENNReal.ofReal (u z * |log (u z)|) ∂space

def above (κ : ℝ) (u v : State) :=
  ∫⁻ z, (if κ ≤ (z.2 0)^2/2 + z.1 then ENNReal.ofReal |u z-v z| else 0) ∂space

def original (G : Gas) (s : ℝ) (z : Point) :=
  G s (z.1+s^2/2) (fallingVelocity s z.2)

open Mirror

abbrev MirrorLabel := Ray × ℝ

/-- Reduce elapsed time to the phase since the preceding contact. -/
def wrap (p x : ℝ) := x - (⌊x / p⌋ : ℝ) * p

/-- The labels are the takeoff velocity and the elapsed time at
time zero. Specular reflection restarts the same parabola. -/
def orbit (t : ℝ) (j : MirrorLabel) : Point :=
  point j.1 (wrap (duration j.1) (j.2+t))

def labels : Measure MirrorLabel :=
  ((rays.prod volume).restrict {j : MirrorLabel | j.2 ∈ Ioo 0 (duration j.1)}).withDensity
    (fun j => ENNReal.ofReal j.1.1)

def verticalEnergy (z : Point) := (z.2 0)^2/2 + z.1

/-- Integrate the signed difference of the two products in the
collision operator against relative speed and angular probability. -/
def netChange (f : Gas) (t : ℝ) (z : Point) : ℝ :=
  ∫ w : V, ∫ σ : Direction, speed (z.2,w) *
    (pairMass f (t,z.1) (after (z.2,w) σ) - pairMass f (t,z.1) (z.2,w)) ∂angular

/-- The inner angular integrals and the outer velocity integral of
the signed collision operator exist in the ordinary integral sense. -/
def finiteChange (f : Gas) (t : ℝ) (z : Point) :=
  let D := fun (w : V) (σ : Direction) => speed (z.2,w) *
    (pairMass f (t,z.1) (after (z.2,w) σ) - pairMass f (t,z.1) (z.2,w))
  (∀ᵐ w : V, Integrable (D w) angular) ∧ Integrable (fun w : V => ∫ σ, D w σ ∂angular)

/-- The signed integral identity for a mild solution above a mirror.
The integrals must exist on almost every path, in unit gravity. -/
def increments (f : Gas) :=
  ∀ᵐ j ∂labels, ∀ l r : ℝ, 0 ≤ l → l ≤ r →
    (∀ᵐ t ∂volume.restrict (Icc l r), finiteChange f t (orbit t j)) ∧
    IntegrableOn (fun t => netChange f t (orbit t j)) (Icc l r) ∧
    val f r (orbit r j) - val f l (orbit l j) =
      ∫ t in Icc l r, netChange f t (orbit t j)

/-- Subsequence convergence on unit time intervals to local Maxwellians
or vacuum in the falling frame. No equation or mass for G is assumed. -/
def localWindows (f : Gas) :=
  ∀ T : ℕ → ℝ, Tendsto T atTop atTop → ∃ (j : ℕ → ℕ) (G : Gas),
    StrictMono j ∧ Measurable (fun p : (ℝ × ℝ) × V => G p.1.1 p.1.2 p.2) ∧
    (∀ᵐ s ∂clock, ∀ᵐ y ∂inAir s, localLaw (G s y)) ∧
    Tendsto (fun n => ∫⁻ s, discrepancy (val f (T (j n)-1+s)) (original G s) ∂clock)
      atTop (𝓝 0)

/-- The transport inequality along reflected paths on a unit interval. -/
def pathEstimate (f : Gas) (m : ℝ) :=
  ∀ T : ℝ, 1 ≤ T → ∀ κ ∈ Ioc (0:ℝ) 1, ∀ θ : ℝ, 0 < θ → ∀ w : V, w 0 = 0 →
    ∀ s ∈ Ioo (0:ℝ) 1,
      above κ (val f T) (cloud m 1 θ w) ≤
        discrepancy (val f (T-1+s)) (cloud m 1 θ w) +
          Mirror.variation (Icc (T-1) T) f Mirror.full 1 κ

/-- Bounds for a solution from Theorem 8.2. The momentum is tested
against each horizontal vector. -/
structure MirrorBounds (f : Gas) (m M H : ℝ) (w : V) : Prop where
  gas : Mirror.Admissible f Mirror.full
  mass_eq : ∀ t : ℝ, 0 ≤ t → mass (val f t) = ENNReal.ofReal m
  energy_le : ∀ t : ℝ, 0 ≤ t → amount 1 (val f t) ≤ ENNReal.ofReal M
  momentum : ∀ t : ℝ, 0 ≤ t → ∀ a : V, a 0 = 0 →
    Integrable (fun z => inner ℝ z.2 a * val f t z) space ∧
    (∫ z, inner ℝ z.2 a * val f t z ∂space) = m * inner ℝ w a
  entropy : ∀ t : ℝ, 0 ≤ t → entropySize (val f t) ≤ ENNReal.ofReal H
  loss : Mirror.entropyLoss (Ici 0) f Mirror.full ≠ ⊤
  count : ∀ κ ∈ Ioc (0:ℝ) 1, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ T : ℝ, 1 ≤ T →
    Mirror.number (Icc (T-1) T) f Mirror.full 1 κ ≤ B

end Isolated

namespace WallDecay
open Stability

def relativeDensity (a b : ℝ) := a * log (a/b) - a + b

def entropy (f : Gas) (m t : ℝ) :=
  ∫⁻ z, ENNReal.ofReal (relativeDensity (val f t z)
    (barometric m 1 1 (energy 1 z.1 z.2))) ∂space

def incoming (f : Gas) (t : ℝ) :=
  ∫ w in {w : V | w 0 < 0}, |w 0| * f t 0 w

def fluxError (f : Gas) (m t : ℝ) :=
  |incoming f t - incoming (equilibrium m 1 1) t|

def fluxMass (f : Gas) (m t L : ℝ) :=
  ∫⁻ s in Icc (t-L) t, ENNReal.ofReal (fluxError f m s)

/-- Growth along a late flight from Lemma 5.3 and the differential
inequality for the error.
The flight lies in the energy band with 1 + 2E at most R². -/
def flightGrowth (f : Gas) (m : ℝ) :=
  ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
    ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, 1 + 2*shell a y z ≤ R^2 →
    ∀ᵐ d : ℝ, T ≤ d → ∀ r ∈ Icc 0 (2*a),
      |traceVal f 1 a y z d r - barometric m 1 1 (shell a y z)| ≤
      |traceVal f 1 a y z d 0 - barometric m 1 1 (shell a y z)| + ε

def meanFlux (f : Gas) (m : ℝ) :=
  ∀ L : ℝ, 0 < L → Tendsto (fun t => fluxMass f m t L) atTop (𝓝 0)

end WallDecay

namespace Weights
open Stability

def radius (z : Point) := sqrt (1+2*energy 1 z.1 z.2)

def error (f : Gas) (m s : ℝ) (z : Point) :=
  |val f s z - barometric m 1 1 (energy 1 z.1 z.2)|

abbrev Weight := ℝ → ℝ → ℝ

def controls (f : Gas) (m : ℝ) (W : Weight) (t B : ℝ) :=
  ∀ s ∈ Icc (0:ℝ) t, ∀ᵐ z ∂space, W s (radius z) * error f m s z ≤ B

/-- The large-energy estimate of Section 6 with an arbitrary upper bound
on the past weighted error in place of its least upper bound. -/
def high (f : Gas) (m : ℝ) (W : Weight) :=
  ∃ R ρ C : ℝ, 1 ≤ R ∧ ρ ∈ Ioo (0:ℝ) 1 ∧ 0 < C ∧
    ∀ t : ℝ, 0 ≤ t → ∀ B : ℝ, 0 < B → controls f m W t B →
      ∀ᵐ z ∂space, R ≤ radius z → W t (radius z)*error f m t z ≤ ρ*B+C

/-- Estimate for bounded energies on a preceding interval from Section 6. -/
def low (f : Gas) (m q : ℝ) :=
  ∀ R : ℝ, 1 ≤ R → ∀ ε ∈ Ioo (0:ℝ) 1,
    ∃ T a : ℝ, 1 ≤ T ∧ 0 ≤ a ∧ ∀ t : ℝ, a+T ≤ t → ∀ B : ℝ, 0 < B →
      (∀ s ∈ Icc (t-T) t, ∀ᵐ z ∂space, (radius z)^q * error f m s z ≤ B) →
      ∀ᵐ z ∂space, radius z ≤ R → error f m t z ≤ ε*B

def powerWeight (p q c : ℝ) : Weight := fun t r => r^q * (r+(1+c*t))^(p-q)

def fastWeight (l b c : ℝ) : Weight := fun t r =>
  r^(7:ℝ) * exp (b * max (r^l) ((1+c*t)^(l/(1+l))))

def tailBound (f : Gas) (m l b : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ᵐ z ∂space,
    error f m t z ≤ C * exp (-b*(radius z)^l)

end Weights

namespace ConeRate
open Rates

def speed (g θ x : ℝ) (v : V) := sqrt (1+2*energy g x v/θ)

/-- The pointwise lower estimate of Section 12 on the incoming cone.
In physical units four times the squared speed of lifting off must be
at least the temperature plus twice the energy. -/
def incoming_cone (f : Gas) (g θ m p Q : ℝ) :=
  ∃ c A ε σ : ℝ, 0 < c ∧ 0 < A ∧ 0 < ε ∧ 0 < σ ∧
    ∀ᶠ t : ℝ in atTop, ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
      v 0 < 0 → θ + 2*energy g x v ≤ 4*((v 0)^2+2*g*x) →
      A * (correction Q t)^σ ≤ speed g θ x v → speed g θ x v ≤ ε*t →
      c*(speed g θ x v)^(-Q)*t^(-(p-Q)) ≤ f t x v - barometric m g θ (energy g x v)

end ConeRate

namespace Slab

/-- The complex operator acts on continuous functions on a compact
space. Use the real value of the finite spectral radius. -/
abbrev Action (X : Type) [TopologicalSpace X] [CompactSpace X] :=
  C(X,ℂ) →L[ℂ] C(X,ℂ)

def rad {X : Type} [TopologicalSpace X] [CompactSpace X] (A : Action X) : ℝ := (spectralRadius ℂ A).toReal

/-- A realization of an integral operator on continuous functions.
Only measurability of each transition and integrability of the
nonnegative kernel are required in the integration variable. -/
structure Represents {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace Y] (μ : Measure Y) (p : X → Y → X) (k : X → Y → ℝ)
    (A : Action X) : Prop where
  sample : ∀ x, ∀ F : C(X,ℂ), Measurable (fun y => F (p x y))
  positive : ∀ x, ∀ᵐ y ∂μ, 0 ≤ k x y
  finite : ∀ x, Integrable (k x) μ
  apply : ∀ F : C(X,ℂ), ∀ x, A F x = ∫ y, (k x y : ℂ) * F (p x y) ∂μ

abbrev Site := Icc (0:ℝ) 1 × Direction
abbrev Draw := Direction × ℝ

def reflected (w : Direction) : Direction :=
  ⟨!₂[-w.val 0,w.val 1,w.val 2],by
    rw [Metric.mem_sphere,dist_zero_right]
    have hw : ‖w.val‖ = 1 := by simp
    have h : ‖(!₂[-w.val 0,w.val 1,w.val 2] : V)‖^2 = ‖w.val‖^2 := by
      have sqV (v : V) : ‖v‖^2 = v 0^2+v 1^2+v 2^2 := by
        simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,sq_abs,add_assoc]
      rw [sqV,sqV]
      change (-w.val 0)^2+(w.val 1)^2+(w.val 2)^2 = _
      rw [neg_sq]
    nlinarith [norm_nonneg (!₂[-w.val 0,w.val 1,w.val 2] : V)]⟩

def drawMeasure : Measure Draw := angular.prod (volume.restrict (Ioi 0))

/-- Length in the integration variable s is optical length divided by
the slab mass. The unfolded height increases on the outgoing leg. -/
def phase (x : Site) (y : Draw) :=
  (if 0 < y.1.val 0 then x.1.val else 2-x.1.val) - |y.1.val 0| * y.2

/-- An outgoing bottom contact counts for positive backward length only. -/
def contacts (x : Site) (y : Draw) : ℕ := ⌈-phase x y/2⌉₊

def folded (x : Site) (y : Draw) := phase x y + 2*(contacts x y : ℝ)

def clipped (t : ℝ) : Icc (0:ℝ) 1 :=
  ⟨max 0 (min t 1),le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

def previous (x : Site) (y : Draw) : Site :=
  if y.1.val 0 = 0 then (x.1,y.1) else
    (clipped (1-|1-folded x y|),
      if (folded x y ≤ 1 ↔ 0 < y.1.val 0) then y.1 else reflected y.1)

def scattering (q : ℝ) (v w : Direction) : ℝ :=
  let t := inner ℝ v.val w.val
  if 0 < t then 8 * t^(q-3) else 0

/-- Kernel of the operator divided by mass, so that the only
dependence on mass is exponential. The angular law is probability. -/
def density (α m q : ℝ) (x : Site) (y : Draw) :=
  scattering q x.2 y.1 * (1-α)^(contacts x y) * exp (-m*y.2)

abbrev Operators := ℝ → ℝ → ℝ → Action Site

def realizes (B : Operators) :=
  ∀ α ∈ Ioc (0:ℝ) 1, ∀ m : ℝ, 0 < m → ∀ q : ℝ, 2 < q →
    Represents drawMeasure previous (density α m q) (B α m q)

def physicalRadius (B : Operators) (α m q : ℝ) :=
  rad ((m : ℂ) • B α m q)

def raw (α m q : ℝ) (F : Site → ℂ) (x : Site) : ℂ :=
  ∫ y, (density α m q x y : ℂ) * F (previous x y) ∂drawMeasure

/-- The normalized operator is selected by its action on every continuous
function. Outside the parameter range where the formula is proved we
make no claim about this choice. -/
def slabNormalized (α m q : ℝ) : Action Site :=
  Classical.epsilon (fun A => Represents drawMeasure previous (density α m q) A)

def transfer (α m q : ℝ) : Action Site := (m:ℂ) • slabNormalized α m q

def slabRadius (α m q : ℝ) := physicalRadius slabNormalized α m q

/-- Scalar inputs from the operator argument in Proposition 11.1. -/
structure Curve (r : ℝ → ℝ) : Prop where
  pos : ∀ q, 2 < q → 0 < r q
  convex : ConvexOn ℝ (Ioi 2) (fun q => log (r q))
  decreasing : AntitoneOn r (Ioi 2)
  left_bound : ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Ioc (2 : ℝ) 3, c/(q-2) ≤ r q
  right : r 6 < 1

/-- The parameters are accommodation, mass, and power, in that order.
Each of these estimates is proved for slabRadius. -/
structure RadiusLaws (R : ℝ → ℝ → ℝ → ℝ) : Prop where
  curve : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ m, 0 < m → Curve (R a m)
  order : ∀ m, 0 < m → ∀ q, 2 < q → AntitoneOn (fun a => R a m q) (Ioc 0 1)
  lower : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ m, 0 < m → ∀ q, 2 < q →
    4/(q-2)*(1-a/(1-exp (-2*m))) ≤ R a m q
  angular : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ s : ℝ, s = 2*(a/8)/a →
    R a (a/8) 5 ≤ max (2*s - 2/3*s^3) (s + 2*s*log (1/s) + 1/3*s^3)
  thick : ∀ q ∈ Ioo (2 : ℝ) 6, ∀ᶠ m in atTop, 1 < R 1 m q
  small : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ q, 2 < q →
    Tendsto (fun m => R a m q) (𝓝[>] 0) (𝓝 0)
  mass_cont : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ q, 2 < q →
    ∀ m, 0 < m → ContinuousAt (fun x => R a x q) m

/-- Radius estimates and local passage through level one. -/
structure Spectrum (R : ℝ → ℝ → ℝ → ℝ) : Prop extends RadiusLaws R where
  sides : ∀ a ∈ Ioc (0:ℝ) 1, ∀ q ∈ Ico (5:ℝ) 6, ∀ m, 0 < m → R a m q = 1 →
    (∀ᶠ n in 𝓝[<] m, R a n q < 1) ∧ (∀ᶠ n in 𝓝[>] m, 1 < R a n q)

def qStar (r : ℝ → ℝ) : ℝ := Classical.epsilon fun q => q ∈ Ioo (2 : ℝ) 6 ∧ r q = 1

def mCrit (R : ℝ → ℝ → ℝ → ℝ) (a : ℝ) : ℝ :=
  Classical.epsilon fun m => 0 < m ∧ R a m 5 = 1

def initialMass (f : Gas) : ℝ := (totalMass f 0).toReal

def decay (R : ℝ → ℝ → ℝ → ℝ) (a m p t : ℝ) : ℝ :=
  if m < mCrit R a then t^(-(p-5)) else
    if m = mCrit R a then t^(-(p-5))*log t else t^(-(p-qStar (R a m)))

end Slab

namespace Shape
open Stability Isolated Metric

def size (u : State) := ∫ z, |u z| ∂space

/-- Normalization is used at finite positive size. It is zero at size zero. -/
def normed (u : State) : State := fun z => u z / size u

def deficit (u : State) : State := fun z => max (-u z) 0

def tail (u : State) (R : ℕ) := ∫ z in (closedBall (0:Point) R)ᶜ, |u z| ∂space

/-- Essential uniform convergence on every bounded set of phase space. -/
def onCompacts {ι : Type} (l : Filter ι) (u : ι → State) (v : State) : Prop :=
  ∀ (R : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in l, ∀ᵐ z ∂space,
    z ∈ closedBall (0:Point) R → |u i z - v z| ≤ ε

def localized {ι : Type} (l : Filter ι) (u : ι → State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ᶠ i in l, tail (u i) R < ε

def errorAt (f : Gas) (m g θ t : ℝ) : State :=
  fun z => f t z.1 z.2 - cloud m g θ 0 z

/-- Conservation and nonvanishing at late times. -/
structure Balanced (u : ℝ → State) : Prop where
  finite : ∀ᶠ t in atTop, Integrable (u t) space
  zero : ∀ᶠ t in atTop, ∫ z, u t z ∂space = 0
  nonzero : ∀ᶠ t in atTop, 0 < size (u t)

def massScale (p Q t : ℝ) : ℝ :=
  if Q < 5 then t^(-(p-5)) else if Q = 5 then t^(-(p-5))*log t else t^(-(p-Q))

/-- Rescale by the time rate. These local limits do not prescribe
the amplitude or the asymptotic value of the full distance. -/
def scaledClusters (u : ℝ → State) (p Q : ℝ) (v : State) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ (φ : ℕ → ℕ) (k : ℝ), StrictMono φ ∧ (5 < Q → 0 < k) ∧
      onCompacts atTop (fun n z => u (t (φ n)) z / massScale p Q (t (φ n)))
        (fun z => k * v z)

def weight (g θ q : ℝ) (z : Point) : ℝ := (1+2*energy g z.1 z.2/θ)^(-q/2)

end Shape

namespace Ancient
open Stability Isolated Metric

abbrev History := ℝ → State
abbrev Past := Set.Iic (0 : ℝ)

/-- Nonpositive width tests a fixed time, including the trace at zero. Positive
width tests a time interval ending at the given time. -/
structure Window where
  stop : Past
  width : ℝ
  area : Set Point
  measurable : MeasurableSet area

def clock (d : ℝ) : Measure ℝ :=
  if 0 < d then volume.restrict (Icc (-d) 0) else Measure.dirac 0

def spatial (u : History) (x : Window) (s : ℝ) : ℝ :=
  ∫ z in x.area, u (s+x.stop.val) z ∂space

def observe (u : History) (x : Window) : ℝ :=
  ∫ s, spatial u x s ∂clock x.width

def pastEq (u v : History) : Prop :=
  ∀ t : ℝ, t ≤ 0 → u t =ᵐ[space] v t

def fixed (D : State) : History := fun _ => D

/-- Signed linearization at the unit-temperature barometric gas.
Both polarizations of the gain are included, with angular probability. -/
def background (m x : ℝ) : V → ℝ := fun v => barometric m 1 1 (energy 1 x v)

abbrev Pair := V × Direction

def pairs : Measure Pair := (volume : Measure V).prod angular

def mixed (F G : V → ℝ) (v : V) (p : Pair) :=
  ‖v-p.1‖ * F ((1/2 : ℝ) • (v+p.1) + (‖v-p.1‖/2) • p.2.val) *
    G ((1/2 : ℝ) • (v+p.1) - (‖v-p.1‖/2) • p.2.val)

def collision (M D : V → ℝ) (v : V) :=
  (∫ p, mixed M D v p ∂pairs) + (∫ p, mixed D M v p ∂pairs) -
    M v * frequency D v - D v * frequency M v

structure FiniteTerms (M D : V → ℝ) (v : V) : Prop where
  left : Integrable (mixed M D v) pairs
  right : Integrable (mixed D M v) pairs
  rate : Integrable (fun w => ‖v-w‖ * D w)

def value (u : History) (a d s : ℝ) : V → ℝ :=
  fun v => u (d+s) (height 1 a s,v)

def ray (u : History) (a y z d : ℝ) (s : ℝ) := value u a d s (vel a y z s)

def fluxFinite (u : History) (d : ℝ) :=
  IntegrableOn (fun v : V => |v 0| * u d (0,v)) {v | v 0 < 0}

/-- For negative times, the incoming signed flux is integrable and
the outgoing values satisfy the linear wall law. -/
def reflection (α : ℝ) (u : History) (a y z d : ℝ) :=
  d < 0 → fluxFinite u d ∧
    u d (0,vel a y z 0) = (1-α) * u d (0,vel a y z (2*a)) +
      α * outgoing 1 (fun v => u d (0,v)) (vel a y z 0)

def onFlight (m : ℝ) (u : History) (a y z d : ℝ) :=
  ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → d+r ≤ 0 →
    AbsolutelyContinuousOnInterval (ray u a y z d) l r ∧
    ∀ᵐ s : ℝ, s ∈ Icc l r →
      let M := background m (height 1 a s)
      let D := value u a d s
      let v := vel a y z s
      FiniteTerms M D v ∧ HasDerivAt (ray u a y z d) (collision M D v) s

/-- Ancient solutions with a coherent terminal value. The flight law
includes the wall traces. Positive times never enter that law. -/
structure Linear (m α : ℝ) (u : History) : Prop where
  measurable : Measurable (Function.uncurry u)
  paths : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    reflection α u a y z d ∧ onFlight m u a y z d

def decayBound (q : ℝ) (u : History) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space,
    |u t z| ≤ C*(1+2*energy 1 z.1 z.2)^(-q/2)

def massLaw (b : ℝ) (u : History) :=
  ∀ᵐ t : ℝ, t < 0 → ∫ z, u t z ∂space = b

structure Member (m α q : ℝ) (u : History) : Prop extends Linear m α u where
  decay : decayBound q u
  nullMass : massLaw 0 u

/-- A stationary solution in spatial equivalence classes. The function u
carries the flight and wall traces. A pointwise modification of D on a
null set need not itself be absolutely continuous on flights. -/
def stationary (m α q : ℝ) (D : State) :=
  ∃ u, Member m α q u ∧ pastEq u (fixed D)

/-- Begin at a positive scale. The first velocity
ball is the one centered at L times (-1,3,1). -/
structure Grid where
  η : ℝ
  start : ℝ
  small : η ∈ Ioo (0:ℝ) 1
  pos : 0 < start

namespace Grid
variable (G : Grid)

def scale (n : ℕ) := G.start + (n:ℝ)

def box (n : ℕ) : Window where
  stop := ⟨(G.η-2)*G.scale n,
    mul_nonpos_of_nonpos_of_nonneg (by linarith [G.small.2]) (add_pos_of_pos_of_nonneg G.pos (Nat.cast_nonneg n)).le⟩
  width := 2*G.η*G.scale n
  area := Ioc (0 : ℝ) 1 ×ˢ closedBall (G.scale n • (!₂[-1,3,1] : V)) (G.η*G.scale n)
  measurable := measurableSet_Ioc.prod measurableSet_closedBall

end Grid

/-- Two profile estimates on the boxes at scale L. The leading
profile is bounded below on the box. The error carries a strictly
higher power. These estimates are independent of the solution. -/
structure BoxBounds (G : Grid) (P Z : State) (q σ : ℝ) : Prop where
  leading : Integrable P space
  error : Integrable Z space
  main_nonneg : ∀ᵐ z ∂space, 0 ≤ P z
  error_nonneg : ∀ᵐ z ∂space, 0 ≤ Z z
  gain : 0 < σ
  lower : ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ᵐ z ∂space, z ∈ (G.box n).area →
    c * G.scale n ^ (-q) ≤ P z
  upper : ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ᵐ z ∂space, z ∈ (G.box n).area →
    Z z ≤ C * G.scale n ^ (-q) * G.scale n ^ (-σ)

/-- The comparison function in the two collision argument. -/
def testGap (m α q : ℝ) (P Z : State) (X : History) :=
  (∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space, 0 ≤ X t z) ∧
    ∃ (u : History) (k a : ℝ), Member m α q u ∧ 0 ≤ a ∧ X = k • fixed P + a • fixed Z - u

/-- The target region has velocity centered at L times (-1,2,0).
Its time interval is adjacent to the terminal time. -/
def reaches (G : Grid) (ρ : ℝ) (X : History) (n : ℕ) (A : ℝ) :=
  ∀ t ∈ Ico (-ρ*G.scale n) 0, ∀ᵐ z ∂space,
    z.1 ≤ 20 → ‖z.2 - G.scale n • (!₂[-1,2,0] : V)‖ ≤ ρ*G.scale n →
      A ≤ X t z

def radius (z : Point) := ConeRate.speed 1 1 z.1 z.2

/-- Analytic inputs from the two-collision bound and the subsequent
propagation to lower energies. Constants multiplying the displayed positive terms
are uniform in the solution and the two comparison coefficients. The
downward bound here includes the terminal trace. -/
structure Propagation (G : Grid) (P Z : State) (m α q : ℝ) : Prop where
  data : ∃ ρ β c γ δ τ σ R : ℝ,
    0 < ρ ∧ 0 < β ∧ 0 < c ∧ 0 < γ ∧ 0 < δ ∧ 0 < τ ∧ 0 < σ ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ z ∂space, radius z ≤ R → P z ≤ B * Z z) ∧
    (∀ X, testGap m α q P Z X → ∃ K : ℝ,
      ∀ᶠ n in atTop, reaches G ρ X n
        (c * (observe X (G.box n) / G.scale n ^ 4) -
          K * G.scale n ^ (-β) * G.scale n ^ (-q))) ∧
    (∀ X, testGap m α q P Z X → ∀ A : ℝ, 0 < A → A < 1 →
      ∃ b C : ℝ, 0 ≤ b ∧ ∀ᶠ n in atTop,
        reaches G ρ X n (A * G.scale n ^ (-q)) →
        ∀ t ∈ Icc (-τ * G.scale n) 0, ∀ᵐ z ∂space,
          R ≤ radius z → radius z ≤ δ * G.scale n →
          γ*A*P z - b*Z z - C * radius z ^ (σ-q) * G.scale n ^ (-σ) ≤ X t z)

def within (u : History) (P Z : State) (k a : ℝ) :=
  ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space, |u t z| ≤ k * P z + a * Z z

/-- Remaining analytic estimates for the first comparison, for
the uniform bound independent of a, and for the propagation step. -/
structure Comparison (G : Grid) (P Z : State) (m α q σ : ℝ) : Prop
    extends BoxBounds G P Z q σ, Propagation G P Z m α q where
  first_bound : ∀ u, Member m α q u → ∃ C : ℝ, 0 ≤ C ∧ within u P Z C C
  uniform : ∃ C : ℝ, 0 < C ∧ ∀ u, Member m α q u → ∀ a : ℝ, 1 ≤ a →
    within u P Z 1 a → ∀ t : ℝ, t ≤ 0 → ∀ᵐ z ∂space, |u t z| ≤ C * Shape.weight 1 1 q z

/-- The single-flight bound on a remainder whose leading coefficient
can be made arbitrarily small. It includes bounded energies. -/
def finalEstimate (m α q : ℝ) (P Z : State) :=
  ∀ u, Member m α q u →
    (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 ≤ a ∧ within (u-fixed P) P Z ε a) →
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ a : ℝ, 0 ≤ a →
        within (u-fixed P) P Z ε a →
          within (u-fixed P) P Z ε ((1-δ)*a+K)

/-- With the comparison estimates and a faster error profile,
the remainder bound fixes the unit leading coefficient. Stationarity is equality in spatial a.e. classes. -/
def normalized (m α q : ℝ) (P Z D : State) :=
  stationary m α q D ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂space, |D z - P z| ≤ C * Z z

/-- For positive σ the last-flight error decays at a faster power. -/
def fastError (q σ : ℝ) (Z : State) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂space, Z z ≤ C * radius z ^ (-q) * radius z ^ (-σ)

/-- Conservation for the linear problem, proved in LinearMass. -/
def conserves (m α : ℝ) :=
  ∀ D, Linear m α D → ∀ r : ℝ, 5 < r → decayBound r D → ∃ b : ℝ, massLaw b D

def rigid (m α q : ℝ) :=
  ∀ r : ℝ, max 5 q < r → ∀ D, Member m α r D → pastEq D 0

open Shape Rates Slab Versions

/-- Cauchy on each bounded open strip, in the essential supremum.
Neither a candidate limit nor any trace value is specified. -/
def stripCauchy (U : ℕ → History) :=
  ∀ T K ε : ℝ, 0 < T → 0 < K → 0 < ε → ∃ N : ℕ,
    ∀ i ≥ N, ∀ j ≥ N, ∀ᵐ s : ℝ, s ∈ Ioo (-T) 0 → ∀ᵐ z ∂space,
      energy 1 z.1 z.2 ≤ K → |U i s z - U j s z| ≤ ε

def rescaled (f : Gas) (m p q : ℝ) (τ : ℕ → ℝ) (n : ℕ) : History :=
  fun s z => errorAt f m 1 1 (τ n+s) z / massScale p q (τ n)

def compactPast (f : Gas) (m p q : ℝ) :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ stripCauchy (rescaled f m p q (t ∘ φ))

/-- Convergence of the rescaled solution at each fixed time in the past,
including the terminal trace. -/
def tracks (u : History) (p q : ℝ) (t : ℕ → ℝ) (D : History) :=
  ∀ s : ℝ, s ≤ 0 → onCompacts atTop
    (fun n z => u (t n+s) z / massScale p q (t n)) (D s)

/-- The conclusion after passing to the linearized equation.
No mass, decay, direction or sign of the limit is included. -/
def extraction (u : History) (m α p q : ℝ) :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ (φ : ℕ → ℕ) (D : History), StrictMono φ ∧ Linear m α D ∧ tracks u p q (t ∘ φ) D

def interiorFlight (m : ℝ) (u : History) (a y z d : ℝ) :=
  ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → d+r < 0 →
    AbsolutelyContinuousOnInterval (ray u a y z d) l r ∧
    ∀ᵐ s : ℝ, s ∈ Icc l r →
      let M := background m (height 1 a s)
      let D := value u a d s
      let v := vel a y z s
      FiniteTerms M D v ∧ HasDerivAt (ray u a y z d) (collision M D v) s

/-- The open past, without a terminal trace. The weighted bound and
mass constraint need hold only at almost every negative time. -/
structure OpenMember (m α q : ℝ) (u : History) : Prop where
  measurable : Measurable (Function.uncurry u)
  paths : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    reflection α u a y z d ∧ interiorFlight m u a y z d
  decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t : ℝ, t < 0 → ∀ᵐ z ∂space,
    |u t z| ≤ C*(1+2*energy 1 z.1 z.2)^(-q/2)
  nullMass : massLaw 0 u

/-- For positive σ the error relative to P is of strictly faster
order than the power q. This normalization does not prescribe the integral of |D|. -/
def asymptotic (q σ : ℝ) (P D : State) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂space,
    |D z - P z| ≤ C * radius z ^ (-q) * radius z ^ (-σ)

/-- A gas in unit variables. Global weighted control,
the pointwise estimates, the incoming lower bound when needed and
compactness on open time intervals are explicit inputs. -/
structure GasData (f : Gas) (m α p q : ℝ) : Prop where
  global_bound : Global f 1 1 α p
  mass : m = initialMass f
  floor : ∃ c : ℝ, 0 < c ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
    c * (1+2*energy 1 x v/1)^(-p/2) ≤ f 0 x v
  pointwise : Pointwise f 1 1 m p q
  lower : 5 ≤ q → ConeRate.incoming_cone f 1 1 m p q
  compact : compactPast f m p q

end Ancient

namespace ReturnUnits
open Stability Isolated Column.Units Slab Versions

/-- The normalized coordinates (x,v) correspond to (b² x/g,b v)
when the wall temperature is b². -/
def expand (g b : ℝ) (D : State) : State :=
  fun z => b^5/g * D (b^2/g*z.1,b • z.2)

/-- Inputs on a physical solution and on its unit-variable version.
The constant b is the square root of the temperature. -/
structure PhysicalData (f : Gas) (g b m α p q : ℝ) : Prop where
  global_bound : Global f g (b^2) α p
  mass : m = initialMass f
  floor : ∃ c : ℝ, 0 < c ∧ ∀ᵐ x : ℝ, 0 < x → ∀ᵐ v : V,
    c*(1+2*energy g x v/b^2)^(-p/2) ≤ f 0 x v
  pointwise : Rates.Pointwise (convertGas g b f) 1 1 m p q
  lower : 5 ≤ q → ConeRate.incoming_cone (convertGas g b f) 1 1 m p q
  compact : Ancient.compactPast (convertGas g b f) m p q

end ReturnUnits

namespace Temperature

/-- Density, mean velocity and temperature at one fixed time and height.
The conclusion includes positivity of density and integrability for
all three fields at almost every height at sufficiently late times. -/
def rho (F : V → ℝ) := ∫ v, F v
def drift (F : V → ℝ) : V := (rho F)⁻¹ • ∫ v : V, F v • v
def thermal (F : V → ℝ) := (∫ v : V, ‖v - drift F‖^2 * F v) / (3 * rho F)
def law (g θ m x : ℝ) := m*g/θ * exp (-(g/θ)*x)

end Temperature

-- End of shared definitions

def atten (f : Gas) (g a y z d l r : ℝ) : ℝ :=
  exp (- (∫ u in l..r, loss f g a y z d u) / g)

/-- Duhamel's formula on any subinterval of a flight at nonnegative times.
The wall values are the endpoint traces. -/
def Flight (f : Gas) (g a y z d : ℝ) : Prop :=
  ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 2*a → 0 ≤ d+l →
    IntervalIntegrable (loss f g a y z d) volume l r ∧
    traceVal f g a y z d r =
      atten f g a y z d l r * traceVal f g a y z d l +
      (∫ u in l..r, atten f g a y z d u r *
        gain (slice f g a d u) (vel a y z u)) / g

/-- The essential bound, in physical height and velocity, with gravity g.
Using 1 + 2E instead of 1 + 2E/θ changes the finite constant. -/
def Envelope (f : Gas) (g p S : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x : ℝ, 0 < x → ∀ᵐ w : V,
    f t x w ≤ S * (1 + 2*g*x + ‖w‖ ^ 2) ^ (-p/2)

/-- Equations and bounds used for the slow relaxation estimates. -/
structure BoundedSolution (f : Gas) (g θ α p S : ℝ) : Prop where
  gravity : 0 < g
  temp : 0 < θ
  accommodation : α ∈ Ioc (0 : ℝ) 1
  power : 6 < p
  size : 0 < S
  measurable : Measurable (fun q : (ℝ × ℝ) × V => f q.1.1 q.1.2 q.2)
  nonneg : ∀ t x v, 0 ≤ f t x v
  bound : Envelope f g p S
  mild : ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ d : ℝ,
    Flight f g a y z d ∧ Wall f g θ α a y z d

/-- The value of the density at time t in flight coordinates. -/
def onShell (f : Gas) (g t a y z u : ℝ) : ℝ :=
  f t (height g a u) (vel a y z u)

/-- The L¹ distance in the coordinates (a,y,z,u). For fixed (y,z), the
Jacobian from (a,u) to (height,vertical velocity) has absolute value a/g. -/
def distance (f : Gas) (g θ m t : ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ z : ℝ, ∫⁻ u in Ioo 0 (2*a),
    ENNReal.ofReal (a/g * |onShell f g t a y z u - barometric m g θ (shell a y z)|)

/-- Initial lower envelope in the interior of almost every flight. -/
def InitialFloor (f : Gas) (g : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ᵐ a : ℝ, 0 < a → ∀ᵐ y : ℝ, ∀ᵐ z : ℝ, ∀ᵐ u : ℝ,
    u ∈ Ioo 0 (2*a) → b (shell a y z) ≤ onShell f g 0 a y z u

end
end Column
