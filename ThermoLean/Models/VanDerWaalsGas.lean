module

public import ThermoLean.Relations.EulerRelation
public import ThermoLean.Mathematics
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Entropy fundamental relation of the ideal van der Waals fluid

The entropy of an ideal van der Waals fluid from the equations of state and the
molar entropy differential.

## i. Overview

`vanDerWaalsEntropyFormula` proves
`S = N[s₀ + cR ln((u+a/v)/(u₀+a/v₀)) + R ln((v-b)/(v₀-b))]` for subsystem `i`
with one chemical component. The entropy function `S` is `entropyFundamentalRelation h2 i`
supplied by Postulate II. Here `N` is the mole number of component `0`, `u = U/N` is molar
internal energy, and `v = V/N` is molar volume. In this formula, quantities without subscripts
are evaluated at `state`. A subscript `₀` denotes evaluation at the reference state `state₀`,
and `s₀ = S₀/N₀` is the reference molar entropy. The two states may have different mole numbers.

For the total entropy formula and its molar form, we assume Postulates II and III, the
mechanical equation `P = RT/(v-b) - a/v²`, and the caloric equation `1/T = cR/(u+a/v)`
throughout `interior (D i)`, with fixed real constants `a`, `b`, `c`, and `R`. We additionally
assume that the interior is preconnected and that every state in the interior belongs to
`admissibleDomain a b`. This domain requires `N > 0`, `v > 0`, `v-b > 0`, and `u+a/v > 0`;
internal energy itself may be negative. We also assume that `state` and `state₀` belong to
the interior. The entropy formulas use the differentiability of entropy supplied by
Postulate III.

`molarEntropyDifferential` proves `ds = (1/T) du + (P/T) dv` at `state`, where `s = S/N`.
The proof first differentiates `S/N`, `U/N`, and `V/N` using the quotient rule and
`entropyTotalDifferential`. The proof then uses `eulerRelation` to cancel the coefficient
of `dN`. The lemma assumes `N ≠ 0` at `state` and requires no additional differentiability
assumptions on temperature, pressure, or the chemical potential.

The compatibility lemmas describe the restrictions that the mechanical equation places
on the derivatives of `1/T`. These lemmas additionally assume that entropy is `C²` at
`state`. First, `inverseTemperature_pressure_compatibility` uses symmetry of the second
derivative of entropy to prove `∂(1/T)/∂v = ∂(P/T)/∂u` at fixed mole number. Next,
`inverseTemperature_compatibilityPDE` substitutes the mechanical equation to obtain
`∂(1/T)/∂v = -(a/v²) ∂(1/T)/∂u`. Finally,
`inverseTemperature_reciprocalCoordinates` expresses this equality in the coordinates
`x = 1/v` and `y = u/a`, where the two partial derivatives of `1/T` are equal.
The caloric equation `1/T = cR/(u+a/v)` is a separate model assumption, rather than a
uniquely determined consequence of these derivative equalities.

`vanDerWaalsMolarEntropyFormula` proves
`s = s₀ + cR ln((u+a/v)/(u₀+a/v₀)) + R ln((v-b)/(v₀-b))`.
The proof first defines `G = cR ln(u+a/v) + R ln(v-b)`. The proof then uses
`vanDerWaalsMolarEntropyDifferential` and `logarithmicEntropyDifferential` to show that
`s` and `G` have equal total differentials throughout the interior. Next, the proof applies
`integrate_from_reference_state` to obtain `s - s₀ = G state - G state₀`. Substituting
the definition of `G` and rewriting differences of logarithms as logarithms of ratios
gives the stated formula.

`vanDerWaalsEntropyFormula` then multiplies the molar entropy by `N` to obtain the total
entropy formula. Finally, `entropy_eq_callen` combines the logarithms to obtain Callen's
form `S = NR ln[(v-b)(u+a/v)^c] + N s_const`, with one constant `s_const` throughout the
interior. The lemma names this constant `s₀`; the constant equals
`S₀/N₀ - cR ln(u₀+a/v₀) - R ln(v₀-b)` and generally differs from the reference molar entropy.

## ii. Key results

- `pressureOverTemperature` proves `P/T = R/(v-b) - (a/v²)(1/T)` from the mechanical equation.
- `molarEntropyDifferential` proves `ds = (1/T) du + (P/T) dv` when `N ≠ 0` at `state`.
- `inverseTemperature_pressure_compatibility` proves
  `∂(1/T)/∂v = ∂(P/T)/∂u` at fixed mole number, assuming `C²` entropy at `state`.
- `inverseTemperature_compatibilityPDE` proves
  `∂(1/T)/∂v = -(a/v²) ∂(1/T)/∂u` from the mechanical equation throughout the interior,
  assuming `C²` entropy and nonzero `v` and `v-b` at `state`.
- `inverseTemperature_reciprocalCoordinates` proves equality of the derivatives of `1/T`
  with respect to `x = 1/v` and `y = u/a`, under the compatibility assumptions and with
  `N`, `v`, `a`, and `v-b` nonzero at `state`.
- `thermalEquationOfState` proves `P/T = R/(v-b) - acR/(uv²+av)` from the mechanical and
  caloric equations, with `v` and `u+a/v` nonzero at `state`.
- `vanDerWaalsMolarEntropyDifferential` proves
  `ds = [cR/(u+a/v)] du + [R/(v-b) - (a/v²)cR/(u+a/v)] dv`
  from the mechanical and caloric equations, with `N ≠ 0` at `state`.
- `logarithmicEntropyDifferential` proves that `G = cR ln(u+a/v) + R ln(v-b)` has
  differential `dG = [cR/(u+a/v)] du + [R/(v-b) - (a/v²)cR/(u+a/v)] dv`,
  with `N`, `v`, `v-b`, and `u+a/v` nonzero at `state`.
- `vanDerWaalsMolarEntropyFormula` proves
  `s = s₀ + cR ln((u+a/v)/(u₀+a/v₀)) + R ln((v-b)/(v₀-b))`.
- `vanDerWaalsEntropyFormula` proves
  `S = N[s₀ + cR ln((u+a/v)/(u₀+a/v₀)) + R ln((v-b)/(v₀-b))]`.
- `entropy_eq_callen` proves that one constant gives
  `S = NR ln[(v-b)(u+a/v)^c] + N s_const` throughout the interior.

## iii. Table of contents

- A. Molar quantities and the entropy differential
- B. Compatibility of the mechanical equation with entropy
- C. The caloric equation and `P/T`
- D. Total and molar entropy in terms of a reference state

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985. [ref: callen_thermodynamics]

* Section 3.5, p. 74, Eq. (3.41): the mechanical van der Waals equation.
* Section 3.5, p. 75, Eqs. (3.42)–(3.43): `P/T` from the mechanical equation and the
  sought dependence of `1/T` on `u` and `v`.
* Section 3.5, p. 75, Eqs. (3.44)–(3.45): the molar entropy differential and equality
  of the mixed second derivatives of molar entropy.
* Section 3.5, p. 76, Eqs. (3.46)–(3.48): compatibility of the equations of state and
  equality of the derivatives of `1/T` in the coordinates `1/v` and `u/a`.
* Section 3.5, p. 76, Eqs. (3.49)–(3.50): the caloric equation and the resulting
  expression for `P/T`.
* Section 3.5, p. 76, Eq. (3.51): total entropy with one integration constant.
-/

@[expose] public section

noncomputable section

namespace Thermodynamics.VanDerWaalsGas

open ContinuousLinearMap
open scoped Topology BigOperators

/-!
## A. Molar quantities and the entropy differential
-/

-- `U`, `V`, and `N` denote internal energy, volume, and the mole number of component `0`
-- as functions of the equilibrium state. `d f state` is the total differential of `f`
-- at `state`, expressed as a continuous linear map.
local notation "U" => (EquilibriumState.U : EquilibriumState 1 → ℝ)
local notation "V" => (EquilibriumState.V : EquilibriumState 1 → ℝ)
local notation "N" => (fun st : EquilibriumState 1 => EquilibriumState.N st 0)
local notation "d" => fderiv ℝ

/-- `molarEnergy` gives the molar internal energy `u = U/N` at `state`. -/
abbrev molarEnergy (state : EquilibriumState 1) : ℝ := U state / N state

/-- `molarVolume` gives the molar volume `v = V/N` at `state`. -/
abbrev molarVolume (state : EquilibriumState 1) : ℝ := V state / N state

local notation "u" => molarEnergy
local notation "v" => molarVolume

/-- `admissibleDomain a b` consists of states with `N > 0`, `v > 0`, `v-b > 0`,
and `u+a/v > 0`. The last two inequalities make the arguments of the logarithms
in the entropy formula positive. These conditions allow negative internal energy. -/
def admissibleDomain (a b : ℝ) : Set (EquilibriumState 1) :=
  {state | 0 < N state ∧ 0 < v state ∧
    0 < v state - b ∧ 0 < u state + a / v state}

-- We consider `n` subsystems with one chemical component, where `D i` is the admissible
-- domain of subsystem `i`. We assume Postulates II (`h2`) and III (`h3`).
variable {n : ℕ} {D : Fin n → Set (EquilibriumState 1)}
    (h2 : Postulate2 (D := D))
    (h3 : Postulate3 (D := D) h2.entropy (entropyFundamentalRelation h2))
    (i : Fin n)

-- For subsystem `i`, `S`, `T`, and `P` denote entropy, temperature, and pressure
-- as functions of the equilibrium state. `s` denotes molar entropy `S/N`.
local notation "S" => entropyFundamentalRelation h2 i
local notation "T" => temperature h2 i
local notation "P" => pressure h2 i
local notation "s" => (fun st : EquilibriumState 1 => S st / N st)

-- `a`, `b`, `c`, and `R` are fixed real constants. `h_interior` assumes that
-- the current state `state` belongs to `interior (D i)`.
variable (a b c R : ℝ) (state : EquilibriumState 1)
    (h_interior : state ∈ interior (D i))

include h3 h_interior in
/-- `pressureOverTemperature` proves `P/T = R/(v-b) - (a/v²)(1/T)` at `state`
from `P = RT/(v-b) - a/v²` (Callen, Eqs. (3.41)–(3.42)).
The proof divides the mechanical equation by the positive temperature at `state`. -/
lemma pressureOverTemperature
    (h_pressure : P state = R * T state / (v state - b) - a / v state ^ 2) :
    P state / T state =
      R / (v state - b) - (a / v state ^ 2) * (1 / T state) := by
  -- `hT` proves `T state ≠ 0` using `temperature_pos` and `ne_of_gt`.
  have hT := ne_of_gt (temperature_pos h2 h3 i state h_interior)
  -- `rw` substitutes `h_pressure`, distributes division over subtraction, and cancels
  -- the temperature in the first term. `ring` arranges the second term as required.
  rw [h_pressure, sub_div, div_right_comm, mul_div_cancel_right₀ _ hT]
  ring

include h3 h_interior in
/-- `molarEntropyDifferential` proves `ds = (1/T) du + (P/T) dv` at `state`,
where `s = S/N`, assuming `N state ≠ 0` (Callen, Eq. (3.44)).
The proof differentiates `S/N`, `U/N`, and `V/N` using the quotient rule, then uses
Euler's relation to cancel the coefficient of `dN`. The lemma requires no additional
differentiability assumptions on temperature, pressure, or the chemical potential. -/
lemma molarEntropyDifferential (hN : N state ≠ 0) :
    d s state = (1 / T state) • d u state + (P state / T state) • d v state := by
  -- `hS` obtains differentiability of entropy from Postulate III.
  have hS := h3.differentiable.subsystem i state h_interior
  -- `hT` proves that temperature is nonzero at `state`.
  have hT := ne_of_gt (temperature_pos h2 h3 i state h_interior)
  -- `hEuler` obtains Euler's relation. `Fin.sum_univ_one` reduces the chemical-potential
  -- sum in `hEuler` to the single component `0`.
  have hEuler := eulerRelation h2 h3 i state h_interior
  simp only [Fin.sum_univ_one] at hEuler
  -- `simp_differential` applies the quotient rule to `S/N`, `U/N`, and `V/N` and
  -- substitutes `entropyTotalDifferential` for `dS`.
  simp_differential [entropyTotalDifferential h2 h3 i state h_interior, Fin.sum_univ_one]
  -- `rw` substitutes Euler's relation. `field_simp` clears the denominators, and
  -- `ring` proves the equality, including cancellation of the coefficient of `dN`.
  rw [hEuler]
  field_simp [hN, hT]
  ring

/-!
## B. Compatibility of the mechanical equation with entropy

The compatibility lemmas prove restrictions on the derivatives of `1/T` that follow
from the mechanical equation and symmetry of the second derivative of entropy
(Callen, Eqs. (3.45)–(3.48)). For these results, we additionally assume that entropy
is `C²` at `state`. The entropy formulas in section D do not use this assumption.
-/

section Compatibility

-- `h_smooth` assumes that entropy is twice continuously differentiable at `state`.
variable (h_smooth : ContDiffAt ℝ 2 (entropyFundamentalRelation h2 i) state)

-- Function quotients `1 / T` and `P / T` are evaluated pointwise at each state.
-- `eU` changes internal energy while holding volume and mole number fixed;
-- `eV` changes volume while holding internal energy and mole number fixed.
local notation "eU" => (⟨1, 0, 0⟩ : EquilibriumState 1)
local notation "eV" => (⟨0, 1, 0⟩ : EquilibriumState 1)

include h_smooth in
/-- `differentiableAt_inverseTemperature` proves that `1/T` is differentiable at
`state`, assuming `C²` entropy there. The proof writes `1/T` as the energy partial
derivative of entropy and uses differentiability of that partial derivative. -/
private lemma differentiableAt_inverseTemperature :
    DifferentiableAt ℝ (1 / T) state := by
  -- `simp` unfolds temperature and cancels the two reciprocals, leaving the energy
  -- partial derivative of entropy. `fun_prop` uses `h_smooth` to prove differentiability.
  simp only [one_div, Pi.inv_def, temperature, inv_inv]
  fun_prop

include h3 h_interior h_smooth in
/-- `inverseTemperature_pressure_compatibility` proves
`∂(1/T)/∂v = ∂(P/T)/∂u` at fixed mole number, assuming `C²` entropy at `state`
(Callen, Eq. (3.46)). When `N ≠ 0`, the vectors `N eV` and `N eU` describe unit
changes in molar volume and molar internal energy, respectively, with the other molar
quantity and `N` fixed. The equality of differential evaluations also holds at `N = 0`.
The proof uses symmetry of the second derivative of entropy. -/
lemma inverseTemperature_pressure_compatibility :
    d (1 / T) state (N state • eV) = d (P / T) state (N state • eU) := by
  -- `h_pressure_coefficient` proves `(P / T) st = d S st eV` at each interior state
  -- by cancelling the nonzero temperature in the definition of pressure.
  have h_pressure_coefficient : ∀ st ∈ interior (D i),
      (P / T) st = d S st eV := by
    intro st hst
    exact mul_div_cancel_left₀ _ (ne_of_gt (temperature_pos h2 h3 i st hst))
  -- `fderiv_eq_of_eqOn` replaces `d(P/T)` with the differential of the volume partial
  -- derivative of entropy, using equality throughout the open interior.
  rw [fderiv_eq_of_eqOn h_pressure_coefficient h_interior]
  -- `simp` writes `1/T` as the energy partial derivative of entropy and moves the
  -- factors of `N` outside the differential evaluations.
  simp only [one_div, Pi.inv_def, temperature, inv_inv, map_smul, smul_eq_mul]
  -- `congrArg` reduces the goal to equality before multiplication by `N`.
  -- `simp_differential` differentiates the two entropy coefficients, and
  -- `h_smooth.isSymmSndFDerivAt` supplies symmetry of the second derivative.
  apply congrArg (fun z : ℝ => N state * z)
  simp_differential []
  simpa using (h_smooth.isSymmSndFDerivAt (by simp)).eq eV eU

section MechanicalEquation

-- `h_pressure` assumes the mechanical equation throughout `interior (D i)`.
-- `hv` and `hvb` assume nonzero `v` and `v-b` at `state`.
variable
    (h_pressure : ∀ st ∈ interior (D i),
      pressure h2 i st = R * temperature h2 i st / (v st - b) - a / v st ^ 2)
    (hv : v state ≠ 0) (hvb : v state - b ≠ 0)

include h3 h_interior h_smooth h_pressure hv hvb in
/-- `pressureOverTemperature_energyDerivative` proves
`d(P/T)(eU) = -(a/v²) d(1/T)(eU)` at `state` from the mechanical equation
throughout the interior, assuming `C²` entropy and nonzero `v` and `v-b` at `state`.
The proof differentiates the expression for `P/T` in Callen, Eq. (3.42), and evaluates
the differential on `eU`. The terms containing `dv(eU)` vanish. -/
private lemma pressureOverTemperature_energyDerivative :
    d (P / T) state eU = -(a / v state ^ 2) * d (1 / T) state eU := by
  -- `hN` obtains `N state ≠ 0` from the assumption `v state ≠ 0`.
  have hN : N state ≠ 0 := (div_ne_zero_iff.mp hv).2
  -- `h_inverseTemperature` obtains differentiability of `1/T` from `h_smooth`.
  have h_inverseTemperature := differentiableAt_inverseTemperature h2 i state h_smooth
  -- `h_vU` proves `dv(eU) = 0`: changing internal energy at fixed volume and
  -- mole number leaves `v = V/N` unchanged.
  have h_vU : d v state eU = 0 := by
    simp_differential []
    simp
  -- `h_model` uses `pressureOverTemperature` to express `P/T` throughout the interior.
  have h_model : ∀ st ∈ interior (D i),
      (P / T) st = R / (v st - b) - (a / v st ^ 2) * (1 / T) st := by
    intro st hst
    exact pressureOverTemperature h2 h3 i a b R st hst (h_pressure st hst)
  -- `fderiv_eq_of_eqOn` replaces `P/T` by the expression in `h_model` before
  -- differentiation. `simp_differential` differentiates that expression and uses
  -- `h_vU` to remove the terms containing `dv(eU)`.
  rw [fderiv_eq_of_eqOn h_model h_interior]
  simp_differential [h_vU]

include h3 h_interior h_smooth h_pressure hv hvb in
/-- `inverseTemperature_compatibilityPDE` proves
`∂(1/T)/∂v = -(a/v²) ∂(1/T)/∂u` at fixed mole number (Callen, Eq. (3.47)).
The proof combines `inverseTemperature_pressure_compatibility` with
`pressureOverTemperature_energyDerivative`. The lemma assumes the mechanical equation
throughout the interior, `C²` entropy at `state`, and nonzero `v` and `v-b` at `state`.
The lemma does not assume the caloric equation. -/
lemma inverseTemperature_compatibilityPDE :
    d (1 / T) state (N state • eV) =
      -(a / v state ^ 2) * d (1 / T) state (N state • eU) := by
  -- `rw` uses `inverseTemperature_pressure_compatibility` to replace the derivative
  -- of `1/T` with respect to molar volume by the derivative of `P/T` with respect
  -- to molar internal energy.
  rw [inverseTemperature_pressure_compatibility h2 h3 i state h_interior h_smooth]
  -- `simp` moves the factors of `N` outside the differential evaluations.
  simp only [map_smul, smul_eq_mul]
  -- `rw` substitutes `pressureOverTemperature_energyDerivative`, and `ring`
  -- rearranges the scalar factors.
  rw [pressureOverTemperature_energyDerivative h2 h3 i a b R state
    h_interior h_smooth h_pressure hv hvb]
  ring

/-- The differential of a map given in product coordinates can be converted to an
equilibrium-state variation by applying `(stateIso r).symm` to its value on a direction. -/
private lemma fderiv_fromProduct (r : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ × ℝ × (Fin r → ℝ)) (x y : E) :
    fderiv ℝ (fun z => (stateIso r).symm (f z)) x y = (stateIso r).symm (fderiv ℝ f x y) := by
  exact DFunLike.congr_fun ((stateIso r).symm.toContinuousLinearEquiv.comp_fderiv (f := f)) y

include h3 h_interior h_smooth h_pressure in
/-- `inverseTemperature_reciprocalCoordinates` proves that the partial derivatives
of `1/T` with respect to `x = 1/v` and `y = u/a` are equal at the coordinate point
`(1/v, u/a)` corresponding to `state` (Callen, Eq. (3.48)).
The map `Φ(x,y) = (Na y, N/x, N)` keeps the mole number fixed. The proof applies
the chain rule to `(1 / T) ∘ Φ` and uses `inverseTemperature_compatibilityPDE`.
The lemma assumes the mechanical equation throughout the interior, `C²` entropy
at `state`, and nonzero `N`, `v`, `a`, and `v-b` at `state`. -/
lemma inverseTemperature_reciprocalCoordinates
    (hN : N state ≠ 0) (hv : v state ≠ 0) (ha : a ≠ 0)
    (hvb : v state - b ≠ 0) :
    let Φ : ℝ × ℝ → EquilibriumState 1 :=
      fun coordinates =>
        (stateIso 1).symm (N state * a * coordinates.2, N state / coordinates.1, state.N)
    d ((1 / T) ∘ Φ) (1 / v state, u state / a) (1, 0) =
      d ((1 / T) ∘ Φ) (1 / v state, u state / a) (0, 1) := by
  intro Φ
  let point : ℝ × ℝ := (1 / v state, u state / a)
  -- `h_state` proves that `Φ point` is the original state by substituting `u = U/N`
  -- and `v = V/N` and cancelling the nonzero factors.
  have h_state : Φ point = state := by
    apply (EquilibriumState.toProduct 1).injective
    change (N state * a * (u state / a), N state / (1 / v state), state.N) =
      (U state, V state, state.N)
    dsimp [molarEnergy, molarVolume]
    congr 1 <;> field_simp [hN, ha]
  -- `hx` proves that the first coordinate `1/v` is nonzero.
  have hx : point.1 ≠ 0 := div_ne_zero one_ne_zero hv
  -- `h_inverseTemperature` obtains differentiability of `1/T` at `state`.
  have h_inverseTemperature := differentiableAt_inverseTemperature h2 i state h_smooth
  -- `simp_differential` applies the chain rule to `(1 / T) ∘ Φ` at `point`.
  -- The differential of `Φ` sends `(1,0)` to `-v² N eV` and `(0,1)` to `a N eU`.
  simp_differential [Φ, point, h_state, fderiv_fromProduct]
  -- `h` multiplies `inverseTemperature_compatibilityPDE` by `-v²`.
  have h := congrArg (fun z : ℝ => -(v state)^2 * z)
    (inverseTemperature_compatibilityPDE h2 h3 i a b R state
      h_interior h_smooth h_pressure hv hvb)
  -- `simp` moves the scalar factors into the differential arguments in `h`.
  simp only [← smul_eq_mul, ← map_smul] at h
  -- In product coordinates, the energy and volume directions are the first two unit vectors.
  have heU : (stateIso 1) eU = (1, 0, 0) := rfl
  have heV : (stateIso 1) eV = (0, 1, 0) := rfl
  -- Compare the two variations in product coordinates and cancel the nonzero denominators.
  convert h using 1 <;> congr 1 <;> apply (stateIso 1).injective <;>
    simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, heU, heV] <;> ext <;>
    simp [smul_eq_mul] <;> field_simp [hN, (div_ne_zero_iff.mp hv).1]

end MechanicalEquation

end Compatibility

/-!
## C. The caloric equation and `P/T`

The hypothesis `h_energy` assumes `1/T = cR/(u+a/v)` (Callen, Eq. (3.49)).
This caloric equation is an additional model assumption. `thermalEquationOfState`
substitutes the caloric equation into `pressureOverTemperature` to express `P/T`
in terms of `u` and `v`.
-/

include h3 h_interior in
/-- `thermalEquationOfState` proves `P/T = R/(v-b) - acR/(uv²+av)` at `state`
from the mechanical and caloric equations, assuming nonzero `v` and `u+a/v`
at `state` (Callen, Eq. (3.50)). The proof substitutes `h_energy` into
`pressureOverTemperature` and simplifies the second term. -/
lemma thermalEquationOfState
    (h_pressure : P state = R * T state / (v state - b) - a / v state ^ 2)
    (h_energy : 1 / T state = c * R / (u state + a / v state))
    (hv : v state ≠ 0) (hq : u state + a / v state ≠ 0) :
    P state / T state =
      R / (v state - b) - a * c * R / (u state * v state ^ 2 + a * v state) := by
  -- `rw` substitutes `pressureOverTemperature`, then the caloric equation `h_energy`.
  rw [pressureOverTemperature h2 h3 i a b R state h_interior h_pressure, h_energy]
  -- `congr 1` reduces the goal to equality of the second terms, and `field_simp`
  -- combines the denominators into `uv² + av`.
  congr 1
  field_simp [div_ne_zero_iff.mp hv]

/-!
## D. Total and molar entropy in terms of a reference state

`vanDerWaalsMolarEntropyDifferential` substitutes the model equations into `ds`.
`logarithmicEntropyDifferential` proves that `G = cR ln(u+a/v) + R ln(v-b)` has
the same differential. `vanDerWaalsMolarEntropyFormula` then uses these equal
differentials to express molar entropy in terms of a reference state.
-/

section EntropyReconstruction

include h3 h_interior in
/-- `vanDerWaalsMolarEntropyDifferential` proves
`ds = [cR/(u+a/v)] du + [R/(v-b) - (a/v²)cR/(u+a/v)] dv` at `state`
from the mechanical and caloric equations, assuming `N state ≠ 0`.
The proof substitutes `pressureOverTemperature` and `h_energy` into
`molarEntropyDifferential` (Callen, Eqs. (3.42), (3.44), and (3.49)). -/
lemma vanDerWaalsMolarEntropyDifferential
    (h_pressure : P state = R * T state / (v state - b) - a / v state ^ 2)
    (h_energy : 1 / T state = c * R / (u state + a / v state))
    (hN : N state ≠ 0) :
    d s state =
      (c * R / (u state + a / v state)) • d u state +
      (R / (v state - b) -
        (a / v state ^ 2) * (c * R / (u state + a / v state))) • d v state := by
  -- `rw` first expands `ds` using `molarEntropyDifferential`, then substitutes
  -- `pressureOverTemperature` for `P/T` and `h_energy` for `1/T`.
  rw [molarEntropyDifferential h2 h3 i state h_interior hN,
    pressureOverTemperature h2 h3 i a b R state h_interior h_pressure, h_energy]

/-- `logarithmicEntropyDifferential` proves
`dG = [cR/(u+a/v)] du + [R/(v-b) - (a/v²)cR/(u+a/v)] dv` at `state`,
where `G = cR ln(u+a/v) + R ln(v-b)`, assuming nonzero `N`, `v`, `v-b`, and
`u+a/v` at `state`. The proof differentiates this explicit logarithmic expression;
the lemma requires no thermodynamic postulates or equations of state. -/
lemma logarithmicEntropyDifferential
    (hN : N state ≠ 0) (hv : v state ≠ 0)
    (hw : v state - b ≠ 0) (hq : u state + a / v state ≠ 0) :
    d (fun st => c * R * Real.log (u st + a / v st) +
      R * Real.log (v st - b)) state =
      (c * R / (u state + a / v state)) • d u state +
      (R / (v state - b) -
        (a / v state ^ 2) * (c * R / (u state + a / v state))) • d v state := by
  -- `simp_differential` applies the logarithm and quotient rules.
  -- `ring` collects the coefficients of `du` and `dv`.
  simp_differential []
  ring

section Integration

-- `h_pressure` and `h_energy` assume the mechanical and caloric equations throughout
-- `interior (D i)`. `h_domain` assumes that every interior state belongs to
-- `admissibleDomain a b`, and `h_connected` assumes that the interior is preconnected.
variable
    (h_pressure : ∀ st ∈ interior (D i),
      pressure h2 i st = R * temperature h2 i st / (v st - b) - a / v st ^ 2)
    (h_energy : ∀ st ∈ interior (D i),
      1 / temperature h2 i st = c * R / (u st + a / v st))
    (h_domain : ∀ st ∈ interior (D i), st ∈ admissibleDomain a b)
    (h_connected : IsPreconnected (interior (D i)))

include h3 h_interior h_pressure h_energy h_domain h_connected in
/-- `vanDerWaalsMolarEntropyFormula` proves
`s = s₀ + cR ln((u+a/v)/(u₀+a/v₀)) + R ln((v-b)/(v₀-b))`, where `s = S/N`
and `s₀ = S₀/N₀`. This is the molar form of Callen, Eq. (3.51), expressed in terms
of a reference state. The proof compares the total differentials of `s` and
`G = cR ln(u+a/v) + R ln(v-b)`, then applies `integrate_from_reference_state`.
The lemma assumes the model equations and membership in `admissibleDomain a b`
throughout the preconnected interior, with `state` and `state₀` in the interior. -/
lemma vanDerWaalsMolarEntropyFormula
    (state₀ : EquilibriumState 1) (h₀ : state₀ ∈ interior (D i)) :
    s state = s state₀ +
      c * R * Real.log ((u state + a / v state) / (u state₀ + a / v state₀)) +
      R * Real.log ((v state - b) / (v state₀ - b)) := by
  -- `G` is the logarithmic function whose differential will be shown to equal `ds`.
  let G := fun st : EquilibriumState 1 =>
    c * R * Real.log (u st + a / v st) + R * Real.log (v st - b)
  -- `h_reference` uses `integrate_from_reference_state` to express the change in
  -- molar entropy from `state₀` to `state` as `G state - G state₀`.
  have h_reference : s state = s state₀ + (G state - G state₀) := by
    apply integrate_from_reference_state h_connected
      (h_state := h_interior) (h₀ := h₀)
    -- `all_goals` introduces an interior state `st` for the differentiability and
    -- equal-differential conditions required by `integrate_from_reference_state`.
    all_goals
      intro st hst
      -- `hS` obtains differentiability of entropy from Postulate III. `h_domain`
      -- supplies positivity of `N`, `v`, `v-b`, and `u+a/v` at `st`.
      have hS := h3.differentiable.subsystem i st hst
      obtain ⟨hN, hv, hw, hq⟩ := h_domain st hst
      -- `fun_prop` attempts to prove differentiability of `s` and `G` at `st`;
      -- `positivity` supplies the required nonzero denominators and logarithm arguments.
      try fun_prop (disch := positivity)
    -- `vanDerWaalsMolarEntropyDifferential` and `logarithmicEntropyDifferential`
    -- express `ds` and `dG` with the same coefficients. Transitivity proves `ds = dG`.
    exact (vanDerWaalsMolarEntropyDifferential h2 h3 i a b c R st hst
      (h_pressure st hst) (h_energy st hst) hN.ne').trans
        (logarithmicEntropyDifferential a b c R st hN.ne' hv.ne' hw.ne' hq.ne').symm
  -- `h_domain` supplies positive logarithm arguments at `state` and `state₀`.
  obtain ⟨_, _, hw, hq⟩ := h_domain state h_interior
  obtain ⟨_, _, hw₀, hq₀⟩ := h_domain state₀ h₀
  -- `Real.log_div` rewrites the logarithms of ratios in the goal as differences
  -- of logarithms. `dsimp` unfolds `G` in `h_reference`, and `linarith` proves the goal.
  rw [Real.log_div hq.ne' hq₀.ne', Real.log_div hw.ne' hw₀.ne']
  dsimp [G] at h_reference
  linarith only [h_reference]

include h3 h_interior h_pressure h_energy h_domain h_connected in
/-- `vanDerWaalsEntropyFormula` proves
`S = N[s₀ + cR ln((u+a/v)/(u₀+a/v₀)) + R ln((v-b)/(v₀-b))]`,
where `s₀ = S₀/N₀`. This is Callen, Eq. (3.51), expressed in terms of a reference state.
The proof multiplies `vanDerWaalsMolarEntropyFormula` by the positive mole number
at `state`. The reference and current states may have different mole numbers. -/
lemma vanDerWaalsEntropyFormula
    (state₀ : EquilibriumState 1) (h₀ : state₀ ∈ interior (D i)) :
    S state = N state *
      (S state₀ / N state₀ +
        c * R * Real.log ((u state + a / v state) / (u state₀ + a / v state₀)) +
        R * Real.log ((v state - b) / (v state₀ - b))) := by
  -- `div_eq_iff` uses the positive mole number from `h_domain` to turn the formula
  -- for `S/N` into a formula for `S`. `mul_comm` arranges the factors as in the goal.
  simpa only [div_eq_iff (h_domain state h_interior).1.ne', mul_comm] using
    vanDerWaalsMolarEntropyFormula h2 h3 i a b c R state h_interior
      h_pressure h_energy h_domain h_connected state₀ h₀

include h3 h_pressure h_energy h_domain h_connected in
/-- `entropy_eq_callen` proves that one constant `s₀` gives
`S = NR ln[(v-b)(u+a/v)^c] + Ns₀` at every interior state (Callen, Eq. (3.51)).
The proof chooses `s₀ = S₀/N₀ - cR ln(u₀+a/v₀) - R ln(v₀-b)`, then combines
the logarithms in `vanDerWaalsEntropyFormula`. This integration constant generally
differs from the reference molar entropy `S₀/N₀`. -/
lemma entropy_eq_callen
    (state₀ : EquilibriumState 1) (h₀ : state₀ ∈ interior (D i)) :
    ∃ s₀ : ℝ, ∀ st ∈ interior (D i),
      S st = N st * R * Real.log ((v st - b) * (u st + a / v st) ^ c) +
        N st * s₀ := by
  -- `s₀` subtracts the reference logarithms from the reference molar entropy.
  let s₀ := S state₀ / N state₀ -
    c * R * Real.log (u state₀ + a / v state₀) - R * Real.log (v state₀ - b)
  -- `refine` chooses this constant for every interior state; `intro` fixes one such state.
  refine ⟨s₀, ?_⟩
  intro st hst
  -- `h_domain` supplies positive logarithm arguments at `st` and `state₀`.
  obtain ⟨_, _, hw, hq⟩ := h_domain st hst
  obtain ⟨_, _, hw₀, hq₀⟩ := h_domain state₀ h₀
  -- `rw` substitutes the total entropy formula in terms of the reference state.
  rw [vanDerWaalsEntropyFormula h2 h3 i a b c R st hst
    h_pressure h_energy h_domain h_connected state₀ h₀]
  -- `Real.log_div`, `Real.log_mul`, and `Real.log_rpow` expand the logarithms
  -- on both sides. `dsimp` unfolds `s₀`, and `ring` proves the resulting equality.
  rw [Real.log_div hq.ne' hq₀.ne', Real.log_div hw.ne' hw₀.ne',
    Real.log_mul hw.ne' (Real.rpow_pos_of_pos hq c).ne', Real.log_rpow hq c]
  dsimp only [s₀]
  ring

end Integration

end EntropyReconstruction

end Thermodynamics.VanDerWaalsGas
