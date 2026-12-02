module
public import ThermoLean.Relations.GibbsDuhemRelation
public import ThermoLean.Mathematics
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy fundamental relation of a simple ideal gas

The entropy of a simple ideal gas from the equations of state, Gibbs–Duhem, and Euler.

## i. Overview

`idealGasEntropyFormula` proves `S = Ns₀ + NcR ln(u/u₀) + NR ln(v/v₀)` for subsystem `i`
with one chemical component. The entropy function `S` is `entropyFundamentalRelation h2 i`
supplied by Postulate II. Here `N` is the mole number of component `0`, `u = U/N` is molar
internal energy, and `v = V/N` is molar volume. In this formula, quantities without subscripts
are evaluated at `state`. A subscript `₀` denotes evaluation at the reference state `state₀`,
and `s₀ = S₀/N₀` is the reference molar entropy.

For the total entropy formula and its molar form, we assume Postulates II and III and the
ideal-gas equations `PV = NRT` and `U = cNRT` throughout `interior (D i)`, with fixed real
constants `c` and `R`. We additionally assume that the interior is preconnected and that
`U`, `V`, and `N` are positive throughout it. We also assume that temperature, pressure,
and the chemical potential are differentiable at every state in the interior, and that
the current state `state` and the reference state `state₀` belong to the interior.

`muOverTDifferential` proves `d(μ/T) = -(cR/u) du - (R/v) dv` at `state`.
The proof first applies `molarGibbsDuhemRelation` to obtain
`d(μ/T) = u d(1/T) + v d(P/T)`. It then uses `caloricEquationOfState` and
`thermalEquationOfState` to establish `1/T = cR/u` and `P/T = R/v` near `state`.
Next, it substitutes these expressions into the molar Gibbs–Duhem relation to obtain
`d(μ/T) = u d(cR/u) + v d(R/v)`. Finally, it differentiates `cR/u` and `R/v`
to obtain the stated formula.

`muOverTReferenceRelation` proves `μ/T = μ₀/T₀ - cR ln(u/u₀) - R ln(v/v₀)`.
Its proof first defines `G = -cR ln u - R ln v`. It then uses `muOverTDifferential`
to show that `μ/T` and `G` have equal total differentials throughout the interior.
Next, it applies `integrate_from_reference_state` to obtain
`μ/T - μ₀/T₀ = G state - G state₀`. Substituting the definition of `G` and rewriting
differences of logarithms as logarithms of ratios gives the stated formula.

`idealGasEntropyFormula` then combines `muOverTReferenceRelation` with
`idealGasEulerRelation` at `state` and `state₀` to obtain the total entropy formula.
Finally, `idealGasMolarEntropyFormula` divides the total entropy by `N` to obtain
`s = s₀ + cR ln(u/u₀) + R ln(v/v₀)`, where `s = S/N`.

## ii. Key results

- `caloricEquationOfState` proves `1/T = cR/u` from `U = cNRT` when `U ≠ 0`.
- `thermalEquationOfState` proves `P/T = R/v` from `PV = NRT` when `V ≠ 0`.
- `idealGasEulerRelation` proves `S = N[(c + 1)R - μ/T]` from the two ideal-gas equations.
- `molarGibbsDuhemRelation` proves `d(μ/T) = u d(1/T) + v d(P/T)` when `N ≠ 0`
  and temperature, pressure, and the chemical potential are differentiable at `state`.
- `muOverTDifferential` proves `d(μ/T) = -(cR/u) du - (R/v) dv` from the ideal-gas equations
  and molar Gibbs–Duhem, with `U`, `V`, and `N` nonzero at `state`.
- `muOverTReferenceRelation` proves `μ/T = μ₀/T₀ - cR ln(u/u₀) - R ln(v/v₀)`.
- `idealGasEntropyFormula` proves `S = Ns₀ + NcR ln(u/u₀) + NR ln(v/v₀)`.
- `idealGasMolarEntropyFormula` proves `s = s₀ + cR ln(u/u₀) + R ln(v/v₀)`.

## iii. Table of contents

- A. Ideal-gas equations of state and Euler's relation
- B. The total differential of `μ/T`
- C. `μ/T` in terms of a reference state
- D. Total and molar entropy in terms of a reference state

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985. [ref: callen_thermodynamics]

* Section 3.4, pp. 66–67, Eqs. (3.25)–(3.28): ideal-gas equations of state
  and their entropy-representation forms.
* Section 3.4, p. 67, Eqs. (3.30)–(3.32): molar Gibbs–Duhem, Euler's relation,
  and the total differential of `μ/T`.
* Section 3.4, p. 67, Eq. (3.33): `μ/T` in terms of a reference state.
* Section 3.4, p. 68, Eqs. (3.34)–(3.35): total entropy and reference molar entropy.
* Section 3.4, p. 68, Eq. (3.38): molar entropy.
-/

@[expose] public section

namespace Thermodynamics.IdealGas

open ContinuousLinearMap
open scoped Topology

-- We consider `n` subsystems with one chemical component, where `D i` is the admissible
-- domain of subsystem `i`. We assume Postulates II (`h2`) and III (`h3`).
-- `c` and `R` are fixed real constants, and `h_interior` assumes `state ∈ interior (D i)`.
variable {n : ℕ} {D : Fin n → Set (EquilibriumState 1)}
    (h2 : Postulate2 (D := D))
    (h3 : Postulate3 (D := D)
      h2.entropy (entropyFundamentalRelation h2))
    (i : Fin n)
    (c R : ℝ)
    (state : EquilibriumState 1)
    (h_interior : state ∈ interior (D i))

-- For subsystem `i`, `T`, `P`, and `S` denote temperature, pressure, and entropy
-- as functions of the equilibrium state.
local notation "T" => temperature h2 i
local notation "P" => pressure h2 i
local notation "S" => entropyFundamentalRelation h2 i

-- `u` and `v` give molar internal energy `U/N` and molar volume `V/N`.
-- `EquilibriumState.N st 0` is the mole number of the single chemical component.
local notation "u" =>
  (fun st : EquilibriumState 1 => EquilibriumState.U st / EquilibriumState.N st 0)
local notation "v" =>
  (fun st : EquilibriumState 1 => EquilibriumState.V st / EquilibriumState.N st 0)
-- `μ` is the chemical potential of component `0` as a function of the equilibrium state.
local notation "μ" => chemicalPotential h2 0 i
-- `d f state` is the total differential of `f` at `state`.
local notation "d" => fderiv ℝ

-- `include` adds Postulate III and interior membership to the lemmas below.
include h3 h_interior

/-!
## A. Ideal-gas equations of state and Euler's relation
-/

/-- `caloricEquationOfState` proves `1/T = cR/u` at `state` from `U = cNRT`,
where `u = U/N`, assuming `state.U ≠ 0` (Callen, Eq. (3.27)). -/
lemma caloricEquationOfState
    (h_energy : state.U = c * state.N 0 * R * T state)
    (hU : state.U ≠ 0) :
    1 / T state = c * R / u state := by
  -- `hT` proves `T state ≠ 0` using `temperature_pos` and `ne_of_gt`.
  have hT : T state ≠ 0 :=
    ne_of_gt (temperature_pos h2 h3 i state h_interior)
  -- `field_simp` clears the denominators, and `nlinarith` proves the resulting equality
  -- using the equation of state `h_energy`.
  field_simp
  nlinarith only [h_energy]

/-- `thermalEquationOfState` proves `P/T = R/v` at `state` from `PV = NRT`,
where `v = V/N`, assuming `state.V ≠ 0` (Callen, Eq. (3.28)). -/
lemma thermalEquationOfState
    (h_pressure : P state * state.V = state.N 0 * R * T state)
    (hV : state.V ≠ 0) :
    P state / T state = R / v state := by
  -- `hT` proves `T state ≠ 0` using `temperature_pos` and `ne_of_gt`.
  have hT : T state ≠ 0 :=
    ne_of_gt (temperature_pos h2 h3 i state h_interior)
  -- `field_simp` clears the denominators, and `nlinarith` proves the resulting equality
  -- using the equation of state `h_pressure`.
  field_simp
  nlinarith only [h_pressure]

/-- `idealGasEulerRelation` proves `S = N[(c + 1)R - μ/T]` at `state` by combining
Euler's relation with `U = cNRT` and `PV = NRT` at `state`.
The proof uses the single-component Euler relation in Callen, Eq. (3.31). -/
lemma idealGasEulerRelation
    (h_energy : state.U = c * state.N 0 * R * T state)
    (h_pressure : P state * state.V = state.N 0 * R * T state) :
    S state =
      state.N 0 * ((c + 1) * R - μ state / T state) := by
  -- `hT` proves `T state ≠ 0` using `temperature_pos` and `ne_of_gt`.
  have hT := ne_of_gt (temperature_pos h2 h3 i state h_interior)
  -- `hEuler` obtains Euler's relation at `state` from `eulerRelation`.
  have hEuler := eulerRelation h2 h3 i state h_interior
  -- `Fin.sum_univ_one` reduces the chemical-potential sum to the single component `0`.
  simp only [Fin.sum_univ_one] at hEuler
  -- `field_simp` clears the temperature denominators in `hEuler` and the goal.
  -- `nlinarith` combines `hEuler` with the equations of state `h_energy` and `h_pressure`.
  field_simp [hT] at hEuler ⊢
  nlinarith only [hEuler, h_energy, h_pressure]

/-!
## B. The total differential of `μ/T`
-/

section ChemicalPotential

-- `h_energy` and `h_pressure` assume `U = cNRT` and `PV = NRT` throughout `interior (D i)`.
-- `hT`, `hP`, and `hμ` assume differentiability of temperature, pressure, and the
-- chemical potential at `state`.
variable
    (h_energy : ∀ st ∈ interior (D i),
      st.U = c * st.N 0 * R * temperature h2 i st)
    (h_pressure : ∀ st ∈ interior (D i),
      pressure h2 i st * st.V = st.N 0 * R * temperature h2 i st)
    (hT : DifferentiableAt ℝ (temperature h2 i) state)
    (hP : DifferentiableAt ℝ (pressure h2 i) state)
    (hμ : ∀ j, DifferentiableAt ℝ (chemicalPotential h2 j i) state)

-- `include` adds the differentiability assumptions at `state` to the lemmas below.
include hT hP hμ

/-- `molarGibbsDuhemRelation` proves `d(μ/T) = u d(1/T) + v d(P/T)` at `state`
when `state.N 0 ≠ 0` and temperature, pressure, and the chemical potential are
differentiable at `state`. The proof divides Gibbs–Duhem by `N` (Callen, Eq. (3.30)). -/
lemma molarGibbsDuhemRelation (hN : state.N 0 ≠ 0) :
    d (fun st => μ st / T st) state =
      u state • d (fun st => 1 / T st) state +
      v state • d (fun st => P st / T st) state := by
  -- `h_gibbs` obtains the Gibbs–Duhem relation at `state` from `gibbsDuhemRelation`.
  have h_gibbs := gibbsDuhemRelation h2 h3 i state hT hP hμ h_interior
  -- `simp` reduces the chemical-potential sum to component `0` and rewrites `h_gibbs`
  -- as `U d(1/T) + V d(P/T) = N d(μ/T)`.
  simp only [Fin.sum_univ_one, sub_eq_zero] at h_gibbs
  -- `congrArg` multiplies both sides of `h_gibbs` by the reciprocal mole number.
  -- `symm` reverses the equality, and `simpa` uses `hN` to cancel `N` and express
  -- the coefficients as the molar quantities `u state` and `v state`.
  simpa [smul_add, smul_smul, div_eq_mul_inv, mul_comm, hN] using
    (congrArg
      (fun L : EquilibriumState 1 →L[ℝ] ℝ => (state.N 0)⁻¹ • L)
      h_gibbs).symm

-- `include` adds the ideal-gas equations throughout the interior to the remaining lemmas.
include h_energy h_pressure

/-- `muOverTDifferential` proves `d(μ/T) = -(cR/u) du - (R/v) dv` at `state`
from the ideal-gas equations throughout the interior and differentiability of `T`, `P`,
and `μ` at `state`. The lemma assumes nonzero `U`, `V`, and `N` at `state` (Callen, Eq. (3.32)). -/
lemma muOverTDifferential
    (hU : state.U ≠ 0) (hV : state.V ≠ 0) (hN : state.N 0 ≠ 0) :
    d (fun st => μ st / T st) state =
      -(c * R / u state) • d u state - (R / v state) • d v state := by
  -- `hu` and `hv` prove that the molar internal energy and molar volume are nonzero
  -- using `hU`, `hV`, and `hN`.
  have hu : u state ≠ 0 := div_ne_zero hU hN
  have hv : v state ≠ 0 := div_ne_zero hV hN
  -- `h_caloric` uses `caloricEquationOfState` to prove `1/T = cR/u` at interior states
  -- with nonzero internal energy.
  have h_caloric : ∀ st ∈ interior (D i) ∩ {st | st.U ≠ 0},
      1 / T st = c * R / u st := by
    rintro st ⟨hst, hUst⟩
    exact caloricEquationOfState h2 h3 i c R st hst (h_energy st hst) hUst
  -- `h_thermal` uses `thermalEquationOfState` to prove `P/T = R/v` at interior states
  -- with nonzero volume.
  have h_thermal : ∀ st ∈ interior (D i) ∩ {st | st.V ≠ 0},
      P st / T st = R / v st := by
    rintro st ⟨hst, hVst⟩
    exact thermalEquationOfState h2 h3 i R st hst (h_pressure st hst) hVst
  -- `rw` applies `molarGibbsDuhemRelation`, and `fderiv_eq_of_eqOn` uses `h_caloric`
  -- and `h_thermal` on open sets containing `state` to replace `d(1/T)` and `d(P/T)`
  -- with `d(cR/u)` and `d(R/v)`.
  rw [molarGibbsDuhemRelation h2 h3 i state h_interior hT hP hμ hN,
    fderiv_eq_of_eqOn h_caloric ⟨h_interior, hU⟩,
    fderiv_eq_of_eqOn h_thermal ⟨h_interior, hV⟩]
  -- `dsimp` unfolds the coordinate functions in the nonzero hypotheses and the goal.
  dsimp only [EquilibriumState.U, EquilibriumState.V, EquilibriumState.N]
    at hU hV hN hu hv ⊢
  -- `simp_differential []` evaluates both sides on an arbitrary direction and applies
  -- the calculus rules to the molar expressions.
  -- `field_simp` clears the denominators, and `ring` proves the remaining scalar equality.
  simp_differential []
  field_simp; ring

/-!
## C. `μ/T` in terms of a reference state
-/

section Integration

-- `omit` removes the differentiability assumptions confined to `state` from automatic
-- inclusion; the reference-state formulas use differentiability throughout the interior.
omit hT hP hμ

-- `h_connected` assumes that `interior (D i)` is preconnected.
-- `hU`, `hV`, and `hN` assume positive internal energy, volume, and mole number throughout
-- the interior. `hT_all`, `hP_all`, and `hμ_all` assume differentiability of temperature,
-- pressure, and the chemical potential at every state in the interior.
variable
    (h_connected : IsPreconnected (interior (D i)))
    (hU : ∀ st ∈ interior (D i), 0 < st.U)
    (hV : ∀ st ∈ interior (D i), 0 < st.V)
    (hN : ∀ st ∈ interior (D i), 0 < st.N 0)
    (hT_all : ∀ st ∈ interior (D i),
      DifferentiableAt ℝ (temperature h2 i) st)
    (hP_all : ∀ st ∈ interior (D i),
      DifferentiableAt ℝ (pressure h2 i) st)
    (hμ_all : ∀ st ∈ interior (D i), ∀ j,
      DifferentiableAt ℝ (chemicalPotential h2 j i) st)

-- `include` adds the preconnectedness, positivity, and differentiability assumptions
-- throughout the interior to the reference-state and entropy lemmas below.
include h_connected hU hV hN hT_all hP_all hμ_all

/-- `muOverTReferenceRelation` proves `μ/T = μ₀/T₀ - cR ln(u/u₀) - R ln(v/v₀)`
for `state` and the reference state `state₀` in `interior (D i)` (Callen, Eq. (3.33)).
The proof compares the total differentials of `μ/T` and `G = -cR ln u - R ln v`. -/
lemma muOverTReferenceRelation
    (state₀ : EquilibriumState 1) (h₀ : state₀ ∈ interior (D i)) :
    μ state / T state = μ state₀ / T state₀ -
      c * R * Real.log (u state / u state₀) - R * Real.log (v state / v state₀) := by
  -- `G` is the logarithmic function whose differential will be shown to equal `d(μ/T)`.
  let G := fun st => -(c * R) * Real.log (u st) - R * Real.log (v st)
  -- `hu` and `hv` prove that `u` and `v` are nonzero at every interior state
  -- using positivity of internal energy, volume, and mole number.
  have hu st hst := div_ne_zero (ne_of_gt (hU st hst)) (ne_of_gt (hN st hst))
  have hv st hst := div_ne_zero (ne_of_gt (hV st hst)) (ne_of_gt (hN st hst))
  -- `h_reference` uses `integrate_from_reference_state` to express the change in `μ/T`
  -- from `state₀` to `state` as `G state - G state₀`.
  have h_reference :
      μ state / T state = μ state₀ / T state₀ + (G state - G state₀) := by
    apply integrate_from_reference_state h_connected
      (h_state := h_interior) (h₀ := h₀)
    -- `all_goals` introduces an interior state `st` for the differentiability and
    -- equal-differential conditions required by `integrate_from_reference_state`.
    all_goals
      intro st hst
      -- `hN_ne`, `hu_ne`, `hv_ne`, and `hT_ne` prove that the mole number, molar quantities,
      -- and temperature are nonzero at `st`.
      have hN_ne := (hN st hst).ne'
      have hu_ne := hu st hst
      have hv_ne := hv st hst
      have hT_ne := (temperature_pos h2 h3 i st hst).ne'
      -- `fun_prop` attempts to prove differentiability of `μ/T` and `G` at `st`.
      try fun_prop [EquilibriumState.U, EquilibriumState.V, EquilibriumState.N]
    -- `rw` applies `muOverTDifferential` to replace `d(μ/T)` in the remaining goal.
    rw [muOverTDifferential h2 h3 i c R st hst h_energy h_pressure
      (hT_all st hst) (hP_all st hst) (hμ_all st hst)
      (hU st hst).ne' (hV st hst).ne' (hN st hst).ne']
    -- `dsimp` unfolds `G` and the coordinate functions in the nonzero hypotheses and goal.
    dsimp only [G, EquilibriumState.U, EquilibriumState.V, EquilibriumState.N]
      at hN_ne hu_ne hv_ne ⊢
    -- `simp_differential []` evaluates both sides on an arbitrary direction and
    -- differentiates the logarithms. `ring` proves that the differential of `G` agrees
    -- with the expression for `d(μ/T)`.
    simp_differential []
    ring
  -- `Real.log_div` rewrites the logarithms of ratios in the goal as differences of
  -- logarithms. `linarith` then proves the equality using `h_reference`.
  rw [Real.log_div (hu state h_interior) (hu state₀ h₀),
    Real.log_div (hv state h_interior) (hv state₀ h₀)]
  linarith only [h_reference]

/-!
## D. Total and molar entropy from a reference state
-/

/-- `idealGasEntropyFormula` proves `S = Ns₀ + NcR ln(u/u₀) + NR ln(v/v₀)`,
where `s₀ = S state₀ / state₀.N 0` is the reference molar entropy.
The formula is equivalent to Callen, Eq. (3.34), with `s₀` identified by Eq. (3.35). -/
lemma idealGasEntropyFormula
    (state₀ : EquilibriumState 1) (h₀ : state₀ ∈ interior (D i)) :
    S state = state.N 0 * (S state₀ / state₀.N 0) +
      state.N 0 * c * R * Real.log (u state / u state₀) +
      state.N 0 * R * Real.log (v state / v state₀) := by
  -- `h_euler` uses `idealGasEulerRelation` to prove `S = N[(c + 1)R - μ/T]` at `state`.
  have h_euler := idealGasEulerRelation h2 h3 i c R state h_interior
    (h_energy state h_interior) (h_pressure state h_interior)
  -- `hs₀` uses `idealGasEulerRelation` at `state₀` to prove
  -- `S state₀ / state₀.N 0 = (c + 1)R - μ state₀ / T state₀`.
  have hs₀ : S state₀ / state₀.N 0 = (c + 1) * R - μ state₀ / T state₀ := by
    rw [idealGasEulerRelation h2 h3 i c R state₀ h₀
      (h_energy state₀ h₀) (h_pressure state₀ h₀)]
    -- `mul_div_cancel_left₀` cancels the positive reference mole number `state₀.N 0`.
    exact mul_div_cancel_left₀ _ (ne_of_gt (hN state₀ h₀))
  -- `h_chemical` obtains the reference-state formula for `μ/T` from `muOverTReferenceRelation`.
  have h_chemical := muOverTReferenceRelation h2 h3 i c R state h_interior
    h_energy h_pressure h_connected hU hV hN hT_all hP_all hμ_all state₀ h₀
  -- `rw` substitutes the entropy at `state`, the reference-state formula for `μ/T`,
  -- and the reference molar entropy. `ring` proves the resulting algebraic equality.
  rw [h_euler, h_chemical, hs₀]
  ring

/-- `idealGasMolarEntropyFormula` proves `s = s₀ + cR ln(u/u₀) + R ln(v/v₀)`,
where `s = S/N` and `s₀ = S₀/N₀` (Callen, Eq. (3.38)).
The proof divides `idealGasEntropyFormula` by the positive mole number at `state`. -/
lemma idealGasMolarEntropyFormula
    (state₀ : EquilibriumState 1) (h₀ : state₀ ∈ interior (D i)) :
    S state / state.N 0 = S state₀ / state₀.N 0 +
      c * R * Real.log (u state / u state₀) +
      R * Real.log (v state / v state₀) := by
  -- `div_eq_iff` uses `hN` to replace the molar-entropy goal with
  -- `S = [s₀ + cR ln(u/u₀) + R ln(v/v₀)] N`.
  apply (div_eq_iff (ne_of_gt (hN state h_interior))).2
  -- `rw` substitutes the total entropy formula from `idealGasEntropyFormula`.
  -- `ring` distributes the mole number and proves the resulting equality.
  rw [idealGasEntropyFormula h2 h3 i c R state h_interior
    h_energy h_pressure h_connected hU hV hN hT_all hP_all hμ_all state₀ h₀]
  ring

end Integration

end ChemicalPotential
end Thermodynamics.IdealGas
