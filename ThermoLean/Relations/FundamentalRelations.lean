/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/
module

public import ThermoLean.Postulates.Postulates
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Tactic.FunProp

/-!
# The entropy fundamental relation and its differential

The fundamental relation gives a subsystem's entropy `S` as a function of `U`, `V`, and `N`.
The partial derivatives of `S` with respect to these coordinates determine temperature `T`,
pressure `P`, and component chemical potentials `μⱼ`. We then use `T`, `P`, and `μⱼ` to express
the total differential of entropy, `dS`.

## i. Overview

In this file, `entropyFundamentalRelation` uses the `subsystemEntropy` field of `Postulate2`
to give each subsystem's entropy as a function of internal energy `U`, volume `V`, and
component mole numbers `N`.

`temperature` defines `T` as the reciprocal of the entropy derivative with respect to `U`.
`pressure` is `T` times the derivative with respect to `V`, and `chemicalPotential` is
`-T` times the derivative with respect to `Nⱼ`. Each derivative holds the other coordinates fixed.

The lemma `temperature_pos` proves that `T` is positive in the interior of the subsystem's
admissible domain. The `positiveEnergyDerivative` field of `Postulate3` requires the entropy
derivative with respect to `U` to be strictly positive there, so its reciprocal is positive as well.

`entropyTotalDifferential` identifies `1/T`, `P/T`, and `-μⱼ/T` as the coefficients of `dU`,
`dV`, and `dNⱼ` in the total differential of entropy, `dS`. This identity holds at every state
in the interior of subsystem `i`'s admissible domain `D i`, where `Postulate3` requires
subsystem entropy to be differentiable. `entropyTotalDifferential_apply` then evaluates the
identity on any state variation `δstate`.

## ii. Key results

- `entropyFundamentalRelation h2 i` gives the entropy function `S(U, V, N)` supplied by
  `Postulate2` for subsystem `i`.
- `temperature`, `pressure`, and `chemicalPotential` define `T`, `P`, and the component
  chemical potentials `μⱼ` from the partial derivatives of subsystem entropy.
- `temperature_pos` proves `T > 0` in the interior of subsystem `i`'s admissible domain `D i`.
- `entropyTotalDifferential` proves that at every state in the interior of `D i`,
  `dS = (1/T) dU + (P/T) dV - ∑ j, (μⱼ/T) dNⱼ`.
- `entropyTotalDifferential_apply` evaluates `dS` on any state variation `δstate` to give
  the corresponding first-order change in entropy, `δS`.

## iii. Table of contents

- A. The entropy fundamental relation for a subsystem
- B. Temperature, pressure, and chemical potentials
- C. The total differential of entropy

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985. [ref: callen_thermodynamics]

* Section 1.10, p. 28, Eq. (1.5): subsystem entropy as a function of internal energy,
  volume, and component mole numbers.
* Section 1.10, p. 29, Eq. (1.7): strict positivity of the entropy derivative with respect
  to internal energy at fixed volume and component mole numbers.
* Section 2.3, p. 40, Eq. (2.26): the fundamental relation in the entropy representation.
* Section 2.3, p. 40, Eq. (2.27): the total differential of entropy, `dS`.
* Section 2.3, p. 41, Eqs. (2.28)–(2.29): the entropy derivatives `1/T`, `P/T`, and
  `-μⱼ/T` with respect to `U`, `V`, and `Nⱼ`, respectively.
-/

@[expose] public section

namespace Thermodynamics

/-!
## A. The entropy fundamental relation for a subsystem
-/

/-- `entropyFundamentalRelation h2 i` takes an equilibrium state `(U, V, N)` of subsystem `i`
and returns its entropy using the subsystem entropy function supplied by `Postulate2`. -/
def entropyFundamentalRelation {r n : ℕ}
    {D : Fin n → Set (EquilibriumState r)}
    (h2 : Postulate2 (D := D)) :
    Fin n → EquilibriumState r → ℝ :=
  h2.subsystemEntropy

/-!
## B. Temperature, pressure, and chemical potentials
-/

section EntropyDifferential

open ContinuousLinearMap
open scoped Topology BigOperators

-- There are `r` chemical components and `n` subsystems.
-- `D i` is the admissible domain of subsystem `i`.
variable {r n : ℕ}
    {D : Fin n → Set (EquilibriumState r)}
    (h2 : Postulate2 (D := D))

-- `S h2 i` is the entropy function for subsystem `i`.
-- `d f state δstate` evaluates the Fréchet derivative of `f` at `state` on the variation `δstate`.
local notation "S" => entropyFundamentalRelation
local notation "d" => fderiv ℝ

-- `U` and `V` extract internal energy and volume from an equilibrium state.
-- `N j` extracts the mole number of chemical component `j`.
local notation "U" => EquilibriumState.U
local notation "V" => EquilibriumState.V
local notation "N" =>
  (fun j (state : EquilibriumState r) => EquilibriumState.N state j)

-- `h3` assumes Postulate III for the composite and subsystem entropy functions supplied by `h2`.
variable (h3 : Postulate3 (D := D) h2.entropy (S h2))

/-- The temperature `T` of subsystem `i` is the reciprocal of `∂S/∂U` at fixed volume
and component mole numbers. -/
noncomputable def temperature
    (i : Fin n) (state : EquilibriumState r) : ℝ :=
  (d (S h2 i) state (1, 0, 0))⁻¹

/-- The pressure of subsystem `i` is `T` times `∂S/∂V` at fixed internal energy
and component mole numbers. -/
noncomputable def pressure (i : Fin n) (state : EquilibriumState r) : ℝ :=
  temperature h2 i state * d (S h2 i) state (0, 1, 0)

/-- The chemical potential of component `j` in subsystem `i` is `-T` times `∂S/∂Nⱼ`
at fixed internal energy, volume, and mole numbers of all other components. -/
noncomputable def chemicalPotential
    (j : Fin r) (i : Fin n) (state : EquilibriumState r) : ℝ :=
  -(temperature h2 i state) *
    d (S h2 i) state (0, 0, Pi.single j 1)

include h3

/-- The temperature of subsystem `i` is positive throughout the interior of `D i`. -/
lemma temperature_pos
    (i : Fin n) (state : EquilibriumState r) (h_interior : state ∈ interior (D i)) :
    0 < temperature h2 i state := by
  simpa only [temperature] using
    inv_pos.mpr (h3.positiveEnergyDerivative i state h_interior)

/-!
## C. The total differential of entropy
-/

/-- `entropyTotalDifferential` expresses the total differential of entropy for subsystem `i` as
`dS = (1/T) dU + (P/T) dV - ∑ⱼ (μⱼ/T) dNⱼ` at each state in the interior of `D i`. -/
lemma entropyTotalDifferential
    (i : Fin n) (state : EquilibriumState r)
    (h_interior : state ∈ interior (D i)) :
    let T := temperature h2 i
    let P := pressure h2 i
    let μ := fun j => chemicalPotential h2 j i
    d (S h2 i) state =
      (1 / T state) • d U state + (P state / T state) • d V state -
        ∑ j : Fin r, (μ j state / T state) • d (N j) state := by
  classical
  intro T P μ
  calc
    -- Expand the entropy differential in the coordinates `U`, `V`, and `N j`.
    d (S h2 i) state =
        d (S h2 i) state (1, 0, 0) • d U state +
        d (S h2 i) state (0, 1, 0) • d V state +
        ∑ j : Fin r,
          d (S h2 i) state (0, 0, Pi.single j 1) • d (N j) state := by
      -- Compare `dS` with its expansion using `prod_ext`. Use `ext_ring` to check `(1, 0, 0)` for `U` and `(0, 1, 0)` for `V`.
      -- For `N`, use `coe_injective` and `pi_ext'` to isolate each `j`, then `ext_ring` to check `(0, 0, Pi.single j 1)`.
      refine prod_ext
        (ext_ring ?_)
        (prod_ext
          (ext_ring ?_)
          (coe_injective
            (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)))
      -- `all_goals` runs `simp` on each goal, reducing both sides to `∂S/∂U` on `(1, 0, 0)`,
      -- to `∂S/∂V` on `(0, 1, 0)`, and to `∂S/∂Nⱼ` on `(0, 0, Pi.single j 1)`.
      all_goals
        simp [EquilibriumState.U, EquilibriumState.V, EquilibriumState.N,
          Function.comp_def, fderiv_fst,
          fderiv.fst (differentiableAt_snd (𝕜 := ℝ) (p := state)),
          fderiv_apply (differentiableAt_snd (𝕜 := ℝ) (p := state)).snd,
          fderiv.snd (differentiableAt_snd (𝕜 := ℝ) (p := state)), fderiv_snd,
          smul_eq_mul, sum_apply, Pi.single_apply] <;> rfl
    -- Rewrite the entropy partial derivatives as `1/T`, `P/T`, and `−μⱼ/T`.
    _ = (1 / T state) • d U state + (P state / T state) • d V state -
          ∑ j : Fin r, (μ j state / T state) • d (N j) state := by
      -- Postulate III and `h_interior` give `∂S/∂U > 0` at `state`, so `ne_of_gt` yields `∂S/∂U ≠ 0`.
      have hU : d (S h2 i) state (1, 0, 0) ≠ 0 :=
        ne_of_gt (h3.positiveEnergyDerivative i state h_interior)
      -- To prove the two expressions for `dS` are equal, show they agree on every state variation.
      apply ContinuousLinearMap.ext
      intro variation
      simp [T, P, μ, temperature, pressure, chemicalPotential, hU,
        smul_eq_mul, sum_apply, mul_left_comm, mul_comm]

/-- `entropyTotalDifferential_apply` evaluates the entropy differential of subsystem `i`
at a state in the interior of `D i`. For any variation `δstate`, the entropy variation satisfies
`δS = (1/T) δU + (P/T) δV - ∑ⱼ (μⱼ/T) δNⱼ`. -/
lemma entropyTotalDifferential_apply
    (i : Fin n) (state : EquilibriumState r)
    (h_interior : state ∈ interior (D i)) (δstate : EquilibriumState r) :
    d (S h2 i) state δstate =
      (1 / temperature h2 i state) * d U state δstate +
      (pressure h2 i state / temperature h2 i state) * d V state δstate -
      ∑ j : Fin r, (chemicalPotential h2 j i state / temperature h2 i state) *
        d (N j) state δstate := by
  simpa only [add_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul] using
    DFunLike.congr_fun
      (entropyTotalDifferential h2 h3 i state h_interior) δstate

end EntropyDifferential

end Thermodynamics
