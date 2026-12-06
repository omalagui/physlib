/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/
module

public import ThermoLean.Postulates.Postulates
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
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
component mole numbers `N`. The linear isometry `stateIso` sends each state to the tuple
of its three fields. It gives the coordinate projections as continuous linear maps and lets
`expandCoordinates` express a differential in terms of the variations of those fields.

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

open scoped BigOperators

/-- The linear isometry that sends each state to its tuple of internal energy, volume,
and component mole numbers. -/
noncomputable def stateIso (r : ℕ) :
    EquilibriumState r ≃ₗᵢ[ℝ] (ℝ × ℝ × (Fin r → ℝ)) where
  toLinearEquiv := (EquilibriumState.toProduct r).addEquiv.linearEquiv ℝ
  norm_map' _ := rfl

/-- The continuous linear map that returns the internal energy of a state. -/
noncomputable def energyCLM (r : ℕ) : EquilibriumState r →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin r → ℝ))).comp
    (stateIso r).toContinuousLinearEquiv.toContinuousLinearMap

/-- The continuous linear map that returns the volume of a state. -/
noncomputable def volCLM (r : ℕ) : EquilibriumState r →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin r → ℝ))).comp
      (stateIso r).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The continuous linear map that returns the mole number of component `j`. -/
noncomputable def moleCLM (r : ℕ) (j : Fin r) : EquilibriumState r →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin r → ℝ))).comp
        (stateIso r).toContinuousLinearEquiv.toContinuousLinearMap))

/-- The energy differential evaluated on a variation `v` is its energy component `v.U`. -/
@[simp] lemma dU_apply {r} (x v : EquilibriumState r) :
    fderiv ℝ EquilibriumState.U x v = v.U := by
  have h : fderiv ℝ EquilibriumState.U x = energyCLM r := (energyCLM r).fderiv
  rw [h]
  rfl

/-- The volume differential evaluated on a variation `v` is its volume component `v.V`. -/
@[simp] lemma dV_apply {r} (x v : EquilibriumState r) :
    fderiv ℝ EquilibriumState.V x v = v.V := by
  have h : fderiv ℝ EquilibriumState.V x = volCLM r := (volCLM r).fderiv
  rw [h]
  rfl

/-- The mole-number differential for component `j` evaluated on `v` is `v.N j`. -/
@[simp] lemma dN_apply {r} (j : Fin r) (x v : EquilibriumState r) :
    fderiv ℝ (fun st : EquilibriumState r => st.N j) x v = v.N j := by
  have h : fderiv ℝ (fun st : EquilibriumState r => st.N j) x = moleCLM r j :=
    (moleCLM r j).fderiv
  rw [h]
  rfl

/-- Internal energy is differentiable at every state. -/
@[fun_prop] lemma differentiableAt_stateU {r : ℕ} (x : EquilibriumState r) :
    DifferentiableAt ℝ (EquilibriumState.U : EquilibriumState r → ℝ) x :=
  (energyCLM r).differentiableAt

/-- Internal energy is continuous on the state space. -/
@[fun_prop] lemma continuous_stateU {r : ℕ} :
    Continuous (EquilibriumState.U : EquilibriumState r → ℝ) :=
  (energyCLM r).continuous

/-- Volume is differentiable at every state. -/
@[fun_prop] lemma differentiableAt_stateV {r : ℕ} (x : EquilibriumState r) :
    DifferentiableAt ℝ (EquilibriumState.V : EquilibriumState r → ℝ) x :=
  (volCLM r).differentiableAt

/-- Volume is continuous on the state space. -/
@[fun_prop] lemma continuous_stateV {r : ℕ} :
    Continuous (EquilibriumState.V : EquilibriumState r → ℝ) :=
  (volCLM r).continuous

/-- The mole number of component `j` is differentiable at every state. -/
@[fun_prop] lemma differentiableAt_stateN {r : ℕ} (j : Fin r) (x : EquilibriumState r) :
    DifferentiableAt ℝ (fun st : EquilibriumState r => st.N j) x :=
  (moleCLM r j).differentiableAt

/-- The mole number of component `j` is continuous on the state space. -/
@[fun_prop] lemma continuous_stateN {r : ℕ} (j : Fin r) :
    Continuous (fun st : EquilibriumState r => st.N j) :=
  (moleCLM r j).continuous

/-- A continuous linear functional is determined by its values on the unit directions for
energy, volume, and each component mole number. The components of `e x` give the coefficients
of these directions in `x`. -/
theorem expandCoordinates {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] (ℝ × ℝ × (Fin r → ℝ))) (L : E →L[ℝ] ℝ) (x : E) :
    L x = (e x).1 * L (e.symm (1, 0, 0)) +
      (e x).2.1 * L (e.symm (0, 1, 0)) +
      ∑ j : Fin r, (e x).2.2 j * L (e.symm (0, 0, Pi.single j 1)) := by
  classical
  have hx : x = (e x).1 • e.symm (1, 0, 0) + (e x).2.1 • e.symm (0, 1, 0) +
        ∑ j : Fin r, (e x).2.2 j • e.symm (0, 0, Pi.single j 1) := by
    apply e.injective
    simp only [map_add, map_smul, map_sum, e.apply_symm_apply]
    apply Prod.ext
    · simp [Prod.fst_sum]
    apply Prod.ext
    · simp [Prod.snd_sum, Prod.fst_sum]
    ext i
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_add, map_sum, map_smul]

/-!
## A. The entropy fundamental relation for a subsystem
-/

/-- `entropyFundamentalRelation h2 i` takes an equilibrium state of subsystem `i` and returns
its entropy using the subsystem entropy function supplied by `Postulate2`. -/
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
  (d (S h2 i) state ⟨1, 0, 0⟩)⁻¹

/-- The pressure of subsystem `i` is `T` times `∂S/∂V` at fixed internal energy
and component mole numbers. -/
noncomputable def pressure (i : Fin n) (state : EquilibriumState r) : ℝ :=
  temperature h2 i state * d (S h2 i) state ⟨0, 1, 0⟩

/-- The chemical potential of component `j` in subsystem `i` is `-T` times `∂S/∂Nⱼ`
at fixed internal energy, volume, and mole numbers of all other components. -/
noncomputable def chemicalPotential
    (j : Fin r) (i : Fin n) (state : EquilibriumState r) : ℝ :=
  -(temperature h2 i state) *
    d (S h2 i) state ⟨0, 0, Pi.single j 1⟩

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
        d (S h2 i) state ⟨1, 0, 0⟩ • d U state +
        d (S h2 i) state ⟨0, 1, 0⟩ • d V state +
        ∑ j : Fin r,
          d (S h2 i) state ⟨0, 0, Pi.single j 1⟩ • d (N j) state := by
      apply ContinuousLinearMap.ext
      intro δ
      have hexp := expandCoordinates (stateIso r) (d (S h2 i) state) δ
      change _ = δ.U * d (S h2 i) state ⟨1, 0, 0⟩ +
        δ.V * d (S h2 i) state ⟨0, 1, 0⟩ +
        ∑ j : Fin r, δ.N j * d (S h2 i) state ⟨0, 0, Pi.single j 1⟩ at hexp
      simpa only [add_apply, sum_apply, smul_apply, smul_eq_mul, dU_apply, dV_apply,
        dN_apply, mul_comm] using hexp
    -- Rewrite the entropy partial derivatives as `1/T`, `P/T`, and `−μⱼ/T`.
    _ = (1 / T state) • d U state + (P state / T state) • d V state -
          ∑ j : Fin r, (μ j state / T state) • d (N j) state := by
      -- Postulate III and `h_interior` give `∂S/∂U > 0` at `state`, so `ne_of_gt` yields `∂S/∂U ≠ 0`.
      have hU : d (S h2 i) state ⟨1, 0, 0⟩ ≠ 0 :=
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
