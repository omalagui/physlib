/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/

import ThermoLean.Mathematics
import ThermoLean.Relations.FundamentalRelations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibrium with respect to matter flow between two subsystems

Equality of temperatures and chemical potentials from entropy maximization under
matter-flow constraints.

## i. Overview

`matter_flow_equilibrium_temperatures_and_chemical_potentials_eq` proves `T₀ = T₁`
and `μ₀ = μ₁` for two subsystems in mutual thermal and diffusive equilibrium, each
with `r` chemical components. The subsystems are separated by a rigid, diathermal wall
permeable only to the chemical component indexed by `component`. The subsystems can
exchange energy and this component while their total energy and the selected component's
total mole number remain fixed. Each subsystem's volume and the mole number of every
other component in that subsystem also remain fixed. Here
`Tᵢ = temperature h2 i (state_f i)` and `μᵢ = chemicalPotential h2 component i (state_f i)`
are the temperature and the selected component's chemical potential in subsystem `i`
at its final state. The subscripts `0` and `1` label the two subsystems and correspond
to subsystems 1 and 2 in Callen.

To prove `T₀ = T₁` and `μ₀ = μ₁`, we first need to relate the composite entropy to the
sum of the two subsystem entropies. Postulate II supplies the composite entropy
`h2.entropy` and the subsystem entropies `S_sub i = entropyFundamentalRelation h2 i`.
The notation `S` denotes `subsystemEntropySum S_sub`, the sum of the two subsystem entropies.
Postulate III identifies `h2.entropy` with `S` at any composite state `state` for which
each subsystem state `state i` lies in its domain `D i`. The lemma
`isEntropyMaximum_subsystemEntropySum` then uses this equality to show that if
`state_f` maximizes `h2.entropy` under the constraints imposed by `matterFlowWalls component`
relative to `state_0`, then `state_f` also maximizes `S` under those same constraints.

Since `S` is differentiable at `state_f`, this entropy maximum implies that `S`’s
first-order change vanishes along the admissible variation `δstate`. To use the entropy
maximum at `state_f` along the variation `δstate`, the nearby states must remain
admissible. The hypothesis `h_admissible` requires `state_f + ε • δstate` to belong to
`constrainedStates D (matterFlowWalls component) state_0` for all real `ε` sufficiently
close to `0`. Thus, for each such `ε`, the composite state `state_f + ε • δstate`
satisfies the matter-flow constraints fixed by `state_0`, and each subsystem state
`(state_f + ε • δstate) i` lies in its domain `D i`.

For any composite state function `F`, including the entropy sum `S`, we write
`δF = d F state_f δstate` for the differential of `F` at `state_f` evaluated on the
variation `δstate`. Similarly, for a state function `Fᵢ` of subsystem `i`, we write
`δFᵢ = d Fᵢ (state_f i) (δstate i)` for the differential of `Fᵢ` at `state_f i`
evaluated on the subsystem variation `δstate i`. Here `Nᵢⱼ` is the mole number of component
`j` in subsystem `i`. For the selected component we write `Nᵢ` for its mole number in
subsystem `i` and `δNᵢ` for its first-order variation.

`matter_flow_energy_variation_eq_neg` proves `δU₁ = -δU₀`, and
`matter_flow_mole_number_variation_eq_neg` proves `δN₁ = -δN₀` along the admissible
variation. First, `matter_flow_constraints` gives conservation of total energy and of
the selected component's total mole number along the nearby states. Next,
`matter_flow_total_energy_differential_eq_zero` and
`matter_flow_total_mole_number_differential_eq_zero` give `δ(U₀ + U₁) = 0` and
`δ(N₀ + N₁) = 0`. The proofs then use `matter_flow_energy_differential_additivity_two`
and `matter_flow_mole_number_differential_additivity_two` to write `δU₀ + δU₁ = 0` and
`δN₀ + δN₁ = 0` and rearrange each equality.

`matter_flow_equilibrium_entropy_differential_eq_zero` proves `δS = 0` at equilibrium.
The proof first uses `isEntropyMaximum_subsystemEntropySum` to obtain an entropy
maximum for `S` at `state_f`. The proof then uses `differential_along_straight_variation`
to express `δS` as the derivative of `S (state_f + ε • δstate)` at `ε = 0`.
Finally, `lineDeriv_eq_zero` gives zero derivative at the maximum along the admissible
variation.

`matter_flow_entropy_differential` expresses `δS` in terms of the energy variations
and the selected component's mole-number variations in both subsystems. The proof first
applies `entropyTotalDifferential_apply` to each subsystem. Next,
`matter_flow_volume_variation_eq_zero` removes the volume term, and
`matter_flow_mole_number_variation_eq_zero` removes every mole-number term except the
one for the selected component. This gives `δSᵢ = (1/Tᵢ) δUᵢ - (μᵢ/Tᵢ) δNᵢ`. The proof
then uses `matter_flow_entropy_differential_additivity_two` to add the two subsystem
entropy variations. The lemma `matter_flow_entropy_differential_reduced` substitutes
`δU₁ = -δU₀` and `δN₁ = -δN₀` to obtain
`δS = (1/T₀ - 1/T₁) δU₀ - (μ₀/T₀ - μ₁/T₁) δN₀`.

At equilibrium, the reduced expression for `δS` vanishes along each of the two
admissible variations assumed by the equilibrium theorem. Along the first variation,
`δstate`, subsystem `0` has zero mole-number variation for the selected component and
nonzero internal energy variation. The mole-number term vanishes, so
`matter_flow_equilibrium_inverse_temperatures_eq` gives `1/T₀ = 1/T₁`. Along the
second variation, `δstate_matter`, subsystem `0` has zero internal energy variation and
nonzero mole-number variation for the selected component. The energy term vanishes, so
`matter_flow_equilibrium_muOverT_eq` gives `μ₀/T₀ = μ₁/T₁`. The zero energy variation is a
hypothesis on this second direction.

Finally, `matter_flow_equilibrium_temperatures_and_chemical_potentials_eq` uses
equality of inverse temperatures to obtain `T₀ = T₁`. Since the common temperature is
positive, equality of the chemical-potential-to-temperature ratios then gives
`μ₀ = μ₁` for the selected component. These are necessary conditions for mutual thermal
and diffusive equilibrium under the stated assumptions.

The last two lemmas use the reduced entropy differential at equal temperatures, even
away from equilibrium. First, `matter_flow_entropy_differential_of_temperatures_eq`
substitutes `T₀ = T₁` to obtain `δS = ((μ₁ - μ₀)/T₀) δN₀`. Next, if `μ₁ < μ₀`,
the coefficient of `δN₀` is negative because `T₀ > 0`. The lemma
`matter_flow_toward_lower_chemical_potential` therefore shows that `δS > 0` implies
`δN₀ < 0`. Thus the selected component’s mole number in subsystem `0`, where its
chemical potential is higher, decreases along the entropy-increasing variation.

## ii. Key results

- `matter_flow_constraints` proves that `state_f` agrees with `state_0` on the total
  energy of subsystems `0` and `1`, the selected component's total mole number, the
  volume of each subsystem, and the mole number of every other component in each
  subsystem.
- `matter_flow_energy_differential_additivity_two` proves `δ(U₀ + U₁) = δU₀ + δU₁`.
- `matter_flow_mole_number_differential_additivity_two` proves
  `δ(N₀ + N₁) = δN₀ + δN₁` for the selected component.
- `matter_flow_total_energy_differential_eq_zero` proves `δ(U₀ + U₁) = 0`
  along an admissible matter-flow variation.
- `matter_flow_total_mole_number_differential_eq_zero` proves `δ(N₀ + N₁) = 0`
  for the selected component along an admissible matter-flow variation.
- `matter_flow_energy_variation_eq_neg` proves `δU₁ = -δU₀`
  along an admissible matter-flow variation.
- `matter_flow_mole_number_variation_eq_neg` proves `δN₁ = -δN₀`
  for the selected component along an admissible matter-flow variation.
- `matter_flow_equilibrium_entropy_differential_eq_zero` proves `δS = 0`
  at equilibrium along an admissible matter-flow variation.
- `matter_flow_entropy_differential_additivity_two` proves `δS = δS₀ + δS₁`.
- `matter_flow_volume_variation_eq_zero` proves `δVᵢ = 0` for each subsystem
  along an admissible matter-flow variation.
- `matter_flow_mole_number_variation_eq_zero` proves `δNᵢⱼ = 0` in each subsystem
  for every component `j ≠ component` along an admissible matter-flow variation.
- `matter_flow_entropy_differential` proves
  `δS = (1/T₀) δU₀ - (μ₀/T₀) δN₀ + (1/T₁) δU₁ - (μ₁/T₁) δN₁`.
- `matter_flow_entropy_differential_reduced` proves
  `δS = (1/T₀ - 1/T₁) δU₀ - (μ₀/T₀ - μ₁/T₁) δN₀`.
- `matter_flow_equilibrium_inverse_temperatures_eq` proves `1/T₀ = 1/T₁` at equilibrium
  when the admissible variation satisfies `δN₀ = 0` and `δU₀ ≠ 0`.
- `matter_flow_equilibrium_muOverT_eq` proves `μ₀/T₀ = μ₁/T₁` at equilibrium
  when the admissible variation satisfies `δU₀ = 0` and `δN₀ ≠ 0`.
- `matter_flow_equilibrium_temperatures_and_chemical_potentials_eq` proves `T₀ = T₁`
  and `μ₀ = μ₁` for the selected component at equilibrium given both admissible variations.
- `matter_flow_entropy_differential_of_temperatures_eq` proves
  `δS = ((μ₁ - μ₀)/T₀) δN₀` at equal temperatures.
- `matter_flow_toward_lower_chemical_potential` proves `δN₀ < 0` for the selected
  component at equal temperatures when `μ₁ < μ₀` and `δS > 0`.

## iii. Table of contents

- A. Matter-flow constraints
- B. State variations and conservation of energy and mole number
- C. Entropy stationarity and subsystem variations
- D. Entropy variation and equality of temperatures and chemical potentials
- E. Direction of matter flow at equal temperatures

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985. [ref: callen_thermodynamics]

* Section 2.4, p. 43, Eq. (2.32) gives entropy additivity for two subsystems.
* Section 2.8, p. 54, introduces the rigid, diathermal wall permeable to a single
  component. Equations (2.57)–(2.60) give the entropy differential, the energy and
  mole-number constraints on the variations, and the reduced entropy differential.
* Section 2.8, p. 54, Eqs. (2.61)–(2.62) give equality of the inverse temperatures
  and of the selected component's chemical-potential-to-temperature ratios at equilibrium.
* Section 2.8, p. 55, Eq. (2.63) and the discussion that follows give the entropy
  variation at equal temperatures and the direction of entropy-increasing matter transfer.

This development was informed by Nathaneal Sajan's fundamental-relation work.
-/

namespace Thermodynamics

open Set Filter EquilibriumState ContinuousLinearMap
open scoped Topology BigOperators

section MatterFlowEquilibrium

-- We consider two subsystems, each with `r` chemical components. `D i` is the domain
-- of subsystem `i`. `state_0` fixes the conserved quantities, and `state_f` is the
-- state at which the differentials are evaluated.
variable {r : ℕ}
    {D : Fin 2 → Set (EquilibriumState r)}
    {state_0 state_f : CompositeState r 2}

-- `h2` and `h3` assume Postulates II and III for these subsystem domains.
variable
    (h2 : Postulate2 (D := D))
    (h3 : Postulate3 (D := D) h2.entropy (entropyFundamentalRelation h2))

-- `S_sub i` is the entropy function of subsystem `i` supplied by Postulate II.
local notation "S_sub" => entropyFundamentalRelation h2

-- `S` is the sum of the subsystem entropies. Postulate III identifies this sum
-- with `h2.entropy` whenever each subsystem state lies in its own domain.
local notation "S" => Thermodynamics.subsystemEntropySum S_sub

-- `d F state` is the total differential of `F` at `state`, expressed as a continuous
-- linear map that acts on state variations.
local notation "d" => fderiv ℝ

/-!
## A. Matter-flow constraints
-/

/-- `matterFlowWalls component` describes a rigid, diathermal wall permeable only
to `component`. The wall allows the subsystems to exchange energy and `component` while
fixing their total energy and the total mole number of `component`. The wall also fixes
each subsystem's volume and the mole number of each other component in each subsystem. -/
def matterFlowWalls (component : Fin r) (subsystems : Finset (Fin 2)) : Wall r where
  restrictsEnergy := subsystems = Finset.univ
  restrictsVolume := True
  restrictsMoleNumber := fun j => j ≠ component ∨ subsystems = Finset.univ

/-- `matter_flow_constraints` proves that `state_f` agrees with `state_0` on the
total energy of subsystems `0` and `1`, the volume of each subsystem, the total mole
number of `component`, and the mole number of each other component in each subsystem,
assuming `Constraints (matterFlowWalls component) state_0 state_f` (Callen, Section 2.8,
p. 54).
The proof applies the energy and selected-component constraints to the pair of subsystems
and the remaining constraints to each subsystem separately. -/
lemma matter_flow_constraints {component : Fin r}
    (h_constraints : Constraints (matterFlowWalls component) state_0 state_f) :
    (state_f 0).U + (state_f 1).U = (state_0 0).U + (state_0 1).U ∧
    (∀ i, (state_f i).V = (state_0 i).V) ∧
    (state_f 0).N component + (state_f 1).N component =
      (state_0 0).N component + (state_0 1).N component ∧
    ∀ i j, j ≠ component → (state_f i).N j = (state_0 i).N j := by
  -- `refine` separates the energy, volume, and two mole-number constraints.
  refine ⟨?_, ?_, ?_, ?_⟩
  -- The energy constraint on `Finset.univ` fixes the total energy. `Fin.sum_univ_two`
  -- writes the sum explicitly as the energies of subsystems `0` and `1`.
  · simpa [Fin.sum_univ_two] using (h_constraints Finset.univ).1 rfl
  -- The volume constraint on `{i}` fixes the volume of subsystem `i`.
  · intro i
    simpa using (h_constraints {i}).2.1 trivial
  -- For the selected `component`, the constraint on `Finset.univ` fixes its total
  -- mole number. `Or.inr rfl` supplies the condition on the set of subsystems.
  · simpa [Fin.sum_univ_two] using
      (h_constraints Finset.univ).2.2 component (Or.inr rfl)
  -- For `j ≠ component`, `Or.inl hj` gives the mole-number constraint on `{i}`.
  · intro i j hj
    simpa using (h_constraints {i}).2.2 j (Or.inl hj)

/-!
## B. State variations and conservation of energy and mole number
-/

-- `component` is the chemical component that can pass through the wall.
-- `δstate` is the supplied composite-state variation. `δstate i` is the variation
-- of subsystem `i`. The equilibrium theorem also uses a second admissible variation.
variable {component : Fin r} (δstate : CompositeState r 2)

-- For a composite state function `F`, `δ F` evaluates its differential at `state_f`
-- on `δstate`.
local notation:max "δ " stateFunction:max =>
  d stateFunction state_f δstate

-- For a family of subsystem state functions `F`, `δ F i` evaluates the differential
-- of `F i` at `state_f i` on `δstate i`.
local notation:max "δ " stateFunctions:max i:max =>
  d (stateFunctions i) (state_f i) (δstate i)

-- `totalEnergy` is the sum of the two subsystem internal energies.
local notation "totalEnergy" =>
  (fun state : CompositeState r 2 =>
    EquilibriumState.U (state 0) + EquilibriumState.U (state 1))

-- `totalMoleNumber` is the sum of the two subsystem mole numbers of `component`.
local notation "totalMoleNumber" =>
  (fun state : CompositeState r 2 =>
    EquilibriumState.N (state 0) component + EquilibriumState.N (state 1) component)

-- `U_sub i`, `V_sub i`, and `N_sub j i` extract subsystem `i`'s internal energy,
-- volume, and mole number of component `j`, respectively.
local notation "U_sub" =>
  (fun _ : Fin 2 => (EquilibriumState.U : EquilibriumState r → ℝ))

local notation "V_sub" =>
  (fun _ : Fin 2 => (EquilibriumState.V : EquilibriumState r → ℝ))

local notation "N_sub" =>
  (fun (j : Fin r) (_ : Fin 2) (state : EquilibriumState r) =>
    EquilibriumState.N state j)

-- `T i` is the temperature of subsystem `i` at `state_f i`.
local notation "T" =>
  (fun i : Fin 2 => temperature h2 i (state_f i))

-- `μ i` is the chemical potential of `component` in subsystem `i` at `state_f i`.
local notation "μ" =>
  (fun i : Fin 2 => chemicalPotential h2 component i (state_f i))

-- For all real `ε` sufficiently close to `0`, `h_admissible` requires the nearby
-- composite state `state_f + ε • δstate` to satisfy the matter-flow constraints and
-- each nearby subsystem state `(state_f + ε • δstate) i` to lie in its domain `D i`.
-- `h_interior` assumes that each `state_f i` lies in `interior (D i)`.
variable
    (h_admissible : ∀ᶠ ε in 𝓝 (0 : ℝ),
      state_f + ε • δstate ∈ constrainedStates D (matterFlowWalls component) state_0)
    (h_interior : ∀ i, state_f i ∈ interior (D i))

/-- `matter_flow_energy_differential_additivity_two` proves `δ(U₀ + U₁) = δU₀ + δU₁`
at `state_f` for the supplied variation `δstate`. The proof specializes
`variation_of_subsystem_sum` to the two subsystem energy functions.
The lemma requires no admissibility or equilibrium assumption. -/
lemma matter_flow_energy_differential_additivity_two :
    δ totalEnergy = δ U_sub 0 + δ U_sub 1 := by
  -- `variation_of_subsystem_sum` differentiates the sum of subsystem energies.
  -- `fun_prop` proves differentiability of the energy functions, and
  -- `Fin.sum_univ_two` expands the sum over the two subsystems.
  simpa only [Fin.sum_univ_two] using
    (variation_of_subsystem_sum
      (stateFunction := U_sub) (state := state_f) (δstate := δstate)
      (by intro i; fun_prop))

/-- `matter_flow_mole_number_differential_additivity_two` proves
`δ(N₀ + N₁) = δN₀ + δN₁` at `state_f` for the supplied variation `δstate`.
Here `δNᵢ` denotes the mole-number variation of `component` in subsystem `i`.
The proof specializes `variation_of_subsystem_sum` to the two subsystem mole-number
functions for `component`. The lemma requires no admissibility or equilibrium assumption. -/
lemma matter_flow_mole_number_differential_additivity_two :
    δ totalMoleNumber = δ (N_sub component) 0 + δ (N_sub component) 1 := by
  -- `variation_of_subsystem_sum` differentiates the sum of subsystem mole numbers
  -- for `component`. `fun_prop` proves differentiability of the mole-number functions,
  -- and `Fin.sum_univ_two` expands the sum over the two subsystems.
  simpa only [Fin.sum_univ_two] using
    (variation_of_subsystem_sum
      (stateFunction := N_sub component)
      (state := state_f) (δstate := δstate)
      (by intro i; fun_prop))

include h_admissible in
/-- `matter_flow_total_energy_differential_eq_zero` proves `δ(U₀ + U₁) = 0`
along an admissible matter-flow variation, as a differential consequence of total-energy
conservation. The proof uses `matter_flow_constraints` to show that total energy is
constant along the nearby states, then differentiates that constant. -/
lemma matter_flow_total_energy_differential_eq_zero :
    δ totalEnergy = 0 := by
  -- `h_admissible_energy` uses `matter_flow_constraints` to show that total energy along
  -- the nearby states equals the fixed total energy at `state_0`.
  have h_admissible_energy : ∀ᶠ ε in 𝓝 (0 : ℝ),
      totalEnergy (state_f + ε • δstate) = totalEnergy state_0 :=
    h_admissible.mono fun ε hε => (matter_flow_constraints hε.2.1).1
  -- `Filter.EventuallyEq.deriv_eq` equates the derivatives of the nearby energy
  -- function and the constant. `differential_along_straight_variation` identifies
  -- the energy derivative with `δ totalEnergy`. The derivative of the constant
  -- vanishes by `deriv_const`.
  simpa only [differential_along_straight_variation
    (stateFunction := totalEnergy) (state := state_f) (δstate := δstate),
    deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_energy

include h_admissible in
/-- `matter_flow_total_mole_number_differential_eq_zero` proves `δ(N₀ + N₁) = 0`
for the selected `component` along an admissible matter-flow variation. The proof uses
`matter_flow_constraints` to show that the component's total mole number is constant
along the nearby states, then differentiates that constant. -/
lemma matter_flow_total_mole_number_differential_eq_zero :
    δ totalMoleNumber = 0 := by
  -- `h_admissible_moles` uses `matter_flow_constraints` to show that the total mole number
  -- of `component` along the nearby states equals its total mole number at `state_0`.
  have h_admissible_moles : ∀ᶠ ε in 𝓝 (0 : ℝ),
      totalMoleNumber (state_f + ε • δstate) = totalMoleNumber state_0 :=
    h_admissible.mono fun ε hε => (matter_flow_constraints hε.2.1).2.2.1
  -- `Filter.EventuallyEq.deriv_eq` equates the derivatives of the nearby mole-number
  -- function and the constant. `differential_along_straight_variation` identifies
  -- the mole-number derivative with `δ totalMoleNumber`. The derivative of the constant
  -- vanishes by `deriv_const`.
  simpa only [differential_along_straight_variation
    (stateFunction := totalMoleNumber) (state := state_f) (δstate := δstate),
    deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_moles

include h_admissible in
/-- `matter_flow_energy_variation_eq_neg` proves `δU₁ = -δU₀` along an admissible
matter-flow variation (Callen, Eq. (2.58)). The proof combines
`matter_flow_total_energy_differential_eq_zero` with
`matter_flow_energy_differential_additivity_two` to obtain `δU₀ + δU₁ = 0`,
then rearranges the equality. -/
lemma matter_flow_energy_variation_eq_neg :
    δ U_sub 1 = -(δ U_sub 0) := by
  -- `h_sum` obtains zero total-energy variation from admissibility.
  have h_sum := matter_flow_total_energy_differential_eq_zero δstate h_admissible
  -- `rw` expresses the total variation as the sum of subsystem variations.
  -- `linarith` then rearranges `δU₀ + δU₁ = 0`.
  rw [matter_flow_energy_differential_additivity_two] at h_sum
  linarith only [h_sum]

include h_admissible in
/-- `matter_flow_mole_number_variation_eq_neg` proves `δN₁ = -δN₀` for the selected
`component` along an admissible matter-flow variation (Callen, Eq. (2.59)).
The proof combines `matter_flow_total_mole_number_differential_eq_zero` with
`matter_flow_mole_number_differential_additivity_two` to obtain `δN₀ + δN₁ = 0`,
then rearranges the equality. -/
lemma matter_flow_mole_number_variation_eq_neg :
    δ (N_sub component) 1 = -(δ (N_sub component) 0) := by
  -- `h_sum` obtains zero variation of the total mole number of `component` from admissibility.
  have h_sum := matter_flow_total_mole_number_differential_eq_zero δstate h_admissible
  -- `rw` expresses the total variation as the sum of subsystem variations.
  -- `linarith` then rearranges `δN₀ + δN₁ = 0`.
  rw [matter_flow_mole_number_differential_additivity_two] at h_sum
  linarith only [h_sum]

/-!
## C. Entropy stationarity and subsystem variations
-/

include h3 h_interior h_admissible in
/-- `matter_flow_equilibrium_entropy_differential_eq_zero` proves `δS = 0` at
composite equilibrium along an admissible matter-flow variation (Callen, Section 2.8).
The proof first obtains an entropy maximum for `S` from
`isEntropyMaximum_subsystemEntropySum`. The proof then expresses `δS` as the derivative
along the straight variation and applies `lineDeriv_eq_zero` at the maximum. -/
lemma matter_flow_equilibrium_entropy_differential_eq_zero
    (h_eq : h2.IsCompositeEquilibrium (matterFlowWalls component) state_0 state_f) :
    δ S = 0 := by
  -- `h_max` obtains the entropy-maximum property for `S`, the sum of subsystem
  -- entropies, from the equilibrium assumption `h_eq`.
  have h_max := isEntropyMaximum_subsystemEntropySum h2 h3 h_eq
  -- `differential_along_straight_variation` expresses `δS` as the derivative of
  -- `S (state_f + ε • δstate)` at zero. Postulate III and `h_interior` supply
  -- differentiability of the entropy sum.
  rw [differential_along_straight_variation
    (h3.differentiable.subsystemEntropySum h_interior)]
  -- `lineDeriv_eq_zero` gives zero derivative at the entropy maximum because
  -- `h_admissible` keeps the nearby states in the constrained set.
  exact h_max.2.2.lineDeriv_eq_zero h_admissible

include h3 h_interior in
/-- `matter_flow_entropy_differential_additivity_two` proves `δS = δS₀ + δS₁` at `state_f`,
as a differential consequence of entropy additivity (Callen, Eq. (2.32)).
The proof applies `variation_of_subsystem_sum` using subsystem entropy differentiability
from Postulate III and interior membership. The lemma requires no admissibility
or equilibrium assumption. -/
lemma matter_flow_entropy_differential_additivity_two :
    δ S = δ S_sub 0 + δ S_sub 1 := by
  -- `unfold` writes `S` as the sum of subsystem entropies.
  unfold Thermodynamics.subsystemEntropySum
  -- `variation_of_subsystem_sum` differentiates the entropy sum using subsystem
  -- differentiability from Postulate III. `Fin.sum_univ_two` expands the two terms.
  simpa only [Fin.sum_univ_two] using
    (variation_of_subsystem_sum
      (stateFunction := S_sub) (state := state_f) (δstate := δstate)
      (fun i => h3.differentiable.subsystem i (state_f i) (h_interior i)))

include h_admissible in
/-- `matter_flow_volume_variation_eq_zero` proves `δVᵢ = 0` for subsystem `i`
along an admissible matter-flow variation. The proof uses `matter_flow_constraints` to show
that the subsystem's volume is constant along the nearby states, then differentiates
that constant. -/
lemma matter_flow_volume_variation_eq_zero (i : Fin 2) :
    δ V_sub i = 0 := by
  -- `h_admissible_volume` uses `matter_flow_constraints` to show that subsystem `i`'s
  -- volume along the nearby states equals its volume at `state_0 i`.
  have h_admissible_volume : ∀ᶠ ε in 𝓝 (0 : ℝ),
      V_sub i (state_f i + ε • δstate i) = V_sub i (state_0 i) :=
    h_admissible.mono fun ε hε => (matter_flow_constraints hε.2.1).2.1 i
  -- `Filter.EventuallyEq.deriv_eq` equates the derivative along the straight
  -- variation with the derivative of the constant volume.
  -- `differential_along_straight_variation` identifies the volume derivative with
  -- `δ V_sub i`. The derivative of the constant is zero.
  simpa only [differential_along_straight_variation
    (stateFunction := V_sub i) (state := state_f i)
    (δstate := δstate i), deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_volume

include h_admissible in
/-- `matter_flow_mole_number_variation_eq_zero` proves `δNᵢⱼ = 0` in subsystem `i`
for each component `j ≠ component` along an admissible matter-flow variation.
The proof uses `matter_flow_constraints` to show that the mole number of component
`j` is constant along the nearby states, then differentiates that constant. -/
lemma matter_flow_mole_number_variation_eq_zero
    (i : Fin 2) (j : Fin r) (hj : j ≠ component) :
    δ (N_sub j) i = 0 := by
  -- `h_admissible_moles` uses `matter_flow_constraints` and `hj` to show that the
  -- mole number of component `j` in subsystem `i` equals its value at `state_0 i`
  -- along the nearby states.
  have h_admissible_moles : ∀ᶠ ε in 𝓝 (0 : ℝ),
      N_sub j i (state_f i + ε • δstate i) = N_sub j i (state_0 i) :=
    h_admissible.mono fun ε hε => (matter_flow_constraints hε.2.1).2.2.2 i j hj
  -- `Filter.EventuallyEq.deriv_eq` equates the derivative along the straight
  -- variation with the derivative of the constant mole number.
  -- `differential_along_straight_variation` identifies this derivative along the
  -- variation with `δ (N_sub j) i`. The derivative of the constant is zero.
  simpa only [differential_along_straight_variation
    (stateFunction := N_sub j i) (state := state_f i)
    (δstate := δstate i), deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_moles

/-!
## D. Entropy variation and equality of temperatures and chemical potentials
-/

include h3 h_interior h_admissible in
/-- `matter_flow_entropy_differential` proves
`δS = (1/T₀) δU₀ - (μ₀/T₀) δN₀ + (1/T₁) δU₁ - (μ₁/T₁) δN₁`
along an admissible matter-flow variation (Callen, Eq. (2.57)). Here `δNᵢ` is the
mole-number variation of the selected component in subsystem `i`. The proof applies
`entropyTotalDifferential_apply` to each subsystem and removes the volume term and
the mole-number terms for components other than the selected one. The proof then uses
`matter_flow_entropy_differential_additivity_two` to add the two subsystem contributions.
The lemma requires no equilibrium assumption. -/
lemma matter_flow_entropy_differential :
    δ S = ((1 / T 0) * δ U_sub 0 - (μ 0 / T 0) * δ (N_sub component) 0) +
      ((1 / T 1) * δ U_sub 1 - (μ 1 / T 1) * δ (N_sub component) 1) := by
  -- `h_sub` proves that only the energy term and the selected component's mole-number
  -- term contribute to each subsystem's entropy variation.
  have h_sub (i : Fin 2) :
      δ S_sub i = (1 / T i) * δ U_sub i - (μ i / T i) * δ (N_sub component) i := by
    -- `h_sum` reduces the sum over chemical components to the selected component.
    have h_sum :
        (∑ j : Fin r, (chemicalPotential h2 j i (state_f i) / T i) *
          δ (N_sub j) i) = (μ i / T i) * δ (N_sub component) i := by
      -- `Finset.sum_eq_single_of_mem` leaves one term once every other term is zero.
      apply Finset.sum_eq_single_of_mem component (Finset.mem_univ component)
      intro j _ hj
      -- `hj` identifies a component other than the selected one, so its mole-number
      -- variation vanishes by `matter_flow_mole_number_variation_eq_zero`.
      rw [matter_flow_mole_number_variation_eq_zero δstate h_admissible i j hj,
        mul_zero]
    -- `entropyTotalDifferential_apply` gives the full subsystem differential.
    -- `matter_flow_volume_variation_eq_zero` removes the volume term, and `h_sum`
    -- supplies the remaining mole-number term with coefficient `-μᵢ/Tᵢ`.
    simpa only [matter_flow_volume_variation_eq_zero δstate h_admissible i,
      mul_zero, add_zero, h_sum] using
      entropyTotalDifferential_apply h2 h3 i (state_f i)
        (h_interior i) (δstate i)
  -- `rw` expands `δS` into its two subsystem contributions and substitutes `h_sub`
  -- for each contribution.
  rw [matter_flow_entropy_differential_additivity_two h2 h3 δstate h_interior,
    h_sub 0, h_sub 1]

include h3 h_interior h_admissible in
/-- `matter_flow_entropy_differential_reduced` proves
`δS = (1/T₀ - 1/T₁) δU₀ - (μ₀/T₀ - μ₁/T₁) δN₀` along an admissible
matter-flow variation (Callen, Eq. (2.60)). The proof substitutes
`matter_flow_energy_variation_eq_neg` and `matter_flow_mole_number_variation_eq_neg`
into `matter_flow_entropy_differential` and collects the energy and mole-number terms.
The lemma requires no equilibrium assumption. -/
lemma matter_flow_entropy_differential_reduced :
    δ S = (1 / T 0 - 1 / T 1) * δ U_sub 0 -
      (μ 0 / T 0 - μ 1 / T 1) * δ (N_sub component) 0 := by
  -- `rw` substitutes the entropy-variation formula, then replaces `δU₁` with
  -- `-δU₀` and the selected component's `δN₁` with `-δN₀`.
  rw [matter_flow_entropy_differential h2 h3 δstate h_admissible h_interior,
    matter_flow_energy_variation_eq_neg δstate h_admissible,
    matter_flow_mole_number_variation_eq_neg δstate h_admissible]
  -- `ring` collects the terms multiplying `δU₀` and `δN₀`.
  ring

include h3 h_interior h_admissible in
/-- `matter_flow_equilibrium_inverse_temperatures_eq` proves `1/T₀ = 1/T₁` at
composite equilibrium when the supplied admissible variation satisfies `δN₀ = 0`
and `δU₀ ≠ 0` (Callen, Eq. (2.61)). The proof combines entropy stationarity
with `matter_flow_entropy_differential_reduced`. The hypothesis `h_fixed_mole_number`
removes the selected component's mole-number term, giving `(1/T₀ - 1/T₁) δU₀ = 0`.
Since `h_exchange` gives `δU₀ ≠ 0`, the difference of inverse temperatures vanishes. -/
lemma matter_flow_equilibrium_inverse_temperatures_eq
    (h_eq : h2.IsCompositeEquilibrium (matterFlowWalls component) state_0 state_f)
    (h_fixed_mole_number : δ (N_sub component) 0 = 0)
    (h_exchange : δ U_sub 0 ≠ 0) :
    1 / T 0 = 1 / T 1 := by
  -- `h_zero` obtains `δS = 0` from the equilibrium and admissibility assumptions.
  have h_zero := matter_flow_equilibrium_entropy_differential_eq_zero
    h2 h3 δstate h_admissible h_interior h_eq
  -- `rw` substitutes the reduced entropy variation into `h_zero`.
  rw [matter_flow_entropy_differential_reduced
    h2 h3 δstate h_admissible h_interior] at h_zero
  -- `h_fixed_mole_number` removes the mole-number term, leaving `(1/T₀ - 1/T₁) δU₀ = 0`.
  simp only [h_fixed_mole_number, mul_zero, sub_zero] at h_zero
  -- `mul_eq_zero` gives that one factor vanishes. `h_exchange` excludes `δU₀ = 0`,
  -- and `sub_eq_zero` converts the vanishing difference into equality of inverses.
  exact sub_eq_zero.mp ((mul_eq_zero.mp h_zero).resolve_right h_exchange)

include h3 h_interior h_admissible in
/-- `matter_flow_equilibrium_muOverT_eq` proves `μ₀/T₀ = μ₁/T₁` for the selected
component at composite equilibrium when the supplied admissible variation satisfies
`δU₀ = 0` and `δN₀ ≠ 0` (Callen, Eq. (2.62)). The proof combines entropy
stationarity with `matter_flow_entropy_differential_reduced`. The hypothesis
`h_fixed_energy` removes the energy term. After cancelling the minus sign,
`(μ₀/T₀ - μ₁/T₁) δN₀ = 0`. Since `h_exchange` gives `δN₀ ≠ 0`, the difference
of the two ratios vanishes. -/
lemma matter_flow_equilibrium_muOverT_eq
    (h_eq : h2.IsCompositeEquilibrium (matterFlowWalls component) state_0 state_f)
    (h_fixed_energy : δ U_sub 0 = 0) (h_exchange : δ (N_sub component) 0 ≠ 0) :
    μ 0 / T 0 = μ 1 / T 1 := by
  -- `h_zero` obtains `δS = 0` from the equilibrium and admissibility assumptions.
  have h_zero := matter_flow_equilibrium_entropy_differential_eq_zero
    h2 h3 δstate h_admissible h_interior h_eq
  -- `rw` substitutes the reduced entropy variation into `h_zero`.
  rw [matter_flow_entropy_differential_reduced
    h2 h3 δstate h_admissible h_interior] at h_zero
  -- `h_fixed_energy` removes the energy term, and `neg_eq_zero` gives
  -- `(μ₀/T₀ - μ₁/T₁) δN₀ = 0`.
  simp only [h_fixed_energy, mul_zero, zero_sub, neg_eq_zero] at h_zero
  -- `mul_eq_zero` gives that one factor vanishes. `h_exchange` excludes `δN₀ = 0`,
  -- and `sub_eq_zero` gives `μ₀/T₀ = μ₁/T₁`.
  exact sub_eq_zero.mp ((mul_eq_zero.mp h_zero).resolve_right h_exchange)

include h3 h_interior h_admissible in
/-- `matter_flow_equilibrium_temperatures_and_chemical_potentials_eq` proves
`T₀ = T₁` and `μ₀ = μ₁` for the selected component at composite equilibrium for
two supplied admissible variations (Callen, Eqs. (2.61)–(2.62)). In subsystem `0`,
`δstate` has nonzero energy variation and zero variation of the selected component's
mole number, while `δstate_matter` has nonzero variation of that mole number and zero
energy variation. The proof uses the energy exchange to obtain equal inverse
temperatures and the matter exchange to obtain equal ratios `μ₀/T₀ = μ₁/T₁`.
Injectivity of inversion gives equal temperatures. Positivity of the common
temperature then gives equal chemical potentials by cancellation. -/
lemma matter_flow_equilibrium_temperatures_and_chemical_potentials_eq
    (h_eq : h2.IsCompositeEquilibrium (matterFlowWalls component) state_0 state_f)
    (h_fixed_mole_number : δ (N_sub component) 0 = 0)
    (h_energy_exchange : δ U_sub 0 ≠ 0)
    (δstate_matter : CompositeState r 2)
    (h_matter_admissible : ∀ᶠ ε in 𝓝 (0 : ℝ),
      state_f + ε • δstate_matter ∈
        constrainedStates D (matterFlowWalls component) state_0)
    (h_matter_fixed_energy : d (U_sub 0) (state_f 0) (δstate_matter 0) = 0)
    (h_matter_exchange :
      d (N_sub component 0) (state_f 0) (δstate_matter 0) ≠ 0) :
    T 0 = T 1 ∧ μ 0 = μ 1 := by
  -- `h_invT` applies the inverse-temperature equality to the energy exchange `δstate`.
  have h_invT := matter_flow_equilibrium_inverse_temperatures_eq
    h2 h3 δstate h_admissible h_interior h_eq h_fixed_mole_number h_energy_exchange
  -- `h_muOverT` applies the equality of the selected component's ratios `μᵢ/Tᵢ`
  -- to the matter exchange `δstate_matter` at the same equilibrium state.
  have h_muOverT := matter_flow_equilibrium_muOverT_eq
    h2 h3 δstate_matter h_matter_admissible h_interior h_eq
      h_matter_fixed_energy h_matter_exchange
  -- `one_div` writes the reciprocals as inverses. `inv_injective` then gives `T₀ = T₁`.
  have hT : T 0 = T 1 := inv_injective (by simpa only [one_div] using h_invT)
  -- `hT` supplies the temperature equality. It remains to show `μ₀ = μ₁`.
  refine ⟨hT, ?_⟩
  -- `temperature_pos` gives `T₁ > 0`, so `div_left_inj'` allows cancellation of `T₁`.
  apply (div_left_inj' (temperature_pos h2 h3 1 (state_f 1) (h_interior 1)).ne').mp
  -- Rewriting `T₀` as `T₁` in `h_muOverT` gives `μ₀/T₁ = μ₁/T₁`, as required.
  simpa only [hT] using h_muOverT

/-!
## E. Direction of matter flow at equal temperatures
-/

include h3 h_interior h_admissible in
/-- `matter_flow_entropy_differential_of_temperatures_eq` proves
`δS = ((μ₁ - μ₀)/T₀) δN₀` for the selected component along an admissible matter-flow
variation when `T₀ = T₁` (Callen, Eq. (2.63)). The proof substitutes the common
temperature into `matter_flow_entropy_differential_reduced`. The energy term vanishes,
leaving the selected component's mole-number variation. The lemma requires no
equilibrium assumption. -/
lemma matter_flow_entropy_differential_of_temperatures_eq (hT : T 0 = T 1) :
    δ S = ((μ 1 - μ 0) / T 0) * δ (N_sub component) 0 := by
  -- `hS` gives the energy and mole-number terms in the reduced entropy variation.
  have hS := matter_flow_entropy_differential_reduced
    h2 h3 δstate h_admissible h_interior
  -- Rewriting `T₁` as `T₀` makes the energy coefficient zero. The minus sign on the
  -- remaining term changes `μ₀ - μ₁` to `μ₁ - μ₀`.
  simpa only [← hT, sub_self, zero_mul, zero_sub,
    sub_div, ← neg_mul, neg_sub] using hS

include h3 h_interior h_admissible in
/-- `matter_flow_toward_lower_chemical_potential` proves `δN₀ < 0` for the selected
component along an admissible variation when `T₀ = T₁`, `μ₁ < μ₀`, and `δS > 0`
(Callen, discussion following Eq. (2.63)). The proof uses
`matter_flow_entropy_differential_of_temperatures_eq` to express `δS` as
`((μ₁ - μ₀)/T₀) δN₀`. Since `μ₁ < μ₀` and `T₀ > 0`, the coefficient of `δN₀` is
negative. A positive entropy variation therefore requires `δN₀ < 0`. This is a
first-order condition on the supplied variation. -/
lemma matter_flow_toward_lower_chemical_potential
    (hT : T 0 = T 1) (hμ : μ 1 < μ 0)
    (h_entropy_increases : 0 < δ S) : δ (N_sub component) 0 < 0 := by
  -- `hS` gives the entropy variation at the common temperature.
  have hS := matter_flow_entropy_differential_of_temperatures_eq
    h2 h3 δstate h_admissible h_interior hT
  -- `hμ` gives `μ₁ - μ₀ < 0`, and `temperature_pos` gives `T₀ > 0`.
  -- Thus the coefficient `(μ₁ - μ₀)/T₀` of `δN₀` is negative.
  have h_coeff : (μ 1 - μ 0) / T 0 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hμ)
      (temperature_pos h2 h3 0 (state_f 0) (h_interior 0))
  -- `rw` expresses the positive entropy variation as the product of this
  -- coefficient and `δN₀`.
  rw [hS] at h_entropy_increases
  -- If `δN₀` were nonnegative, this product would be nonpositive, contradicting
  -- the hypothesis that the entropy variation is positive.
  by_contra hN_nonneg
  have h_nonpos := mul_nonpos_of_nonpos_of_nonneg h_coeff.le (le_of_not_gt hN_nonneg)
  linarith only [h_entropy_increases, h_nonpos]

end MatterFlowEquilibrium

end Thermodynamics
