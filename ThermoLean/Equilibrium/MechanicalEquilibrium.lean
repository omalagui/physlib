/-
Copyright (c) 2026 Omar Aguilar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omar Aguilar, Fabio Anza
-/

import ThermoLean.Mathematics
import ThermoLean.Relations.FundamentalRelations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mechanical equilibrium of two subsystems

Equality of temperatures and pressures from entropy maximization under mechanical constraints.

## i. Overview

`mechanical_equilibrium_temperatures_and_pressures_eq` proves `T₀ = T₁` and `P₀ = P₁`
for two subsystems in mutual thermal and mechanical equilibrium, each with `r` chemical
components. The subsystems are separated by a movable, diathermal wall impermeable to
matter. Their individual energies and volumes can vary while their total energy, total
volume, and each subsystem's component mole numbers remain fixed.
Here `Tᵢ = temperature h2 i (state_f i)` and `Pᵢ = pressure h2 i (state_f i)` are the
temperature and pressure of subsystem `i` at its final state. The subscripts `0` and `1`
label the two subsystems and correspond to subsystems 1 and 2 in Callen.

To prove `T₀ = T₁` and `P₀ = P₁`, we first need to relate the composite entropy to the
sum of the two subsystem entropies. Postulate II supplies the composite entropy
`h2.entropy` and the subsystem entropies `S_sub i = entropyFundamentalRelation h2 i`.
The notation `S` denotes `subsystemEntropySum S_sub`, the sum of the two subsystem entropies.
Postulate III identifies `h2.entropy` with `S` at any composite state `state` for which
each subsystem state `state i` lies in its domain `D i`. The lemma
`isEntropyMaximum_subsystemEntropySum` then uses this equality to show that if
`state_f` maximizes `h2.entropy` under the constraints imposed by `mechanicalWalls`
relative to `state_0`, then `state_f` also maximizes `S` under those same constraints.

Since `S` is differentiable at `state_f`, this entropy maximum implies that `S`’s
first-order change vanishes along the admissible variation `δstate`. To use the entropy
maximum at `state_f` along the variation `δstate`, the nearby states must remain
admissible. The hypothesis `h_admissible` requires `state_f + ε • δstate` to belong to
`constrainedStates D mechanicalWalls state_0` for all real `ε` sufficiently close to `0`.
Thus, for each such `ε`, the composite state `state_f + ε • δstate` satisfies the
mechanical constraints fixed by `state_0`, and each subsystem state
`(state_f + ε • δstate) i` lies in its domain `D i`.

For any composite state function `F`, including the entropy sum `S`, we write
`δF = d F state_f δstate` for the differential of `F` at `state_f` evaluated on the
variation `δstate`. Similarly, for a state function `Fᵢ` of subsystem `i`, we write
`δFᵢ = d Fᵢ (state_f i) (δstate i)` for the differential of `Fᵢ` at `state_f i`
evaluated on the subsystem variation `δstate i`.

`mechanical_energy_variation_eq_neg` proves `δU₁ = -δU₀`, and
`mechanical_volume_variation_eq_neg` proves `δV₁ = -δV₀` along the admissible
variation. First, `mechanical_constraints` gives conservation of total energy and total
volume along the nearby states. Next, `mechanical_total_energy_differential_eq_zero`
and `mechanical_total_volume_differential_eq_zero` give `δ(U₀ + U₁) = 0` and
`δ(V₀ + V₁) = 0`. The proofs then use `mechanical_energy_differential_additivity_two`
and `mechanical_volume_differential_additivity_two` to write `δU₀ + δU₁ = 0` and
`δV₀ + δV₁ = 0` and rearrange each equality.

`mechanical_equilibrium_entropy_differential_eq_zero` proves `δS = 0` at equilibrium.
The proof first uses `isEntropyMaximum_subsystemEntropySum` to obtain an entropy
maximum for `S` at `state_f`. The proof then uses `differential_along_straight_variation`
to express `δS` as the derivative of `S (state_f + ε • δstate)` at `ε = 0`.
Finally, `lineDeriv_eq_zero` gives zero derivative at the maximum along the admissible
variation.

`mechanical_entropy_differential` expresses `δS` in terms of the energy and volume
variations of both subsystems. The proof first applies `entropyTotalDifferential_apply`
to each subsystem. Next, `mechanical_mole_number_variation_eq_zero` removes the
mole-number terms, giving `δSᵢ = (1/Tᵢ) δUᵢ + (Pᵢ/Tᵢ) δVᵢ`. The proof then uses
`mechanical_entropy_differential_additivity_two` to add the two subsystem entropy
variations. The lemma `mechanical_entropy_differential_reduced` substitutes
`δU₁ = -δU₀` and `δV₁ = -δV₀` to obtain
`δS = (1/T₀ - 1/T₁) δU₀ + (P₀/T₀ - P₁/T₁) δV₀`.

At equilibrium, the reduced expression for `δS` vanishes along each of the two
admissible variations assumed by the final theorem. Along the first variation,
`δstate`, subsystem `0` has zero volume variation and nonzero internal energy variation.
The volume term vanishes, so `mechanical_equilibrium_inverse_temperatures_eq` gives
`1/T₀ = 1/T₁`. Along the second variation, `δstate_volume`, subsystem `0` has zero
internal energy variation and nonzero volume variation. The energy term vanishes, so
`mechanical_equilibrium_pressure_div_temperature_eq` gives `P₀/T₀ = P₁/T₁`.

Finally, `mechanical_equilibrium_temperatures_and_pressures_eq` uses equality of
inverse temperatures to obtain `T₀ = T₁`. Since the common temperature is positive,
equality of the pressure-to-temperature ratios then gives `P₀ = P₁`. These are
necessary conditions for mutual thermal and mechanical equilibrium under the stated
assumptions.

## ii. Key results

- `mechanical_constraints` proves that `state_f` agrees with `state_0` on the total
  energy and total volume of subsystems `0` and `1`, and on the mole number of each
  chemical component in each subsystem.
- `mechanical_energy_differential_additivity_two` proves `δ(U₀ + U₁) = δU₀ + δU₁`.
- `mechanical_volume_differential_additivity_two` proves `δ(V₀ + V₁) = δV₀ + δV₁`.
- `mechanical_total_energy_differential_eq_zero` proves `δ(U₀ + U₁) = 0`
  along an admissible mechanical variation.
- `mechanical_total_volume_differential_eq_zero` proves `δ(V₀ + V₁) = 0`
  along an admissible mechanical variation.
- `mechanical_energy_variation_eq_neg` proves `δU₁ = -δU₀`
  along an admissible mechanical variation.
- `mechanical_volume_variation_eq_neg` proves `δV₁ = -δV₀`
  along an admissible mechanical variation.
- `mechanical_equilibrium_entropy_differential_eq_zero` proves `δS = 0`
  at equilibrium along an admissible mechanical variation.
- `mechanical_entropy_differential_additivity_two` proves `δS = δS₀ + δS₁`.
- `mechanical_mole_number_variation_eq_zero` proves `δNᵢⱼ = 0` for each component
  in each subsystem along an admissible mechanical variation.
- `mechanical_entropy_differential` proves
  `δS = (1/T₀) δU₀ + (P₀/T₀) δV₀ + (1/T₁) δU₁ + (P₁/T₁) δV₁`.
- `mechanical_entropy_differential_reduced` proves
  `δS = (1/T₀ - 1/T₁) δU₀ + (P₀/T₀ - P₁/T₁) δV₀`.
- `mechanical_equilibrium_inverse_temperatures_eq` proves `1/T₀ = 1/T₁` at equilibrium
  when the admissible variation satisfies `δV₀ = 0` and `δU₀ ≠ 0`.
- `mechanical_equilibrium_pressure_div_temperature_eq` proves `P₀/T₀ = P₁/T₁` at
  equilibrium when the admissible variation satisfies `δU₀ = 0` and `δV₀ ≠ 0`.
- `mechanical_equilibrium_temperatures_and_pressures_eq` proves `T₀ = T₁` and `P₀ = P₁`
  at equilibrium given both admissible variations.

## iii. Table of contents

- A. Mechanical constraints
- B. State variations and conservation of energy and volume
- C. Entropy stationarity and subsystem variations
- D. Entropy variation and equality of temperatures and pressures

## iv. References

Herbert B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd edition, John Wiley & Sons, 1985. [ref: callen_thermodynamics]

* Section 2.4, p. 43, Eq. (2.32) gives entropy additivity for two subsystems.
* Section 2.7, pp. 49–50, describes the movable, diathermal wall impermeable to matter.
  Equations (2.46)–(2.47) on p. 50 fix the total energy and total volume.
* Section 2.7, p. 50, Eqs. (2.48)–(2.52) give entropy stationarity, expand the entropy
  differential, and reduce it using the energy and volume constraints.
* Section 2.7, pp. 50–51, Eqs. (2.53)–(2.56) give equality of the inverse temperatures
  and pressure-to-temperature ratios, followed by equality of temperatures and pressures.

This development was informed by Nathaneal Sajan's fundamental-relation work.
-/

namespace Thermodynamics

open Set Filter EquilibriumState ContinuousLinearMap
open scoped Topology BigOperators

section MechanicalEquilibrium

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
## A. Mechanical constraints
-/

/-- `mechanicalWalls` restricts the total energy and total volume of the two
subsystems while allowing energy and volume exchange between them. The walls also fix
each subsystem's component mole numbers. Both `restrictsEnergy` and `restrictsVolume`
hold only for the set of both subsystems. -/
def mechanicalWalls (subsystems : Finset (Fin 2)) : Wall r where
  restrictsEnergy := subsystems = Finset.univ
  restrictsVolume := subsystems = Finset.univ
  restrictsMoleNumber := fun _ => True

/-- `mechanical_constraints` proves that `state_f` agrees with `state_0` on the
total energy and total volume of subsystems `0` and `1` and on the mole number of each
chemical component in each subsystem, assuming `Constraints mechanicalWalls state_0 state_f`
(Callen, Section 2.7, p. 50, Eqs. (2.46)–(2.47) and the preceding setup).
The proof applies the energy and volume constraints to the pair of subsystems and the
mole-number constraint to each subsystem separately. -/
lemma mechanical_constraints
    (h_constraints : Constraints mechanicalWalls state_0 state_f) :
    (state_f 0).U + (state_f 1).U = (state_0 0).U + (state_0 1).U ∧
    (state_f 0).V + (state_f 1).V = (state_0 0).V + (state_0 1).V ∧
    ∀ i, (state_f i).N = (state_0 i).N := by
  -- `refine` separates conservation of total energy, total volume, and mole numbers.
  refine ⟨?_, ?_, ?_⟩
  -- The energy constraint on `Finset.univ` fixes the total energy. `Fin.sum_univ_two`
  -- writes the sum explicitly as the energies of subsystems `0` and `1`.
  · simpa [Fin.sum_univ_two] using (h_constraints Finset.univ).1 rfl
  -- The volume constraint on `Finset.univ` likewise fixes the total volume.
  · simpa [Fin.sum_univ_two] using (h_constraints Finset.univ).2.1 rfl
  -- The constraint on `{i}` fixes the component mole numbers of subsystem `i`.
  · intro i
    -- `funext j` reduces equality of the mole-number functions to equality for component `j`.
    funext j
    simpa using (h_constraints {i}).2.2 j trivial

/-!
## B. State variations and conservation of energy and volume
-/

-- `δstate` is the supplied composite-state variation. `δstate i` is the variation
-- of subsystem `i`. The final theorem also uses a second admissible variation.
variable (δstate : CompositeState r 2)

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

-- `totalVolume` is the sum of the two subsystem volumes.
local notation "totalVolume" =>
  (fun state : CompositeState r 2 =>
    EquilibriumState.V (state 0) + EquilibriumState.V (state 1))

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

-- `P i` is the pressure of subsystem `i` at `state_f i`.
local notation "P" =>
  (fun i : Fin 2 => pressure h2 i (state_f i))

-- For all real `ε` sufficiently close to `0`, `h_admissible` requires the nearby
-- composite state `state_f + ε • δstate` to satisfy the mechanical constraints and
-- each nearby subsystem state `(state_f + ε • δstate) i` to lie in its domain `D i`.
-- `h_interior` assumes that each `state_f i` lies in `interior (D i)`.
variable
    (h_admissible : ∀ᶠ ε in 𝓝 (0 : ℝ),
      state_f + ε • δstate ∈ constrainedStates D mechanicalWalls state_0)
    (h_interior : ∀ i, state_f i ∈ interior (D i))

/-- `mechanical_energy_differential_additivity_two` proves `δ(U₀ + U₁) = δU₀ + δU₁`
at `state_f` for the supplied variation `δstate`. The proof specializes
`variation_of_subsystem_sum` to the two subsystem energy functions.
The lemma requires no admissibility or equilibrium assumption. -/
lemma mechanical_energy_differential_additivity_two :
    δ totalEnergy = δ U_sub 0 + δ U_sub 1 := by
  -- `variation_of_subsystem_sum` differentiates the sum of subsystem energies.
  -- `fun_prop` proves differentiability of the energy functions, and
  -- `Fin.sum_univ_two` expands the sum over the two subsystems.
  simpa only [Fin.sum_univ_two] using
    (variation_of_subsystem_sum
      (stateFunction := U_sub) (state := state_f) (δstate := δstate)
      (by intro i; fun_prop))

/-- `mechanical_volume_differential_additivity_two` proves `δ(V₀ + V₁) = δV₀ + δV₁`
at `state_f` for the supplied variation `δstate`. The proof specializes
`variation_of_subsystem_sum` to the two subsystem volume functions.
The lemma requires no admissibility or equilibrium assumption. -/
lemma mechanical_volume_differential_additivity_two :
    δ totalVolume = δ V_sub 0 + δ V_sub 1 := by
  -- `variation_of_subsystem_sum` differentiates the sum of subsystem volumes.
  -- `fun_prop` proves differentiability of the volume functions, and
  -- `Fin.sum_univ_two` expands the sum over the two subsystems.
  simpa only [Fin.sum_univ_two] using
    (variation_of_subsystem_sum
      (stateFunction := V_sub) (state := state_f) (δstate := δstate)
      (by intro i; fun_prop))

include h_admissible in
/-- `mechanical_total_energy_differential_eq_zero` proves `δ(U₀ + U₁) = 0`
along an admissible mechanical variation, as a differential consequence of total-energy
conservation (Callen, Eq. (2.46)). The proof uses `mechanical_constraints` to show that
total energy is constant along the nearby states, then differentiates that constant. -/
lemma mechanical_total_energy_differential_eq_zero :
    δ totalEnergy = 0 := by
  -- `h_admissible_energy` uses `mechanical_constraints` to show that total energy along
  -- the nearby states equals the fixed total energy at `state_0`.
  have h_admissible_energy : ∀ᶠ ε in 𝓝 (0 : ℝ),
      totalEnergy (state_f + ε • δstate) = totalEnergy state_0 :=
    h_admissible.mono fun ε hε => (mechanical_constraints hε.2.1).1
  -- `Filter.EventuallyEq.deriv_eq` equates the derivatives of the nearby energy
  -- function and the constant. `differential_along_straight_variation` identifies
  -- the energy derivative with `δ totalEnergy`. The derivative of the constant
  -- vanishes by `deriv_const`.
  simpa only [differential_along_straight_variation
    (stateFunction := totalEnergy) (state := state_f) (δstate := δstate),
    deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_energy

include h_admissible in
/-- `mechanical_total_volume_differential_eq_zero` proves `δ(V₀ + V₁) = 0`
along an admissible mechanical variation, as a differential consequence of total-volume
conservation (Callen, Eq. (2.47)). The proof uses `mechanical_constraints` to show that
total volume is constant along the nearby states, then differentiates that constant. -/
lemma mechanical_total_volume_differential_eq_zero :
    δ totalVolume = 0 := by
  -- `h_admissible_volume` uses `mechanical_constraints` to show that total volume along
  -- the nearby states equals the fixed total volume at `state_0`.
  have h_admissible_volume : ∀ᶠ ε in 𝓝 (0 : ℝ),
      totalVolume (state_f + ε • δstate) = totalVolume state_0 :=
    h_admissible.mono fun ε hε => (mechanical_constraints hε.2.1).2.1
  -- `Filter.EventuallyEq.deriv_eq` equates the derivatives of the nearby volume
  -- function and the constant. `differential_along_straight_variation` identifies
  -- the volume derivative with `δ totalVolume`. The derivative of the constant
  -- vanishes by `deriv_const`.
  simpa only [differential_along_straight_variation
    (stateFunction := totalVolume) (state := state_f) (δstate := δstate),
    deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_volume

include h_admissible in
/-- `mechanical_energy_variation_eq_neg` proves `δU₁ = -δU₀` along an admissible
mechanical variation (Callen, Eq. (2.50)). The proof combines
`mechanical_total_energy_differential_eq_zero` with
`mechanical_energy_differential_additivity_two` to obtain `δU₀ + δU₁ = 0`,
then rearranges the equality. -/
lemma mechanical_energy_variation_eq_neg :
    δ U_sub 1 = -(δ U_sub 0) := by
  -- `h_sum` obtains zero total-energy variation from admissibility.
  have h_sum := mechanical_total_energy_differential_eq_zero δstate h_admissible
  -- `rw` expresses the total variation as the sum of subsystem variations.
  -- `linarith` then rearranges `δU₀ + δU₁ = 0`.
  rw [mechanical_energy_differential_additivity_two] at h_sum
  linarith only [h_sum]

include h_admissible in
/-- `mechanical_volume_variation_eq_neg` proves `δV₁ = -δV₀` along an admissible
mechanical variation (Callen, Eq. (2.51)). The proof combines
`mechanical_total_volume_differential_eq_zero` with
`mechanical_volume_differential_additivity_two` to obtain `δV₀ + δV₁ = 0`,
then rearranges the equality. -/
lemma mechanical_volume_variation_eq_neg :
    δ V_sub 1 = -(δ V_sub 0) := by
  -- `h_sum` obtains zero total-volume variation from admissibility.
  have h_sum := mechanical_total_volume_differential_eq_zero δstate h_admissible
  -- `rw` expresses the total variation as the sum of subsystem variations.
  -- `linarith` then rearranges `δV₀ + δV₁ = 0`.
  rw [mechanical_volume_differential_additivity_two] at h_sum
  linarith only [h_sum]

/-!
## C. Entropy stationarity and subsystem variations
-/

include h3 h_interior h_admissible in
/-- `mechanical_equilibrium_entropy_differential_eq_zero` proves `δS = 0` at
composite equilibrium along an admissible mechanical variation (Callen, Eq. (2.48)).
The proof first obtains an entropy maximum for `S` from
`isEntropyMaximum_subsystemEntropySum`. The proof then expresses `δS` as the derivative
along the straight variation and applies `lineDeriv_eq_zero` at the maximum. -/
lemma mechanical_equilibrium_entropy_differential_eq_zero
    (h_eq : h2.IsCompositeEquilibrium mechanicalWalls state_0 state_f) :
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
/-- `mechanical_entropy_differential_additivity_two` proves `δS = δS₀ + δS₁` at `state_f`,
as a differential consequence of entropy additivity (Callen, Eq. (2.32)).
The proof applies `variation_of_subsystem_sum` using subsystem entropy differentiability
from Postulate III and interior membership. The lemma requires no admissibility
or equilibrium assumption. -/
lemma mechanical_entropy_differential_additivity_two :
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
/-- `mechanical_mole_number_variation_eq_zero` proves `δNᵢⱼ = 0` for component `j`
in subsystem `i` along an admissible mechanical variation. The proof uses
`mechanical_constraints` to show that the component's mole number is constant along
the nearby states, then differentiates that constant. -/
lemma mechanical_mole_number_variation_eq_zero
    (i : Fin 2) (j : Fin r) :
    δ (N_sub j) i = 0 := by
  -- `h_admissible_moles` uses `mechanical_constraints` to fix the mole-number function
  -- along the nearby states. `congrFun` evaluates the equality at component `j`.
  have h_admissible_moles : ∀ᶠ ε in 𝓝 (0 : ℝ),
      N_sub j i (state_f i + ε • δstate i) =
        N_sub j i (state_0 i) :=
    h_admissible.mono fun ε hε =>
      congrFun ((mechanical_constraints hε.2.1).2.2 i) j
  -- `Filter.EventuallyEq.deriv_eq` equates the derivative along the straight
  -- variation with the derivative of the constant mole number.
  -- `differential_along_straight_variation` identifies this derivative along the
  -- variation with `δ (N_sub j) i`. The derivative of the constant is zero.
  simpa only [differential_along_straight_variation
    (stateFunction := N_sub j i) (state := state_f i)
    (δstate := δstate i), deriv_const] using
    Filter.EventuallyEq.deriv_eq h_admissible_moles

/-!
## D. Entropy variation and equality of temperatures and pressures
-/

include h3 h_interior h_admissible in
/-- `mechanical_entropy_differential` proves
`δS = (1/T₀) δU₀ + (P₀/T₀) δV₀ + (1/T₁) δU₁ + (P₁/T₁) δV₁`
along an admissible mechanical variation. This is Callen’s Eq. (2.49) with its entropy
derivatives expressed in terms of temperature and pressure. The proof applies
`entropyTotalDifferential_apply` to each subsystem, removes the zero mole-number
variations, and uses `mechanical_entropy_differential_additivity_two` to add the two
subsystem contributions. The lemma requires no equilibrium assumption. -/
lemma mechanical_entropy_differential :
    δ S = ((1 / T 0) * δ U_sub 0 + (P 0 / T 0) * δ V_sub 0) +
      ((1 / T 1) * δ U_sub 1 + (P 1 / T 1) * δ V_sub 1) := by
  -- `h_sub` proves that only the energy and volume terms contribute to each
  -- subsystem's entropy variation. `entropyTotalDifferential_apply` gives the full
  -- differential, and `mechanical_mole_number_variation_eq_zero` removes the
  -- component mole-number terms.
  have h_sub (i : Fin 2) :
      δ S_sub i = (1 / T i) * δ U_sub i + (P i / T i) * δ V_sub i := by
    simpa only [mechanical_mole_number_variation_eq_zero δstate h_admissible i,
      mul_zero, Finset.sum_const_zero, sub_zero] using
      entropyTotalDifferential_apply h2 h3 i (state_f i)
        (h_interior i) (δstate i)
  -- `rw` expands `δS` into its two subsystem contributions and substitutes `h_sub`
  -- for each contribution.
  rw [mechanical_entropy_differential_additivity_two h2 h3 δstate h_interior, h_sub 0, h_sub 1]

include h3 h_interior h_admissible in
/-- `mechanical_entropy_differential_reduced` proves
`δS = (1/T₀ - 1/T₁) δU₀ + (P₀/T₀ - P₁/T₁) δV₀` along an admissible
mechanical variation (Callen, Eq. (2.52)). The proof substitutes
`mechanical_energy_variation_eq_neg` and `mechanical_volume_variation_eq_neg`
into `mechanical_entropy_differential` and collects the energy and volume terms.
The lemma requires no equilibrium assumption. -/
lemma mechanical_entropy_differential_reduced :
    δ S = (1 / T 0 - 1 / T 1) * δ U_sub 0 +
      (P 0 / T 0 - P 1 / T 1) * δ V_sub 0 := by
  -- `rw` substitutes the entropy-variation formula, then replaces `δU₁` with
  -- `-δU₀` and `δV₁` with `-δV₀`.
  rw [mechanical_entropy_differential h2 h3 δstate h_admissible h_interior,
    mechanical_energy_variation_eq_neg δstate h_admissible,
    mechanical_volume_variation_eq_neg δstate h_admissible]
  -- `ring` collects the terms multiplying `δU₀` and `δV₀`.
  ring

include h3 h_interior h_admissible in
/-- `mechanical_equilibrium_inverse_temperatures_eq` proves `1/T₀ = 1/T₁` at
composite equilibrium when the supplied admissible variation satisfies `δV₀ = 0`
and `δU₀ ≠ 0` (Callen, Eq. (2.53)). The proof combines entropy stationarity
with `mechanical_entropy_differential_reduced`. The hypothesis `h_fixed_volume`
removes the volume term, giving `(1/T₀ - 1/T₁) δU₀ = 0`. Since `h_exchange`
gives `δU₀ ≠ 0`, the difference of inverse temperatures vanishes. -/
lemma mechanical_equilibrium_inverse_temperatures_eq
    (h_eq : h2.IsCompositeEquilibrium mechanicalWalls state_0 state_f)
    (h_fixed_volume : δ V_sub 0 = 0) (h_exchange : δ U_sub 0 ≠ 0) :
    1 / T 0 = 1 / T 1 := by
  -- `h_zero` obtains `δS = 0` from the equilibrium and admissibility assumptions.
  have h_zero := mechanical_equilibrium_entropy_differential_eq_zero
    h2 h3 δstate h_admissible h_interior h_eq
  -- `rw` substitutes the reduced entropy variation into `h_zero`.
  rw [mechanical_entropy_differential_reduced
    h2 h3 δstate h_admissible h_interior] at h_zero
  -- `h_fixed_volume` removes the volume term, leaving `(1/T₀ - 1/T₁) δU₀ = 0`.
  simp only [h_fixed_volume, mul_zero, add_zero] at h_zero
  -- `mul_eq_zero` gives that one factor vanishes. `h_exchange` excludes `δU₀ = 0`,
  -- and `sub_eq_zero` converts the vanishing difference into equality of inverses.
  exact sub_eq_zero.mp ((mul_eq_zero.mp h_zero).resolve_right h_exchange)

include h3 h_interior h_admissible in
/-- `mechanical_equilibrium_pressure_div_temperature_eq` proves `P₀/T₀ = P₁/T₁`
at composite equilibrium when the supplied admissible variation satisfies `δU₀ = 0`
and `δV₀ ≠ 0` (Callen, Eq. (2.54)). The proof combines entropy stationarity
with `mechanical_entropy_differential_reduced`. The hypothesis `h_fixed_energy`
removes the energy term, giving `(P₀/T₀ - P₁/T₁) δV₀ = 0`. Since `h_exchange`
gives `δV₀ ≠ 0`, the difference of the pressure-to-temperature ratios vanishes. -/
lemma mechanical_equilibrium_pressure_div_temperature_eq
    (h_eq : h2.IsCompositeEquilibrium mechanicalWalls state_0 state_f)
    (h_fixed_energy : δ U_sub 0 = 0) (h_exchange : δ V_sub 0 ≠ 0) :
    P 0 / T 0 = P 1 / T 1 := by
  -- `h_zero` obtains `δS = 0` from the equilibrium and admissibility assumptions.
  have h_zero := mechanical_equilibrium_entropy_differential_eq_zero
    h2 h3 δstate h_admissible h_interior h_eq
  -- `rw` substitutes the reduced entropy variation into `h_zero`.
  rw [mechanical_entropy_differential_reduced
    h2 h3 δstate h_admissible h_interior] at h_zero
  -- `h_fixed_energy` removes the energy term, leaving `(P₀/T₀ - P₁/T₁) δV₀ = 0`.
  simp only [h_fixed_energy, mul_zero, zero_add] at h_zero
  -- `mul_eq_zero` gives that one factor vanishes. `h_exchange` excludes `δV₀ = 0`,
  -- and `sub_eq_zero` gives equality of the pressure-to-temperature ratios.
  exact sub_eq_zero.mp ((mul_eq_zero.mp h_zero).resolve_right h_exchange)

include h3 h_interior h_admissible in
/-- `mechanical_equilibrium_temperatures_and_pressures_eq` proves `T₀ = T₁` and
`P₀ = P₁` at composite equilibrium for two supplied admissible variations
(Callen, Eqs. (2.55)–(2.56)). In subsystem `0`, `δstate` has nonzero energy
variation and zero volume variation, while `δstate_volume` has nonzero volume
variation and zero energy variation. The proof first uses the energy exchange
to obtain equal inverse temperatures and the volume exchange to obtain equal
pressure-to-temperature ratios. Injectivity of inversion gives equal temperatures.
Positivity of the common temperature then gives equal pressures by cancellation. -/
lemma mechanical_equilibrium_temperatures_and_pressures_eq
    (h_eq : h2.IsCompositeEquilibrium mechanicalWalls state_0 state_f)
    (h_fixed_volume : δ V_sub 0 = 0) (h_energy_exchange : δ U_sub 0 ≠ 0)
    (δstate_volume : CompositeState r 2)
    (h_volume_admissible : ∀ᶠ ε in 𝓝 (0 : ℝ),
      state_f + ε • δstate_volume ∈ constrainedStates D mechanicalWalls state_0)
    (h_volume_fixed_energy : d (U_sub 0) (state_f 0) (δstate_volume 0) = 0)
    (h_volume_exchange : d (V_sub 0) (state_f 0) (δstate_volume 0) ≠ 0) :
    T 0 = T 1 ∧ P 0 = P 1 := by
  -- `h_invT` applies the inverse-temperature equality to the energy exchange `δstate`.
  have h_invT := mechanical_equilibrium_inverse_temperatures_eq
    h2 h3 δstate h_admissible h_interior h_eq h_fixed_volume h_energy_exchange
  -- `h_PT` applies the pressure-to-temperature equality to the volume exchange
  -- `δstate_volume` at the same equilibrium state.
  have h_PT := mechanical_equilibrium_pressure_div_temperature_eq
    h2 h3 δstate_volume h_volume_admissible h_interior h_eq
      h_volume_fixed_energy h_volume_exchange
  -- `one_div` writes the reciprocals as inverses. `inv_injective` then gives `T₀ = T₁`.
  have hT : T 0 = T 1 := inv_injective (by simpa only [one_div] using h_invT)
  -- `hT` supplies the temperature equality. It remains to show `P₀ = P₁`.
  refine ⟨hT, ?_⟩
  -- `temperature_pos` gives `T₁ > 0`, so `div_left_inj'` allows cancellation of `T₁`.
  apply (div_left_inj' (temperature_pos h2 h3 1 (state_f 1) (h_interior 1)).ne').mp
  -- Rewriting `T₀` as `T₁` in `h_PT` gives `P₀/T₁ = P₁/T₁`, as required.
  simpa only [hT] using h_PT

end MechanicalEquilibrium

end Thermodynamics
