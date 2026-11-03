/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import DixJac

/-!
# Controls

* The axiom audit would catch a `sorry`: `#print axioms` reports `sorryAx` for an unproved
  statement.
* The Weyl algebra is not the zero ring, so the Dixmier conjecture is not vacuously true.
* The implication specialises to the rationals in dimension `2`, where the Dixmier and Jacobian
  conjectures are both open.
* In the polynomial representation the canonical commutation relation `x y - y x = 1` acts as the
  identity, and `y` acts as `-∂/∂X`, which is not zero: the representation is not the trivial one.
* The counterexample really is one: `cG` has Jacobian determinant `1` and identifies two points
  of `ℚ³`.
-/

open MvPolynomial Arxiv.«math.0608009» JacobianConjecture WeylAlgebra

public theorem unproved : DixmierConjectureFor ℚ 1 := by
  sorry

/-- info: 'unproved' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unproved

/-- The Weyl algebra is not the zero ring, so `DixmierConjectureFor` is not vacuously true. -/
example : Nontrivial (WeylAlgebra ℚ (Fin 1)) :=
  ⟨⟨1, 0, fun h => by simpa using congrArg (fun z => rep ℚ (Fin 1) z 1) h⟩⟩

example (h : DixmierConjectureFor ℚ 2) : JacobianConjectureProp ℚ (Fin 2) :=
  dixmier_conjecture.variants.jacobian_implication 2 h

example : rep ℚ (Fin 1) (x ℚ 0 * y ℚ 0 - y ℚ 0 * x ℚ 0) = 1 := by
  rw [commutator_of_inl_of_inr_self, map_one]

example : rep ℚ (Fin 1) (y ℚ 0) (X 0) = -1 := by
  simp [repGen]

example : (DixJac.cG (K := ℚ)).Jacobian.det = 1 := DixJac.det_jacobian_cG

example : (DixJac.cG (K := ℚ)).aeval (![1, 0, 1] : Fin 3 → ℚ) =
    (DixJac.cG (K := ℚ)).aeval (![0, 3, -71] : Fin 3 → ℚ) :=
  DixJac.aeval_cG_eq
