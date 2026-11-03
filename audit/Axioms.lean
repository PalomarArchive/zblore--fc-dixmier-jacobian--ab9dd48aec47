/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import DixJac

/-!
# Axioms of the main results

Fails if any main result, or a key lemma, comes to depend on anything beyond Lean's three
standard axioms.
-/

/--
info: 'Arxiv.«math.0608009».dixmier_conjecture' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Arxiv.«math.0608009».dixmier_conjecture

/--
info: 'Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_three' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_three

/--
info: 'Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_ge_three' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_ge_three

/--
info: 'Arxiv.«math.0608009».dixmier_conjecture.variants.jacobian_implication' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Arxiv.«math.0608009».dixmier_conjecture.variants.jacobian_implication

/--
info: 'DixmierConjecture.dixmier_conjecture' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DixmierConjecture.dixmier_conjecture

/--
info: 'DixmierConjecture.dixmier_conjecture.variants.dimension_three' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DixmierConjecture.dixmier_conjecture.variants.dimension_three

/--
info: 'DixmierConjecture.dixmier_conjecture.variants.dimension_ge_three' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DixmierConjecture.dixmier_conjecture.variants.dimension_ge_three

/--
info: 'DixmierConjecture.dixmier_conjecture.variants.jacobian_implication' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DixmierConjecture.dixmier_conjecture.variants.jacobian_implication

/--
info: 'WeylAlgebra.rep_injective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeylAlgebra.rep_injective

/--
info: 'WeylAlgebra.eq_ι_of_commute' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeylAlgebra.eq_ι_of_commute

/--
info: 'WeylAlgebra.vf_comm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeylAlgebra.vf_comm

/--
info: 'DixJac.jacobianConjectureProp_of_bijective' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DixJac.jacobianConjectureProp_of_bijective

/--
info: 'DixJac.not_jacobianConjectureProp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DixJac.not_jacobianConjectureProp
