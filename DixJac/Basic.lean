/-
Copyright 2026 Zayn Blore.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import DixJac.Defs

/-!
# The Weyl algebra: polynomials inside it, and its polynomial representation

* `aevalComm`: evaluating a polynomial at a commuting family in a noncommutative algebra.
* `WeylAlgebra.ι` and `WeylAlgebra.η`: the polynomial algebra on the position generators and on
  the momentum generators, as subalgebras of the Weyl algebra.
* `WeylAlgebra.rep`: the representation on `MvPolynomial σ R` in which the `i`-th position
  generator multiplies by `X i` and the `i`-th momentum generator acts as `-∂/∂X i`.
* `WeylAlgebra.ι_injective`, from `rep (ι p) 1 = p`.
* The commutation rules `y j * ι p = ι p * y j - ι (∂_j p)` and
  `η q * x i = x i * η q - η (∂_i q)`.
-/

@[expose] public section

open MvPolynomial

section aevalComm

variable {R : Type*} [CommRing R] {σ : Type*} {A : Type*} [Ring A] [Algebra R A]

open scoped IsMulCommutative in
/-- Evaluation of polynomials at a pairwise commuting family `f` in a possibly noncommutative
`R`-algebra, through the commutative subalgebra that `f` generates. -/
noncomputable def aevalComm (f : σ → A) (h : ∀ i j, Commute (f i) (f j)) :
    MvPolynomial σ R →ₐ[R] A :=
  haveI := Algebra.isMulCommutative_adjoin R (s := Set.range f)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -; exact h i j)
  letI : CommRing (Algebra.adjoin R (Set.range f)) := inferInstance
  (Algebra.adjoin R (Set.range f)).val.comp
    (aeval (S₁ := Algebra.adjoin R (Set.range f)) fun i => ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

variable (f : σ → A) (h : ∀ i j, Commute (f i) (f j))

@[simp]
theorem aevalComm_X (i : σ) : aevalComm (R := R) f h (X i) = f i := by
  simp [aevalComm]

/-- An element commuting with every `f i` commutes with every polynomial in them. -/
theorem commute_aevalComm {a : A} (ha : ∀ i, Commute a (f i)) (p : MvPolynomial σ R) :
    Commute a (aevalComm f h p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa [AlgHom.commutes] using Algebra.commute_algebraMap_right r a
  | add p q hp hq => simpa using hp.add_right hq
  | mul_X p i hp => simpa using hp.mul_right (ha i)

theorem commute_aevalComm_aevalComm (p q : MvPolynomial σ R) :
    Commute (aevalComm f h p) (aevalComm f h q) := by
  exact commute_aevalComm f h (fun i => (commute_aevalComm f h (fun j => h i j) p).symm) q

end aevalComm

namespace WeylAlgebra

variable (R : Type*) [CommRing R] {σ : Type*}

/-- The `i`-th position generator. -/
noncomputable abbrev x (i : σ) : WeylAlgebra R σ := of R (Sum.inl i)

/-- The `i`-th momentum generator. -/
noncomputable abbrev y (i : σ) : WeylAlgebra R σ := of R (Sum.inr i)

theorem x_commute (i j : σ) : Commute (x R i) (x R j) := of_inl_mul_comm R i j

theorem y_commute (i j : σ) : Commute (y R i) (y R j) := of_inr_mul_comm R i j

variable {R}

/-- `y j * x i = x i * y j - δ i j`. -/
theorem y_mul_x [DecidableEq σ] (i j : σ) :
    y R j * x R i = x R i * y R j - if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    rw [of_inl_mul_of_inr_self]
    abel
  · rw [of_inl_mul_of_inr_of_ne R hij, sub_zero]

variable (R σ)

/-- Polynomials in the position generators. -/
noncomputable def ι : MvPolynomial σ R →ₐ[R] WeylAlgebra R σ :=
  aevalComm (x R) (x_commute R)

/-- Polynomials in the momentum generators. -/
noncomputable def η : MvPolynomial σ R →ₐ[R] WeylAlgebra R σ :=
  aevalComm (y R) (y_commute R)

variable {R σ}

@[simp] theorem ι_X (i : σ) : ι R σ (X i) = x R i := aevalComm_X _ _ i

@[simp] theorem η_X (i : σ) : η R σ (X i) = y R i := aevalComm_X _ _ i

theorem ι_commute (p q : MvPolynomial σ R) : Commute (ι R σ p) (ι R σ q) :=
  commute_aevalComm_aevalComm _ _ p q

theorem η_commute (p q : MvPolynomial σ R) : Commute (η R σ p) (η R σ q) :=
  commute_aevalComm_aevalComm _ _ p q

theorem x_commute_ι (i : σ) (p : MvPolynomial σ R) : Commute (x R i) (ι R σ p) := by
  simpa using ι_commute (X i) p

theorem y_commute_η (i : σ) (p : MvPolynomial σ R) : Commute (y R i) (η R σ p) := by
  simpa using η_commute (X i) p

/-- Moving a momentum generator to the right past a polynomial in the positions:
`y j * ι p = ι p * y j - ι (∂_j p)`. -/
theorem y_mul_ι (j : σ) (p : MvPolynomial σ R) :
    y R j * ι R σ p = ι R σ p * y R j - ι R σ (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [Algebra.commutes]
  | add p q hp hq =>
    simp only [map_add, mul_add, hp, hq, add_mul]
    abel
  | mul_X p i hp =>
    have hc := (x_commute_ι (R := R) i (pderiv j p)).eq
    rw [map_mul, ι_X, ← mul_assoc, hp, sub_mul, mul_assoc, y_mul_x, Derivation.leibniz,
      pderiv_X]
    by_cases h : i = j
    · subst h
      simp only [Pi.single_eq_same, ite_true, smul_eq_mul, mul_one, map_add, map_mul, ι_X]
      rw [hc]
      noncomm_ring
    · simp only [Pi.single_apply, h, ite_false, smul_eq_mul, mul_zero,
        map_mul, ι_X, zero_add]
      rw [hc]
      noncomm_ring

/-- Moving a position generator to the left past a polynomial in the momenta:
`η q * x i = x i * η q - η (∂_i q)`. -/
theorem η_mul_x (i : σ) (q : MvPolynomial σ R) :
    η R σ q * x R i = x R i * η R σ q - η R σ (pderiv i q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp [Algebra.commutes]
  | add p q hp hq =>
    simp only [map_add, add_mul, hp, hq, mul_add]
    abel
  | mul_X q j hq =>
    have hc := (y_commute_η (R := R) j (pderiv i q)).eq
    rw [map_mul, η_X, mul_assoc, y_mul_x, mul_sub, ← mul_assoc, hq, sub_mul, Derivation.leibniz,
      pderiv_X]
    by_cases h : i = j
    · subst h
      simp only [Pi.single_eq_same, ite_true, smul_eq_mul, mul_one, map_add, map_mul, η_X]
      rw [← hc]
      noncomm_ring
    · have h' : j ≠ i := Ne.symm h
      simp only [Pi.single_apply, h, h', ite_false, smul_eq_mul, mul_zero, zero_add,
        map_mul, η_X]
      rw [← hc]
      noncomm_ring

/-! ### The polynomial representation -/

variable (R σ)

/-- Where `rep` sends the generators. -/
noncomputable def repGen : σ ⊕ σ → Module.End R (MvPolynomial σ R)
  | Sum.inl i => LinearMap.mulLeft R (X i)
  | Sum.inr i => -(pderiv i).toLinearMap

theorem pderiv_pderiv_comm (i j : σ) (p : MvPolynomial σ R) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, hp, Pi.single_apply]
    split_ifs <;> simp [add_comm, add_left_comm]

/-- The representation of the Weyl algebra on `MvPolynomial σ R`: `x i` multiplies by `X i`
and `y i` acts as `-∂/∂X i`. -/
noncomputable def rep : WeylAlgebra R σ →ₐ[R] Module.End R (MvPolynomial σ R) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (repGen R σ), by
    classical
    rintro _ _ ⟨⟩
    · refine LinearMap.ext fun p => ?_
      simp only [map_mul, FreeAlgebra.lift_ι_apply, repGen, Module.End.mul_apply,
        LinearMap.mulLeft_apply]
      ring
    · refine LinearMap.ext fun p => ?_
      simp [repGen, pderiv_pderiv_comm]
    · rename_i i j hij
      refine LinearMap.ext fun p => ?_
      simp [repGen, Derivation.leibniz, pderiv_X, Ne.symm hij]
    · rename_i i
      refine LinearMap.ext fun p => ?_
      simp [repGen, Derivation.leibniz, pderiv_X]⟩

variable {R σ}

@[simp]
theorem rep_of (v : σ ⊕ σ) : rep R σ (of R v) = repGen R σ v := by
  rw [rep, of, mkAlgHom]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply R (FreeAlgebra.lift R (repGen R σ)) _
    (FreeAlgebra.ι R v)).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp]
theorem rep_x_apply (i : σ) (p : MvPolynomial σ R) : rep R σ (x R i) p = X i * p := by
  simp [repGen]

@[simp]
theorem rep_y_apply (i : σ) (p : MvPolynomial σ R) : rep R σ (y R i) p = -pderiv i p := by
  simp [repGen]

/-- On polynomials in the positions, `rep` is multiplication. -/
theorem rep_ι (p : MvPolynomial σ R) : rep R σ (ι R σ p) = LinearMap.mulLeft R p := by
  have : (rep R σ).comp (ι R σ) = Algebra.lmul R (MvPolynomial σ R) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine LinearMap.ext fun q => ?_
    simp [repGen]
  exact congrArg (fun f => f p) this

theorem rep_ι_apply (p q : MvPolynomial σ R) : rep R σ (ι R σ p) q = p * q := by
  simp [rep_ι]

theorem ι_injective : Function.Injective (ι R σ) := by
  intro p q h
  simpa [rep_ι_apply] using congrArg (fun z => rep R σ z 1) h

end WeylAlgebra
