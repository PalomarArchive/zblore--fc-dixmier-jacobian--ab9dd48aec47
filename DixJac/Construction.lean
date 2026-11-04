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

public import DixJac.Faithful

/-!
# The classical Weyl-algebra lift

The lift described by Bass, Connell and Wright (1982, p. 297), who credit Vaserstein and Kac.

Let `F` be a polynomial map with `IsUnit F.Jacobian.det`, and `A` the inverse of its Jacobian
matrix (Formal Conjectures' convention: `F.Jacobian i j = ∂ (F j) / ∂ (X i)`). The derivations
`D i = Σ_j A i j • ∂_j` satisfy `D i (F k) = δ i k` and pairwise commute (`vf_comm`): their
commutator kills every `F k`, and a derivation killing every `F k` is zero because the Jacobian
is invertible. So `x k ↦ ι (F k)`, `y i ↦ Σ_j ι (A i j) * y j` respects the Weyl relations and
defines an algebra endomorphism `bcw hJ` of the Weyl algebra (`hJ` the unit-determinant
hypothesis) with `bcw hJ ∘ ι = ι ∘ bind₁ F`.
-/

@[expose] public section

open MvPolynomial

namespace WeylAlgebra

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]

/-! ### Derivations of a polynomial ring -/

/-- A derivation of `MvPolynomial σ R` is determined by its values on the variables. -/
theorem derivation_eq_sum (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (f : MvPolynomial σ R) : D f = ∑ m, D (X m) * pderiv m f := by
  classical
  have : D = ∑ m, D (X m) • pderiv m := by
    apply MvPolynomial.derivation_ext
    intro n
    simp [pderiv_X, Pi.single_apply]
  conv_lhs => rw [this]
  simp

/-- The derivations `Σ_j A i j • ∂_j`. -/
noncomputable def vf (A : Matrix σ σ (MvPolynomial σ R)) (i : σ) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  ∑ j, A i j • pderiv j

theorem vf_apply (A : Matrix σ σ (MvPolynomial σ R)) (i : σ) (f : MvPolynomial σ R) :
    vf A i f = ∑ j, A i j * pderiv j f := by
  simp [vf]

theorem vf_X (A : Matrix σ σ (MvPolynomial σ R)) (i m : σ) : vf A i (X m) = A i m := by
  classical
  simp [vf_apply, pderiv_X, Pi.single_apply]

variable [DecidableEq σ] (F : MvPolynomial.RegularFunction R σ σ)

theorem vf_F {A : Matrix σ σ (MvPolynomial σ R)} (hA : A * F.Jacobian = 1) (i k : σ) :
    vf A i (F k) = if i = k then 1 else 0 := by
  rw [vf_apply, ← Matrix.one_apply, ← hA, Matrix.mul_apply]
  rfl

/-- The derivations `vf A i` pairwise commute when `A` is the inverse of the Jacobian. -/
theorem vf_comm {A : Matrix σ σ (MvPolynomial σ R)} (hA : A * F.Jacobian = 1)
    (hA' : F.Jacobian * A = 1) (i l m : σ) : vf A i (A l m) = vf A l (A i m) := by
  set E := ⁅vf A i, vf A l⁆ with hE
  have hEF : ∀ k, E (F k) = 0 := by
    intro k
    rw [hE, Derivation.commutator_apply, vf_F F hA, vf_F F hA]
    split_ifs <;> simp
  -- the row vector of values of `E` on the variables is killed by the Jacobian
  have hrow : Matrix.vecMul (fun m => E (X m)) F.Jacobian = 0 := by
    funext k
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← hEF k, derivation_eq_sum E (F k)]
    rfl
  have hzero : (fun m => E (X m)) = 0 := by
    rw [← Matrix.vecMul_one (fun m => E (X m)), ← hA', ← Matrix.vecMul_vecMul, hrow,
      Matrix.zero_vecMul]
  have := congrFun hzero m
  rw [hE, Derivation.commutator_apply, vf_X, vf_X] at this
  exact sub_eq_zero.mp this

/-! ### The endomorphism -/

omit [DecidableEq σ] in
/-- Moving `Σ_j ι (c j) * y j` past a polynomial in the positions. -/
theorem sum_mul_ι (c : σ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    (∑ j, ι R σ (c j) * y R j) * ι R σ p =
      ι R σ p * (∑ j, ι R σ (c j) * y R j) - ι R σ (∑ j, c j * pderiv j p) := by
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, y_mul_ι, mul_sub, ← mul_assoc, (ι_commute (c j) p).eq, mul_assoc, map_mul]

variable {F}

omit [DecidableEq σ] in
/-- Where `bcw` sends the generators. -/
noncomputable def bcwGen (A : Matrix σ σ (MvPolynomial σ R)) : σ ⊕ σ → WeylAlgebra R σ
  | Sum.inl k => ι R σ (F k)
  | Sum.inr i => ∑ j, ι R σ (A i j) * y R j

omit [DecidableEq σ] in
theorem bcwGen_inr_mul (A : Matrix σ σ (MvPolynomial σ R)) (i l : σ) :
    bcwGen (F := F) A (Sum.inr i) * bcwGen (F := F) A (Sum.inr l) =
      (∑ b, ∑ a, ι R σ (A l b * A i a) * (y R a * y R b)) -
        ∑ b, ι R σ (vf A i (A l b)) * y R b := by
  simp only [bcwGen]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, sum_mul_ι, sub_mul, vf_apply, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, mul_assoc, mul_assoc, mul_assoc]

/-- The classical Weyl-algebra lift described by Bass, Connell and Wright (1982, p. 297), who
credit Vaserstein and Kac. -/
noncomputable def bcw (hJ : IsUnit F.Jacobian.det) : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (bcwGen (F := F) F.Jacobian⁻¹), by
    have hA : F.Jacobian⁻¹ * F.Jacobian = 1 := Matrix.nonsing_inv_mul _ hJ
    have hA' : F.Jacobian * F.Jacobian⁻¹ = 1 := Matrix.mul_nonsing_inv _ hJ
    rintro _ _ ⟨⟩
    · rename_i k k'
      simp only [map_mul, FreeAlgebra.lift_ι_apply, bcwGen]
      exact (ι_commute _ _).eq
    · rename_i i l
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [bcwGen_inr_mul, bcwGen_inr_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        exact congrArg₂ (· * ·) (congrArg _ (mul_comm _ _)) (y_commute R b a).eq
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [vf_comm F hA hA']
    · rename_i k i hki
      simp only [map_mul, FreeAlgebra.lift_ι_apply, bcwGen]
      rw [sum_mul_ι, ← vf_apply, vf_F F hA]
      simp [Ne.symm hki]
    · rename_i k
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, bcwGen]
      rw [sum_mul_ι, ← vf_apply, vf_F F hA]
      simp⟩

theorem bcw_of (hJ : IsUnit F.Jacobian.det) (v : σ ⊕ σ) :
    bcw hJ (of R v) = bcwGen (F := F) F.Jacobian⁻¹ v := by
  rw [bcw, of, mkAlgHom]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply R (FreeAlgebra.lift R (bcwGen F.Jacobian⁻¹)) _
    (FreeAlgebra.ι R v)).trans (FreeAlgebra.lift_ι_apply _ _)

/-- On polynomials in the positions, `bcw hJ` is substitution of `F`. -/
theorem bcw_comp_ι (hJ : IsUnit F.Jacobian.det) :
    (bcw hJ).comp (ι R σ) = (ι R σ).comp (bind₁ F) := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, ι_X, bind₁_X_right]
  exact bcw_of hJ (Sum.inl k)

end WeylAlgebra
