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

public import DixJac.Basic

/-!
# The polynomial representation is faithful, and the centralizer of the positions

* `WeylAlgebra.nf`: the normal-ordering map, sending `Σ_b c_b Y^b` (a polynomial in the
  momenta with coefficients polynomials in the positions) to `Σ_b ι c_b * η Y^b`.
* `WeylAlgebra.nf_surjective`: every element of the Weyl algebra is in normal order.
* `WeylAlgebra.rep_injective`: over a domain of characteristic zero, the polynomial
  representation is faithful. If `rep (nf P) = 0`, then commuting with each position generator
  differentiates `P` in the momenta, so by induction on the degree every derivative of `P`
  vanishes; in characteristic zero `P` is then a constant `C c`, and `rep (ι c) 1 = c`.
* `WeylAlgebra.eq_ι_of_commute`: an element commuting with every position generator is a
  polynomial in the positions.
-/

@[expose] public section

open MvPolynomial

namespace WeylAlgebra

variable {R : Type*} [CommRing R] {σ : Type*}

/-- The normal-ordering map: `monomial b c ↦ ι c * η (monomial b 1)`, extended additively. -/
noncomputable def nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ :=
  (Finsupp.liftAddHom fun b =>
    (AddMonoidHom.mulRight (η R σ (monomial b 1))).comp (ι R σ).toRingHom.toAddMonoidHom).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp]
theorem nf_monomial (b : σ →₀ ℕ) (c : MvPolynomial σ R) :
    nf (monomial b c) = ι R σ c * η R σ (monomial b 1) := by
  change Finsupp.liftAddHom _ (Finsupp.single b c) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem nf_C (c : MvPolynomial σ R) : nf (C c) = ι R σ c := by
  rw [← monomial_zero', nf_monomial]
  simp

/-! ### Every element is in normal order -/

theorem ι_mul_nf_mem (a : MvPolynomial σ R) (P : MvPolynomial σ (MvPolynomial σ R)) :
    ι R σ a * nf P ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ).range := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c => exact ⟨monomial b (a * c), by simp [mul_assoc]⟩
  | add P Q hP hQ => simpa [mul_add] using AddSubgroup.add_mem _ hP hQ

theorem y_mul_nf_mem (j : σ) (P : MvPolynomial σ (MvPolynomial σ R)) :
    y R j * nf P ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ).range := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    have hm : X j * monomial b (1 : R) = monomial (b + Finsupp.single j 1) 1 := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    refine ⟨monomial (b + Finsupp.single j 1) c - monomial b (pderiv j c), ?_⟩
    rw [map_sub, nf_monomial, nf_monomial, nf_monomial, ← mul_assoc, y_mul_ι, sub_mul, mul_assoc,
      ← η_X (R := R), ← map_mul, hm]
  | add P Q hP hQ => simpa [mul_add] using AddSubgroup.add_mem _ hP hQ

theorem nf_surjective :
    Function.Surjective (nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ) := by
  have key : ∀ w : FreeAlgebra R (σ ⊕ σ), ∀ m ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+
      WeylAlgebra R σ).range, mkAlgHom R σ w * m ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+
      WeylAlgebra R σ).range := by
    intro w
    induction w using FreeAlgebra.induction with
    | grade0 r =>
      rintro _ ⟨P, rfl⟩
      rw [AlgHom.commutes, ← (ι R σ).commutes r]
      exact ι_mul_nf_mem _ P
    | grade1 v =>
      rintro _ ⟨P, rfl⟩
      rcases v with i | j
      · have : mkAlgHom R σ (FreeAlgebra.ι R (Sum.inl i)) = ι R σ (X i) := by
          rw [ι_X]; rfl
        rw [this]
        exact ι_mul_nf_mem _ P
      · exact y_mul_nf_mem j P
    | mul a b ha hb =>
      intro m hm
      rw [map_mul, mul_assoc]
      exact ha _ (hb m hm)
    | add a b ha hb =>
      intro m hm
      rw [map_add, add_mul]
      exact AddSubgroup.add_mem _ (ha m hm) (hb m hm)
  intro z
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R σ) z
  have h1 : (1 : WeylAlgebra R σ) ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+
      WeylAlgebra R σ).range := ⟨C 1, by rw [nf_C, map_one]⟩
  obtain ⟨P, hP⟩ := key w 1 h1
  exact ⟨P, by rw [hP, mul_one]; rfl⟩

/-! ### Commuting with a position generator differentiates in the momenta -/

theorem nf_mul_x_sub (i : σ) (P : MvPolynomial σ (MvPolynomial σ R)) :
    nf P * x R i - x R i * nf P = -nf (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    have e1 : pderiv i (monomial b c) =
        monomial (b - Finsupp.single i 1) (c * ((b i : ℕ) : MvPolynomial σ R)) := pderiv_monomial
    have e2 : pderiv i (monomial b (1 : R)) =
        (b i) • monomial (b - Finsupp.single i 1) (1 : R) := by
      rw [pderiv_monomial, one_mul, ← Nat.cast_smul_eq_nsmul R, smul_monomial, smul_eq_mul,
        mul_one]
    have hc := (x_commute_ι i c).eq
    rw [e1, nf_monomial, nf_monomial, mul_assoc, η_mul_x, e2, map_nsmul, map_mul, map_natCast,
      mul_sub, ← mul_assoc (ι R σ c) (x R i), ← hc, nsmul_eq_mul]
    noncomm_ring
  | add P Q hP hQ =>
    rw [map_add, add_mul, mul_add, map_add, map_add, neg_add, ← hP, ← hQ]
    abel

/-! ### Faithfulness -/

theorem totalDegree_pderiv_le (i : σ) {S : Type*} [CommRing S] (P : MvPolynomial σ S) {d : ℕ}
    (hP : P.totalDegree ≤ d + 1) : (pderiv i P).totalDegree ≤ d := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hm' : P.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    apply (mem_support_iff.mp hm)
    rw [coeff_pderiv, h0, zero_mul]
  have := (le_totalDegree (mem_support_iff.mpr hm')).trans hP
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    at this
  omega

variable [IsDomain R] [CharZero R]

theorem eq_C_of_pderiv_eq_zero (P : MvPolynomial σ (MvPolynomial σ R))
    (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by
  classical
  have : CharZero (MvPolynomial σ R) := CharP.charP_to_charZero (MvPolynomial σ R)
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    exact hm (Finsupp.ext fun i => (hcon i).symm)
  have hsplit : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext k
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [Ne.symm hk]
  have h0 := congrArg (fun Q => Q.coeff (m - Finsupp.single i 1)) (h i)
  simp only [coeff_pderiv, hsplit] at h0
  rcases mul_eq_zero.mp (h0.trans (by simp)) with h0 | h0
  · exact h0
  · exact absurd h0 (Nat.cast_add_one_ne_zero _)

theorem eq_zero_of_rep_nf (P : MvPolynomial σ (MvPolynomial σ R)) (h : rep R σ (nf P) = 0) :
    P = 0 := by
  suffices ∀ d, ∀ P : MvPolynomial σ (MvPolynomial σ R), P.totalDegree ≤ d →
      rep R σ (nf P) = 0 → P = 0 from this _ P le_rfl h
  have const : ∀ P : MvPolynomial σ (MvPolynomial σ R), P = C (P.coeff 0) →
      rep R σ (nf P) = 0 → P = 0 := by
    intro P hP h
    rw [hP, nf_C] at h
    have := congrArg (fun f => f 1) h
    simp only [rep_ι_apply, mul_one, LinearMap.zero_apply] at this
    rw [hP, this, map_zero]
  intro d
  induction d with
  | zero =>
    intro P hP h
    exact const P (totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP)) h
  | succ d ih =>
    intro P hP h
    refine const P (eq_C_of_pderiv_eq_zero P fun i => ih _ (totalDegree_pderiv_le i P hP) ?_) h
    have := congrArg (rep R σ) (nf_mul_x_sub i P)
    rw [map_sub, map_mul, map_mul, h, zero_mul, mul_zero, sub_zero, map_neg] at this
    exact neg_eq_zero.mp this.symm

/-- Over a domain of characteristic zero the polynomial representation is faithful. -/
theorem rep_injective : Function.Injective (rep R σ) := by
  refine (injective_iff_map_eq_zero (rep R σ)).mpr fun z hz => ?_
  obtain ⟨P, rfl⟩ := nf_surjective z
  rw [eq_zero_of_rep_nf P hz, map_zero]

/-- An element commuting with every position generator is a polynomial in the positions. -/
theorem eq_ι_of_commute (z : WeylAlgebra R σ) (h : ∀ j, Commute z (x R j)) :
    z = ι R σ (rep R σ z 1) := by
  have hz : ∀ p, rep R σ z p = p * rep R σ z 1 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : C a = a • (1 : MvPolynomial σ R) := by rw [smul_eq_C_mul, mul_one]
      rw [this, map_smul, smul_mul_assoc, one_mul]
    | add p q hp hq => rw [map_add, hp, hq, add_mul]
    | mul_X p j hp =>
      have := congrArg (fun f => f p) (congrArg (rep R σ) (h j).eq)
      simp only [map_mul, Module.End.mul_apply, rep_x_apply] at this
      rw [mul_comm p (X j), this, hp]
      ring
  apply rep_injective
  refine LinearMap.ext fun p => ?_
  rw [hz, rep_ι_apply, mul_comm]

end WeylAlgebra
