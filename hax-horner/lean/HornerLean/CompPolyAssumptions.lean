import HornerLean.Spec
import CompPoly.Multivariate.CMvPolynomialEvalLemmas
import CompPoly.Multivariate.MvPolyEquiv

namespace HornerLean

/-
`eval_X_simp` remains a temporary assumption to unblock the PoC: it represents a missing
simp/grind/bridge lemma needed for a clean proof of Horner correctness against
`CMvPolynomial.eval`. `eval_C_simp` (below) has been proved from the CompPoly primitives,
using the `fromCMvPolynomial`/mathlib `MvPolynomial` bridge from `MvPolyEquiv.lean`.

Once `eval_X_simp` is proved (or exists upstream in CompPoly), the PoC will be fully
proof-complete (no sorry/axiom).
-/

/-- `(C c)[m]?` at the zero monomial, when `c ≠ 0`: the singleton lookup succeeds. -/
private theorem C_getElem?_zero {n : ℕ} {R : Type} [CommSemiring R] [BEq R] [LawfulBEq R]
    (c : R) (hc : c ≠ 0) :
    (CPoly.CMvPolynomial.C (n := n) (R := R) c)[(CPoly.CMvMonomial.zero : CPoly.CMvMonomial n)]?
      = some c := by
  unfold CPoly.CMvPolynomial.C CPoly.Lawful.C
  rw [CPoly.Lawful.getElem?_eq_val_getElem?]
  unfold CPoly.Unlawful.C
  simp only [hc, if_false]
  unfold CPoly.MonoR.C CPoly.Unlawful.ofList
  exact Std.ExtTreeMap.getElem?_ofList_of_mem
    (k := CPoly.CMvMonomial.zero) (k' := CPoly.CMvMonomial.zero) (by simp)
    (List.pairwise_singleton _ _) (by simp)

/-- `C 0` is the empty polynomial, so every lookup fails. -/
private theorem C_getElem?_of_zero {n : ℕ} {R : Type} [CommSemiring R] [BEq R] [LawfulBEq R]
    (m : CPoly.CMvMonomial n) :
    (CPoly.CMvPolynomial.C (n := n) (R := R) 0)[m]? = none := by
  unfold CPoly.CMvPolynomial.C CPoly.Lawful.C
  rw [CPoly.Lawful.getElem?_eq_val_getElem?]
  unfold CPoly.Unlawful.C
  simp
  exact Std.ExtTreeMap.getElem?_empty

/-- `(C c)[m]?` away from the zero monomial: the singleton lookup misses. -/
private theorem C_getElem?_ne_zero {n : ℕ} {R : Type} [CommSemiring R] [BEq R] [LawfulBEq R]
    (c : R) (hc : c ≠ 0) (m : CPoly.CMvMonomial n) (hm : m ≠ CPoly.CMvMonomial.zero) :
    (CPoly.CMvPolynomial.C (n := n) (R := R) c)[m]? = none := by
  unfold CPoly.CMvPolynomial.C CPoly.Lawful.C
  rw [CPoly.Lawful.getElem?_eq_val_getElem?]
  unfold CPoly.Unlawful.C
  simp only [hc, if_false]
  unfold CPoly.MonoR.C CPoly.Unlawful.ofList
  exact Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false (by simp [hm])

/-- `CMvMonomial.ofFinsupp` sends the zero `Finsupp` to the zero monomial. -/
private theorem ofFinsupp_zero {n : ℕ} :
    CPoly.CMvMonomial.ofFinsupp (0 : Fin n →₀ ℕ) = CPoly.CMvMonomial.zero := by
  unfold CPoly.CMvMonomial.ofFinsupp CPoly.CMvMonomial.zero
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  rw [Vector.getElem_replicate]
  rfl

/-- `CMvMonomial.ofFinsupp` only sends the zero `Finsupp` to the zero monomial (via
injectivity plus `ofFinsupp_zero`). -/
private theorem ofFinsupp_ne_zero {n : ℕ} (f : Fin n →₀ ℕ) (hf : f ≠ 0) :
    CPoly.CMvMonomial.ofFinsupp f ≠ CPoly.CMvMonomial.zero := by
  intro hcontra
  apply hf
  apply CPoly.CMvMonomial.injective_ofFinsupp
  rw [hcontra, ofFinsupp_zero]

/-- Bridge `C c` to mathlib's `MvPolynomial.C c` via the `fromCMvPolynomial` equivalence,
using extensionality on the underlying `Finsupp` (`fromCMvPolynomial`'s `toFun` is
`p[·]?.getD 0`, so the three `C_getElem?_*` lemmas above pin it down at every input). -/
private theorem fromCMvPolynomial_C {n : ℕ} {R : Type} [CommSemiring R] [BEq R] [LawfulBEq R]
    (c : R) :
    CPoly.fromCMvPolynomial (CPoly.CMvPolynomial.C (n := n) (R := R) c) = MvPolynomial.C c := by
  unfold CPoly.fromCMvPolynomial
  apply Finsupp.ext
  intro f
  by_cases hc : c = 0
  · subst hc
    simp only [Finsupp.coe_mk]
    rw [C_getElem?_of_zero]
    simp
  · by_cases hf : f = 0
    · subst hf
      simp only [Finsupp.coe_mk]
      rw [ofFinsupp_zero, C_getElem?_zero c hc]
      show c = MvPolynomial.coeff 0 (MvPolynomial.C c)
      simp
    · simp only [Finsupp.coe_mk]
      rw [C_getElem?_ne_zero c hc _ (ofFinsupp_ne_zero f hf)]
      show (0 : R) = MvPolynomial.coeff f (MvPolynomial.C c)
      simp [Ne.symm hf]

theorem eval_C_simp {n : ℕ} {R : Type} [CommSemiring R] [BEq R] [LawfulBEq R]
    (vals : Fin n → R) (c : R) :
    (CPoly.CMvPolynomial.C (n := n) (R := R) c).eval vals = c := by
  rw [CPoly.eval_equiv, fromCMvPolynomial_C]
  simp

axiom eval_X_simp {n : ℕ} {R : Type} [CommSemiring R] [BEq R] [LawfulBEq R]
  (vals : Fin n → R) (i : Fin n) :
  (CPoly.CMvPolynomial.X (n := n) (R := R) i).eval vals = vals i

-- Specialize the axioms to our HornerLean setting (n=1, R=ℤ)
@[simp] theorem evalAt_C (x c : ℤ) : evalAt x (C c) = c := by
  -- unfold evalAt/C and use eval_C_simp
  simp [HornerLean.evalAt, HornerLean.C, eval_C_simp]

@[simp] theorem evalAt_X0 (x : ℤ) : evalAt x X0 = x := by
  simp [HornerLean.evalAt, HornerLean.X0, eval_X_simp]

end HornerLean
