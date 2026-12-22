import HornerLean.Spec
import HornerLean.CompPolyAssumptions
import CompPoly.Multivariate.CMvPolynomialEvalLemmas
import ExtTreeMapLemmas.ExtTreeMap
import Std.Data.DTreeMap.Internal.WF.Lemmas

-- Horner spec over ℤ agrees with CompPoly eval ("math correctness on spec layer")

namespace HornerLean

open Std

-- Horner spec over ℤ
def hornerZ : List ℤ → ℤ → ℤ
| [],      _ => 0
| c :: cs, x => c + x * hornerZ cs x

/-
CompPoly's `CMvPolynomial n R` (= `Lawful n R`) carries TWO distinct `+`/`*` instances at a
fixed dimension `n`: the ring-structure one (`Lawful.instAdd`/`instMul`, direct, no padding)
and the heterogeneous `instHAddMaxNat`/`instHMulMaxNat` (via `liftPoly`/`align`, padding both
operands to a common dimension via `extend` before adding/multiplying). Default instance
resolution in `Spec.lean` picks the latter for `polyOfCoeffs`'s `+`/`*`, but the upstream
`eval_add`/`eval_mul` lemmas (`CMvPolynomialEvalLemmas.lean`) are stated for the former (the
`instHAddMaxNat` family cannot even unify at a *variable* dimension `n`, since `n ⊔ n = n`
is not `rfl` for symbolic `n` — only the direct instance survives generic elaboration there).
The section below bridges the two: `extend`-to-the-same-dimension is a no-op (`Unlawful.extend`
insertion via `ExtTreeMap.ofList` round-trips through `toList`), which collapses
`instHAddMaxNat`/`instHMulMaxNat` down to the direct `Lawful.add`/`Lawful.mul` once dimensions
coincide. Without this, `evalAt_add`/`evalAt_mul` (as originally proved via a bare
instance-disabling section) never actually fire on `polyOfCoeffs`'s output.
-/

/-- Extending an `Unlawful` polynomial to its own dimension is the identity: the relabelled
key list round-trips back through `ExtTreeMap.ofList ∘ toList`. Internal `Impl`-level lemmas
(`values_eq_map_snd`, `Const.toList_eq_toListModel_map`) are needed because the public
`Std.ExtTreeMap` API has no lemma connecting `values` to `toList`. -/
theorem unlawful_extend_self (p : CPoly.Unlawful 1 ℤ) :
    CPoly.Unlawful.extend (max 1 1) p = p := by
  unfold CPoly.Unlawful.extend
  cases p with
  | mk inner =>
    induction inner using Std.ExtDTreeMap.inductionOn with
    | _ t =>
      have hk : ({ inner := ExtDTreeMap.mk t } : ExtTreeMap (CPoly.CMvMonomial 1) ℤ compare).keys
          = t.keys := rfl
      have hv : ({ inner := ExtDTreeMap.mk t } : ExtTreeMap (CPoly.CMvMonomial 1) ℤ compare).values
          = t.values := rfl
      have htl : ({ inner := ExtDTreeMap.mk t } : ExtTreeMap (CPoly.CMvMonomial 1) ℤ compare).toList
          = DTreeMap.Const.toList t := rfl
      have hzip : t.keys.zip t.values = DTreeMap.Const.toList t := by
        have h1 : t.values = t.inner.values := rfl
        have h2 : t.inner.values = t.inner.toListModel.map (·.2) :=
          Std.DTreeMap.Internal.Impl.values_eq_map_snd
        have h3 : DTreeMap.Const.toList t = t.inner.toListModel.map (fun e => (e.1, e.2)) :=
          Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map
        have hv' : t.values = (DTreeMap.Const.toList t).map Prod.snd := by
          rw [h3, h1, h2, List.map_map]; rfl
        rw [hv', ← DTreeMap.Const.map_fst_toList_eq_keys (t := t)]
        generalize DTreeMap.Const.toList t = l
        induction l with
        | nil => rfl
        | cons hd tl ih => simp [ih]
      have hextend :
          (CPoly.CMvMonomial.extend (max 1 1) : CPoly.CMvMonomial 1 → CPoly.CMvMonomial (max 1 1))
            = id :=
        funext (fun m => rfl)
      rw [hk, hv, hextend, List.map_id, hzip, ← htl]
      exact ExtTreeMap.toList_ofList

/-- `Lawful.extend`-to-its-own-dimension is the identity, lifted from `unlawful_extend_self`
via `fromUnlawful_cast` (filtering an already-zero-coefficient-free polynomial is a no-op). -/
theorem lawful_extend_self (p : CPoly.Lawful 1 ℤ) :
    CPoly.Lawful.extend (max 1 1) p = p := by
  unfold CPoly.Lawful.extend
  rw [unlawful_extend_self]
  exact CPoly.Lawful.fromUnlawful_cast

/-- The default (`instHAddMaxNat`) `+` on `P` collapses to the direct, named `Lawful.add`:
unfolding `instHAddMaxNat → liftPoly → align` leaves exactly `extend (max 1 1) p`/`q`, which
`lawful_extend_self` erases. -/
theorem add_default_eq_direct (p q : P) :
    (p + q : P) = CPoly.Lawful.add p q := by
  show @HAdd.hAdd P P P CPoly.Lawful.instHAddMaxNat p q = CPoly.Lawful.add p q
  unfold CPoly.Lawful.instHAddMaxNat CPoly.Lawful.liftPoly CPoly.Lawful.align Function.uncurry
  simp only [lawful_extend_self, cast_eq]
  rfl

/-- The default (`instHMulMaxNat`) `*` on `P` collapses to the direct, named `Lawful.mul`;
mirrors `add_default_eq_direct`. -/
theorem mul_default_eq_direct (p q : P) :
    (p * q : P) = CPoly.Lawful.mul p q := by
  show @HMul.hMul P P P CPoly.Lawful.instHMulMaxNat p q = CPoly.Lawful.mul p q
  unfold CPoly.Lawful.instHMulMaxNat CPoly.Lawful.liftPoly CPoly.Lawful.align Function.uncurry
  simp only [lawful_extend_self, cast_eq]
  rfl

-- `evalAt` distributes over the *direct* `+` (the instance `CPoly.eval_add` is stated for;
-- disabling `instHAddMaxNat` forces `p + q` below to resolve to it). Not `@[simp]`: its `+`
-- does not match what `polyOfCoeffs` produces (see `evalAt_add` below).
section
  attribute [-instance] CPoly.Lawful.instHAddMaxNat
  theorem evalAt_add_direct (x : ℤ) (p q : P) :
      evalAt x (p + q) = evalAt x p + evalAt x q := by
    simpa [evalAt] using (CPoly.eval_add (vals := fun _ => x) p q)
end

/-- Default-instance version of `evalAt_add_direct`, bridged via `add_default_eq_direct` —
this is the one that actually fires on `polyOfCoeffs`'s output. -/
@[simp] theorem evalAt_add (x : ℤ) (p q : P) :
    evalAt x (p + q) = evalAt x p + evalAt x q := by
  rw [add_default_eq_direct]
  exact evalAt_add_direct x p q

-- `evalAt` distributes over the *direct* `*`; mirrors `evalAt_add_direct`.
section
  attribute [-instance] CPoly.Lawful.instHMulMaxNat
  theorem evalAt_mul_direct (x : ℤ) (p q : P) :
      evalAt x (p * q) = evalAt x p * evalAt x q := by
    simpa [evalAt] using (CPoly.eval_mul (vals := fun _ => x) p q)
end

@[simp] theorem evalAt_mul (x : ℤ) (p q : P) :
    evalAt x (p * q) = evalAt x p * evalAt x q := by
  rw [mul_default_eq_direct]
  exact evalAt_mul_direct x p q

theorem eval_polyOfCoeffs_eq_hornerZ (cs : List ℤ) (x : ℤ) :
    evalAt x (polyOfCoeffs cs) = hornerZ cs x := by
  induction cs with
  | nil =>
      -- evalAt x (C 0) = 0
      simp [polyOfCoeffs, hornerZ]
  | cons c cs ih =>
      simp only [polyOfCoeffs, hornerZ]
      -- Rewrite the inner `X0 * polyOfCoeffs cs` to the direct/named `Lawful.mul` first: its
      -- result lands back at the literal type `P`, which is what lets the outer `evalAt_add`
      -- match syntactically (its second operand would otherwise carry a `max 1 1`-nested
      -- instance argument coming from `instHMulMaxNat`'s output-type formula).
      rw [mul_default_eq_direct X0 (polyOfCoeffs cs)]
      rw [evalAt_add]
      rw [show evalAt x (CPoly.Lawful.mul X0 (polyOfCoeffs cs)) =
          evalAt x X0 * evalAt x (polyOfCoeffs cs) from evalAt_mul_direct x X0 (polyOfCoeffs cs)]
      rw [evalAt_C, evalAt_X0, ih]

end HornerLean
