module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Valid

/-! # Ordered Elgot conservativity for a pure test on input atoms

Scope:
- closed syntax over `TSig G gsrc gtrg K P src trg a₀`: `PreProd`'s product-tree
  pure generators and effectful primitives `prim k p : src k → trg k` with an
  arbitrary `Preorder` on each fibre, plus **one pure test
  `test : a₀ → unit + unit` on atoms**. It is the only sum-valued pure primitive;
- the purity test `TEff.pure`: the generators and the test are pure;
- the theory `tTheory`: the original primitive preorder axioms, with abort
  sequencing. No axiom mentions the test or a generator;
- an **atomic** bound context `Δ` and terms whose tests are all applied
  directly to input slots of `Δ` in a duplicate-free list `S` (`TArgs S`). The
  tests may occur anywhere: in both branches of a case, below `let`s and
  request binders, before and after effects, and the same slot may be tested
  any number of times.

The models are `testModel δ` for **arbitrary functions `δ : Code → Bool`** on the
atom codes. Each is in the ordered strong Elgot class at `TEff.pure`: the test
is the central pure map `x ↦ if δ x then inl () else inr ()`, so equal atoms get
equal answers, wherever they are tested.

Method:
- **elimination** (`elim_equiv`): `t ≡ let x = dTable S in dAbs S 0 t`. The
  table is the tuple of the tests `test(x_j)`, `j ∈ S`. The body reads every
  test on `x_j`, at any binder depth, from the same table entry, and calls no
  test. Derivable by pure pair beta and one `let`-beta;
- **finite constraints extend to a model** (`consistent_extends`,
  `realize_table`): at the canonical input environment the slots carry
  distinct codes, so every table literal `p` is the run of the table in the
  model `realize S p`;
- **readback** (`refine_of_trun_atomic`): at each literal `p`, the run of the
  body is the run of the term in `realize S p`, so `PreProd`'s atomic readback
  gives the body refinement at `p`. Refinement extensionality over the finite
  table type (`fin_ext_ref`) and the leading `let` reassemble them.

Results: `elim_equiv`, `testModel_test`, `consistent_extends`, `realize_table`,
`trun_le_of_refinement`, `refine_of_trun_atomic`, **`refinement_iff_trun_atomic`**
and **`refinement_iff_valid_atomic`**.

Not covered, with the exact missing lemma:
- **tests on atoms bound inside the term**: request replies, generator results
  and case payloads. Their codes are not known before the run, so no finite
  table of answers can be fixed in advance. The missing lemma is a symbolic
  readback: normal forms with test nodes `case test(x) of …` on symbolic atoms
  `x` (`PHead` with tests), and **reconstruction under a branch**: under
  `case test(x) of inl _ => M | inr _ => N`, every test of a symbolic atom equal
  to `x` in `M`, also below binders, can be replaced by `inl ()`, derivably.
  A readback would then extend the partial valuation along each finite run;
- non-atomic bound contexts;
- tests whose argument is not a bare input slot, e.g. `test(g(x))`;
- empty types in tests, and pure equations or orders involving the test.

The term language has no equality test on atoms; distinct input slots are
separated by models answering differently on their codes.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)
open PreFin (FTy)
open PreFin.FTy (val)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- **Reconstruction**: a term is the leading binding of the pure test table
over its body, which reads every test on an input slot of `S` from the table. -/
theorem elim_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} (S : List (Fin n))
    (hS : ∀ j ∈ S, Δ.get j = .base a₀) {t : Tm Empty Σ' n} {A : Ty α}
    (h : HasType Σ' Γ₀ Δ t A) :
    Equiv TEff.pure Γ₀ Δ t (.let₁ (dTable S) (dAbs (S.map Fin.val) 0 t)) A :=
  PreTestProofs.elim_equiv S hS h

/-- The body is typed at the context with the table slot. -/
theorem dAbs_typed {n : Nat} {Δ : BoundCtx (Ty α) n} (S : List (Fin n)) {t : Tm Empty Σ' n}
    {A : Ty α} (h : HasType Σ' Γ₀ Δ t A) :
    HasType Σ' Γ₀ (Δ.snoc (tabFTy S.length).ty) (dAbs (S.map Fin.val) 0 t) A :=
  PreTestProofs.dAbs_typed_top S h

/-- **Finite consistent constraints extend to a total answer function.** -/
theorem consistent_extends {C : Type} (L : List (C × Bool))
    (h : ∀ c b b', (c, b) ∈ L → (c, b') ∈ L → b = b') :
    ∃ δ : C → Bool, ∀ c b, (c, b) ∈ L → δ c = b :=
  PreTestProofs.consistent_extends L h

variable [∀ k, Preorder (P k)]

/-- In `testModel δ` the test answers `inl ()` exactly at the codes where `δ`
holds. -/
theorem testModel_test (δ : Code Σ' → Bool) (x : CVal α Σ' (.base a₀)) :
    Isotope.Semantics.InstructionModel.eval (testModel δ) (TSig.test : Σ') x =
      pure (if δ x then (Sum.inl PUnit.unit : CVal α Σ' (.coprod .unit .unit))
        else Sum.inr PUnit.unit) :=
  rfl

/-- **Every table literal is realized** at the canonical input environment, by
the model reading its bits on the input codes. -/
theorem realize_table {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ) (S : List (Fin n))
    (nd : S.Nodup) (hS : ∀ j ∈ S, Δ.get j = .base a₀) (p : (tabFTy S.length).Idx) :
    trun (realize (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
      (src := src) (trg := trg) (a₀ := a₀) S p) (dTableDer S hS) (codeEnv hΔ) =
      pure (val p) :=
  PreTestProofs.realize_table hΔ S nd hS p

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- Refinement includes the runs of every test model. -/
theorem trun_le_of_refinement (δ : Code Σ' → Bool) {n : Nat} {Δ : BoundCtx (Ty α) n}
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Refinement TEff.pure Γ₀ Q Δ t u A) (ρ : BoundEnv (CVal α Σ') Δ) :
    Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ) :=
  PreTestProofs.trun_le_of_valid δ d e (Ordered.valid_of_refinement TEff.pure h d e) ρ

/-- **Readback from the test models at an atomic context.** -/
theorem refine_of_trun_atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    (S : List (Fin n)) (nd : S.Nodup) (hS : ∀ j ∈ S, Δ.get j = .base a₀) {t u : Tm Empty Σ' n}
    {A : Ty α} (ht : TArgs S t) (hu : TArgs S u) (d : Derivation Σ' Γ₀ Δ t A)
    (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ δ : Code Σ' → Bool,
      Tagged.outcomes (trun δ d (codeEnv hΔ)) ⊆ Tagged.outcomes (trun δ e (codeEnv hΔ))) :
    Refinement TEff.pure Γ₀ Q Δ t u A :=
  PreTestProofs.refine_of_trun_atomic hΔ S nd hS ht hu d e le

/-- At an atomic context, the test models at the canonical input codes decide
refinement. -/
theorem refinement_iff_trun_atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    (S : List (Fin n)) (nd : S.Nodup) (hS : ∀ j ∈ S, Δ.get j = .base a₀) {t u : Tm Empty Σ' n}
    {A : Ty α} (ht : TArgs S t) (hu : TArgs S u) (d : Derivation Σ' Γ₀ Δ t A)
    (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement TEff.pure Γ₀ Q Δ t u A ↔ ∀ δ : Code Σ' → Bool,
      Tagged.outcomes (trun δ d (codeEnv hΔ)) ⊆ Tagged.outcomes (trun δ e (codeEnv hΔ)) :=
  ⟨fun h δ => trun_le_of_refinement δ d e h _, refine_of_trun_atomic hΔ S nd hS ht hu d e⟩

/-- **Ordered strong Elgot conservativity with a pure test on input atoms**, at
an atomic context. -/
theorem refinement_iff_valid_atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    (S : List (Fin n)) (nd : S.Nodup) (hS : ∀ j ∈ S, Δ.get j = .base a₀) {t u : Tm Empty Σ' n}
    {A : Ty α} (ht : TArgs S t) (hu : TArgs S u) (d : Derivation Σ' Γ₀ Δ t A)
    (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement TEff.pure Γ₀ Q Δ t u A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h d e,
    fun hv => refine_of_trun_atomic hΔ S nd hS ht hu d e
      (fun δ => PreTestProofs.trun_le_of_valid δ d e hv _)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
