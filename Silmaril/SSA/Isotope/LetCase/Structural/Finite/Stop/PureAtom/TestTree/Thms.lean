module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree

/-! # Two different trees of fixed pure tests

`tests_iff` compares two programs with **different** test trees. Each
program cases on fixed declared-pure sum queries over the segment input
`Δ`:
- in its own order;
- on its own subset of tests along each path;
- stopping at its own points.

Leaves are product-calling bodies that may use their own payloads and make
effectful requests. Valid equality then equals native equality.

The proof replays both trees, natively, into one shared basis:
- **Basis.** The basis lists the union of both trees' keys.
- **Hoisting.** In each tree, every test becomes a case on the answer
  variable of its key's slot in the basis. Substituting each slot by its
  query gives back the original program exactly. So `bind_beta` makes the
  program natively the binding of the basis followed by this hoisted body
  (`shared_basis`).
- **Leaves.** They are only renamed past the answers. Effects stay at their
  leaves, and one execution still makes each effect at most once.
- **Comparison.** `lists_iff` compares the two hoisted programs, aligning
  query lists by typed selection.

No semantic nonaliasing is assumed. Distinct keys may still alias at
particular inputs; only separated environments are used.

`case_insert` is the native case insertion: a pure test whose branches
ignore the payload and agree is redundant.

Not covered: test keys that use earlier test payloads, and requests between
tests.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d}

/-- **Shared basis.** Both programs are natively bindings of one common list
of their keys, followed by product-calling bodies whose tests read answer
variables. -/
theorem shared_basis (T T' : TestTree Φ Δ Δ) {C : Ty α} (F : T.Fill C) (F' : T'.Fill C)
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.BodiesOK pe F)
    (hF' : T'.BodiesOK pe F') :
    ∃ (m : Nat) (q : Fin m → Query Φ Δ) (b b' : Tm Empty Φ (d + m)),
      (∀ i, IsPure pe (q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q i).op)) ∧
      HasType Φ Γ₀ (answerCtx Δ q) b C ∧ HasType Φ Γ₀ (answerCtx Δ q) b' C ∧
      ProdCalls (α := α) pe b ∧ ProdCalls (α := α) pe b' ∧
      Equiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) F) (bindQueries q b) C ∧
      Equiv pe Γ₀ Δ (T'.term (BoundCtx.Renaming.id Δ) F') (bindQueries q b') C :=
  TestTreeProofs.shared_basis T T' F F' hP hP' hF hF'

/-- **Completeness for differently ordered test trees.** -/
theorem tests_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T T' : TestTree Φ Δ Δ) {C : Ty α}
    (F : T.Fill C) (F' : T'.Fill C) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.BodiesOK pe F) (hF' : T'.BodiesOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) F) (T'.term (BoundCtx.Renaming.id Δ) F') C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) F)
        (T'.derivation (BoundCtx.Renaming.id Δ) F') :=
  TestTreeProofs.tests_iff hps T T' F F' hP hP' hF hF'

/-- **Native case insertion.** -/
theorem case_insert {n : Nat} {Γ : BoundCtx (Ty α) n} {A B C : Ty α} {e : Tm Empty Φ n}
    (pe' : Pure pe e) (te : HasType Φ Γ₀ Γ e (.coprod A B)) {t : Tm Empty Φ n}
    (tt : HasType Φ Γ₀ Γ t C) :
    Equiv pe Γ₀ Γ (.case e (t.rename Fin.succ) (t.rename Fin.succ)) t C :=
  TestTreeProofs.case_insert pe' te tt

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree
