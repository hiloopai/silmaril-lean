module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl

public section

/-! # Heap, reference, value and defined-type subtyping, declaratively: the checker decides them

| Checker | Judgement | Theorem | Premise |
| --- | --- | --- | --- |
| `absSub a b` | `AbsSub a b` | `absSub_iff` | none |
| `E.defSub x y` | `∃ z, Up E x z ∧ E.eqv z y = true` | `defSub_iff_of_descends` | `Descends E x` |
| `checkTypes gs = .ok ()` | `Descends (TypeEnv.ofGroups gs) x` for every `x` | `descends_of_checkTypes` | — |
| `E.heapSub a b` | `HeapSub E a b` | `heapSub_iff` | `HeapDescends E a` |
| `E.refSub r s` | `RefSub E r s` | `refSub_iff` | `HeapDescends E r.typ` |
| `E.valSub t u` | `ValSub E t u` | `valSub_iff` | `ValDescends E t` |

The premises for heap, reference and value matching are `Descends` for the defined type on
the left, if there is one, and nothing otherwise; only the arm that runs `defSub` uses it.
Soundness (`heapSub_sound`) needs no premise. For the environment of a passing type section
the premise always holds (`heapSub_iff_of_checkTypes`, `valSub_iff_of_checkTypes`). These
statements characterize the checker; transitivity stays `SubLaws`' `heapSub_trans` and
`valSub_trans`.

`Up` and the premise-free soundness `TypeEnv.defSubN_sound` are `SubLaws`'; this topic adds
only the scoped premise and its completeness direction. `SubLaws.defSub_iff` states the same
equivalence under the module-wide `E.Wf`; `Descends E x` asks only for the chain the
traversal visits. It is sufficient, and it cannot be dropped in general: `SubtypeDecl.Tests`
gives a type section that `checkTypes` rejects, with an increasing supertype chain, in whose
environment the path exists and `defSub` is `false` (kernel-checked). That is not a claim
that the premise is necessary for every `x` and `y`. Proofs in
`Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem absSub_iff {a b : HeapType Nat} : absSub a b = true ↔ AbsSub a b :=
  Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.absSub_iff

/-- **Defined-type subtyping is the declared-supertype path to an equivalent type**, from a
type whose supertype chain descends. -/
theorem defSub_iff_of_descends {E : TypeEnv} {x y : Nat} (hd : Descends E x) :
    E.defSub x y = true ↔ ∃ z, TypeEnv.Up E x z ∧ E.eqv z y = true :=
  Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.defSub_iff_of_descends hd

/-- An environment whose declared supertypes all come earlier gives `Descends` for every
type. -/
theorem descends_of_superLt {E : TypeEnv} (hlt : ∀ x s, E.sup? x = some s → s < x) (x : Nat) :
    Descends E x :=
  Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.descends_of_superLt hlt x

/-- A passing type section gives `Descends` for every type of its own environment. -/
theorem descends_of_checkTypes {gs : List BRecType} (h : checkTypes gs = .ok ()) (x : Nat) :
    Descends (TypeEnv.ofGroups gs) x :=
  Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.descends_of_checkTypes h x

/-- **Heap-type matching is sound** for `HeapSub`, with no premise. -/
theorem heapSub_sound {E : TypeEnv} {a b : HeapType Nat} (h : E.heapSub a b = true) :
    HeapSub E a b :=
  Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.heapSub_sound h

/-- **Heap-type matching, declaratively**, when a defined type on the left descends. -/
theorem heapSub_iff {E : TypeEnv} {a b : HeapType Nat} (hd : HeapDescends E a) :
    E.heapSub a b = true ↔ HeapSub E a b :=
  Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.heapSub_iff hd

/-- **Reference-type matching, declaratively.** -/
theorem refSub_iff {E : TypeEnv} {r s : RefType Nat} (hd : HeapDescends E r.typ) :
    E.refSub r s = true ↔ RefSub E r s :=
  Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.refSub_iff hd

/-- **Value-type matching, declaratively.** -/
theorem valSub_iff {E : TypeEnv} {t u : BValType} (hd : ValDescends E t) :
    E.valSub t u = true ↔ ValSub E t u :=
  Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.valSub_iff hd

/-- Heap-type matching in the environment of a passing type section, with no other premise. -/
theorem heapSub_iff_of_checkTypes {gs : List BRecType} (h : checkTypes gs = .ok ())
    {a b : HeapType Nat} :
    (TypeEnv.ofGroups gs).heapSub a b = true ↔ HeapSub (TypeEnv.ofGroups gs) a b :=
  heapSub_iff (Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.heapDescends_of_checkTypes h a)

/-- Value-type matching in the environment of a passing type section, with no other
premise. -/
theorem valSub_iff_of_checkTypes {gs : List BRecType} (h : checkTypes gs = .ok ())
    {t u : BValType} :
    (TypeEnv.ofGroups gs).valSub t u = true ↔ ValSub (TypeEnv.ofGroups gs) t u :=
  valSub_iff (Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.valDescends_of_checkTypes h t)

end Silmaril.Wasm.Wax.Full.Validate
