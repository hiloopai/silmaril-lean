module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl

public section

/-! # Abstract and defined-type subtyping, declaratively: the checker decides them

| Checker | Judgement | Theorem | Premise |
| --- | --- | --- | --- |
| `absSub a b` | `AbsSub a b` | `absSub_iff` | none |
| `E.defSub x y` | `∃ z, Up E x z ∧ E.eqv z y = true` | `defSub_iff_of_descends` | `Descends E x` |
| `checkTypes gs = .ok ()` | `Descends (TypeEnv.ofGroups gs) x` for every `x` | `descends_of_checkTypes` | — |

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

/-- A passing type section gives `Descends` for every type of its own environment. -/
theorem descends_of_checkTypes {gs : List BRecType} (h : checkTypes gs = .ok ()) (x : Nat) :
    Descends (TypeEnv.ofGroups gs) x :=
  Proofs.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.descends_of_checkTypes h x

end Silmaril.Wasm.Wax.Full.Validate
