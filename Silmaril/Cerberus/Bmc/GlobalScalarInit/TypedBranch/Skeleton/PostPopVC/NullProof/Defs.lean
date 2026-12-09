module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Defs

/-! Portable projection of one observed datatype proof rule, not a proof DAG
checker. Live replay authenticates the projected types and references. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NullProof

open Silmaril.Logic.Smt

structure Node where
  aliasRoot : Nat
  trackedRoot : Nat
  tracker : Nat
  nodes : Nat
  selected : Nat
  asserted : Nat
  assumptions : Nat
  constructorTag : Nat
  eqOperand : Nat
  recognizerTag : Nat
  testOperand : Nat

def decode (input : String) : Option Node := do
  if input.utf8ByteSize > 4096 then none else
    let some [.list [.atom "vc-null-proof-v1",
      .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
      .list [.atom "query", .list [.atom "prefix", .atom "1315"],
        .list [.atom "alias", .atom "173", aliasRoot, .atom "0"],
        .list [.atom "tracked", .atom "1315", trackedRoot], .list [.atom "effective-tracker", tracker]],
      .list [.atom "proof", .list [.atom "nodes", nodes], .list [.atom "selected", selected],
        .list [.atom "asserted", asserted], .list [.atom "assumptions", assumptions]],
      .list [.atom "th-lemma", .atom "datatype", .list [.atom "or",
        .list [.atom "eq", .list [.atom "pnvi-constructor", ctor], .list [.atom "operand", lhs]],
        .list [.atom "not", .list [.atom "pnvi-recognizer", recognizer, .list [.atom "operand", rhs]]]]]]] :=
      readForms input.toUTF8.data.toList | none
    return ⟨← nat aliasRoot, ← nat trackedRoot, ← nat tracker, ← nat nodes, ← nat selected,
      ← nat asserted, ← nat assumptions, ← nat ctor, ← nat lhs, ← nat recognizer, ← nat rhs⟩

/-- Local rule shape: the equality and recognizer refer to operand 0, and both
use the null constructor's ordinal in the actual PNVI declaration. -/
def rule (n : Node) : Bool :=
  n.constructorTag == 1 && n.eqOperand == 0 && n.recognizerTag == 1 && n.testOperand == 0

/-- Check internal agreement with the same-session opaque queue capture. Proof
positions and counts are provenance, not evidence that any other step is valid. -/
def check (c : Capture) (n : Node) : Bool :=
  PostPopVC.check c && c.slot == 1315 && c.postPop[173]? == some n.aliasRoot &&
  c.installed == n.trackedRoot && c.tracker == n.tracker &&
  n.selected > 0 && n.selected < n.nodes && n.asserted > 1 &&
  n.asserted < n.nodes && n.assumptions == 1 && rule n

def nullary {Addr : Type} : Nat → Option (Body1.Pointer Addr)
  | 1 => some .null
  | 2 => some .fn
  | _ => none

/-- Meaning of the projected disjunction. The nullary constructors suffice
for this grammar; ordinal 0 is not a nullary constructor. -/
def holds {Addr : Type} (n : Node) (v : Nat → Body1.Pointer Addr) : Prop :=
  ∃ c t, nullary n.constructorTag = some c ∧ nullary n.recognizerTag = some t ∧
    (c = v n.eqOperand ∨ t ≠ v n.testOperand)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NullProof
