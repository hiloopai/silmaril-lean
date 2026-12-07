module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Defs

/-! # Asserted-leaf projection

An asserted node has no proof premises and concludes one existing Boolean
term reference. Its only semantic assumption is that the identified input
slot (or the effective tracking literal) holds. This is not a general DAG
checker: no rule or local hypothesis other than `asserted` is accepted here. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted

open Silmaril.Logic.Smt

inductive Source where
  | slot (index : Nat)
  | tracker
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure Leaf where
  ordinal : Nat
  conclusion : Nat
  source : Source

structure Projection where
  proofNodes : Nat
  leaves : List Leaf

def source : SE → Option Source
  | .list [.atom "slot", i] => .slot <$> TypedOr.nat i
  | .list [.atom "tracker"] => some .tracker
  | _ => none

def leaf : SE → Option Leaf
  | .list [.atom "node", i, .atom "asserted", .list [.atom "premises"],
      .list [.atom "conclusion", t], src] =>
      return ⟨← TypedOr.nat i, ← TypedOr.nat t, ← source src⟩
  | _ => none

def decode (bytes : ByteArray) : Option Projection := do
  guard (bytes.size ≤ 16384 && wireBytes bytes)
  let some [.list [.atom "typed-or-asserted-v1", .list [.atom "proof-nodes", n],
    .list (.atom "asserted" :: raw)]] := readForms bytes.data.toList | none
  return ⟨← TypedOr.nat n, ← raw.mapM leaf⟩

def sourceRef (p : LinkedPacket) : Source → Option Nat
  | .slot i => p.roots[i]?
  | .tracker => some p.tracker

def boolTerm (p : LinkedPacket) (k : Nat) : Option SE := do
  let n ← p.nodes[k]?
  guard (decide (n.ty = boolSort))
  return n.expanded

def checkLeaf (p : LinkedPacket) (l : Leaf) : Bool :=
  sourceRef p l.source == some l.conclusion && (boolTerm p l.conclusion).isSome

/-- Relative to the complete typed atom values, all actual inputs hold.
No assumption is made about a Z3 inference, underived hypothesis, or proof root. -/
def InputsTrue (p : LinkedPacket) (v : SE → Bool) : Prop :=
  ∀ s k t, sourceRef p s = some k → boolTerm p k = some t → v t = true

def increasing (prev : Nat) : List Leaf → Bool
  | [] => true
  | l :: rest => prev < l.ordinal && increasing l.ordinal rest

def check (p : LinkedPacket) (a : Projection) : Bool :=
  a.leaves.length == 55 && increasing 0 a.leaves &&
  (a.leaves.filter (fun l => l.source == .tracker)).length == 1 &&
  a.leaves.any (fun l => l.source == .slot 1315) &&
  a.leaves.all (fun l => l.ordinal < a.proofNodes && checkLeaf p l)

def validate (packet asserted : ByteArray) : Bool :=
  match decodeLinked true packet, decode asserted with
  | some p, some a => check p a
  | _, _ => false

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted
