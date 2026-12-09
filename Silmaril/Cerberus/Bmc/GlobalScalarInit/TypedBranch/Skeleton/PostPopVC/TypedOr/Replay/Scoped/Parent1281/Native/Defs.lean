module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Lower.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native

open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Uflia (SortCode Formula Term)

abbrev UModel := @Silmaril.Logic.Smt.Uflia.Model String
open Bounds.Realization (Ptr Addr)
open Bounds.Realization.Lower (Sig ambient WireDecl symbolAt)

def constantKey (s : SE) (wire : String) : SE :=
  .list [.atom "uf", .atom wire, .list [], s]
def pointerKey := constantKey pnviSort "x5f3530395f353131213732"
def aliasKey := constantKey pnviSort "x3f5f343833213731"
def addressKey := constantKey pnviAddrSort "x626173655f616464725f3121313338"
def pointerTerm : SE := .list [pnviSort,pointerKey,.list []]
def aliasTerm : SE := .list [pnviSort,aliasKey,.list []]
def addressTerm : SE := .list [pnviAddrSort,addressKey,.list []]
def provenanceTerm : SE := .list [intSort,.list [.atom "int-lit",.atom "1"],.list []]

def allocInputs : Fin 2 → SortCode String := Fin.cases .int (fun _ => Addr)

inductive Decl : (n : Nat) → (Fin n → SortCode String) → SortCode String → Type where
  | pointer : Decl 0 Fin.elim0 Ptr
  | aliased : Decl 0 Fin.elim0 Ptr
  | address : Decl 0 Fin.elim0 Addr
  | allocated : Decl 2 allocInputs Ptr

abbrev signature : Sig := ⟨Decl⟩

structure Heads (p : LinkedPacket) where
  pointer : WireDecl p 0 Fin.elim0 Ptr
  aliased : WireDecl p 0 Fin.elim0 Ptr
  address : WireDecl p 0 Fin.elim0 Addr
  allocated : WireDecl p 2 allocInputs Ptr

def Heads.map {p : LinkedPacket} (h : Heads p) :
    Silmaril.Logic.Algebraic.ManySorted.Signature.Hom (SortCode String) signature (ambient p) where
  operations
    | .pointer => h.pointer
    | .aliased => h.aliased
    | .address => h.address
    | .allocated => h.allocated

def heads (p : LinkedPacket) : Option (Heads p) := do
  guard (p.packet.datatypes.contains pnviSchema && p.packet.datatypes.contains pnviAddrSchema)
  return ⟨← symbolAt p Fin.elim0 Ptr 631 pointerKey,
    ← symbolAt p Fin.elim0 Ptr 294 aliasKey,
    ← symbolAt p Fin.elim0 Addr 625 addressKey,
    ← symbolAt p allocInputs Ptr 632 pnviAllocated⟩

structure Checked {r : Result} (q : Linked r) where
  pointer : q.pointer = pointerTerm
  aliased : q.aliased = aliasTerm
  allocated : q.allocated = pnviAllocatedTerm provenanceTerm addressTerm
  literal : (r.packet.nodes[78]?).map (·.expanded) = some provenanceTerm
  children : (r.packet.nodes[632]?).map (·.kids) = some [78,625]
  declarations : Heads r.packet
  exact : heads r.packet = some declarations

/-- Link the two accepted assertions to fixed heads and to the ordered arguments
of constructor 0. All roles are checked by scoped replay before this elaboration. -/
def check {r : Result} (q : Linked r) : Option (Checked q) := do
  match e : heads r.packet with
  | none => none
  | some decls =>
    if h : q.pointer = pointerTerm ∧ q.aliased = aliasTerm ∧
        q.allocated = pnviAllocatedTerm provenanceTerm addressTerm ∧
        (r.packet.nodes[78]?).map (·.expanded) = some provenanceTerm ∧
        (r.packet.nodes[632]?).map (·.kids) = some [78,625] then
      some ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,decls,e⟩
    else none

def ptr : Term signature Ptr := .app (.uf .pointer) (fun i => Fin.elim0 i)
def aliased : Term signature Ptr := .app (.uf .aliased) (fun i => Fin.elim0 i)
def addr : Term signature Addr := .app (.uf .address) (fun i => Fin.elim0 i)

def operands {C : SortCode String → Type} (prov : C .int) (address : C Addr) :
    (i : Fin 2) → C (allocInputs i) := Fin.cases prov (fun _ => address)

def alloc : Term signature Ptr := .app (.uf .allocated) (operands (Term.integer 1) addr)

def binding172 : Formula signature := .app (.eq Ptr) (fun i => if i = 0 then ptr else alloc)
def binding173 : Formula signature := .app (.eq Ptr) (fun i => if i = 0 then aliased else ptr)

def elaborated172 {r : Result} {q : Linked r} (c : Checked q) : Formula (ambient r.packet) :=
  Term.map c.declarations.map binding172

def elaborated173 {r : Result} {q : Linked r} (c : Checked q) : Formula (ambient r.packet) :=
  Term.map c.declarations.map binding173

/-- Read the original operations of one ambient interpretation. No datatype law
is needed to construct this reduct or to evaluate either elaborated assertion. -/
def reduct {r : Result} {q : Linked r} (c : Checked q) (M : UModel (ambient r.packet)) : UModel signature :=
  ⟨M.carriers, fun d xs => M.operation (c.declarations.map.operations d) xs⟩

/-- Only the constructor law used by this transport, separate from assertion
truth and from reduct construction. No injectivity or full datatype model is assumed. -/
structure Coherent (R : UModel signature) where
  pointer : R.carriers.value Ptr → Body1.Pointer Int
  address : R.carriers.value Addr → Int
  allocated : ∀ z a, pointer (R.operation .allocated (operands z a)) = .allocated z (address a)

def pointerValue (R : UModel signature) := R.operation .pointer (fun i => Fin.elim0 i)
def aliasValue (R : UModel signature) := R.operation .aliased (fun i => Fin.elim0 i)
def addressValue (R : UModel signature) := R.operation .address (fun i => Fin.elim0 i)
def allocatedValue (R : UModel signature) := R.operation .allocated (operands 1 (addressValue R))

/-- Extend a replay assignment at the three exact constant declarations only.
The same `pointerTerm` lookup is used in both formulas. Other assignments
remain unchanged; this does not construct a full interpretation of the queue. -/
def restrict {R : UModel signature} (d : Coherent R) (m : Replay.Model) : Replay.Model :=
  { m with
    pnvi := fun t => if t = pointerTerm then d.pointer (pointerValue R)
      else if t = aliasTerm then d.pointer (aliasValue R) else m.pnvi t
    pnviAddress := fun t => if t = addressTerm then d.address (addressValue R) else m.pnviAddress t }

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native
