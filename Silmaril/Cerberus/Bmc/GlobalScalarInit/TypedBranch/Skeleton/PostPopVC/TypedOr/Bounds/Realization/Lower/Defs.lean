module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Defs
public import Silmaril.Logic.Smt.Uflia.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Lower

open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Uflia (SortCode Formula Term Model)
open GuardBinding.Semantics.Decision (wireName)

abbrev Sig := Silmaril.Logic.Smt.Uflia.Signature String

def dagName (name : String) : SE := .atom (String.ofList ('x' :: (wireName name).toList.drop 1))

def wireSort : SortCode String → SE
  | .bool => boolSort
  | .int => intSort
  | .user n => .list [.atom "dt", dagName n]

/-- A checked application occurrence with exactly this head and ordered
sorts, including its operand sorts from earlier packet references. -/
def appAt (p : LinkedPacket) (ref : Nat) (key : SE) (inputs : List SE) (output : SE) : Bool := Id.run do
  let .list (.atom kind :: _) := key | return false
  if !( ["uf", "access", "ctor", "is"].contains kind) then return false
  let some n := p.nodes[ref]? | return false
  let some kids := n.kids.mapM (fun i => p.nodes[i]?) | return false
  return n.key == key && n.ty == output && kids.map Node.ty == inputs

/-- The ambient UFLIA signature contains *only* heads with a typed packet
occurrence, no independent symbols for repeated application sites. This is a
signature of declaration heads, not a semantics for all live DAG options.
Arrays are outside its sort grammar; datatype heads acquire no laws from
UFLIA alone. No other live operation is evaluated by this definition. -/
abbrev WireDecl (p : LinkedPacket) (n : Nat) (inputs : Fin n → SortCode String) (out : SortCode String) :=
  { key : SE // ∃ ref, appAt p ref key (List.ofFn (wireSort ∘ inputs)) (wireSort out) = true }

def ambient (p : LinkedPacket) : Sig := ⟨WireDecl p⟩

def symbolAt (p : LinkedPacket) {n : Nat} (inputs : Fin n → SortCode String) (out : SortCode String)
    (ref : Nat) (key : SE) : Option (WireDecl p n inputs out) :=
  if h : appAt p ref key (List.ofFn (wireSort ∘ inputs)) (wireSort out) = true then
    some ⟨key,ref,h⟩
  else none

/-- The exact five heads exercised by the lower comparison, not all the
constructors and selectors required by the later query. -/
inductive Decl : (n : Nat) → (Fin n → SortCode String) → SortCode String → Type where
  | pointer : Decl 0 Fin.elim0 Ptr
  | address : Decl 1 (fun _ => Ptr) Addr
  | index : Decl 1 (fun _ => Addr) .int
  | provenance : Decl 1 (fun _ => Ptr) .int
  | minimum : Decl 1 (fun _ => .int) .int

abbrev signature : Sig := ⟨Decl⟩

def toPnvi : Silmaril.Logic.Algebraic.ManySorted.Signature.Hom (SortCode String) signature Realization.Signature where
  operations
    | .pointer => .pointerDecl 0
    | .address => .addressDecl
    | .index => .indexDecl
    | .provenance => .provDecl
    | .minimum => .minDecl

def formula : Formula signature :=
  let p : Term signature Ptr := .app (.uf .pointer) (fun i => Fin.elim0 i)
  let a : Term signature Addr := .app (.uf .address) (fun _ => p)
  let i : Term signature .int := .app (.uf .index) (fun _ => a)
  let v : Term signature .int := .app (.uf .provenance) (fun _ => p)
  let b : Term signature .int := .app (.uf .minimum) (fun _ => v)
  -- The checked wire is `ge i b`; the fixed UFLIA core implements `le b i`.
  .app .le (fun j => if j = 0 then b else i)

structure Heads (p : LinkedPacket) where
  pointer : WireDecl p 0 Fin.elim0 Ptr
  address : WireDecl p 1 (fun _ => Ptr) Addr
  index : WireDecl p 1 (fun _ => Addr) .int
  provenance : WireDecl p 1 (fun _ => Ptr) .int
  minimum : WireDecl p 1 (fun _ => .int) .int

def Heads.map {p : LinkedPacket} (h : Heads p) :
    Silmaril.Logic.Algebraic.ManySorted.Signature.Hom (SortCode String) signature (ambient p) where
  operations
    | .pointer => h.pointer
    | .address => h.address
    | .index => h.index
    | .provenance => h.provenance
    | .minimum => h.minimum

def heads (p : LinkedPacket) (r : Refs) : Option (Heads p) := do
  let ptr := dagName "Ptr_PNVI"
  let addr := dagName "Addr_PNVI"
  let field (kind : SE) (i : String) := SE.list [.atom "access",kind,.atom "0",.atom i]
  return ⟨
    ← symbolAt p Fin.elim0 Ptr r.pointer (.list [.atom "uf",dagName (rawName 0),.list [],wireSort Ptr]),
    ← symbolAt p (fun _ => Ptr) Addr r.address (field ptr "1"),
    ← symbolAt p (fun _ => Addr) .int r.index (field addr "0"),
    ← symbolAt p (fun _ => Ptr) .int r.provenance (field ptr "0"),
    ← symbolAt p (fun _ => .int) .int r.bound (.list [.atom "uf",dagName "__alloc_min!1",.list [intSort],intSort])⟩

/-- Required path from the exact installed wrapper into its ordered payload.
No proof assertion or tracker truth is introduced by traversing it. -/
def child (p : LinkedPacket) (s : Slot p) : Option Nat := do
  let r ← p.nodes[s.root]?
  let [_,neg] := r.kids | none
  let n ← p.nodes[neg]?
  let [c] := n.kids | none
  let andNode ← p.nodes[c]?
  andNode.kids[2]?

structure Checked (p : LinkedPacket) where
  slot : Slot p
  inPayload : child p slot = some 7513
  link : Bounds.Linked p .lower 7513
  site : LinkedSite link
  first : site.site = 0
  declarations : Heads p
  exact : heads p link.refs = some declarations

def check (p : LinkedPacket) : Option (Checked p) := do
  let slot ← checkSlot p
  let link ← Bounds.link p .lower 7513
  let site ← linkSite link
  match e : heads p link.refs with
  | none => none
  | some decls =>
      if h : child p slot = some 7513 ∧ site.site = 0 then
        some ⟨slot,h.1,link,site,h.2,decls,e⟩
      else none

def elaborated {p : LinkedPacket} (c : Checked p) : Formula (ambient p) := Term.map c.declarations.map formula

/-- Read the five shared model operations and use standard Int order. This
interpretation of the one checked comparison is independent of the term map. -/
def order {p : LinkedPacket} (c : Checked p) (M : Model (ambient p)) : Prop :=
  let h := c.declarations
  let p := M.operation h.pointer (fun i => Fin.elim0 i)
  let v := M.operation h.provenance (fun _ => p)
  let a := M.operation h.address (fun _ => p)
  M.operation h.minimum (fun _ => v) ≤ M.operation h.index (fun _ => a)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Lower
