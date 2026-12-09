module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Defs
public import Silmaril.Logic.Smt.Uflia.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization

open Silmaril.Logic.Smt.Uflia
open GuardBinding.Semantics.Decision (wireName)

abbrev Ptr : SortCode String := .user "Ptr_PNVI"
abbrev Addr : SortCode String := .user "Addr_PNVI"

abbrev Site := Fin 5

def rawName : Site → String :=
  !["_509_511!72", "_501_518!79", "_502_546!107", "_504_558!119", "_506_570!131"]

def site? (n : String) : Option Site :=
  (List.finRange 5).find? fun i => wireName (rawName i) == n

/-- An exact, typed signature for the fragment. `testerDecl` is the checked
role `(is Ptr_PNVI 1)`, not an assumption about Z3's tester spelling. -/
inductive Decl : (n : Nat) → (Fin n → SortCode String) → SortCode String → Type where
  | pointerDecl (i : Site) : Decl 0 Fin.elim0 Ptr
  | addressDecl : Decl 1 (fun _ => Ptr) Addr
  | indexDecl : Decl 1 (fun _ => Addr) .int
  | provDecl : Decl 1 (fun _ => Ptr) .int
  | testerDecl : Decl 1 (fun _ => Ptr) .bool
  | minDecl : Decl 1 (fun _ => .int) .int
  | maxDecl : Decl 1 (fun _ => .int) .int
  | addressCtorDecl : Decl 1 (fun _ => .int) Addr
  | allocatedCtorDecl : Decl 2 (Fin.cases .int (fun _ => Addr)) Ptr
  | nullCtorDecl : Decl 0 Fin.elim0 Ptr
  | fnCtorDecl : Decl 0 Fin.elim0 Ptr

abbrev Signature : Silmaril.Logic.Smt.Uflia.Signature String := ⟨Decl⟩

open Decl

/-- Native names for the named operations; the tester uses a role alias. -/
def Decl.name {n : Nat} {inputs : Fin n → SortCode String} {output : SortCode String} :
    Decl n inputs output → String
  | .pointerDecl i => rawName i
  | .addressDecl => "get_addr"
  | .indexDecl => "get_index_pnvi"
  | .provDecl => "get_prov"
  | .testerDecl => "is_null_role"
  | .minDecl => "__alloc_min!1"
  | .maxDecl => "__alloc_max!2"
  | .addressCtorDecl => "addr_pnvi"
  | .allocatedCtorDecl => "ptr_pnvi"
  | .nullCtorDecl => "null_pnvi"
  | .fnCtorDecl => "fn_pnvi"

def const (M : Model Signature) (n : Site) :=
  M.operation (pointerDecl n) (fun i => Fin.elim0 i)

def unary (M : Model Signature) {a b : SortCode String} (d : Signature.operations 1 (fun _ => a) b)
    (x : M.carriers.value a) : M.carriers.value b := M.operation d (fun _ => x)

/-- Exact constructor-domain presentation presumed for this fragment. The
laws identify the presentations with the model's *actual* selector and tester
operations at their constructor cases. No off-constructor value is prescribed. -/
structure Datatype (M : Model Signature) where
  pointer : M.carriers.value Ptr ≃ Body1.Pointer Int
  address : M.carriers.value Addr ≃ Int
  addressCtor : ∀ i, address (unary M addressCtorDecl i) = i
  allocatedCtor : ∀ p a,
    pointer (M.operation allocatedCtorDecl (Fin.cases p (fun _ => a))) = .allocated p (address a)
  nullCtor : pointer (M.operation nullCtorDecl (fun i => Fin.elim0 i)) = .null
  fnCtor : pointer (M.operation fnCtorDecl (fun i => Fin.elim0 i)) = .fn
  index_law : ∀ a, unary M indexDecl a = address a
  addr_allocated : ∀ prov idx,
    address (unary M addressDecl (pointer.symm (.allocated prov idx))) = idx
  prov_allocated : ∀ prov idx,
    unary M provDecl (pointer.symm (.allocated prov idx)) = prov
  null_law : ∀ p, unary M testerDecl p = (pointer p).isNull

/-- Off-constructor selector values and the two functions are *read from M*,
not chosen afresh, and thus shared by every term in the slice. -/
def project (M : Model Signature) (h : Datatype M) : PNVI where
  pointer n :=
    match site? n with
    | some s => h.pointer (const M s)
    | none => h.pointer (M.operation nullCtorDecl (fun i => Fin.elim0 i))
  offProvenance p := unary M provDecl (h.pointer.symm p)
  offAddress p := h.address (unary M addressDecl (h.pointer.symm p))
  allocMin := unary M minDecl
  allocMax := unary M maxDecl

def pointer (i : Site) : Term Signature Ptr := .app (.uf (pointerDecl i)) (fun j => Fin.elim0 j)

def app1 {a b : SortCode String} (d : Signature.operations 1 (fun _ => a) b)
    (x : Term Signature a) : Term Signature b := .app (.uf d) (fun _ => x)

def le (a b : Term Signature .int) : Formula Signature := .app .le (fun i => if i = 0 then a else b)

def bound (s : Side) (i : Site) : Formula Signature :=
  let p := pointer i
  let z := app1 indexDecl (app1 addressDecl p)
  let provenance := app1 provDecl p
  match s with
  | .lower => le (app1 minDecl provenance) z
  | .upper => le (app1 maxDecl provenance) z

structure LinkedSite {p : LinkedPacket} {s : Side} {i : Nat} (q : Bounds.Linked p s i) where
  site : Site
  exact : Installed.smtName q.name = wireName (rawName site)
  indexed : site? (Installed.smtName q.name) = some site

def linkSite {p : LinkedPacket} {s : Side} {i : Nat} (q : Bounds.Linked p s i) : Option (LinkedSite q) := do
  let name := Installed.smtName q.name
  match h : site? name with
  | none => none
  | some k => if e : name = wireName (rawName k) then some ⟨k,e,h⟩ else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization
