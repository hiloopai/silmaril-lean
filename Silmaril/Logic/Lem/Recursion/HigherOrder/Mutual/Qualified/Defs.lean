module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Order
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Batch
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Source
public import Silmaril.Logic.Lem.Classes.Adapter.Thms

/-! # Simultaneous monotypes, ordered dictionaries and signed exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
open Core Indreln.Binders
open Elaboration (World Scope)
open Classes (Requirement)

variable {n k : Nat} {T : TypeModel}

/-- A nonempty prefix. The empty case already has an ordinary group installer. -/
structure Prefix (n : Nat) where
  first : Requirement n
  rest : List (Requirement n)

namespace Prefix
variable (p : Prefix n)

abbrev needs := p.first :: p.rest
abbrev domains : Ctx n p.needs.length := fun i => (p.needs.get i).goal.dict
abbrev scheme (a : Ty n) : Classes.Qualified := ⟨⟨n, a⟩, p.needs⟩

/-- These slots contain only dictionaries. Recursive variables occupy
a disjoint telescope, even when two carriers coincide. -/
def bindings : Classes.Bindings p.domains := fun r =>
  if h : p.needs.idxOf r < p.needs.length then
    some ⟨⟨p.needs.idxOf r, h⟩, congrArg (fun z => z.goal.dict) (List.getElem_idxOf h)⟩
  else none

end Prefix

/-- Split off the first dictionary to use the existing recursive table. -/
def lower (p : Fin k → Prefix n) (a : Ctx n k) : Signature n k :=
  ⟨fun i => (p i).domains 0, fun i => Ty.arrows (Fin.tail (p i).domains) (a i)⟩

structure Orders (S : Signature n k) (p : Prefix n) where
  order : Fin k → Prefix n
  result : Ctx n k
  align : ∀ i, CrossTarget.Order.Alignment ((order i).scheme (result i)) (p.scheme (ctx S i))

variable {S : Signature n k} {p : Prefix n}
abbrev shared (S : Signature n k) (p : Prefix n) := lower (fun _ => p) (ctx S)

namespace Orders
variable (a : Orders S p)

abbrev publicSig := lower a.order a.result
abbrev spec (i : Fin k) := (a.order i).scheme (a.result i)

def toShared (N : @Model T a.publicSig.fragment) : Model (shared S p).fragment
  | _, .fn i => (a.align i).families (N _ (.fn i))

def toPublic (N : @Model T (shared S p).fragment) : Model a.publicSig.fragment
  | _, .fn i => (a.align i).families.symm (N _ (.fn i))

/-- A recursive occurrence is specialized at the common assignment,
with that member's own parameter and constraint permutations. -/
def ref {F : Fragment} (i : Fin k) : Term (F.sum a.publicSig.fragment) Fin.elim0 (ctx (shared S p) i) :=
  (a.align i).wrapper (.inr (.fn i))

/-- Specialize the public *source* symbol at the shared rigid assignment. -/
def sourceCall {F : Fragment} (g : Hom a.publicSig.fragment F) (i : Fin k)
    {d} {Γ : Ctx n d} : Term (Classes.source F) Γ (ctx S i) :=
  let r : Ref (Classes.source F) n :=
    ⟨(a.spec i).plain, .qualified (a.spec i) (g _ (.fn i)), Ty.param ∘ (a.align i).params⟩
  r.term (a.align i).body

def sides {F : Fragment} (u : Bodies F (shared S p)) (i : Fin k) :=
  (a.ref (F := F) i, Directives.Inline.subst a.ref ((u i).map Hom.left))

end Orders

variable (S : Signature n k) (p : Prefix n) {F : Fragment}

/-- The recursive locals keep their *plain* types. Abstract the
translated row, then replace each local by the corresponding function
applied to the current dictionaries. Substitution lifts under binders. -/
def close (i : Fin k) (u : Term F (under (ctx S) p.domains) (ctx S i)) :
    Term F (ctx (shared S p)) (ctx (shared S p) i) :=
  let Γ := ctx (shared S p)
  let ds := (inner Γ p.domains).var
  let send := fun j => Term.apps (as := p.domains) (b := ctx S j) ((outer Γ p.domains).var j) ds
  Classes.abstractArgs p.domains (Term.apps (Directives.Inline.subst send (Classes.abstractArgs p.domains u)) ds)

def locals {δ : TyEnv n} (f : @Table T _ _ (shared S p) δ Id) (ds : Env δ p.domains) : Env δ (ctx S) :=
  fun i => Curried.uncurry δ p.domains (ctx S i) (env f i) ds

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
