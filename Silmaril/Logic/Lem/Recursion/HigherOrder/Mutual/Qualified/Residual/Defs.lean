module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Install
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Ordering
public import Silmaril.Logic.Lem.Inference.Thms

/-! # Shared residual constraints and public dictionary projections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
open Core Indreln.Binders
open Classes (Requirement)

variable {n k d : Nat} {F : Fragment} {T : TypeModel}

abbrev Needs (n : Nat) := List (Requirement n)
abbrev domains (qs : Needs n) : Ctx n qs.length := fun i => (qs.get i).goal.dict

def places : (qs : Needs n) → Classes.Bindings (domains qs)
  | [] => fun _ => none
  | r :: rs => (Prefix.mk r rs).bindings

/-- All uses in all members contribute, even uses outside the recursive cycle. -/
def union (uses : Fin k → Needs n) : Needs n :=
  Classes.Adapter.orderedRequirements (List.ofFn uses).flatten.eraseDups

/-- A residual list is exact if it characterizes the independent insertion
judgment for *every* set of dictionary bindings at these monotypes. -/
def Exact {Γ : Ctx n d} {a : Ty n} (data : Hom Data.fragment F) (rs : List (Classes.Entry F))
    (t : Term (Classes.source F) Γ a)
    (qs : Needs n) : Prop :=
  ∀ {m} {Δ : Ctx n m} (r : Ren Γ Δ) (b : Classes.Bindings Δ),
    (∃ u, Classes.Translates data rs r b t u) ↔ ∀ q ∈ qs, (b q).isSome

variable (S : Signature n k)

/-- The empty residual uses the original ordinary signature. -/
def worker : Needs n → Signature n k
  | [] => S
  | r :: rs => shared S ⟨r, rs⟩

def body (i : Fin k) : (qs : Needs n) → Term F (under (ctx S) (domains qs)) (ctx S i) →
    Term F (ctx (worker S qs)) (ctx (worker S qs) i)
  | [], u => u
  | r :: rs, u => close S ⟨r, rs⟩ i u

def localValues {δ : TyEnv n} : (qs : Needs n) → @Table T _ _ (worker S qs) δ Id →
    Env δ (domains qs) → Env δ (ctx S)
  | [], f, _ => env f
  | r :: rs, f, ds => locals S ⟨r, rs⟩ f ds

def function {Γ : Ctx n d} (i : Fin k) : (qs : Needs n) →
    Term (worker S qs).fragment Γ (Ty.arrows (domains qs) (ctx S i))
  | [] => S.function i
  | r :: rs => (shared S ⟨r, rs⟩).function i

/-- A public prefix can contain additional requirements in arbitrary positions.
Match whole requirements, including nominal classes, before comparing carriers. -/
def projection {qs : Needs n} (p : Prefix n) (cover : qs ⊆ p.needs) : Ren (domains qs) p.domains :=
  fun j =>
    let h := List.idxOf_lt_length_iff.mpr (cover (List.get_mem qs j))
    ⟨⟨_, h⟩, congrArg (fun r => r.goal.dict) (List.getElem_idxOf h)⟩

variable (qs : Needs n) (ps : Fin k → Prefix n) (cover : ∀ i, qs ⊆ (ps i).needs)

abbrev exports := lower ps (ctx S)

/-- A closed Core term. Its only global is this member's shared worker. -/
def wrapper (i : Fin k) : Term (worker S qs).fragment Fin.elim0 (ctx (exports S ps) i) :=
  let send := projection (ps i) (cover i)
  Classes.abstractArgs (ps i).domains (Term.apps (function S i qs)
    (fun j => rename (inner Fin.elim0 (ps i).domains) (send.var j)))

def publish (W : @Model T (worker S qs).fragment) : Model (exports S ps).fragment
  | _, .fn i => (wrapper S qs ps cover i).value W

/-- The original arrow and the lowered arrow use exactly the same
parameter injection. The ordered nominal constraints must also agree. -/
structure Layout (names : List String) (S : Signature names.length k) (ps : Fin k → Prefix names.length) where
  plain : Exports names S
  written : (i : Fin k) → Prefix (plain.sig i).params.length
  keys : ∀ i, (written i).needs.map (fun r => ⟨r.cls, plain.index i r.param⟩) = (ps i).needs
  typed : ∀ i, ((written i).scheme (plain.sig i).result).lower.body.subst
    (fun j => .param (plain.index i j)) = ctx (exports S ps) i

namespace Layout
variable {names : List String} {S : Signature names.length k} {ps : Fin k → Prefix names.length}
    (e : Layout names S ps)

abbrev spec (i : Fin k) := (e.written i).scheme (e.plain.sig i).result

def lowered : Exports names (exports S ps) :=
  ⟨fun i => ⟨(e.plain.sig i).params, (e.spec i).lower.body⟩,
    e.plain.index, e.plain.injective, e.plain.named, e.typed⟩

def uniform (names : List String) (S : Signature names.length k) (ps : Fin k → Prefix names.length) :
    Layout names S ps :=
  ⟨.shared names S, ps, fun i => List.map_id (ps i).needs, fun i => (ctx (exports S ps) i).subst_id⟩

end Layout

/-- Both sets of equations live in a single target room. Only the
public symbols receive names in the linked source scope. -/
def sides {G : Fragment} (a : Family.Instances G (exports S ps)) (u : Bodies F (worker S qs)) (j : Fin k ⊕ Fin k) :
    let A := Term ((F.sum (worker S qs).fragment).sum G) Fin.elim0 (Sum.elim (ctx (worker S qs)) (ctx (exports S ps)) j)
    A × A :=
  match j with
  | .inl i => (((Mutual.sides u i).1).map Hom.left, ((Mutual.sides u i).2).map Hom.left)
  | .inr i => ((a i).map Hom.right, (wrapper S qs ps cover i).map (Hom.right.comp Hom.left))

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
