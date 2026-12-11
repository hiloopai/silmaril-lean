module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Input

/-! # Check one original declaration in the world preceding it -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate

open Core Generation
open Elaboration (World Scope Check reject)

section
variable {w : World} {m : Nat} {σ : Signature 0 m}
  {ctx : Context w [] σ} {ls : List String} {Γ : Ctx 0 ls.length}

def usesLists : {e : Surface.ExprNode} → Mapped.Body ctx ls Γ e → Bool
  | _, .ordinary .. => false
  | _, .each _ => true
  | _, .both _ _ p q => usesLists p || usesLists q
  | _, .paren p | _, .block p => usesLists p

abbrev layout (r : Rule w.frag σ) : Constructor 0 m :=
  ⟨r.head.rel, r.locals, (calls r.premise).length, fun j => (child r j).rel⟩

def instantiate {types r} (a : Mapped.Clause ctx types r) : Row w.types σ (layout a.direct) :=
  fun ρ => ⟨guards w.runtime Fin.elim0 ρ a.direct.premise,
    fun j => ((child a.direct j).fact w.runtime Fin.elim0 ρ).2,
    a.body.demands ρ, (a.head.fact w.runtime Fin.elim0 ρ).2⟩

end

variable (f : Family) (w : World) (s : Scope) (rs : List Surface.Relation) (cs : List Surface.Rule)

structure Table where
  current : Fin rs.length → f.Id
  slot : Fin cs.length → Fin f.shape.count
  clause : ∀ k, Mapped.Clause (f.ctx w s rs) (Adapter.environment s).types (cs.get k)
  prior : ∀ i, Option { _p : Pair f i w.frame // Visible f i s }

namespace Table
variable {f w s rs cs} (b : Table f w s rs cs)

def index (k : Fin f.shape.count) : Option (Fin cs.length) :=
  (List.finRange cs.length).find? fun j => b.slot j == k

/-- Only the current declaration may contribute constructors for
its heads. All its rules and every occurrence of a child are required. -/
def Local (i : f.Id) := i ∈ List.ofFn b.current
instance (i) : Decidable (b.Local i) := by unfold Local; infer_instance

def Fits (j : Fin rs.length) : Prop :=
  let i := b.current j
  (f.member i).matches (rs.get j) ∧ FitsSpec s (f.member i).name ⟨0, predicateTypes f.sig i⟩ ∧
    s.available (f.member i).checker ∧ (f.member i).witness ∉ reserved ++ (Adapter.environment s).typeNames ∧
    (b.prior i).isNone ∧ i ∈ List.ofFn (fun k => (b.clause k).head.rel)

instance (j) : Decidable (b.Fits j) := by unfold Fits; infer_instance

def Aligns (k : Fin cs.length) : Prop :=
  let a := b.clause k
  b.Local a.head.rel ∧ layout a.direct = f.shape.ctor (b.slot k) ∧
    b.index (b.slot k) = some k ∧ (f.slots.get (b.slot k)).1 = (cs.get k).name.val ∧
    s.available (constructorName a.direct) ∧
    ∀ i ∈ a.body.uses, b.Local i ∨ (b.prior i).isSome

instance (k) : Decidable (b.Aligns k) := by unfold Aligns; infer_instance

def Valid : Prop :=
  f.path = s.path ∧ rs.length > 0 ∧ (f.members.map Member.name).Nodup ∧
    (f.members.map Member.witness).Nodup ∧ (∀ j, b.Fits j) ∧ (∀ k, b.Aligns k) ∧
    ∀ k, b.Local (f.shape.ctor k).head → (b.index k).isSome

instance : Decidable b.Valid := by unfold Valid; infer_instance

end Table

structure Group extends Table f w s rs cs where
  headers : ∀ j, Header (Adapter.environment s) [] (rs.get j) (f.sig (current j))
  library : (∃ k, usesLists (clause k).body = true) → Mapped.Library w s.visible
  valid : toTable.Valid

def check (span : Surface.Span) (hook : Elaboration.GroupExpressionHook w)
    (hints : Surface.Rule → Option Surface.Ty) : Check (Group f w s rs cs) := do
  let E := Adapter.environment s
  let hs ← gather fun j => do
    let r := rs.get j
    let some i := (List.finRange f.members.length).find? (fun i => (f.member i).name == r.name.val)
      | reject r.name.span "missing witness member"
    let t ← linkHeader E 256 [] r
    if h : t.val = f.sig i then
      return (⟨i, h ▸ t.property⟩ : {i // Header E [] r (f.sig i)})
    else reject r.name.span "different witness header"
  let current := fun j => (hs j).val
  let slots ← gather fun k => do
    let r := cs.get k
    let some j := (List.finRange f.shape.count).find? (fun i => (f.slots.get i).1 == r.name.val)
      | reject r.name.span "missing witness slot"
    return j
  let ctx := f.ctx w s rs
  let clauses ← gather fun k => do
    let r := cs.get k
    Mapped.readClause ctx (Mapped.hintReader w s hook hints r) E.types r (← Mapped.hintTypes s hints r)
  let uses := (List.ofFn fun k => (clauses k).body.uses).flatten
  let earlier ← gather fun i => do
    if (List.ofFn current).contains i || !uses.contains i then return none
    let some p := prior? f i w.frame s
      | reject span ("missing or shadowed earlier witness/checker for " ++ (f.member i).name)
    return some p
  let b : Table f w s rs cs := ⟨current, slots, clauses, earlier⟩
  if h : b.Valid then
    if hL : ∃ k, usesLists (clauses k).body = true then
      let L ← Mapped.library w s.visible span
      return ⟨b, fun j => (hs j).property, fun _ => L, h⟩
    else return ⟨b, fun j => (hs j).property, fun hit => (hL hit).elim, h⟩
  else reject span "conflicting witness names, nonlocal head or different constructor layout"

namespace Group

variable {f w s rs cs} (g : Group f w s rs cs)

theorem fits (j) : g.toTable.Fits j := g.valid.2.2.2.2.1 j
theorem aligns (k) : g.toTable.Aligns k := g.valid.2.2.2.2.2.1 k

def row (k : Fin cs.length) : Row w.types f.sig (f.shape.ctor (g.slot k)) :=
  (g.aligns k).2.1 ▸ instantiate (g.clause k)

def atSlot (j : Fin f.shape.count) : Option (Row w.types f.sig (f.shape.ctor j)) := do
  let k ← g.toTable.index j
  if h : g.slot k = j then return h ▸ g.row k else none

def site (C : f.Codec w.types) : Site w.types f.sig f.shape where
  input i := (g.prior i).map fun p => p.val.input rfl C
  row := g.atSlot

end Group
end Silmaril.Logic.Lem.Indreln.Source.Separate
