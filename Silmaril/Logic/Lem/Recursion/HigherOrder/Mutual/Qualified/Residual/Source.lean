module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Thms

/-! # Residual constraints in an original simultaneous lexical scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
open Core Indreln.Binders Reconstruction.Expression
open Elaboration (World Scope)
open Classes.Adapter (Inventory)

variable (w : World) (s : Scope) (info : Inventory) (ps xs : List String)
    (S : Signature ps.length xs.length)

/-- Plain types are supplied and checked together. Local references, including
recursive calls, are monomorphic. Qualified globals see the preceding table. -/
structure Rows where
  nonempty : xs ≠ []
  params : ps.Nodup
  slot : ∀ i, Source.index s xs (s.key (xs.get i)) = some i
  fresh : ∀ i, w.lookup (s.key (xs.get i)) = none ∧ w.familyAt (s.key (xs.get i)) = none
  entries : List (Classes.Entry w.frag)
  factories : Classes.Adapter.Installed w info.context.factories entries
  binding : Fin xs.length → Source.Binding
  row : ∀ i, Mutual.Row (view w info) s ps xs S i (binding i)
  clear : ∀ i, Classes.Adapter.clearUses ((row i).tree.emit noForms)
  uses : Fin xs.length → Needs ps.length
  exact : ∀ i, Exact w.data entries ((row i).tree.emit noForms) (uses i)

/-- Only successful collection certifies the residuals. Depth is absent
from the reference insertion judgment. -/
def rows? (bs : Fin xs.length → Source.Binding) (fuel := 128) :
    Option {o : Rows w s info ps xs S // o.binding = bs} := do
  if h : xs ≠ [] ∧ ps.Nodup ∧ (∀ i, Source.index s xs (s.key (xs.get i)) = some i) ∧
      (∀ i, (w.lookup (s.key (xs.get i))).isNone ∧ (w.familyAt (s.key (xs.get i))).isNone) then
    let some ⟨rs, hr⟩ := Classes.Adapter.load w info.context.factories | none
    let v := view w info
    let read := fun i => Mutual.read? v s ps xs S i (bs i) (Elaboration.synth v s.visible ps fuel)
    let row ← if ok : ∀ i, (read i).isSome then some (fun i => (read i).get (ok i)) else none
    let B : Classes.Backend w.frag := ⟨w.data, rs, fuel⟩
    let t := fun i => (row i).tree.emit noForms
    if clear : ∀ i, Classes.Adapter.clearUses (t i) then
      let some uses := Classes.collect (fun i => (B.requirements (t i)).attach) | none
      let fresh := fun i => And.intro (Option.isNone_iff_eq_none.mp (h.2.2.2 i).1)
        (Option.isNone_iff_eq_none.mp (h.2.2.2 i).2)
      let o : Rows w s info ps xs S := ⟨h.1, h.2.1, h.2.2.1, fresh, rs, hr, bs, row, clear,
        fun i => (uses i).val, fun i => exact_of_requirements B _ (uses i).property⟩
      return ⟨o, rfl⟩
    else none
  else none

variable (live : Needs ps.length) (pub : Fin xs.length → Prefix ps.length)

/-- Signed names retain their full, ordered scheme. Fresh unsigned names
receive precisely the group residual, including uses in other members. -/
def Header (e : Layout ps S pub) (i : Fin xs.length) : Prop :=
  let x := xs.get i
  let q := e.spec i
  let names := (e.plain.sig i).params
  q.Valid ∧ TupleShape.clear (ctx S i) ∧
  (info.context.methods.lookup (s.key x)).isNone ∧ (info.context.replacements.lookup (s.key x)).isNone ∧
  ((info.specs.lookup (s.key x) = some (names, q) ∧
    (s.pending.lookup x).map (fun z => (z.params, z.scheme)) = some (names, q.lower) ∧
    s.visible.values.lookup x = some (s.key x)) ∨
   (info.specs.lookup (s.key x) = none ∧ s.pending.lookup x = none ∧ s.available x ∧
    s.exports.values.lookup x = none ∧ s.visible.values.lookup x ≠ some (s.key x) ∧
    s.visible.constructorAt [x] = none ∧ names = ps ∧ (pub i).needs = live))

instance (e : Layout ps S pub) (i : Fin xs.length) : Decidable (Header s info ps xs S live pub e i) := by
  unfold Header; infer_instance

abbrev inside := (places live).rename (inner (ctx S) (domains live))

structure Origin (e : Layout ps S pub := Layout.uniform ps S pub) extends Rows w s info ps xs S where
  inferred : union uses = live
  cover : ∀ i, live ⊆ (pub i).needs
  header : ∀ i, Header s info ps xs S live pub e i
  code : ∀ i, Term w.frag (under (ctx S) (domains live)) (ctx S i)
  inserts : ∀ i, Classes.Translates w.data entries (outer (ctx S) (domains live))
    (inside ps xs S live) ((row i).tree.emit noForms) (code i)

variable {w s info ps xs S}

def Rows.original (o : Rows w s info ps xs S) (i) : Term (Classes.source w.frag) (ctx S) (ctx S i) :=
  (o.row i).tree.emit noForms

def Rows.check? (o : Rows w s info ps xs S) (live : Needs ps.length)
    (pub : Fin xs.length → Prefix ps.length) (fuel := 128) (e : Layout ps S pub := Layout.uniform ps S pub) :
    Option {a : Origin w s info ps xs S live pub e // a.toRows = o} := do
  if h : union o.uses = live ∧ (∀ i, live ⊆ (pub i).needs) ∧ (∀ i, Header s info ps xs S live pub e i) then
    let B : Classes.Backend w.frag := ⟨w.data, o.entries, fuel⟩
    let some us := Classes.collect (fun i =>
      (B.translate (outer (ctx S) (domains live)) (inside ps xs S live) (o.original i)).attach) | none
    return ⟨⟨o, h.1, h.2.1, h.2.2, fun i => (us i).val, fun i => B.translate_sound (us i).property⟩, rfl⟩
  else none

/-- Recover each scheme from its reservation, preserving dictionary
order. Names propose the parameter injection, including unused slots. -/
def Rows.infer? (o : Rows w s info ps xs S) (fuel := 128) :
    Option (Σ p, Σ e : Layout ps S p, {a : Origin w s info ps xs S (union o.uses) p e // a.toRows = o}) := do
  let needs := union o.uses
  let pick := fun i : Fin xs.length => show Option (Σ t : Elaboration.Signature, Prefix t.params.length) from do
    match info.specs.lookup (s.key (xs.get i)) with
    | none =>
      let r :: rs := needs | none
      return ⟨⟨ps, ctx S i⟩, ⟨r, rs⟩⟩
    | some (names, q) =>
      if h : q.plain.arity = names.length then
        let r :: rs := (h ▸ q.needs : Needs names.length) | none
        return ⟨⟨names, h ▸ q.plain.body⟩, ⟨r, rs⟩⟩
      else none
  let some q := Classes.collect pick | none
  let sig := fun i => (q i).1
  let some index := Classes.collect (fun i => Classes.collect fun j => ps.finIdxOf? ((sig i).params.get j)) | none
  if h : (∀ i, Function.Injective (index i)) ∧
      (∀ i j, (sig i).params.get j = ps.get (index i j)) ∧
      (∀ i, (sig i).result.subst (fun j => .param (index i j)) = ctx S i) then
    let plain : Exports ps S := ⟨sig, index, h.1, h.2.1, h.2.2⟩
    let written := fun i => (q i).2
    let lift := fun i (r : Classes.Requirement (sig i).params.length) =>
      (⟨r.cls, index i r.param⟩ : Classes.Requirement ps.length)
    let order := fun i => Prefix.mk (lift i (written i).first) ((written i).rest.map (lift i))
    if ty : ∀ i, ((written i).scheme (sig i).result).lower.body.subst (fun j => .param (index i j)) =
        ctx (exports S order) i then
      let e : Layout ps S order := ⟨plain, written, fun _ => rfl, ty⟩
      return ⟨order, e, ← o.check? needs order fuel e⟩
    else none
  else none

variable {live pub}

namespace Rows
variable (o : Rows w s info ps xs S)

theorem lowers (i) :
    Elaboration.Lowers (view w info) s.visible ps xs (ctx S) (o.row i).rhs.val (ctx S i) (o.original i).erase :=
  (o.row i).tree.ordinary_lowers

def written (i) : Binding.Focus (o.row i).tree (o.binding i).body.val :=
  Binding.focus Binding.ordinary_exposes _ (o.row i).original (o.row i).tree

theorem written_typed (i) :
    let b := (o.written i).body
    Typed (registered (info.context.names w)) s.visible ps (ordinary ps) b.locals b.ctx
      (o.binding i).body.val b.type :=
  (o.written i).body.tree.typing

end Rows

namespace Origin
variable {e : Layout ps S pub} (o : Origin w s info ps xs S live pub e)

def bodies : Bodies w.frag (worker S live) := fun i => body S i live (o.code i)

/-- Equations on the original expressions. Self and mutual references
share one assignment and one tuple of residual dictionary values. -/
def Equations {T : TypeModel} (M : Model w.frag) (δ : TyEnv ps.length) (f : Table (worker S live) δ Id) : Prop :=
  ∀ i (ds : Env δ (domains live)), let ρ := localValues S live f ds
    Classes.Denotes M o.entries δ ((places live).values ds) (o.original i) ρ (ρ i)

/-- Public equations stated on values, independently of the generated wrapper. -/
def Projects {T : TypeModel} (W : Model (worker S live).fragment) (V : Model e.lowered.fragment) : Prop :=
  ∀ δ i (ds : Env δ (pub i).domains),
    Curried.uncurry δ (pub i).domains (ctx S i) (env (Family.table e.lowered.instances V δ) i) ds =
      localValues S live ((worker S live).table W δ) ((projection (pub i) (o.cover i)).pull ds) i

/-- All original equations at the caller's full source dictionary environment.
A recursive reference reads a plain local, even in another member's body. -/
def Lexical {T : TypeModel} (M : Model w.frag) (δ : TyEnv ps.length) (i : Fin xs.length)
    (ds : Env δ (pub i).domains) (ρ : Env δ (ctx S)) : Prop :=
  ∀ j, Classes.Denotes M o.entries δ (((pub i).scheme (ctx S i)).arguments ds) (o.original j) ρ (ρ j)

/-- Each public call must return its component of a simultaneous lexical
solution. No worker, projection or independence property occurs here. -/
def relation : Development.PrimitiveRelation w.frag e.lowered.fragment := fun old v =>
  letI := old.types
  ∀ δ i (ds : Env δ (pub i).domains), ∃ ρ, o.Lexical old.terms δ i ds ρ ∧
    Curried.uncurry δ (pub i).domains (ctx S i) (env (Family.table e.lowered.instances v δ) i) ds = ρ i

end Origin
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
