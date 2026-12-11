module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Model.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Hints
public import Silmaril.Logic.Lem.Indreln.Source.Chain.Thms

/-! # An opt-in elaboration policy for mapped inductive groups -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped

open Core
open Elaboration (Frame Scope World Key Rules Publication Component Check Hooks reject)

variable {t : Surface.Target} {w : World} {s : Scope}
  {rs : List Surface.Relation} {rules : List Surface.Rule}

abbrev Scoped (w : World) (s : Scope) := Group (Adapter.environment s) w s

def Represents (g : Scoped w s rs rules) (Q : Adapter.Full w.types) (C : g.Codecs) (v : Frame) : Prop :=
  ∃ (ht : v.types = w.types) (f : Hom (w.frag.sum g.fragment) v.frag),
    @Model.reduct w.types _ _ f (v.runtimeAt ht) = @Model.sum w.types _ _ w.runtime (g.model Q C) ∧
    ∀ c, v.lookup (s.key (g.spelling c)) = some (c.map (Hom.right.comp f))

def Realized (level : String → Nat) (v : Frame) (path : Key)
    (rs : List Surface.Relation) (rules : List Surface.Rule) : Prop :=
  ∃ (w : World) (s : Scope) (g : Scoped w s rs rules) (Q : Adapter.Full w.types) (C : g.Codecs),
    s.path = path ∧ g.Advertised ∧ g.Ordered (level ∘ memberNames rs) ∧ Represents g Q C v

def policy (t : Surface.Target) (level : String → Nat) : Rules where
  target := t
  declaration before s d pub v :=
    ∃ (ts : Surface.Targets) (rs : List Surface.Relation) (cs : List Surface.Rule)
      (w : World) (g : Scoped w s rs cs) (Q : Adapter.Full w.types) (C : g.Codecs),
      d.val = .relations ts rs cs ∧ Elaboration.selected t ts ∧ before = w.frame ∧
      pub = Adapter.publication s rs cs ∧ g.Advertised ∧
      g.Ordered (level ∘ memberNames rs) ∧ Represents g Q C v

/-- A one-sided test for member references inside an application operand.
It need only recognize enough syntax to exclude the direct rule grammar. -/
def mentions (xs : List String) : Surface.ExprNode → Bool
  | .ident p => xs.contains p.root.val
  | .app ⟨_, f⟩ ⟨_, x⟩ => mentions xs f || mentions xs x
  | .lambda _ ⟨_, x⟩ | .paren ⟨_, x⟩ | .block ⟨_, x⟩ => mentions xs x
  | _ => false

def nested (xs : List String) : Surface.ExprNode → Bool
  | .app _ x => mentions xs x.val
  | .paren ⟨_, x⟩ | .block ⟨_, x⟩ => nested xs x
  | .binop ⟨_, x⟩ _ ⟨_, y⟩ => nested xs x || nested xs y
  | _ => false

def hasNested (rs : List Surface.Relation) (rules : List Surface.Rule) : Bool :=
  rules.any fun r => nested (List.ofFn (memberNames rs)) r.premise.val

/-- Retain the source grouping of tuple arguments when replaying the
original operands. Shared by closed and separately installed groups. -/
def hintReader (w : World) (s : Scope) (hook : Elaboration.GroupExpressionHook w)
    (hints : Surface.Rule → Option Surface.Ty) (r : Surface.Rule) : Reader w s.visible :=
  let key := (hints r).bind (fun ty => (Elaboration.Shape.typeKeys s.visible [] 256 ty).map Subtype.val)
  let keys := (localNames r).zip (key.toList.flatMap (fun k => domains k))
  fun ps ls Γ e hint =>
    let δ : Elaboration.Shape.Locals Γ := fun i => (keys.lookup (ls.get i)).bind fun a =>
      Elaboration.Shape.keyAt (Γ i) (a.subst Fin.elim0)
    Elaboration.synthGroup w (mapHint hook) s.visible ps 512 ls Γ δ e hint none

def hintTypes (s : Scope) (hints : Surface.Rule → Option Surface.Ty) (r : Surface.Rule) :
    Check (List (Ty 0)) := do
  let some a := hints r | reject r.name.span "missing rule binder types"
  return domains (← (Adapter.environment s).types.lower [] 256 a).val

def withHints (w : World) (s : Scope) (hook : Elaboration.GroupExpressionHook w)
    (hints : Surface.Rule → Option Surface.Ty) (span : Surface.Span)
    (rs : List Surface.Relation) (rules : List Surface.Rule) : Check (Scoped w s rs rules) :=
  check (Adapter.environment s) w s (hintReader w s hook hints) span rs rules (hintTypes s hints)

structure Supply (D : TypeModel) where
  predicates : Adapter.Full D
  layouts : Adapter.Layouts
  fields : List TypeCtor
  realizes : layouts.Realizes fields D
  results : Adapter.Results D

variable {r : Rules} {level : String → Nat}

def install (hp : (policy t level).Included r) (hr : w.rules = some r)
    (s : Scope) (d : Surface.Decl) (pub : Publication) (hook : Elaboration.GroupExpressionHook w)
    (supply : Supply w.types) (hints : Surface.Rule → Option Surface.Ty) :
    Check (Elaboration.Installation w s d pub) :=
  match eq : d.val with
  | .relations ts ms cs =>
    (withHints w s hook hints d.span ms cs).bind fun g =>
    let Q := supply.predicates
    match g.codecs? supply.layouts supply.realizes supply.results with
    | none => reject d.span "mapped witness layout differs from the checked clauses"
    | some C =>
      if h : Elaboration.selected t ts ∧ pub = Adapter.publication s ms cs ∧ g.Advertised ∧
          g.Ordered (level ∘ memberNames ms) ∧ w.compatibleNames (fun k => g.table.lookup k) then
        let p := g.package Q C h.2.2.1
        have rep : Represents g Q C (w.install p).frame :=
          ⟨rfl, Hom.id _, rfl, g.installed Q C h.2.2.1⟩
        .ok ⟨w.install p, .install w p (by simp [hr]), r, hr, hp.2.2.1 _ _ _ _ _
          ⟨ts, ms, cs, w, g, Q, C, eq, h.1, rfl, h.2.1, h.2.2.1, h.2.2.2.1, rep⟩⟩
      else reject d.span "inactive, conflicting or forward mapped relation"
  | _ => reject d.span "expected inductive declaration"

/-- Only explicitly selected sites use the mapped policy. The supplied
adapter handles every other site, including search-mode requests. -/
def extend {D} (level : String → Nat) (supply : Supply D)
    (choose : Scope → Surface.Decl → Bool) (hints : Surface.Rule → Option Surface.Ty)
    (base : Elaboration.Adapter r D) : Elaboration.Adapter ((policy r.target level).union r rfl) D :=
  fun _ inc =>
    let hp := ((Component.left (a := policy r.target level) (b := r) rfl).trans inc).rules
    let old := base _ ((Component.right (a := policy r.target level) (b := r) rfl).trans inc)
    let new : Hooks _ D := {
      install := fun w hr hd s d pub _ =>
        match d.val with
        | .relations _ ms _ =>
          if choose s d && ms.all (·.functions.isEmpty) then
            some (install hp hr s d pub (old.runGroup w hr hd) (hd.symm ▸ supply) hints)
          else none
        | _ => none }
    new.orElse old

end Silmaril.Logic.Lem.Indreln.Source.Mapped
