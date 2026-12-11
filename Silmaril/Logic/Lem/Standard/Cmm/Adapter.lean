module

public import Silmaril.Logic.Lem.Standard.Cmm.Prefixes
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Adapter

/-! # Opt-in linking of the original HOL4 Cmm relational printers

The order printer has the wrong argument types. Record a foreign obligation,
keeping both the frame and preferred expansions unchanged.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Elaboration Directives

inductive Printer where
  | order | prefixes
  deriving DecidableEq

def Printer.name : Printer → String
  | .order => "strict_total_order_over"
  | .prefixes => "finite_prefixes"

def Printer.key (o : Printer) : Key := ["Cmm", o.name]

def Printer.token : Printer → String
  | .order => "strict_linear_order"
  | .prefixes => "finite_prefixes"

def Printer.publication (o : Printer) := Library.Lists.publication o.key

def Printer.Evidence (w : World) : Printer → Type
  | .order => Certified w
  | .prefixes => Prefixes w

def Printer.check {w : World} (i : Directives.Cmm.Inputs w.frame) :
    (o : Printer) → Except String (o.Evidence w)
  | .order => certify i
  | .prefixes => match prefixes? i with
    | some c => .ok c
    | none => .error "unexpected Cmm.finite_prefixes body"

inductive Site (s : Scope) (o : Printer) : Surface.DeclNode → Prop where
  | mk {x loc} : s.path = ["Cmm"] → x.val = o.name →
      s.visible.Resolves [x.val] o.key → Linker.locked .hol s.visible ⟨x, []⟩ o.key = false →
      Library.Lists.free s o.publication →
      Site s o (.directive (.termRep .hol .function ⟨x, []⟩ [] (.replacement ⟨loc, .backend o.token⟩)))

def site? (s : Scope) (o : Printer) : (d : Surface.DeclNode) → Option (PLift (Site s o d))
  | .directive (.termRep .hol .function ⟨x, []⟩ [] (.replacement ⟨loc, .backend rhs⟩)) => do
    let k ← (s.visible.resolve x.span [x.val]).toOption
    if h : s.path = ["Cmm"] ∧ x.val = o.name ∧ k.val = o.key ∧ rhs = o.token ∧
        Linker.locked .hol s.visible ⟨x, []⟩ o.key = false ∧ Library.Lists.free s o.publication then
      return ⟨by
        obtain ⟨owner, name, hk, tok, unlocked, free⟩ := h
        rw [tok]; exact .mk owner name (hk ▸ k.property) unlocked free⟩
    else none
  | _ => none

def candidate (s : Scope) : Surface.DeclNode → Option Printer
  | .directive (.termRep .hol .function id ..) =>
      let resolved := (s.visible.resolve id.root.span (components id)).toOption
      [Printer.order, .prefixes].find? fun o =>
        s.path ++ components id == o.key || resolved.any (·.val == o.key)
  | _ => none

def rules : Rules where
  target := .hol
  -- These printers have installed polymorphic primitives with no
  -- hidden arguments. Only their unchanged schemes guide inference.
  claimScheme _ _ _ k s :=
    let _ := Library.Adapter.sameScheme
    if [Directives.Cmm.Op.minimal, .countable].any (fun o => k == o.key && decide (s = o.scheme)) then
      some ⟨s, fun _ => some []⟩
    else none
  declaration w s d pub v :=
    ∃ o, Site s o d.val ∧ pub = o.publication ∧ v = w ∧ ∃ u : World, u.frame = w ∧ Nonempty (o.Evidence u)

variable (p : Prepared .hol) {r : Rules} (std : Component p.rules r p.types)

def hooks (inc : rules.Included r) : Hooks (some r) p.types where
  plan _ s d := (candidate s d.val).map fun o =>
    if (site? s o d.val).isSome then .ok o.publication else reject d.span ("invalid Cmm printer for " ++ o.name)
  install w hr hd s d pub _ := (candidate s d.val).map fun o => do
    let some site := site? s o d.val | reject d.span "invalid Cmm relational printer"
    let some i := Directives.Cmm.inputs? p std w hr hd | reject d.span "Cmm relations require full quantification"
    match o.check i with
    | .error msg => reject d.span msg
    | .ok c =>
      if e : pub = o.publication then
        return ⟨w, .id w, _, hr, inc.2.2.1 _ _ _ _ _ ⟨o, site.down, e, rfl, w, rfl, ⟨c⟩⟩⟩
      else reject d.span "conflicting Cmm printer publication"

def extend (base : Adapter r p.types) : Adapter (rules.union r std.rules.1) p.types :=
  fun _ inc =>
    let left := (Component.left (a := rules) std.rules.1).trans inc
    let right := (Component.right (a := rules) std.rules.1).trans inc
    (hooks p (std.trans right) left.rules).orElse (base _ right)

open Recursion.Nominal

def printers := rules.union (Directives.Cmm.rules.union p.rules rfl) rfl

def printerPart : Component p.rules (printers p) p.types :=
  (Component.right (a := Directives.Cmm.rules) (b := p.rules) rfl).trans
    (Component.right (a := rules) (b := Directives.Cmm.rules.union p.rules rfl) rfl)

def policy := (Traversal.rules p.groups .hol).union (printers p) rfl

def standardPart : Component p.rules (policy p) p.types :=
  (printerPart p).trans (Component.right (a := Traversal.rules p.groups .hol) (b := printers p) rfl)

def traversalPart : Component (Traversal.rules p.groups .hol) (policy p) p.types :=
  Component.left (a := Traversal.rules p.groups .hol) (b := printers p) rfl

/-- Add only the nominal traversal on Isabelle. The source selects no HOL printers there. -/
def isabelle (p : Prepared .isabelle) := Traversal.adapter p

def adapter : Adapter (policy p) p.types :=
  Traversal.extend p (printerPart p)
    (extend p (Component.right (a := Directives.Cmm.rules) (b := p.rules) rfl) (Directives.Cmm.adapter p))

end Silmaril.Logic.Lem.Standard.Cmm
