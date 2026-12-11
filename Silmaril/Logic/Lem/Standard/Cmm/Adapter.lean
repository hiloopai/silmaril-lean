module

public import Silmaril.Logic.Lem.Standard.Cmm.Check

/-! # Opt-in linking of the original HOL4 Cmm order printer

The printer has the wrong argument types. Record a foreign obligation,
keeping both the frame and preferred expansions unchanged.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Elaboration Directives

def token := "strict_linear_order"
def publication := Library.Lists.publication key

inductive Site (s : Scope) : Surface.DeclNode → Prop where
  | mk {x loc} : s.path = ["Cmm"] → x.val = "strict_total_order_over" →
      s.visible.Resolves [x.val] key → Linker.locked .hol s.visible ⟨x, []⟩ key = false →
      Library.Lists.free s publication →
      Site s (.directive (.termRep .hol .function ⟨x, []⟩ [] (.replacement ⟨loc, .backend token⟩)))

def site? (s : Scope) : (d : Surface.DeclNode) → Option (PLift (Site s d))
  | .directive (.termRep .hol .function ⟨x, []⟩ [] (.replacement ⟨loc, .backend rhs⟩)) => do
    let k ← (s.visible.resolve x.span [x.val]).toOption
    if h : s.path = ["Cmm"] ∧ x.val = "strict_total_order_over" ∧ k.val = key ∧ rhs = token ∧
        Linker.locked .hol s.visible ⟨x, []⟩ key = false ∧ Library.Lists.free s publication then
      return ⟨by
        obtain ⟨owner, name, hk, tok, unlocked, free⟩ := h
        rw [tok]; exact .mk owner name (hk ▸ k.property) unlocked free⟩
    else none
  | _ => none

def candidate (s : Scope) : Surface.DeclNode → Bool
  | .directive (.termRep .hol .function id ..) =>
      s.path ++ components id == key ||
        (s.visible.resolve id.root.span (components id)).toOption.any (·.val == key)
  | _ => false

def rules : Rules where
  target := .hol
  declaration w s d pub v :=
    Site s d.val ∧ pub = publication ∧ v = w ∧ ∃ u : World, u.frame = w ∧ Nonempty (Certified u)

variable (p : Prepared .hol) {r : Rules} (std : Component p.rules r p.types)

def hooks (inc : rules.Included r) : Hooks (some r) p.types where
  plan _ s d := if candidate s d.val then some <|
    if (site? s d.val).isSome then .ok publication else reject d.span "invalid Cmm HOL4 order printer"
    else none
  install w hr hd s d pub _ := if candidate s d.val then some <| do
    let some site := site? s d.val | reject d.span "invalid Cmm HOL4 order printer"
    let some i := Directives.Cmm.inputs? p std w hr hd | reject d.span "Cmm order requires full quantification"
    match certify i with
    | .error msg => reject d.span msg
    | .ok c =>
      if e : pub = publication then
        return ⟨w, .id w, _, hr, inc.2.2.1 _ _ _ _ _ ⟨site.down, e, rfl, w, rfl, ⟨c⟩⟩⟩
      else reject d.span "conflicting Cmm order publication"
    else none

def extend (base : Adapter r p.types) : Adapter (rules.union r std.rules.1) p.types :=
  fun _ inc =>
    let left := (Component.left (a := rules) std.rules.1).trans inc
    let right := (Component.right (a := rules) std.rules.1).trans inc
    (hooks p (std.trans right) left.rules).orElse (base _ right)

def policy := rules.union (Directives.Cmm.rules.union p.rules rfl) rfl

def standardPart : Component p.rules (policy p) p.types :=
  (Component.right (a := Directives.Cmm.rules) (b := p.rules) rfl).trans (Component.right (a := rules) (b := Directives.Cmm.rules.union p.rules rfl) rfl)

def adapter : Adapter (policy p) p.types :=
  extend p (Component.right (a := Directives.Cmm.rules) (b := p.rules) rfl) (Directives.Cmm.adapter p)

end Silmaril.Logic.Lem.Standard.Cmm
