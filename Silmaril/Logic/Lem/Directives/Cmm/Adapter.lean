module

public import Silmaril.Logic.Lem.Directives.Cmm.Defs
public import Silmaril.Logic.Lem.Standard.Defs

/-! # An opt-in interpretation of Cmm's two HOL4 set printers

Standard's own primitive inclusions supply the entire Core vocabulary.
The added component has no anonymous primitives and no expression rules.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Cmm
open Core Elaboration

structure Inputs (w : Frame) where
  lib : @Sugar.Library w.types _ w.runtime
  sets : @Sugar.Sets.Codec w.types _ w.runtime
  full : @Sugar.Full w.types _ w.runtime

def Inputs.term {w} (i : Inputs w) (o : Op) : Body w.frag o.scheme :=
  body i.lib i.sets i.full o

variable (p : Standard.Prepared .hol) {r : Rules} (std : Component p.rules r p.types)

def basicPart : Component p.basicRules p.rules p.types :=
  let h : (p.printerRules.union p.wordRules p.selected.symm).target =
    (Library.Collections.rules p.collections .hol).target := rfl
  let lib := (Component.right (a := Standard.siteRules .hol) (b := p.libraryRules) rfl).trans p.cataloguePart
  let printers := (Component.left p.selected.symm).trans ((Component.left h).trans lib)
  let part : Component p.basicRules p.printerRules p.types :=
    (Component.left (a := p.basicRules) (b := Standard.structuralRules .hol (some p.groups)) rfl).trans
      (by unfold Standard.Prepared.printerRules; apply Component.right)
  part.trans printers

def inputs? (w : World) (hr : w.rules = some r) (hd : w.types = p.types) : Option (Inputs w.frame) := do
  let q ← Standard.predicateMap p.predicates?
  let full := Standard.fullThrough (((basicPart p).trans std).includes hr hd) q
  let part : Component (Sugar.Adapter.standardRules .hol p.sets p.sugar) p.syntaxRules p.types :=
    by unfold Standard.Prepared.syntaxRules; apply Component.right
  let sugar := part.trans ((p.syntaxPart p.expressionPart).trans std)
  let seed := includeThrough (sugar.includes hr hd) (Basis.onSelf (Sugar.Adapter.seedModel p.sets))
  let kit := Sugar.Adapter.worldKit (views := p.sugar.views) w hr hd p.sets seed (some full)
  return ⟨⟨kit.data, kit.lists⟩, kit.sets, ← kit.full?⟩

def Op.signature (o : Op) : Signature := ⟨["a"], o.type⟩

def Op.publication (o : Op) : Publication :=
  { Library.Lists.publication o.key with values := [o.name] }

/-- A fresh local promise, an unqualified primary, no formals and the
entire unqualified backend token. The publication retains foreign metadata. -/
inductive Site (s : Scope) (o : Op) : Surface.DeclNode → Prop where
  | mk {x loc} : s.path = ["Cmm"] → x.val = o.name →
      s.visible.Resolves [x.val] o.key →
      (s.pending.lookup x.val).map Signature.scheme = some o.scheme →
      Linker.locked .hol s.visible ⟨x, []⟩ o.key = false → Library.Lists.free s o.publication →
      Site s o (.directive (.termRep .hol .function ⟨x, []⟩ [] (.replacement ⟨loc, .backend o.name⟩)))

def site? (s : Scope) (o : Op) : (d : Surface.DeclNode) → Option (PLift (Site s o d))
  | .directive (.termRep .hol .function ⟨x, []⟩ [] (.replacement ⟨loc, .backend token⟩)) => do
    let _ := Library.Adapter.sameScheme
    let k ← (s.visible.resolve x.span [x.val]).toOption
    if h : s.path = ["Cmm"] ∧ x.val = o.name ∧ k.val = o.key ∧ token = o.name ∧
        (s.pending.lookup x.val).map Signature.scheme = some o.scheme ∧
        Linker.locked .hol s.visible ⟨x, []⟩ o.key = false ∧ Library.Lists.free s o.publication then
      return ⟨by
        obtain ⟨owner, name, key, tok, sig, unlocked, free⟩ := h
        rw [tok]; exact .mk owner name (key ▸ k.property) sig unlocked free⟩
    else none
  | _ => none

/-- Commit to validating both local keys. A bad form cannot fall through
to a less restrictive rule for foreign strings. -/
def candidate (s : Scope) : Surface.DeclNode → Option Op
  | .directive (.termRep .hol .function ⟨x, []⟩ ..) =>
    [Op.countable, Op.minimal].find? (fun o => s.key x.val == o.key)
  | _ => none

def rules : Rules where
  target := .hol
  declaration w s d pub v := ∃ (o : Op) (i : Inputs w), Site s o d.val ∧
    pub = o.publication ∧ w.lookup o.key = none ∧ w.familyAt o.key = none ∧
      Linker.Denotes w v o.key o.signature (i.term o)

def hooks (inc : rules.Included r) : Hooks (some r) p.types where
  plan _ s d := (candidate s d.val).map fun o =>
    if (site? s o d.val).isSome then .ok o.publication
    else reject d.span ("invalid Cmm HOL4 representation of " ++ o.name)
  install w hr hd s d pub _ := (candidate s d.val).map fun o => do
    let some site := site? s o d.val | reject d.span "invalid Cmm HOL4 site"
    let some i := inputs? p std w hr hd | reject d.span "Cmm HOL4 set operations require full quantification"
    if ok : pub = o.publication ∧ w.lookup o.key = none ∧ w.familyAt o.key = none then
      let e := Extension.add w o.key o.scheme (i.term o) ok.2.1
      let den := Linker.fresh_denotes (w := w) o.key o.signature (i.term o)
      return ⟨_, e, _, hr, inc.2.2.1 _ _ _ _ _ ⟨o, i, site.down, ok.1, ok.2.1, ok.2.2, den⟩⟩
    else reject d.span "conflicting Cmm HOL4 publication"

/-- Add the rules to any policy containing Standard, including profiles
with collection and guarded recursion supplements. -/
def extend (base : Adapter r p.types) : Adapter (rules.union r std.rules.1) p.types :=
  fun _ inc =>
    let right := (Component.right (a := rules) std.rules.1).trans inc
    let left := (Component.left (a := rules) std.rules.1).trans inc
    (hooks p (std.trans right) left.rules).orElse (base _ right)

def adapter : Adapter (rules.union p.rules rfl) p.types :=
  extend p (.refl p.rules) p.adapter

end Silmaril.Logic.Lem.Directives.Cmm
