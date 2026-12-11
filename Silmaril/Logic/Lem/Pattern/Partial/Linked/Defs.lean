module

public import Silmaril.Logic.Lem.Pattern.Partial.OptionMap.Defs
public import Silmaril.Logic.Lem.Pattern.Partial.Image
public import Silmaril.Logic.Lem.Shallow.Targets
public import Silmaril.Logic.Lem.Sugar.Sets.Thms

/-! # Check pattern equations against named bodies in the final world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Linked
open Core Elaboration

section

variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
  (b : Build t reg w fs) (key : Key) {s : Scheme} (code : Body b.world.frag s)

/-- Check the public spelling, canonical key, scheme and saved lowering. -/
structure Checked where
  ref : Shallow.Value b key s
  canonical : ref.key = key
  saved : (b.world.bodyAt ref.key).isSome
  agrees : ∀ (D : TypeModel) (M : @Model D b.world.frag), (ref.saved saved).value M = code.value M

def check? : Option (Checked b key code) := do
  let v ← Shallow.value? b key s
  if h : v.key = key ∧ (b.world.bodyAt v.key).isSome then
    let ⟨eq⟩ ← Directives.Linker.compareBodiesWith b.world.symbolEq (v.saved h.2) code
    return ⟨v, h.1, h.2, eq⟩
  none

end

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F} {n : Nat}

/-- Specialize exactly the unary branch installed by the nominal adapter. -/
abbrev Unary (M : Model F) (a b : Ty n) := Σ make : Closed F (.arr a b), View M (.ctor make)

def unary? (a : Ty n) {b : Ty n} : Constructor M b → Option (Unary (O := O) M a b)
  | .applied 0 c make v => if h : c = a then some (h ▸ (⟨make, v⟩ : Unary (O := O) M c b)) else none
  | _ => none

def constant? {b : Ty n} : Constructor M b → Option (Constant M b)
  | .constant c => some c
  | _ => none

variable {t : Surface.Target} {p : Standard.Prepared t} {w : World}

def branch? (v : Standard.Views p w.frame) (key : Key) (b : Ty n) :
    Option (@Constructor w.types v.observations _ _ w.runtime b) :=
  letI := w.types
  letI := v.observations
  do
  let ⟨g, id⟩ ← p.groups.lookupCtor v.data.types key
  let ops := includeThrough v.data.includes g.law.inclusion
  (Datatype.Adapter.Coverage.headFor v.table ops id).instantiate b

/-- Recover the same allocated branches and primitive inclusions after all imports. -/
def views (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
    {fs : List Surface.File} (b : DevelopmentWith r p.types fs) :=
  p.patternImports inc b.world b.files.extension.rules_eq b.files.extension.types_eq

namespace Image
abbrev A : Ty 2 := .param 1
abbrev B : Ty 2 := .param 0
abbrev Opt := Library.Structural.Maybe.Source.nominal 1
abbrev l : Locals 2 := [("xs", Sugar.Sets.ty A), ("f", .arr A Opt)]
abbrev scope : Locals 2 := ("x", A) :: l

structure Inputs (M : Model F) where
  resolver : Resolver M 2
  lists : Includes M Lists.model
  just : Unary (O := O) M B Opt
  nothing : Constant M Opt
  codec : Sugar.Sets.Codec M
  full : Sugar.Full M

variable (i : Inputs (O := O) M)

def arg : Term F scope.ctx Opt := .app (a := A) (.var 2) (.var 0)

def projection : Clause M scope Opt B :=
  ⟨.via i.just.2 (.bind "y"), by simp [Pat.Linear, Pat.scope], (.var 0 : Term F (scope.ctx.push B) B)⟩

def rows : List (Clause M scope Opt .bool) :=
  [⟨.via i.just.2 .wild, by simp [Pat.Linear, Pat.scope], .bool true⟩,
   ⟨i.nothing.pat, by simp [Pat.Linear, Constant.pat, Pat.scope], .bool false⟩]

def keep := atInput i.resolver i.lists arg (rows i)
def project := atInput i.resolver i.lists arg [projection i]

def expr : Sugar.Expr M l (Sugar.setTy B) :=
  .image (.set (.full i.full) (.app i.codec.read (.var 0))) (.bind "x")
    (.guard (keep i) (.set (.full i.full) [project i]) (.set (.full i.full) []))

def body : Body F OptionMap.signature :=
  .lam (.lam (.app i.codec.write ((expr i).lower ⟨i.resolver.data, i.lists⟩)))

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
  {fs : List Surface.File} (b : DevelopmentWith r p.types fs)

def basicPart : Component p.basicRules p.rules p.types :=
  let lib := (Component.right (a := Standard.siteRules t) (b := p.libraryRules) rfl).trans p.cataloguePart
  let keys := (Component.left (a := p.printerRules.union p.wordRules p.selected.symm)
    (b := Library.Collections.rules p.collections t) rfl).trans lib
  let printers := (Component.left p.selected.symm).trans keys
  let part : Component p.basicRules p.printerRules p.types :=
    (Component.left (a := p.basicRules) (b := Standard.structuralRules t (some p.groups)) rfl).trans
      (by unfold Standard.Prepared.printerRules; apply Component.right)
  part.trans printers

def inputs? : Option (@Inputs b.world.types (views p inc b).2.observations _ b.world.runtime) :=
  let v := views p inc b
  letI := b.world.types
  letI := v.2.observations
  do
  let just ← branch? v.2 ["Maybe", "Just"] Opt >>= unary? B
  let nothing ← branch? v.2 ["Maybe", "Nothing"] Opt >>= constant?
  let q ← Standard.predicateMap p.predicates?
  let hr := b.files.extension.rules_eq
  let hd := b.files.extension.types_eq
  let full := Standard.fullThrough (((basicPart p).trans inc).includes (w := b.world) hr hd) q
  let part : Component (Sugar.Adapter.standardRules t p.sets p.sugar) p.syntaxRules p.types :=
    by unfold Standard.Prepared.syntaxRules; apply Component.right
  let sugar := part.trans (p.syntaxPart (p.expressionPart.trans inc))
  let seed := includeThrough (sugar.includes (w := b.world) hr hd) (Basis.onSelf (Sugar.Adapter.seedModel p.sets))
  let kit := Sugar.Adapter.worldKit (views := p.sugar.views) b.world hr hd p.sets seed (some full)
  return ⟨v.1.resolver (.mk [] [] []) ["b", "a"] v.2.observations, kit.lists, just, nothing, kit.sets, ← kit.full?⟩

def key : Key := ["MachineDefUtils", "set_option_map"]

/-- Evidence is tied to the prepared branches, even under additional policies. -/
def verify? : Option (Σ i : {i // inputs? p inc b = some i}, Checked b key (body i.val)) := do
  let i ← (inputs? p inc b).attach
  return ⟨i, ← check? b key (body i.val)⟩

end Image
end Silmaril.Logic.Lem.Pattern.Partial.Linked
