module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Terms
public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Reach
public import Silmaril.Logic.Lem.CrossTarget.Compound.Thms
public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Core.Thms

/-! # Check saved dependencies and the retained recursive kernel without running the source -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
open Core Elaboration Library.Collections Pattern.Partial.Linked CrossTarget.Compound

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
  {fs : List Surface.File} (b : DevelopmentWith r p.types fs)

abbrev model := b.world.runtimeAt b.files.extension.types_eq

def kit? : Option (@Kit p.types _ (model p b)) := do
  let _ := p.types
  let q ← Standard.predicateMap p.predicates?
  let hr := b.files.extension.rules_eq
  let hd := b.files.extension.types_eq
  let full := Standard.fullThrough (((Image.basicPart p).trans inc).includes (w := b.world) hr hd) q
  let sugar : Component (Sugar.Adapter.standardRules t p.sets p.sugar) p.syntaxRules p.types :=
    by unfold Standard.Prepared.syntaxRules; apply Component.right
  let part := sugar.trans (p.syntaxPart (p.expressionPart.trans inc))
  let seed := includeThrough (part.includes (w := b.world) hr hd) (Basis.onSelf (Sugar.Adapter.seedModel p.sets))
  return ⟨⟨b.world.dataIncludes hr hd, b.world.listsIncludes hr hd⟩,
    ⟨p.sets, includeThrough seed ⟨Hom.right, rfl⟩⟩, full⟩

def keep : List Key :=
  [Op.member.slot.key, Op.size.slot.key, Op.union.slot.key, Op.subset.slot.key,
   utils "domain", utils "range", utils "immediate_predecessors", ["Relation","inRel"]]

theorem expand_at {w : World} {D : TypeModel} (hd : w.types = D) {s : Scheme} (u : Body w.frag s)
    (passes : Nat) : (expand w u passes keep).value (w.runtimeAt hd) = u.value (w.runtimeAt hd) := by
  cases hd
  exact expand_value u passes keep

/-- Dependencies may be expanded only by checked equations for their actual symbols. -/
structure Named (key : Key) (q : Classes.Qualified) (code : Body b.world.frag q.lower) where
  ref : Shallow.Value b key q.lower
  canonical : ref.key = key
  recorded : recorded? p inc b key = some q
  saved : (b.world.bodyAt ref.key).isSome
  passes : Nat
  checked : Directives.Linker.beta (expand b.world (ref.saved saved) passes keep) =
    Directives.Linker.beta (expand b.world code passes keep)

theorem Named.value {p inc b key q code} (u : @Named t p r inc fs b key q code) (δ : TyEnv q.lower.arity) :
    u.ref.apply δ = @Term.value _ p.types _ _ (model p b) code δ := by
  let _ := p.types
  have eq := congrArg (fun e : Body b.world.frag q.lower => e.value (b.world.runtimeAt b.files.extension.types_eq)) u.checked
  erw [Directives.Linker.beta_value, Directives.Linker.beta_value, expand_at, expand_at] at eq
  exact (u.ref.saved_eq u.saved δ).symm.trans (congrFun eq δ)

def named? (key : Key) (q : Classes.Qualified) (code : Body b.world.frag q.lower) (passes : Nat := 2) :
    Option (Named p inc b key q code) := do
  let _ := sameProfile
  let v ← Shallow.value? b key q.lower
  if h : v.key = key ∧ recorded? p inc b key = some q ∧ (b.world.bodyAt v.key).isSome then
    let u := v.saved h.2.2
    let normalize := fun a : Body b.world.frag q.lower => Directives.Linker.beta (expand b.world a passes keep)
    let ⟨eq⟩ ← Recursion.NatMatch.sameTerm b.world (normalize u) (normalize code)
    return ⟨v, h.1, h.2.1, h.2.2, passes, eq⟩
  none

structure Dependencies where
  kit : @Kit p.types _ (model p b)
  sub : Installed p b .subset
  subset : Named p inc b ["Set","subset"] Op.subset.profile (subsetAlias sub.ref.symbol)
  un : Installed p b .union
  size : Installed p b .size
  member : Installed p b .member
  dom : Named p inc b (utils "domain") (projectQ 0) (domain kit)
  ran : Named p inc b (utils "range") (projectQ 1) (range kit)
  dict : Term b.world.frag edgeCtx .bool
  inRel : Named p inc b ["Relation","inRel"] edgeQ (edge kit member.ref.symbol dict)
  pred : Named p inc b (utils "immediate_predecessors") predQ (immediate kit dom.ref.symbol inRel.ref.symbol)
  recorded : recorded? p inc b (utils "fix") = some fixQ
  fix : Recursion.Iteration.Installed b.world (utils "fix") .bool xsTy
  stop : fix.kernel.stop = (kernel subset.ref.symbol un.ref.symbol).stop
  next : fix.kernel.next = (kernel subset.ref.symbol un.ref.symbol).next

variable {p inc b}

def Dependencies.calls (v : Dependencies p inc b) : Calls b.world.frag :=
  ⟨v.dom.ref.symbol, v.ran.ref.symbol, v.size.ref.symbol, v.un.ref.symbol, v.member.ref.symbol, v.pred.ref.symbol,
    v.fix.sym⟩

abbrev edges {D : TypeModel} (h : Carriers D) (δ : TyEnv 1) (s : @Val _ D δ (rel elt)) :=
  h.elts δ (elt.prod elt) s

/-- The installed size, with its configured behavior on infinite sets. -/
noncomputable def Dependencies.budget (v : Dependencies p inc b) (δ : TyEnv 1) (d : Bool)
    (s : @Val _ p.types δ (rel elt)) : Nat :=
  v.size.ref.apply δ d (p.carriers.encode δ elt (endpoints (edges p.carriers δ s)))

variable (p inc b)

structure Verified where
  deps : Dependencies p inc b
  code : Named p inc b (utils "down_closure") downQ (body deps.kit deps.calls)

def verify? : Option (Verified p inc b) := do
  let _ := sameProfile
  let k ← kit? p inc b
  let sub ← installed? p b .subset
  let subset ← named? p inc b ["Set","subset"] Op.subset.profile (subsetAlias sub.ref.symbol) 0
  let un ← installed? p b .union
  let size ← installed? p b .size
  let mem ← installed? p b .member
  let dom ← named? p inc b (utils "domain") _ (domain k) 4
  let ran ← named? p inc b (utils "range") _ (range k) 4
  let dict := Term.bool (F := b.world.frag) (Γ := edgeCtx) true
  let rel ← named? p inc b ["Relation","inRel"] _ (edge k mem.ref.symbol dict) 2
  let pred ← named? p inc b (utils "immediate_predecessors") _ (immediate k dom.ref.symbol rel.ref.symbol)
  if h : recorded? p inc b (utils "fix") = some fixQ then
    let fix ← Recursion.Iteration.retained? (utils "fix") .bool xsTy b.files.extension
    let expected := kernel subset.ref.symbol un.ref.symbol
    let ⟨stop⟩ ← Recursion.NatMatch.sameTerm b.world fix.kernel.stop expected.stop
    let ⟨next⟩ ← Recursion.NatMatch.sameTerm b.world fix.kernel.next expected.next
    let d : Dependencies p inc b := ⟨k, sub, subset, un, size, mem, dom, ran, dict, rel, pred, h, fix, stop, next⟩
    return ⟨d, ← named? p inc b (utils "down_closure") _ (body k d.calls)⟩
  else none

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
