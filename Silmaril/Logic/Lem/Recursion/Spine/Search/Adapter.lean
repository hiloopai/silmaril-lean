module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Defs
public import Silmaril.Logic.Lem.Pattern.Partial.Standard

/-! # Opt in to the type's point for an exhausted recursive search -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search
open Core Elaboration

variable {t : Surface.Target} {P : Pattern.Linker.Profile} {f : Elaboration.Frame}
    {s : Scope} {b : Source.Binding}

/-- Require the lexical constructor to have the displayed curried type
and the active pattern profile to supply its two-field inverse. -/
structure Origin (P : Pattern.Linker.Profile) (f : Elaboration.Frame) (s : Scope) (b : Source.Binding) where
  layout : Layout s.visible b
  a : Ty 0
  k : Ty 0
  v : Ty 0
  fresh : f.lookup (s.key (Source.name b)) = none
  available : s.available (Source.name b) ∧ s.visible.values.lookup (Source.name b) = none
  clear : TupleShape.clear (type a k v)
  lib : Pattern.Linker.Imports f
  ev : P.Evidence f
  plan : @Searcher f.frag f.types (P.observations ev) f.runtime a k v
  binds : ((s.visible.constructorAt (components layout.ctor)).bind f.lookup).map Sigma.fst =
    some ⟨0, .arr k (.arr v a)⟩
  view : letI := f.types
    letI := P.observations ev
    ((P.resolver ev lib s.visible []).head? layout.ctor).bind (·.instantiate a) =
      some (.applied 1 (.prod k v) plan.make plan.view)

variable (o : Origin P f s b)

def Origin.premise : DeclPremise f.frag :=
  ⟨s.visible, [], [o.layout.key, o.layout.query], (one o.k).push o.k, o.layout.test.val, .bool, o.plan.compare⟩

def Origin.scheme : Scheme := ⟨0, type o.a o.k o.v⟩

def publication (b : Source.Binding) : Publication := {values := [Source.name b]}

inductive Step (P : Pattern.Linker.Profile) (t : Surface.Target) (f : Elaboration.Frame) (s : Scope) :
    Surface.DeclNode → Publication → Elaboration.Frame → List (DeclPremise f.frag) → Prop where
  | search {ts b} (o : Origin P f s b) : selected t ts →
      Step P t f s (.value (.recursive ts [b])) (publication b)
        (extendFrame f (s.key (Source.name b)) o.scheme o.plan.body) [o.premise]

def rules (P : Pattern.Linker.Profile) (t : Surface.Target) : Elaboration.Rules where
  target := t
  declarationStep v s d := Step P t v s d.val

variable {r : Elaboration.Rules} (p : Standard.Prepared t) (inc : Component p.rules r p.types)
    (own : Component (rules p.patterns t) r p.types) {w : World} (hr : w.rules = some r) (hd : w.types = p.types)

def check (m : Layout s.visible b) (go : Recur w s.visible []) :
    Check {o : Origin p.patterns w.frame s b // o.premise.Lowered (w := w)} := do
  let x := Source.name b
  letI := w.frame.types
  let (lib, ev) := p.patternImports inc w hr hd
  letI := p.patterns.observations ev
  let R := p.patterns.resolver ev lib s.visible []
  match ty : ((s.visible.constructorAt (components m.ctor)).bind w.lookup).map Sigma.fst with
  | some ⟨0, .arr k (.arr v a)⟩ =>
    if ok : w.lookup (s.key x) = none ∧ s.available x ∧ s.visible.values.lookup x = none ∧
        TupleShape.clear (type a k v) then
      match view : (R.head? m.ctor).bind (·.instantiate a) with
      | some (.applied 1 (.prod l y) make resolve) =>
        if eq : l = k ∧ y = v then do
          let test ← requireType (ps := []) m.test.span .bool
            (← go [m.key, m.query] ((one l).push l) m.test (some .bool))
          let plan : Searcher w.frame.runtime a l y := ⟨R.data, w.listsIncludes hr rfl, R.primitives, make, resolve, test.term⟩
          let o : Origin p.patterns w.frame s b :=
            ⟨m, a, l, y, ok.1, ⟨ok.2.1, ok.2.2.1⟩, by rw [eq.1, eq.2]; exact ok.2.2.2,
              lib, ev, plan, by rw [eq.1, eq.2]; exact ty, view⟩
          return ⟨o, test.lowers⟩
        else reject b.body.span "different search constructor fields"
      | _ => reject b.body.span "expected a certified binary constructor view"
    else reject b.body.span "expected a fresh monomorphic search"
  | _ => reject b.body.span "expected a visible monomorphic constructor"

def hooks : Hooks (some r) p.types where
  installStep w hr hd s d pub go := match src : d.val with
    | .value (.recursive ts [b]) => do
      let some m := layout? s.visible b | none
      if ok : selected t ts ∧ pub = publication b then
        if [Source.name b, m.xs, m.query, m.key, m.value].any
            (fun x => r.reserved s.visible (.ident ⟨⟨d.span, x⟩, []⟩)) then none
        return (check p inc hr hd m (go [])).bind fun ⟨o, h⟩ => do
          let j := Extension.add w (s.key (Source.name b)) o.scheme o.plan.body o.fresh
          have law : (rules p.patterns t).declarationStep w.frame s d pub
              (extendFrame w.frame (s.key (Source.name b)) o.scheme o.plan.body) [o.premise] := by
            change Step _ _ _ _ d.val _ _ _
            rw [src, ok.2]
            exact .search o ok.1
          return Installation.step j hr [o.premise] (own.declarationStep _ _ _ _ _ _ law)
            (fun _ hc => List.mem_singleton.mp hc ▸ h)
      else none
    | _ => none

def extend (base : Adapter r p.types) : Adapter ((rules p.patterns t).union r inc.rules.1) p.types := fun _ i =>
  let left := (Component.left (a := rules p.patterns t) inc.rules.1).trans i
  let right := (Component.right (a := rules p.patterns t) inc.rules.1).trans i
  (hooks p (inc.trans right) left).orElse (base _ right)

def adapter := extend p (.refl _) p.adapter

end Silmaril.Logic.Lem.Recursion.Spine.Search
