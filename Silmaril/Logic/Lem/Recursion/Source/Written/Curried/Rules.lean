module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Numbers
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Ordered

/-! # Which original arm judgments and interpretations license a recursive job? -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core Reconstruction
open Elaboration (World Scope Publication Extension)
variable {w v : World} {s : Scope} {b : Source.Binding}

def dictionaries {ps} {a t : Ty ps.length} (k : Spine.Ordered.Template w.frame s b ps a t) : List String :=
  match k with
  | .qualified (slot := slot) _ => [slot.name]
  | _ => []

/-- The index is the designated assignment in the preceding carrier
model. The checked programs, ranks and original cases are the ones
used in the declaration rules. No constructor accepts an arbitrary dispatcher. -/
inductive Rule (w : World) (s : Scope) (b : Source.Binding) :
    Publication → Elaboration.Frame → List String → {ps : List String} → {t : Ty ps.length} →
    Dispatch w ps t → @Model w.types (Spine.decl t) → Prop where
  | list (o : Spine.Origin w s b) (u : Elaboration.Body w.frag o.sig.scheme) :
      Nonempty (Spine.Compiled o.arms) → o.arms.Implements w.data w.lists u →
      Rule w s b {values := [Source.name b]} (o.output u) [] (list o.toPlan)
        (letI := w.types; (Elaboration.define u).model w.runtime)
  | ordered (o : Spine.Ordered.Plan w.frame s b) (u : Elaboration.Body w.frag o.sig.scheme) :
      Nonempty (Spine.Compiled o.code.arms) → o.code.arms.Implements w.data w.lists u →
      Rule w s b o.publication (o.output u) (dictionaries o.code) (ordered o.code)
        (letI := w.types; (Elaboration.define u).model w.runtime)
  | natural (o : NatMatch.Plan w.frame s b) (p : NatMatch.Program w.frag o.kind) :
      (letI := w.types; p.Validates w.runtime o.arms) →
      Rule w s b {values := [Source.name b]} (o.output (letI := w.types; p.table w.runtime))
        [] (natural o) (letI := w.types; p.table w.runtime)
  | signed (o : Signed.Plan w.frame s b) (h : @Signed.V w.types o.index = Int) (p : Signed.Program w.frag o.base) :
      (letI := w.types; p.Validates w.runtime h o.body) →
      Rule w s b {values := [Source.name b]} (batch w.frame o.names (letI := w.types; p.table w.runtime h))
        [] (indexed o) (letI := w.types; p.table w.runtime h)
  | accumulator (o : Signed.Plan w.frame s b) (e : Ranked.Arms w.frag o.index o.base o.base)
      (rank : letI := w.types; ∀ δ, e.Rank w.runtime δ) :
      (letI := w.types; Ranked.Accumulator.Corresponds w.runtime e o.body) →
      Rule w s b {values := [Source.name b]}
        (batch w.frame o.names (letI := w.types; Ranked.Accumulator.table w.runtime e rank))
        [] (indexed o) (letI := w.types; Ranked.Accumulator.table w.runtime e rank)
  | iteration (o : Iteration.Plan w.frame s b) (p : Iteration.Kernel w.frag o.slot.dict o.state)
      (value : o.kind.Supply) :
      Iteration.Certified w.data o.arms p →
      Rule w s b (Spine.Ordered.Qualified.publication s b) (o.output (letI := w.types; p.table w.runtime value))
        [o.slot.name] (iterate o) (letI := w.types; p.table w.runtime value)

inductive RowContract (t : Surface.Target) : Whole.Contract where
  | rows {w v : World} (f : Extension w v) {s span ts b pub pre ps a} {d : Dispatch w ps a} {T}
      (active : Elaboration.selected t ts = true) (rule : Rule w s b pub v.frame pre d T)
      (q : Parameters (ps := ps) b pre a) (r : Parts s d) :
      RowContract t f s (decl span ts [b]) pub (singleton b (r.context q))

/-- Pin these very trees in a composite contract and exhibit a
realization at every type assignment in the installed model. -/
inductive RowAligned (t : Surface.Target) {C : Whole.Contract} {w v : World} {f : Extension w v} {s : Scope} :
    {src : Surface.Decl} → {pub : Publication} → Whole.Installation C f s src pub → Prop where
  | rows {span ts b pub pre ps a} {d : Dispatch w ps a} {T}
      (active : Elaboration.selected t ts = true) (rule : Rule w s b pub v.frame pre d T)
      (q : Parameters (ps := ps) b pre a) (r : Parts s d)
      {x : Whole.Installation C f s (decl span ts [b]) pub}
      (plan : x.plan = singleton b (r.context q))
      (exactTrees : HEq x.trees (singletonTrees (span := span) (ts := ts) (r.tree q)))
      (laws : letI := w.types; ∃ m, (∀ δ, Expression.Realizes w.runtime δ r.code r.ok (m δ)) ∧
        r.Equation q w.runtime m T) : RowAligned t x

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
