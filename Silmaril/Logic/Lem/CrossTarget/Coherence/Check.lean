module

public import Silmaril.Logic.Lem.CrossTarget.Coherence.Projection
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms

/-! # Certifying a declaration when the two selected factory trees differ -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence
open Core Elaboration Scheduled

variable (w : World) (hw : w.rules.isSome) {s : Scheme}

/-- Expand only definitions with an interpretation law. Interleave
projection and beta reduction to remove unused dictionary fields. -/
def exposeFields (v : Body w.frag s) (passes : Nat) (keep : List Key) :
    letI := w.types
    {u : Body w.frag s // v.value w.runtime = u.value w.runtime} :=
  letI := w.types
  let r := simplify w hw (Compound.expand w v passes keep) passes
  ⟨r.val, (Compound.expand_value v passes keep).symm.trans (funext fun δ => r.property δ _)⟩

/-- Compare two closed bodies, possibly abstractions over dictionary locals. -/
def bodies? (v u : Body w.frag s) (passes : Nat) (keep : List Key) :
    letI := w.types
    Option (PLift (v.value w.runtime = u.value w.runtime)) := do
  let x := exposeFields w hw v passes keep
  let y := exposeFields w hw u passes keep
  let ⟨eq⟩ ← Directives.Linker.compareBodiesWith w.symbolEq x.val y.val
  return ⟨x.property.trans ((eq _ _).trans y.property.symm)⟩

variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} {a : Origin d k}
    (o : Original a) (r : o.Updated)

/-- Equality of the installed symbol and the actual retranslation, at
its entire dictionary-prefixed scheme. -/
def Stable : Prop :=
  letI := d.world.types
  d.world.runtime _ a.final = (r.term : Body d.world.frag a.q.lower).value d.world.runtime

theorem installed :
    letI := d.world.types
    d.world.runtime _ a.final = o.transported.value d.world.runtime := by
  obtain ⟨⟨s, c, hc, term, law⟩, _, e⟩ := o.survives
  cases Option.some.inj (hc.symm.trans a.lookup)
  cases e; exact funext law

/-- A failed comparison is inconclusive. The operands are the exact
stored and rechecked terms, including their local dictionary indices. -/
def check? (passes := 2) (keep : List Key := []) : Option (PLift (Stable o r)) := do
  let w := d.world
  let hw : w.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  let ⟨eq⟩ ← bodies? w hw o.transported r.term passes keep
  return ⟨(installed o).trans eq⟩

private theorem at_types {v : World} {b : Body v.frag s} {c : v.frag.Const s}
    {D} (hd : v.types = D) (h : v.runtime s c = @Term.value _ v.types _ _ v.runtime b) :
    v.runtimeAt hd s c = @Term.value _ D _ _ (v.runtimeAt hd) b := by
  cases hd; exact h

/-- Applies to the adapter's direct and mixed judgments in its two
actual scopes. The earlier interpretation is supplied by Original.denotes. -/
theorem Stable.meaning (h : Stable o r) :
    o.source.Meaning a.site.updated a.site.rules r.mixed (d.world.runtimeAt a.site.through.types_eq _ a.final) :=
  (at_types a.site.through.types_eq h).symm ▸ r.meaning

/-- One differing application of a specialized value certifies failure. -/
theorem unstable {α : Type} (δ : TyEnv a.q.plain.arity) (observe : @Val _ d.world.types δ a.q.lower.body → α)
    (diff : observe (d.world.runtime _ a.final δ) ≠ observe (@Term.value _ d.world.types _ _ d.world.runtime r.term δ)) :
    ¬ Stable o r := fun h => diff (congrArg observe (congrFun h δ))

end Silmaril.Logic.Lem.CrossTarget.Coherence
