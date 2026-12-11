module

public import Silmaril.Logic.Lem.Library.Collections.Adapter.Defs

/-! # Unbound comparison specifications on the two prover targets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Unavailable
open Core Elaboration

/-- In the pinned catalogue these are the 24 comparison-parameterized
specifications without a prover equation or printer. A class constraint,
an ordinary definition or a printer (even ARB) rules out this policy. -/
def eligible (t : Surface.Target) (o : Op) : Bool :=
  o.external t && o.slot.profile.needs.isEmpty && (printer? t o.slot.key).isNone

/-- Reuse the common type-only publication and preserve the source
parameter names. The catalogue establishes absence of a selected body,
so no empty representation directive is required. -/
inductive Records (t : Surface.Target) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Prop where
  | spec {x ty sig} (o : Op) : eligible t o = true → s.key x.val = o.slot.key →
      o.slot.ascii = none → s.available x.val = true →
      SpecifiesIn s.visible ty sig → sig.scheme = o.slot.profile.plain →
      w.lookup o.slot.key = none → w.familyAt o.slot.key = none →
      Records t w s (.spec x none ty) (Elaboration.Unavailable.specPub x.val none sig)

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := Records t w s d.val p ∧ v = w

variable {D : TypeModel} {t : Surface.Target} {r : Rules}

/-- Skip explicit typed imports, which the normal collection installer
checks and publishes. Never intercept a let or a representation. -/
def candidate (lib : Supply D) (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) : Option Op := do
  let .spec x .. := d | none
  let o ← external? t (s.key x.val)
  guard (eligible t o && (lib o).isNone)
  return o

def install (inc : (rules t).Included r) (w : World) (hr : w.rules = some r)
    (s : Scope) (d : Surface.Decl) (p : Publication) (o : Op) : Check (Installation w s d p) :=
  match d with
  | ⟨span, .spec x none ty⟩ =>
    (signatureIn s.visible (1 + (span.stop.offset - span.start.offset)) ty).bind fun ⟨sig, src⟩ =>
    letI := Library.Adapter.sameScheme
    if ok : eligible t o = true ∧ s.key x.val = o.slot.key ∧ o.slot.ascii = none ∧
        s.available x.val = true ∧ sig.scheme = o.slot.profile.plain ∧
        w.vacant o.slot.key = true ∧ p = Elaboration.Unavailable.specPub x.val none sig then
      have law : Records t w.frame s (.spec x none ty) p := by
        obtain ⟨on, key, ascii, fresh, eq, absent, rfl⟩ := ok
        simp only [World.vacant, Bool.and_eq_true, Option.isNone_iff_eq_none] at absent
        exact .spec o on key ascii fresh src eq absent.1 absent.2
      .ok ⟨w, .id w, r, hr, inc.2.2.1 _ _ _ _ _ ⟨law, rfl⟩⟩
    else reject span "incorrect or duplicate unavailable collection specification"
  | d => reject d.span "expected an unaliased collection specification"

def adapter (t : Surface.Target) (D : TypeModel) (lib : Supply D := fun _ => none) :
    Elaboration.Adapter (rules t) D := fun _ i => {
  plan _ s d := do
    guard (candidate lib t s d.val).isSome
    return (← Elaboration.Unavailable.propose t s false d.val).map Subtype.val
  install w hr _ s d p _ :=
    match candidate lib t s d.val with
    | some o => if p.unavailable.isSome && !p.awaitUndefined then some (install i.rules w hr s d p o) else none
    | none => none }

end Silmaril.Logic.Lem.Library.Collections.Unavailable
