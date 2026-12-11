module

public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Defs

/-! # Retain unused foreign extrema without inventing an ordering -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Unavailable
open Core Elaboration

/-- These two specifications have representations but no selected Lem
implementation. Ordered conversion is used by setCompareBy and is excluded. -/
def extremum (t : Surface.Target) (o : Op) : Bool :=
  o.external t && (o == .findMin || o == .findMax)

/-- Additional type-only sites, with the same qualification check as a
callable collection import. Printers require a preceding local entry. -/
inductive Extrema (t : Surface.Target) (w : Frame) (s : Scope) :
    Surface.DeclNode → Publication → Prop where
  | spec {x ty sig info} (o : Op) : extremum t o = true → Origin t s info o (.spec x none ty) →
      Elaboration.Unavailable.Effect t s (.spec x none ty) (Elaboration.Unavailable.qualifiedPub x.val sig) →
      sig.scheme = o.slot.profile.plain → w.lookup o.slot.key = none → w.familyAt o.slot.key = none →
      Extrema t w s (.spec x none ty) (Elaboration.Unavailable.qualifiedPub x.val sig)
  | printer {dst id xs rhs pr} (o : Op) : extremum t o = true → (t == dst) = true →
      s.visible.Resolves (components id) o.slot.key →
      s.exports.unavailable o.slot.key = some o.slot.profile.plain →
      printer? t o.slot.key = some pr → matchesSite t s id xs rhs o.slot pr = true →
      Lists.free s (Lists.publication o.slot.key) = true →
      w.lookup o.slot.key = none → w.familyAt o.slot.key = none →
      Extrema t w s (.directive (.termRep dst .function id xs rhs)) (Lists.publication o.slot.key)

/-- A qualified specification writes the exact checked target profile
into the class history of the preceding world. Neither lookup changes. -/
inductive Recorded (t : Surface.Target) : Frame → Scope → Surface.DeclNode → Publication → Frame → Prop where
  | unchanged {w s d p} : p.qualifiedUnavailable = none → Recorded t w s d p w
  | spec {D r} (cls : Component (Classes.Adapter.rules t) r D) (w : World) (hr : w.rules = some r)
      {s d p} (o : Op) : p.qualifiedUnavailable.isSome → w.vacant o.slot.key →
      Origin t s (Classes.Adapter.inventory (cls.readNotes hr) s.visible) o d →
      Recorded t w.frame s d p (w.prepend (cls.note hr (.typeOnly o.slot.key o.profile))).frame

def extendedRules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := (Records t w s d.val p ∨ Extrema t w s d.val p) ∧ Recorded t w s d.val p v

variable {t : Surface.Target} {D : TypeModel} {r : Rules}

def plainPart (i : Component (extendedRules t) r D) : Component (rules t) r D :=
  { i with rules := ⟨i.rules.1, i.rules.2.1,
      fun w s d p v h => i.rules.2.2.1 w s d p v
        ⟨.inl h.1, h.2.symm ▸ .unchanged (by cases d; cases h.1; rfl)⟩, i.rules.2.2.2⟩ }

def missingExtremum (lib : Supply D) (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) : Option Op := do
  let k ← match d with
    | .spec x .. => some (s.key x.val)
    | .directive (.termRep dst .function id ..) => do
      guard (t == dst)
      let key ← (s.visible.resolve id.root.span (components id)).toOption
      guard (s.exports.unavailable key.val).isSome
      pure key.val
    | _ => none
  let o ← external? t k
  guard (extremum t o && (lib o).isNone)
  return o

/-- Check the original class prefix in the same preceding inventory
used for implementations. Only the specification adds a note. -/
def checkExtremum (w : World) (info : Classes.Adapter.Inventory) (s : Scope) (d : Surface.Decl)
    (p : Publication) (o : Op) : Check (PLift (Extrema t w.frame s d.val p ∧
      (p.qualifiedUnavailable.isSome → w.vacant o.slot.key ∧ Origin t s info o d.val))) := do
  if ok : extremum t o = true ∧ w.vacant o.slot.key = true then
    have vacant : w.lookup o.slot.key = none ∧ w.familyAt o.slot.key = none := by
      simpa only [World.vacant, Bool.and_eq_true, Option.isNone_iff_eq_none] using ok.2
    letI := Library.Adapter.sameScheme
    match d with
    | ⟨l, .spec x none ty⟩ => do
      let source ← checkSource t s info o ⟨l, .spec x none ty⟩
      let q ← Elaboration.Unavailable.qualified t s ⟨l, .spec x none ty⟩
      let some (_, sig) := p.qualifiedUnavailable | reject l "expected a type-only collection signature"
      if h : sig.scheme = o.slot.profile.plain ∧ p = Elaboration.Unavailable.qualifiedPub x.val sig ∧ q.val = p then
        return ⟨h.2.1.symm ▸ Extrema.spec o ok.1 source.down ((h.2.2.trans h.2.1) ▸ q.property)
          h.1 vacant.1 vacant.2, fun _ => ⟨ok.2, source.down⟩⟩
      else reject l "incorrect signature for unavailable extremum"
    | ⟨l, .directive (.termRep dst .function id xs rhs)⟩ => do
      let k ← s.visible.resolve l (components id)
      match rep : printer? t o.slot.key with
      | none => reject l "unknown representation of unavailable extremum"
      | some pr =>
        if h : (t == dst) = true ∧ k.val = o.slot.key ∧ s.exports.unavailable o.slot.key = some o.slot.profile.plain ∧
            matchesSite t s id xs rhs o.slot pr = true ∧ Lists.free s (Lists.publication o.slot.key) = true ∧
            p = Lists.publication o.slot.key then
          return ⟨by
            obtain ⟨target, key, sig, shape, fresh, rfl⟩ := h
            exact ⟨.printer o ok.1 target (key ▸ k.property) sig rep shape fresh vacant.1 vacant.2,
              fun h => by cases h⟩⟩
        else reject l "incorrect or duplicate representation of unavailable extremum"
    | _ => reject d.span "expected an unaliased extremum specification or its printer"
  else reject d.span "invalid or occupied extremum key"

def extendedHooks (lib : Supply D) (i : Component (extendedRules t) r D)
    (cls : Component (Classes.Adapter.rules t) r D) : Hooks (some r) D :=
  let prior := adapter t D lib r (plainPart i)
  { prior with
    plan u s d :=
      match missingExtremum lib t s d.val with
      | none => prior.plan u s d
      | some o => if d.val matches .spec .. then
          some ((Elaboration.Unavailable.qualified t s d).map Subtype.val)
        else some (.ok (Lists.publication o.slot.key))
    install w hr hd s d p go :=
      match missingExtremum lib t s d.val with
      | none => prior.install w hr hd s d p go
      | some o =>
        let info := Classes.Adapter.inventory (cls.readNotes hr) s.visible
        some ((checkExtremum (t := t) w info s d p o).map fun h =>
          if on : p.qualifiedUnavailable.isSome then
            let note := cls.note hr (.typeOnly o.slot.key o.profile)
            let proof := h.down.2 on
            ⟨w.prepend note, .note w note, r, hr, i.rules.2.2.1 _ _ _ _ _
              ⟨.inr h.down.1, .spec cls w hr o on proof.1 proof.2⟩⟩
          else
            ⟨w, .id w, r, hr, i.rules.2.2.1 _ _ _ _ _
              ⟨.inr h.down.1, .unchanged (by simpa using on)⟩⟩) }

end Silmaril.Logic.Lem.Library.Collections.Unavailable
