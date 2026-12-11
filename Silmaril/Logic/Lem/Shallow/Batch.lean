module

public import Silmaril.Logic.Lem.Shallow.Standard

/-! # Sharing preparation and proposition checks across named Lem goals -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow
open Elaboration

variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
variable {b : Build t reg w fs} {path : Key} {p : Prop}

/-- Keep lookup failure distinct from every proposition, including False. -/
def proposition? (b : Build t reg w fs) (key : Key) : Option Prop :=
  (b.obligation? key).map fun q => q.sentence.holds ⟨b.world.types, b.world.runtime⟩

/-- Reuse a single kernel conversion for both named lookup and a native statement. -/
def NamedObligation.ofEquation (h : proposition? b path = some p) : NamedObligation b path :=
  namedObligation b path (by simpa [proposition?] using congrArg Option.isSome h)

theorem NamedObligation.holds_eq (q : NamedObligation b path)
    (h : proposition? b path = some p) : q.Holds = p := by
  unfold proposition? at h
  rw [q.found] at h
  exact Option.some.inj h

variable {ss more : Sources}

/-- Combine separately certified literal batches, retaining their order and spans. -/
def Parsed.append (p : Parsed ss) (q : Parsed more) : Parsed (ss ++ more) :=
  ⟨p.val ++ q.val, by
    unfold parseSources
    simp only [List.mapM_append, ← parseSources.eq_1, p.property, q.property]
    rfl⟩

/-- Compute the carrier table separately from the link. Equality with the
ordinary source entry point requires preparation on precisely this batch. -/
theorem Parsed.start_standard_ok (p : Parsed ss) {plan : Standard.Prepared t} {full reals profile}
    (e : Standard.prepare t p.val full reals profile = .ok plan)
    (h : (linkFilesWith plan.rules plan.types plan.hooks p.val).toOption.isSome) :
    Standard.linkSources t ss full reals profile = .ok (p.start plan h) := by
  unfold Standard.linkSources; split
  · rename_i err eq; cases eq.symm.trans p.property
  · rename_i xs eq; cases Except.ok.inj (eq.symm.trans p.property)
    simp only [Standard.linkFiles, e, bind, Except.bind, (success _ h).property]; lem_rfl

end Silmaril.Logic.Lem.Shallow
