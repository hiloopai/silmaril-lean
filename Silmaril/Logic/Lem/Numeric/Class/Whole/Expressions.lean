module

public import Silmaril.Logic.Lem.Numeric.Class.Standard
public import Silmaril.Logic.Lem.Numeric.Class.Meaning
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Replay
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning

/-! # Numeric method references and Standard operands in the same lexical tree -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Whole.Expressions
open Elaboration (World Namespace Hooks)
open Reconstruction.Expression
open Classes.Reconstruction.Declarations (Language)
variable {t : Surface.Target} (a : Standard.Prepared t) (w : World) (ns : Namespace) (ps : List String)

/-- Retain the same Standard adapter and dictionary selection, with
vector symbol maps reducible at the prepared carriers. -/
def replay : {h : Hooks (some (policy a)) a.types // h = (standard a).hooks} := by
  refine ⟨?_, ?_⟩
  swap
  conv => rhs; simp only [Elaboration.Adapter.hooks, standard, ← (Source.Meaning.Replay.hooks a ((base a).trans (.refl _))).property]

namespace Local
variable (hr : w.rules = some (policy a)) (hd : w.types = a.types)

def language : Language w := .combined a (base a) hr hd (standard a).hooks
def inventory := (Classes.Adapter.inventory ((a.classes.trans (base a)).readNotes hr) ns).context

def forms : Forms ps :=
  Forms.sum (Meaning.Form w ((part a).readNotes hr) ns ps)
    ((language a w hr hd).forms (inventory a w ns hr) ns ps)

def code : Handler (forms a w ns ps hr hd) (Site.Code w.frag) :=
  Handler.sum Meaning.code (language a w hr hd).emit

def ready : Condition (forms a w ns ps hr hd) w.frag :=
  Condition.sum Meaning.ready (language a w hr hd).valid

theorem exposes : Binding.Exposes (forms a w ns ps hr hd) :=
  Binding.Exposes.sum (by intro _ _ _ op; cases op <;> trivial) (language a w hr hd).exposes

theorem licensed : Licensed w ns (code a w ns ps hr hd) (ready a w ns ps hr hd) :=
  Licensed.sum (Meaning.licensed hr (part a).notes (part a).rules Meaning.ready)
    ((language a w hr hd).licensed (a.classes.trans (base a)) hr rfl)

variable (M : Core.Interpretation w.frag) (basis : (language a w hr hd).Basis ns M)

noncomputable def value (δ : Core.TyEnv ps.length) : Handler (forms a w ns ps hr hd) (@Site.Value ps M.types δ) :=
  Handler.sum (Meaning.value M.terms δ) ((language a w hr hd).interpret M basis δ)

theorem realizes (data : Standard.Denotation.HasData w M) (δ : Core.TyEnv ps.length) :
    letI := M.types
    Realizes M.terms δ (code a w ns ps hr hd) (ready a w ns ps hr hd) (value a w ns ps hr hd M basis δ) :=
  letI := M.types
  Realizes.sum (Meaning.realizes M.terms δ data Meaning.ready) ((language a w hr hd).realizes M basis data δ)

def proposer (fuel : Nat) : Read.Proposer w (code a w ns ps hr hd) (ready a w ns ps hr hd) :=
  let next := Source.Meaning.Replay.proposer a (base a) ⟨w, hr, hd⟩ ps ns fuel (replay a).val
  let i := Adapter.Constrained.site (a.classes.trans (base a)) (a.qualifiedPart.trans (base a)) hr
  (Meaning.proposer w ((part a).readNotes hr) ns (some i)).sum next.val

end Local

/-- Both halves of a mixed expression use the exact components in
this prefix. A raw global is never needed to stand for a selector. -/
structure Form (q : Site ps) {n : Nat} (qs : Fin n → Site ps) where
  hr : w.rules = some (policy a)
  hd : w.types = a.types
  tag : Local.forms a w ns ps hr hd q qs

def code : Handler (Form a w ns ps) (Site.Code w.frag) :=
  fun op => Local.code a w ns ps op.hr op.hd op.tag

def ready : Condition (Form a w ns ps) w.frag :=
  fun op => Local.ready a w ns ps op.hr op.hd op.tag

noncomputable def meaning (δ : Core.TyEnv ps.length) : Handler (Form a w ns ps) (@Site.Value ps w.types δ) :=
  fun op => Local.value a w ns ps op.hr op.hd (Development.runtime w)
    (Local.language a w op.hr op.hd).runtime δ op.tag

theorem licensed : Licensed w ns (code a w ns ps) (ready a w ns ps) :=
  fun op => Local.licensed a w ns ps op.hr op.hd op.tag

theorem realizes (δ : Core.TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code a w ns ps) (ready a w ns ps) (meaning a w ns ps δ) :=
  fun op => Local.realizes a w ns ps op.hr op.hd (Development.runtime w)
    (Local.language a w op.hr op.hd).runtime (w.dataLaw (by simp [op.hr])) δ op.tag

def proposer (hr : w.rules = some (policy a)) (hd : w.types = a.types) (fuel : Nat) :
    Read.Proposer w (code a w ns ps) (ready a w ns ps) :=
  fun q u => (Local.proposer a w ns ps hr hd fuel q u).map fun x =>
    ⟨x.count, x.sites, ⟨hr, hd, x.tag⟩, x.children, x.emits, x.ready⟩

open Reconstruction.Whole (Contract Profile Alignment ReaderAt InstallReaderAt GoalTree)
abbrev profile (C : Contract) : Profile := ⟨Form a, C⟩
abbrev alignment {C : Contract} (L : Contract.Law C) : Alignment (profile a C) := ⟨code a, ready a, L⟩

def reader {C : Contract} {L : Contract.Law C} (install : InstallReaderAt L (some (policy a)) a.types)
    (fuel := 256) : ReaderAt (alignment a L) (some (policy a)) a.types where
  expression w hr hd ns ps := Read.read _ _ _ _ (proposer a w ns ps hr hd fuel).step fuel
  install := install

variable {a} {C : Contract} {L : Contract.Law C} {fs : List Surface.File}
  (b : Elaboration.DevelopmentWith (policy a) a.types fs) (x : GoalTree (alignment a L) b.world)

/-- Entailment in each induced target of this development is equivalent
to truth of the selected source claim in its original scope. -/
theorem targets :
    let S := Development.adapted b
    let truth := x.Holds (Development.runtime x.claim.origin)
      (meaning a x.claim.origin x.saved.ns x.saved.params)
    (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V x.claim.sentence) ↔ truth) ∧
      ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate x.claim.sentence) ↔ truth) :=
  let on := x.claim.extension.rules_eq ▸ (show b.world.rules.isSome by rw [b.files.extension.rules_eq]; rfl)
  x.targets b _ ⟨x.claim.origin.dataLaw on, x.claim.origin.listsLaw on, realizes a _ _ _⟩

end Silmaril.Logic.Lem.Numeric.Class.Whole.Expressions
