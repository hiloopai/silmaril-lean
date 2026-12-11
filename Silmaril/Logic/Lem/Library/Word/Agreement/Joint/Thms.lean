module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
public import Silmaril.Logic.Lem.Library.Word.Agreement.Thms
public import Silmaril.Logic.Lem.CrossTarget.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.Agreement.Joint.Values

/-! # Two-way entailment for the common Word and Machine_word primitives -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement
open Core CrossTarget Elaboration

variable {ss : Sources} {manual : Bool} {t : Surface.Target} {e : Symbol}

theorem realized {d : Standard.Linked t ss} (h : supplied d e) :
    e.Realized d.prepared.backend (Standard.wordProfile d.prepared.size) d.prepared.types (world d).frame :=
  Proofs.realized h

variable (d : Linked ss manual)

/-- The predicate on keys produces bindings and cannot silently include
a missing symbol. -/
theorem binding (he : portable d e) : ∃ x : (fragment d).Const e.scheme, x.key = e.key :=
  Proofs.binding d he

theorem value {D : TypeModel} (hu : (world d.hol).types = D) (hv : (world d.isa).types = D)
    (size : d.hol.prepared.size = d.isa.prepared.size)
    (s) (x : (fragment d).Const s) (δ : TyEnv s.arity) :
    (world d.hol).runtimeAt hu s x.hol δ = (world d.isa).runtimeAt hv s x.isa δ :=
  Proofs.value d hu hv size s x δ

theorem size_eq {full? profile} (ok : linkSources ss manual full? profile = .ok d)
    (words : (profile .hol).words? = (profile .isabelle).words? := by rfl) :
    d.hol.prepared.size = d.isa.prepared.size :=
  Proofs.size_eq d ok words

/-- Joint linking, shared witness layouts and a common word configuration
suffice. No assumptions about translated bodies or truth of claims. -/
theorem entails {full? profile} (ok : linkSources ss manual full? profile = .ok d)
    (layouts : d.hol.prepared.layouts = d.isa.prepared.layouts)
    (ps : Set (Sentence (fragment d))) (q : Sentence (fragment d)) (V : HOL4.FromLem.Family.Supply)
    (words : (profile .hol).words? = (profile .isabelle).words? := by rfl) :
    ((Development.hol4 V).I.obj d.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' (Sentence.map toHOL '' ps)) (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
    (Development.isabelle.I.obj d.isa.signature).Entails
      (ToIsabelle.translate '' (Sentence.map toIsa '' ps)) (ToIsabelle.translate (q.map toIsa)) :=
  let same := d.types_eq ok layouts words
  d.entails_agree rfl same.symm toHOL toIsa (value d rfl same.symm (size_eq d ok words)) ps q V

end Silmaril.Logic.Lem.Library.Word.Agreement
