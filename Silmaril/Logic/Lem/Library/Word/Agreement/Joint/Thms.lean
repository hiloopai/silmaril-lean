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
  Proofs.value d.hol d.isa hu hv size s x δ

theorem size_eq {full? profile} (ok : linkSources ss manual full? profile = .ok d)
    (words : (profile .hol).words? = (profile .isabelle).words? := by rfl) :
    d.hol.prepared.size = d.isa.prepared.size :=
  Proofs.size_eq d ok words

private theorem runtime (u : World) {D} (h : u.types = D) :
    Development.runtime u = ⟨D, u.runtimeAt h⟩ := by cases h; rfl

/-- Extensionality on common named bindings, allowing transport to either table. -/
theorem reduct_of_values {D : TypeModel} {keys : Key → Prop}
    (hu : (world d.hol).types = D) (hv : (world d.isa).types = D)
    (eq : ∀ s (x : Binding (world d.hol) (world d.isa) keys s) δ,
      (world d.hol).runtimeAt hu s x.hol δ = (world d.isa).runtimeAt hv s x.isa δ) :
    (Development.runtime (world d.hol)).reduct (toHOL : Hom (dependencies _ _ keys) _) =
      (Development.runtime (world d.isa)).reduct toIsa := by
  rw [runtime _ hu, runtime _ hv]
  exact congrArg (Interpretation.mk D) (funext fun s => funext fun x => funext (eq s x))

/-- Comparing only the installed symbols does not require the joint audit
of source alternatives excluded by both targets. -/
theorem reductOf (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle ss)
    (types : (world hol).types = (world isa).types) (size : hol.prepared.size = isa.prepared.size) :
    (Development.runtime (world hol)).reduct (toHOL : Hom (dependencies _ _ (keysOf hol isa)) _) =
      (Development.runtime (world isa)).reduct toIsa := by
  rw [runtime _ (rfl : (world hol).types = _), runtime _ types.symm]
  exact congrArg (Interpretation.mk _) (funext fun s => funext fun x =>
    funext (Proofs.value hol isa rfl types.symm size s x))

/-- The two interpretations become equal on the common primitive fragment. -/
theorem reduct {full? profile} (ok : linkSources ss manual full? profile = .ok d)
    (layouts : d.hol.prepared.layouts = d.isa.prepared.layouts)
    (words : (profile .hol).words? = (profile .isabelle).words? := by rfl) :
    (Development.runtime (world d.hol)).reduct (toHOL : Hom (fragment d) _) =
      (Development.runtime (world d.isa)).reduct toIsa :=
  let same := d.types_eq ok layouts words
  reduct_of_values d rfl same.symm (value d rfl same.symm (size_eq d ok words))

/-- Satisfaction in the two induced models agrees for every sentence. -/
theorem satisfaction {full? profile} (ok : linkSources ss manual full? profile = .ok d)
    (layouts : d.hol.prepared.layouts = d.isa.prepared.layouts)
    (q : Sentence (fragment d)) (V : HOL4.FromLem.Family.Supply)
    (words : (profile .hol).words? = (profile .isabelle).words? := by rfl) :
    HOL4.FromLem.Family.family.holds (Development.runtime (world d.hol))
        (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
      (ToIsabelle.translate (q.map toIsa)).holds (ToIsabelle.expand (Development.runtime (world d.isa))) := by
  rw [HOL4.FromLem.Family.sat_iff, ToIsabelle.satisfaction, ToIsabelle.restrict_expand,
    q.holds_map, q.holds_map, reduct d ok layouts words]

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
