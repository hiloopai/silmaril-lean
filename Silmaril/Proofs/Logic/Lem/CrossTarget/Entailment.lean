module

public import Silmaril.Logic.Lem.CrossTarget.Defs
public import Silmaril.Logic.Lem.Standard.Thms

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Core Elaboration
variable {ss : Sources} {manual : Bool} {D : TypeModel} {F : Fragment}

private theorem runtime {w : World} (h : w.types = D) :
    Development.runtime w = ⟨D, w.runtimeAt h⟩ := by cases h; rfl

private theorem mapped {t} (d : Standard.Linked t ss) (f : Hom F (world d).frag)
    (ps : Set (Sentence F)) (q : Sentence F) :
    (Development.plain.room d.signature).Entails (Sentence.map f '' ps) (q.map f) ↔
      ((∀ p ∈ ps, p.holds ((Development.runtime (world d)).reduct f)) →
        q.holds ((Development.runtime (world d)).reduct f)) := by
  constructor
  · intro e h
    apply (q.holds_map f _).mp
    apply e (Development.adaptedModel d.development)
    rintro _ ⟨p, hp, rfl⟩
    exact (p.holds_map f _).mpr (h p hp)
  · intro e M h
    have eq : M.val = Development.runtime (world d) :=
      Set.mem_singleton_iff.mp ((Set.ext_iff.mp (Development.adapted_models d.development) _).mp M.property)
    change (q.map f).holds M.val
    rw [eq]
    apply (q.holds_map f _).mpr
    apply e
    intro p hp
    have v : (p.map f).holds M.val := h _ ⟨p, hp, rfl⟩
    rw [eq] at v
    exact (p.holds_map f _).mp v

public theorem entails_reduct (d : Linked ss manual)
    (f : Hom F (world d.hol).frag) (g : Hom F (world d.isa).frag)
    (reduct : (Development.runtime (world d.hol)).reduct f = (Development.runtime (world d.isa)).reduct g)
    (ps : Set (Sentence F)) (q : Sentence F) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj d.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' (Sentence.map f '' ps)) (HOL4.FromLem.Family.sentence V (q.map f)) ↔
    (Development.isabelle.I.obj d.isa.signature).Entails
      (ToIsabelle.translate '' (Sentence.map g '' ps)) (ToIsabelle.translate (q.map g)) := by
  have left := mapped d.hol f ps q
  rw [reduct] at left
  exact (Development.hol4_entails d.hol.signature _ _ V).symm.trans <|
    left.trans ((mapped d.isa g ps q).symm.trans (Development.isabelle_entails d.isa.signature _ _))

public theorem entails (d : Linked ss manual)
    (hu : (world d.hol).types = D) (hv : (world d.isa).types = D)
    (f : Hom F (world d.hol).frag) (g : Hom F (world d.isa).frag)
    (agree : ∀ s c δ, (world d.hol).runtimeAt hu s (f s c) δ = (world d.isa).runtimeAt hv s (g s c) δ)
    (ps : Set (Sentence F)) (q : Sentence F) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj d.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' (Sentence.map f '' ps)) (HOL4.FromLem.Family.sentence V (q.map f)) ↔
    (Development.isabelle.I.obj d.isa.signature).Entails
      (ToIsabelle.translate '' (Sentence.map g '' ps)) (ToIsabelle.translate (q.map g)) := by
  have reduct : (Development.runtime (world d.hol)).reduct f = (Development.runtime (world d.isa)).reduct g := by
    rw [runtime hu, runtime hv]
    exact congrArg (Interpretation.mk D) (funext fun s => funext fun c => funext (agree s c))
  exact entails_reduct d f g reduct ps q V

end Silmaril.Logic.Lem.CrossTarget.Proofs
