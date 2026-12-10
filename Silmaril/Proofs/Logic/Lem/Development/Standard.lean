module

public import Silmaril.Logic.Lem.Numeric.Adapter.Thms
public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Development.Continuation.Thms

public section

namespace Silmaril.Logic.Lem.Development.Proofs

open Elaboration (Build Sources parseSources)

variable {t : Surface.Target} {ss more : Sources} {a : Standard.Linked t ss}
  {b : Standard.Linked t (ss ++ more)}

theorem standard_append (ok : Standard.linkAfter a more = .ok b) :
    ∃ fs, parseSources more = .ok fs ∧
      ∃ (suffix : Build a.prepared.rules.target a.development.exports a.development.world fs)
        (parsed : parseSources (ss ++ more) = .ok (a.source.inputs ++ fs)),
        b = ⟨a.prepared, _, parsed, a.development.append suffix⟩ := by
  unfold Standard.linkAfter at ok
  split at ok
  · contradiction
  · rename_i fs hf
    cases hb : Elaboration.linkAfter a.prepared.hooks a.development fs with
    | error e => rw [hb] at ok; contradiction
    | ok next =>
      rw [hb] at ok
      obtain ⟨tail, rfl⟩ := linkAfter_append hb
      cases Except.ok.inj ok
      exact ⟨fs, hf, tail, _, rfl⟩

open Elaboration (World Extension Key Namespace components)

variable {u v : World} {k : Key} {ns ns' : Namespace} {x y : Surface.Path} {σ : Core.Ty 0}
  {sizes : List Nat} {args : List (Core.Ty 0)} {q : Numeric.Family u.frag}

theorem family_import_eq (e : Extension u v) {I : Core.TypeModel} (hd : u.types = I)
    (old : Numeric.Adapter.Imported u ns x sizes args σ)
    (now : Numeric.Adapter.Imported v ns' y sizes args σ)
    (first : ns.Resolves (components x) k) (second : ns'.Resolves (components y) k)
    (found : u.familyAt k = some q) :
    letI := I
    old.term.value (u.runtimeAt hd) Fin.elim0 = now.term.value (v.runtimeAt (e.types_eq.trans hd)) Fin.elim0 := by
  subst I
  obtain ⟨hs, ht, ok, _, a⟩ := old.atKey rfl first found
  obtain ⟨_, _, _, _, b⟩ := now.atKey e.types_eq second (e.family found)
  exact eq_of_heq (a.trans ((heq_of_eq (e.family_eval q _ ok _).symm).trans b.symm))

end Silmaril.Logic.Lem.Development.Proofs
