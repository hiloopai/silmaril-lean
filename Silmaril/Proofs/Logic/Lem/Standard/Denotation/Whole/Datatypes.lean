module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Policies
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Sites

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
open Core Elaboration Development Development.Target Datatype.Adapter
variable {w v : World} {f : Extension w v} {g : Datatype.Adapter.Prepared} {s d p}
  (x : Reconstruction.Whole.Installation (Reconstruction.Whole.Datatypes.contract g) f s d p)

public theorem fresh_types (e : Extension w v) (has : installs e = true)
    (N : Interpretation v.frag) (ok : installations freshReference e N) : v.types = N.types := by
  induction e with
  | id | note | replace | add => cases has
  | install _ a _ => exact ok.1.choose
  | comp a b ih jh =>
    rcases Bool.or_eq_true_iff.mp has with h | h
    · exact b.types_eq.trans (ih h _ ok.1)
    · exact jh h _ ok.2

public theorem fresh_admitted_types (e : Extension w v) (has : installs e = true) (C : Development.Contract w.frag)
    (N : Interpretation v.frag) (hn : N ∈ (follow freshReference e C).admitted) : v.types = N.types := by
  have ok := (permitted_iff freshReference e C _).mpr ((VerifiedTargets.restore_reduct e hn).symm ▸ hn)
  rw [permitted, VerifiedTargets.restore_reduct e hn] at ok
  exact fresh_types e has N ok.2

public theorem named_datatype (certificate : Reconstruction.Whole.Datatypes.law g x) (has : installs f = true)
    (named : ∀ ds (a : Assigned g s ds), d.val = .types ds → p = a.pub → namedConstructors w v a) :
    inputLaw freshReference (datatypeMeaning g) x := by
  obtain ⟨ht, eq, ds, decl, a, pub, ha⟩ := certificate (.id v)
  have keys := named ds a decl pub
  apply (input_iff x _).mpr
  intro C N hn
  have ty := fresh_admitted_types f has C N hn
  cases N with
  | mk D m =>
    cases ty
    refine ⟨ht, eq, ds, decl, a, pub, ?_⟩
    cases a with
    | indexed _ => cases keys
    | nested a =>
      obtain ⟨h, law⟩ := ha
      refine ⟨h, fun c => ?_⟩
      obtain ⟨u, found, val⟩ := law c
      have value := (opaque_value (fresh_at _) f C (keys c).1 found (keys c).2 ⟨_, m⟩ hn).2
      exact ⟨u, found, fun δ => (congrFun (eq_of_heq value) δ).trans (val δ)⟩
    | regular a =>
      obtain ⟨h, law⟩ := ha
      refine ⟨h, fun i c x name => ?_⟩
      have exports := law i c x name
      have size : (Datatype.Source.header s.path ds a.batch.scope).lengths = 0 := keys.1
      simp only [Exports, size, ↓reduceIte] at exports ⊢
      obtain ⟨u, hu, val⟩ := exports
      obtain ⟨free, opaqueKey⟩ := keys.2 i c x name
      have value := (opaque_value (fresh_at _) f C free hu opaqueKey ⟨_, m⟩ hn).2
      let _ := v.types
      refine ⟨u, hu, fun δ xs => ?_⟩
      exact (congrArg (fun op => Curried.uncurry δ _ _ op xs) (congrFun (eq_of_heq value) δ)).trans (val δ xs)

public theorem pinned_datatype (certificate : Reconstruction.Whole.Datatypes.law g x) (has : installs f = true) :
    inputLaw pinned (datatypeMeaning g) x := by
  apply (pinned_input_iff x _ has).mpr
  obtain ⟨ht, eq, ds, decl, a, pub, ha⟩ := certificate (.id v)
  refine ⟨ht, eq, ds, decl, a, pub, ?_⟩
  cases a <;> exact ha

end Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
