module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Thms
public import Silmaril.Logic.Lem.Development.Targets.Equations.Sites.Thms
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Inputs

/-! # Indexed operations in an admissible HOL4 history -/

public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Proofs

open Lem
open Lem.Datatype (Header Group)
open Lem.Datatype.Indexed (Labels)
open Lem.Development (Contract InstallPolicy follow canExtend join)
open Lem.Development.Target (hol4 permitted permitted_iff)
open Lem.Standard.VerifiedTargets (Imports includeImports restore restore_free)

variable {H : Header} {G : Group H} {heads : H.Index → Core.TypeCtor} {L : Labels G heads}
  {w z : Elaboration.World} (V : Family.Supply)
  (e : Elaboration.Extension w z) (P : InstallPolicy) (C : Contract w.frag)

theorem history_iff (f : Core.Hom L.fragment z.frag) :
    (∀ X : Core.Interpretation z.frag, (hol4 V).Solves e X →
      permitted P e C (X.reduct (includeImports e)) →
      ∃ h : L.Realizes X.types, Builds f X h ∧ Laws f V X) ↔
    ∀ I, permitted P e C I →
      ∃ h : L.Realizes I.types, Builds f (restore e I) h ∧ Matches f (restore e I) h := by
  constructor
  · intro ok I hi
    have ha := ((hol4 V).admitted_iff P e C (restore e I)).mp ((permitted_iff P e C I).mp hi)
    obtain ⟨h, make, laws⟩ := ok (restore e I) ha.1 ha.2
    exact ⟨h, make, (laws_iff V make).mp laws⟩
  · intro ok X hs hi
    have eq : restore e (X.reduct (includeImports e)) = X := ((hol4 V).solves_iff e X).mp hs
    obtain ⟨h, make, hit⟩ := ok _ hi
    rw [← eq]
    exact ⟨h, make, (laws_iff V make).mpr hit⟩

theorem expand (I : Core.Interpretation (Imports e)) (allow : permitted P e C I)
    (f : Core.Hom L.fragment (Imports e)) (h : L.Realizes I.types)
    (basis : (I.reduct f).terms = h.model) :
    let X := restore e I
    let g := f.comp (includeImports e)
    X ∈ (follow P e C).admitted ∧ (hol4 V).Solves e X ∧ X.reduct (includeImports e) = I ∧
      (X.reduct g).terms = h.model ∧ Builds g X h ∧ Laws g V X := by
  intro X g
  have red := (restore_free e I).2
  have eq : X.reduct g = I.reduct f := congrArg (Core.Interpretation.reduct f) red
  have op : (X.reduct g).terms = h.model :=
    (eq_of_heq (Core.Interpretation.mk.inj eq).2).trans basis
  have adm := (permitted_iff P e C I).mp allow
  exact ⟨adm, ((hol4 V).admitted_iff P e C X).mp adm |>.1, red, op, of_reduct V op⟩

theorem installation_iff {u : Elaboration.World} {p : Elaboration.Primitives u}
    {enabled : u.rules.isSome} {pre : Elaboration.Extension w u} {post : Elaboration.Extension (u.install p) z}
    (cut : Lem.Standard.Denotation.Cut e pre ((Elaboration.Extension.install u p enabled).comp post))
    (f : Core.Hom L.fragment (u.install p).frag) :
    (∀ X : Core.Interpretation z.frag, (hol4 V).Solves e X →
      permitted P e C (X.reduct (includeImports e)) →
      ∃ h : L.Realizes X.types, Builds (f.comp post.hom) X h ∧ Laws (f.comp post.hom) V X) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P p).admitted →
      join M a ∈ canExtend P post Set.univ →
      ∃ h : L.Realizes M.types, Builds f (join M a) h ∧ Matches f (join M a) h := by
  let Q (N : Core.Interpretation (u.install p).frag) :=
    ∃ h : L.Realizes N.types, Builds f N h ∧ Matches f N h
  refine Iff.trans ?_ ((hol4 V).primitive_iff (Family.lower_modelExpansive V) P C cut (fun M a => Q (join M a)))
  refine forall_congr' fun X => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  change _ ↔ Q (join ((X.reduct post.hom).reduct .left) ((X.reduct post.hom).reduct .right).terms)
  erw [Development.join_reduct]
  exact exists_congr fun h => and_congr_right fun ok => laws_iff V ok

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Proofs
