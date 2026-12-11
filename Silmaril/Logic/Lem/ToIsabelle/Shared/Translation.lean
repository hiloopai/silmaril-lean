module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Syntax
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Shared.Translation

/-! # The shared sequents express the original equations and claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared
open Core
open Development.Target (hol)
open Elaboration (Build)
open Institution.Metatheory.HOL (room)

variable {t reg w fs} (b : Build t reg w fs)

theorem equations_eq :
    (collect b).equations.map (fun x => (x.1, x.2.2.source)) = hol.equations b.files.extension :=
  Proofs.equations_eq b

theorem goals_eq :
    (collect b).goals.map (fun x => (x.1, x.2.2.source)) = Development.Target.goals Lem.ToHOL.lower b := by
  rw [collect, Development.Target.Compilation.compile, List.map_map]
  rfl

theorem solves_iff (M : Interpretation b.world.frag) :
    (∀ i ∈ laws b, Lem.ToHOL.family.holds M i.val.2.source) ↔ hol.Solves b.files.extension M :=
  Proofs.solves_iff b M

theorem goal_iff (M : Interpretation b.world.frag) (q : Goal b) :
    Lem.ToHOL.family.holds M (goalSite b q).val.2.source ↔ q.val.sentence.holds M :=
  Lem.ToHOL.sat_iff M q.val.sentence

variable {b} (g : Ground b)

theorem source_eq (i : Site b) : (row g i).source = i.val.2.source := by
  rcases i with ⟨⟨n, x⟩, h⟩
  cases (show n = 0 from g _ h); rfl

universe u
variable [DecidableEq (Ref b.world.frag 0)] {M : Interpretation b.world.frag}
  {N : HOLLight.Model.{u} (layout g).sig}

/-- All locals are universally quantified, including higher-order arguments. -/
theorem sat_iff (R : Lem.ToHOL.Representation (binding g) M.terms Fin.elim0 N) (i : Site b) :
    (room (layout g).sign).Sat (.mk N) (sequent g i) ↔ Lem.ToHOL.family.holds M i.val.2.source := by
  rw [← source_eq g i]
  exact Proofs.row_iff R _ _ _

theorem valid_iff (R : Lem.ToHOL.Representation (binding g) M.terms Fin.elim0 N) (i : Site b) :
    Isabelle.Pure.Valid (Isabelle.HOL.expand N) (judgment g i) ↔ Lem.ToHOL.family.holds M i.val.2.source :=
  (Isabelle.HOL.translate_valid _ rfl _).trans (sat_iff g R i)

/-- One native model for every job and premise, before assuming any claim. -/
noncomputable def expand (M : Interpretation b.world.frag) :
    ((Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign).Mod :=
  Isabelle.Logics.HOL.expand ((binding g).model M.terms Fin.elim0)

theorem expand_sat (M : Interpretation b.world.frag) (i : Site b) :
    Isabelle.Pure.Valid (expand g M).obj.as (judgment g i) ↔ Lem.ToHOL.family.holds M i.val.2.source :=
  valid_iff g ((binding g).representation M.terms Fin.elim0) i

theorem expand_admitted (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (X : (Development.linked b P C).Model) :
    expand g X.val ∈ ((Isabelle.rooms Isabelle.HOL.Native.theory).obj (layout g).sign).modelsOf
      (presentation g).axioms := by
  rintro _ ⟨i, hi, rfl⟩
  exact (expand_sat g X.val i).mpr ((solves_iff b _).mpr ((hol.admitted_iff P _ C _).mp X.property).1 i hi)

end Silmaril.Logic.Lem.ToIsabelle.Shared
