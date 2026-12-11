module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Syntax
public import Silmaril.Logic.Lem.ToHOL.Shared.Rows

/-! # The shared sequents express the original equations and claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared
open Core
open Development.Target (hol)
open Elaboration (Build)
open Institution.Metatheory.HOL (room)

export Lem.ToHOL.Shared (equations_eq goals_eq solves_iff goal_iff)

variable {t reg w fs} {b : Build t reg w fs} (g : Ground b)

theorem source_eq (i : Site b) : (row g i).source = i.val.2.source := by
  rcases i with ⟨⟨n, x⟩, h⟩
  cases (show n = 0 from g _ h); rfl

universe u
variable [DecidableEq (Ref b.world.frag 0)] {M : Interpretation b.world.frag}
  {N : HOLLight.Model.{u} (layout g).sig}

/-- All locals are universally quantified, including higher-order arguments. -/
theorem sat_iff (R : Lem.ToHOL.Representation (binding g) M.terms Fin.elim0 N) (i : Site b) :
    (room (layout g).sign).Sat (.mk N) (sequent g i) ↔ Lem.ToHOL.family.holds M i.val.2.source := by
  rw [← source_eq g i, Lem.ToHOL.Shared.Row.holds_iff]
  exact (Lem.ToHOL.Shared.Batch.sat_iff (row g) R i).trans
    ⟨fun h δ => (show Fin.elim0 = δ from funext fun j => j.elim0) ▸ h, fun h => h _⟩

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
