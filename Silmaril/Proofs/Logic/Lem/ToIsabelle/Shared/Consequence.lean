module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Rooms

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared.Proofs
open Core
open Elaboration (Build)
open Development (InstallPolicy linked Contract installs)
open Development.Target (hol)

variable {t reg w fs} (b : Build t reg w fs) (P : InstallPolicy) (C : Contract w.frag)
  (ordinary : installs b.files.extension = false)

include ordinary in
theorem consequence (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      (room b C).Entails (laws b ∪ goalSite b '' ps) (goalSite b q) := by
  constructor
  · intro h M hm
    have eqs := (solves_iff b M.as.val).mp (fun i hi => hm i (.inl hi))
    have adm := (hol.no_install_iff P _ C _ ordinary).mpr ⟨eqs, M.as.property⟩
    refine (goal_iff b _ q).mpr (h ⟨M.as.val, adm⟩ ?_)
    rintro _ ⟨p, hp, rfl⟩
    exact (goal_iff b _ p).mp (hm _ (.inr ⟨p, hp, rfl⟩))
  · intro h M hm
    obtain ⟨eqs, initial⟩ := (hol.no_install_iff P _ C _ ordinary).mp M.property
    refine (goal_iff b _ q).mp (h (.mk ⟨M.val, initial⟩) ?_)
    rintro i (hi | ⟨p, hp, rfl⟩)
    · exact (solves_iff b M.val).mpr eqs i hi
    · exact (goal_iff b _ p).mpr (hm _ ⟨p, hp, rfl⟩)

variable {b C} {g : Ground b} [DecidableEq (Ref b.world.frag 0)] (a : Readback C g)

include ordinary in
theorem admitted_iff (N : ((Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign).Mod) :
    (a.read N.obj.as.object).val ∈ (linked b P C).contract.admitted ↔
      N ∈ ((Isabelle.rooms Isabelle.HOL.Native.theory).obj (layout g).sign).modelsOf (presentation g).axioms := by
  let M := a.read N.obj.as.object
  have e := hol.no_install_iff P _ C M.val ordinary
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    exact (a.native.sat N i).mpr ((solves_iff b M.val).mpr (e.mp h).1 i hi)
  · intro h
    refine e.mpr ⟨(solves_iff b M.val).mp ?_, M.property⟩
    exact fun i hi => (a.native.sat N i).mp (h _ ⟨i, hi, rfl⟩)

include a ordinary in
theorem outcomes_iff (yes : Set (Goal b)) :
    (∃ M : (linked b P C).Model, ∀ q : Goal b, q.val.sentence.holds M.val ↔ q ∈ yes) ↔
      ∃ N ∈ ((Isabelle.rooms.{0} Isabelle.HOL.Native.theory).obj (layout g).sign).modelsOf
          (presentation g).axioms, ∀ q : Goal b, Isabelle.Pure.Valid N.obj.as (judgment g (goalSite b q)) ↔ q ∈ yes := by
  constructor
  · rintro ⟨M, h⟩
    exact ⟨expand g M.val, expand_admitted g P C M, fun i =>
      (expand_sat g M.val (goalSite b i)).trans ((goal_iff b M.val i).trans (h i))⟩
  · rintro ⟨N, hn, h⟩
    let M := (a.read N.obj.as.object).val
    exact ⟨⟨M, (admitted_iff P ordinary a N).mpr hn⟩, fun i =>
      (goal_iff b M i).symm.trans ((a.native.sat N (goalSite b i)).symm.trans (h i))⟩

include a ordinary in
theorem consistent :
    ∃ M : (linked b P C).Model,
      expand g M.val ∈ ((Isabelle.rooms Isabelle.HOL.Native.theory).obj (layout g).sign).modelsOf
        (presentation g).axioms := by
  let old := a.base.reduct b.files.extension.hom
  have h : old ∈ C.admitted := a.free _ (fun _ _ _ _ => rfl)
  obtain ⟨M, _⟩ := (Development.no_install_bijective P _ C ordinary).2 ⟨old, h⟩
  exact ⟨M, expand_admitted g P C M⟩

end Silmaril.Logic.Lem.ToIsabelle.Shared.Proofs
