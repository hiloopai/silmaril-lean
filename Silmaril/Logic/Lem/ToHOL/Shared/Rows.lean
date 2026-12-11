module

public import Silmaril.Logic.Lem.ToHOL.Shared.Defs
import Silmaril.Proofs.Logic.Lem.ToHOL.Shared.Rows

/-! # The shared sequents express the original equations and claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToHOL.Shared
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

variable {F : Fragment} {n : Nat} {l : Layout n}

theorem Row.holds_iff (x : Row F n) (M : Interpretation F) :
    Lem.ToHOL.family.holds M x.source ↔ ∀ δ, x.At M δ := by
  cases x with
  | goal p => exact Lem.ToHOL.sat_iff M p.close
  | equation p q => exact Lem.ToHOL.equation_holds_iff M p q

universe u
theorem Row.sat_iff [DecidableEq (Ref F n)] {B : Binding F l} {M : Interpretation F} {δ : TyEnv n}
    {N : HOLLight.Model.{u} l.sig} (R : Representation B M.terms δ N)
    (x : Row F n) (ht hr) :
    (room l.sign).Sat (.mk N) (x.sequent B ht hr) ↔ x.At M δ :=
  Proofs.row_iff R x ht hr

variable {xs : List (Entry F)} (get : {i // i ∈ xs} → Row F n)
  [DecidableEq (Ref F n)] {M : Interpretation F} {δ : TyEnv n}
  {N : HOLLight.Model.{u} (Batch.layout get).sig}

theorem Batch.sat_iff (R : Representation (Batch.binding get) M.terms δ N) (i : {i // i ∈ xs}) :
    (room (Batch.layout get).sign).Sat (.mk N) (Batch.sequent get i) ↔ (get i).At M δ :=
  Row.sat_iff R _ _ _

end Silmaril.Logic.Lem.ToHOL.Shared
