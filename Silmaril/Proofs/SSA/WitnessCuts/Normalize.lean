module

public import Silmaril.Proofs.SSA.WitnessCuts.Core

@[expose] public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u v : RTm (model N) Γ l (.lab k)} {p q : Spine}

theorem erase (d : Path p L t u M) : Proven (.eqLab L t u M) := by
  induction d with
  | record a => exact a.derive
  | independent _ _ e => exact e.derive
  | refl a => exact a.reflLab
  | symm _ a => exact a.symmLab
  | trans _ _ a b => exact a.transLab b
  | sub _ h a => exact a.subEq h
  | narrow _ h a => exact a.narrowEqLab h
  | frame _ F a => exact a.frameEqLab F
  | effects _ h i a => exact a.effEqLab h i
  | fst _ a => exact a.congFst
  | snd _ a => exact a.congSnd
  | pair _ _ a b => exact a.congPair b
  | slet _ _ a b => exact a.congSletLab b
  | fix _ _ a b => exact a.congFix b

private theorem self (M : LTyR (model N) Γ k) : Inc M (cap M M) :=
  fun γ x => by rw [cap_at, Set.inter_self]

private theorem grades (h : M.set .none = V.set .none) : Inc V M := by
  intro γ x
  have f := congrArg (fun A => A.at γ x) h
  rw [LTyR.at_set, LTyR.at_set] at f
  exact f.ge

theorem normalize (d : Path p L t u M) : Core p t u (close M) := by
  induction d with
  | independent a b e => exact .independent a b (build (.narrowEqLab (build (.frameEqLab e .top)) (permit _)))
  | record d =>
    exact .record (Outer.step (.narrowEqLab (Outer.step (.frameEqLab d .top) trivial) (permit _)) trivial)
  | refl a =>
    exact .id (BasePreservation.Endpoints.label (fun _ _ _ _ b => b)
      ((a.reflLab.frameEqLab .top).narrowEqLab (permit _))).1
  | symm _ a => exact a.flip
  | trans _ _ a b => exact (a.cut b).restrict (self _)
  | sub _ h a => exact a.restrict (Inc.closed h.sound.1)
  | narrow _ _ a => exact a
  | frame _ F a => exact a.restrict (framed _ F)
  | effects _ _ i a => exact a.restrict (grades i).closed
  | fst _ a => exact .fst a (.id _)
  | snd _ a => exact .snd a (.id _)
  | pair _ _ a b => exact .pair a b (.id _)
  | slet _ c a b => exact .slet a b (demand (erase c)) (.id _)
  | fix _ c a b => exact .fix a b (demand (erase c)) (.id _)

end SSA.WitnessCuts.Proofs
