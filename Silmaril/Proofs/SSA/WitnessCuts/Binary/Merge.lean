module

public import Silmaril.Proofs.SSA.WitnessCuts.Binary.Rebuild
public import Silmaril.SSA.WitnessCuts.Binary.Defs
public import Silmaril.Proofs.SSA.WitnessCuts.Normalize

/-! Intersect along each individual chain, then unite corresponding
domains across two independent proofs of the same equation. -/

@[expose] public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation Binary

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)} {p q : Spine}

private theorem beta (h : LabBeta t u) : Compare t u M :=
  fun _ a b => (BasePreservation.Endpoints.lab_beta_iff (fun _ _ _ _ x => x) h).mpr ⟨a.at_exit, b.at_exit⟩

theorem merge (h : Match p q t u) (a : Core p t u M) (b : Core q t u V) : Compare t u (M.meet V) := by
  induction h with
  | same => exact Compare.refl
  | ordinary e => exact fun _ d _ => (record_of_leqv e d.at_exit).derive
  | beta e => exact beta e
  | revBeta e => exact Compare.flip (beta e)
  | record =>
    cases a with
    | id => exact Compare.refl
    | record f =>
      cases b with
      | id => exact Compare.refl
      | record g => exact fun i _ _ => limit_eq (meet_record f g) i
  | fst _ ih =>
    cases a with
    | id => exact Compare.refl
    | fst c i =>
      cases b with
      | id => exact Compare.refl
      | fst d j => exact Compare.restrict (Compare.fst (ih c d)) (i.union j)
  | snd _ ih =>
    cases a with
    | id => exact Compare.refl
    | snd c i =>
      cases b with
      | id => exact Compare.refl
      | snd d j => exact Compare.restrict (Compare.snd (ih c d)) (i.union j)
  | pair _ _ ih ik =>
    cases a with
    | id => exact Compare.refl
    | pair c d i =>
      cases b with
      | id => exact Compare.refl
      | pair f g j => exact Compare.restrict (Compare.pair (ih c f) (ik d g)) (i.union j)
  | slet _ _ h ih ik =>
    cases a with
    | id => exact Compare.refl
    | slet c d e i =>
      cases b with
      | id => exact Compare.refl
      | slet f g y j => exact Compare.restrict (Compare.slet (ih c f) (ik d g) (e.union y) h) (i.union j)
  | fix _ _ h ih ik =>
    cases a with
    | id => exact Compare.refl
    | fix c d e i =>
      cases b with
      | id => exact Compare.refl
      | fix f g y j => exact Compare.restrict (Compare.fix (ih c f) (ik d g) (e.union y) h) (i.union j)

theorem match_flip (h : Match p q t u) : Match p q u t := by
  induction h with
  | same => exact .same
  | ordinary e => exact .ordinary e.symm
  | beta e => exact .revBeta e
  | revBeta e => exact .beta e
  | record => exact .record
  | fst _ a => exact .fst a
  | snd _ a => exact .snd a
  | pair _ _ a b => exact .pair a b
  | slet _ _ h a b => exact .slet a b (h.imp Eq.symm Or.symm)
  | fix _ _ h a b => exact .fix a b h.symm

theorem from_left (d : Core p t u M) (x : p = spine t) (a : p.clients t) : Match p p t u := by
  induction d with
  | id => exact .same
  | record => exact .record
  | @independent _ _ s => cases s <;> cases x
  | fst _ _ i => exact .fst (i (Spine.fst.inj x) a)
  | snd _ _ i => exact .snd (i (Spine.snd.inj x) a)
  | pair _ _ _ i j =>
    obtain ⟨y,z⟩ := Spine.pair.inj x
    exact .pair (i y a.1) (j z a.2)
  | slet _ _ _ _ i j =>
    obtain ⟨y,z⟩ := Spine.slet.inj x
    exact .slet (i y a.1) (j z a.2.1) (.inr (.inl a.2.2))
  | fix _ _ _ _ i j =>
    obtain ⟨y,z⟩ := Spine.fix.inj x
    exact .fix (i y a.1) (j z a.2.1) (.inl a.2.2)

end SSA.WitnessCuts.Proofs
