module

public import Silmaril.Proofs.SSA.WitnessCuts.Binary.Merge

/-! Normalize original identity simulations alongside fix congruences. -/

public noncomputable section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation Binary
open Conservativity.Sequential (embed)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)} {p q : Spine}

theorem deriveChain (d : Chain p L t u M) : Proven (.eqLab L t u M) := by
  induction d with
  | path a => exact a.derive
  | sim a b m c e g =>
    exact .fixSim (h := .stoup) (φh := .one) (.inl trivial) a b m c e g.derive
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

/-- Invert the whole left typing to find an actual domain of the
seed. Track back edges using the independent single-round typing. -/
private theorem normalizeSim {B : LTyR (model N) Γ j} {s : RTm (model N) Γ l (.lab j)}
    {r : Lbl sig Γ (.prod j k) k} {v : RTm (model N) Γ (.prod j k) (.lab k)} {m : Mode} {φ : Fx}
    (d : Proven (.lab m ((B.prod M).set .one) (embed (model N) r) (M.set φ)))
    (a : Proven (.lab .part L (.fix s (embed (model N) r)) M))
    (g : Outer RecordRule (.eqLab (.prod B V) (rewire (embed (model N) r)) v M)) :
    Core (.fix p .leaf) (.fix s (embed (model N) r)) (.fix s v) (close M) := by
  have h : Checks (.prod B M) (embed (model N) r) M := by
    simpa only [Checks, Types, LTyR.set_set] using Checks.of_der d
  have e : Outer RecordRule (.eqLab (anyExit N Γ (.prod j k)) (embed (model N) r) v M) :=
    Outer.step (.transLab (reassemble r h.allow.at_exit) (Outer.step (.narrowEqLab g (permit _)) trivial)) trivial
  obtain ⟨D, I, i, x, y⟩ := (Checks.of_der (a.frameLab .top)).inspect
  have t := (y.input i).fits
  have u := (demand (h.at_exit.reflLab.effEqLab rfl (LTyR.set_set M ..))).first
  have f : Fits (.prod D (close M)) (embed (model N) r) (close M) := by
    intro γ z w hz
    refine ⟨(t γ z w hz).1, fun a b c => ?_⟩
    cases a with
    | inl _ => exact (t γ z w hz).2 _ b c
    | inr _ => exact (u γ z w hz).2 _ b c
  have eq := (demand e.derive).agree
  exact .fix (.id x.allow.at_exit) (normalize (.record e)) ⟨eq, f, f.transfer eq⟩ (.id _)

private theorem normalizeChain (d : Chain p L t u M) : Core p t u (close M) := by
  induction d with
  | path a => exact normalize a
  | sim a _ _ c _ g => exact normalizeSim a c g
  | symm _ a => exact a.flip
  | trans _ _ a b => exact (a.cut b).restrict ((Inc.id _).cap (.id _))
  | sub _ h a => exact a.restrict (Inc.closed h.sound.1)
  | narrow _ _ a => exact a
  | frame _ F a => exact a.restrict (framed _ F)
  | effects _ _ i a =>
    apply a.restrict
    apply Inc.closed
    intro γ x
    have h := congrArg (fun Z => Z.at γ x) i
    rw [LTyR.at_set, LTyR.at_set] at h
    exact h.ge
  | fst _ a => exact .fst a (.id _)
  | snd _ a => exact .snd a (.id _)
  | pair _ _ a b => exact .pair a b (.id _)
  | slet _ c a b => exact .slet a b (demand (deriveChain c)) (.id _)
  | fix _ c a b => exact .fix a b (demand (deriveChain c)) (.id _)

theorem combine {H : LTyR (model N) Γ l} (d : Chain p L t u M) (e : Chain q K t u V)
    (h : Match p q t u) (i : Inc L H) (j : Inc K H) : Proven (.eqLab H t u (M.meet V)) := by
  obtain ⟨a, b⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ x => x) (deriveChain d)
  obtain ⟨c, f⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ x => x) (deriveChain e)
  have x := ((Checks.of_types a).output i).union ((Checks.of_types c).output j)
  have y := ((Checks.of_types b).output i).union ((Checks.of_types f).output j)
  have eq := merge h (normalizeChain d) (normalizeChain e) ((into M).union (into V)) x.allow y.allow
  exact change_exits x.at_exit y.at_exit eq

theorem automatic (d : Outer Congruence (.eqLab L t u M)) (e : Outer Congruence (.eqLab L t u V))
    (h : (spine t).clients t ∨ (spine u).clients u) : Proven (.eqLab L t u (M.meet V)) := by
  obtain ⟨i,a⟩ := WitnessCuts.align d
  have b := (WitnessCuts.align e).2
  have g := normalize a
  refine combine (.path a) (.path b) ?_ (.id _) (.id _)
  exact h.elim (from_left g rfl) (fun x => match_flip (from_left g.flip i (i.symm ▸ x)))

end SSA.WitnessCuts.Proofs
