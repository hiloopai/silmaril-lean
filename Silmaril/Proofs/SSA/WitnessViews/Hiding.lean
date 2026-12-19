module

public import Silmaril.Proofs.SSA.WitnessViews.Round
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! # Apply the original equation at a visible key

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessViews.Proofs

open Ref Nom SSA.Std SepAlg HeapTypicality RecordSaturation RecordBasis BaseRuleRepair
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Z Y : sig.Ty}
  {l k : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {P : Assn (model N) (A :: Y :: Γ)} {R : Assn (model N) (A :: Z :: Γ)}
  {t u : RTm (model N) Γ l (.lab (.arr A))}
open SSA.BasePreservation.Escape (Proven)

/-- On visible footprints the argument itself can serve as key. -/
theorem of_visible (h : (hidden P).Entails ((hidden (visible P)).star .top)) : HasView P := by
  let R := (skip (hidden (visible P)) A).and (.pure (fun δ => δ.1.2 = δ.2)
    (fun π _ e => congrArg (π • ·) e))
  refine ⟨A, R, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ p q => p.2.symm.trans q.2
  · exact fun _ _ _ _ _ _ _ _ _ _ p q => p.2.trans q.2.symm
  · rintro γ z x w ⟨⟨y, p, s⟩, e⟩
    change z = x at e
    subst z
    exact ⟨y, p, s⟩
  · rintro ⟨γ, x⟩ w p
    obtain ⟨a, b, q, _, j⟩ := h _ p
    exact ⟨a, b, ⟨x, q, rfl⟩, trivial, j⟩

/-- A unit key suffices if the argument is already recoverable after hiding. -/
theorem entries_of_recoverable {B : LTyR (model N) (Y :: Γ) k}
    (f : BaseRecordEquality.Recoverable B.ex) : Entries B := by
  induction B with
  | top => trivial
  | prod _ _ ih ik => exact ⟨ih f.1, ik f.2⟩
  | arr A P _ =>
    refine ⟨.unit, skip (hidden P) .unit, fun δ => f δ.1, ?_, ?_, ?_⟩
    · rintro _ _ _ _ _ _ ⟨⟩ ⟨⟩ _ _ _ _
      rfl
    · rintro γ z x w ⟨y, p⟩
      refine ⟨y, p, ?_⟩
      rw [supp_punit z]
      exact Finset.empty_subset _
    · exact fun _ w h => ⟨w, emp, ⟨(), h⟩, trivial, join_emp w⟩

theorem typed {t u : RTm (model N) Γ l (.lab k)} (d : Proven (.eqLab L t u M)) :
    TypedEquation (specs N) (effects N) L t u M :=
  let a := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  ⟨a.1, a.2, d⟩

/-- Reuse the entire premise without opening it under the argument binder. -/
theorem on_view (d : EqAt L.wk t.wk u.wk P) (f : Reads R) (g : Reads (WitnessPackets.swap R))
    (h : Exposes R P) : EqAt L t u (hidden R) := by
  let K := ((liftView R Y).and (skip P Z)).ex
  have a : Proven (.lab .part (arr P) (view R).wk (arr K)) := by
    rw [view_wk]
    exact view_lab (R := liftView R Y) (fun δ => f (δ.1.1, δ.2)) (fun _ _ p => p)
  have b : EqAt L.wk (RTm.slet t (view R)).wk (RTm.slet u (view R)).wk K :=
    d.congSletLab a.reflLab
  have expose : R.ex.Entails (hidden (visible K)) := by
    rintro ⟨γ, z⟩ w ⟨x, p⟩
    obtain ⟨y, q, s⟩ := h γ z x w p
    exact ⟨y, ⟨x, p, q⟩, s⟩
  have closed : (hidden K).Entails ((hidden (visible K)).star .top) := by
    rintro ⟨γ, z⟩ w ⟨_, x, p, _⟩
    exact ⟨w, emp, expose _ ⟨x, p⟩, trivial, join_emp w⟩
  have back : R.ex.Entails (hidden K) := by
    rintro δ w p
    obtain ⟨y, q, _⟩ := expose δ p
    exact ⟨y, q⟩
  have e := (ex_of_visible (t := .slet t (view R)) (u := .slet u (view R)) (typed b) closed).equation
  have eq : EqAt L (.slet t (view R)) (.slet u (view R)) R.ex :=
    .subEq e (.arr back (Fx.le_refl _))
  have sub : SubD (arr (hidden P)) (arr (hidden R)) := by
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨γ, x⟩ w ⟨z, r⟩
    obtain ⟨y, p, _⟩ := h γ z x w r
    exact ⟨y, p⟩
  have p := typed d
  have ht := (Der.exLab p.left).subLab sub
  have hu := (Der.exLab p.right).subLab sub
  have v := view_type f
  exact BaseRecordEquality.cancel_encoding ht hu (.sletLab .stoup v) (send_lab g)
    (restore f g) (.sletLab ht v) (.sletLab hu v) eq

theorem ex_arrow (d : EqAt L.wk t.wk u.wk P) (h : HasView P) : EqAt L t u (hidden P) := by
  obtain ⟨Z, R, f, g, a, b⟩ := h
  have p := typed d
  exact of_framed (Der.exLab p.left) (Der.exLab p.right) (on_view d f g a) (fun γ x => b (γ, x))

private theorem forget_ex (B : LTyR (model N) (Y :: Γ) k) :
    (B.set .none).ex = B.ex.set .none := by
  induction B with
  | top => rfl
  | arr => rfl
  | prod _ _ ih ik => exact congrArg₂ LTyR.prod ih ik

theorem ex {t u : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (Y :: Γ) k}
    (d : Proven (.eqLab L.wk t.wk u.wk B)) (h : Entries B) : Proven (.eqLab L t u B.ex) := by
  have p := typed d
  have ht := Der.exLab p.left
  have hu := Der.exLab p.right
  rw [forget_ex] at ht hu
  clear p
  induction B with
  | top => exact (Der.topEta ht .top).transLab (Der.topEta hu .top).symmLab
  | prod a b ih ik =>
    apply BaseRecordEquality.record_ext ht hu
    · exact ih d.congFst h.1 ht.fst hu.fst
    · exact ik d.congSnd h.2 ht.snd hu.snd
  | arr A P φ =>
    have w : EqAt L.wk t.wk u.wk P := .effEqLab d rfl rfl
    exact .effEqLab (ex_arrow w h) rfl rfl

end SSA.WitnessViews.Proofs
