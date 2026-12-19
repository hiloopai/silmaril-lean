module

public import Silmaril.Proofs.SSA.WitnessElimination.TableCore
import Silmaril.Proofs.SSA.WitnessElimination.Fibers
import Silmaril.SSA.TypedCompleteness.Thms
import Silmaril.SSA.HandlerChains.Thms
import Silmaril.SSA.RecordBasis.Witness.Thms

/-! Apply the released exit retraction to typed clients of an extended
region table in Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Table.Proofs
open Ref SSA.Std RecordBasis RecordSaturation BaseRuleRepair HandlerChains HeapTypicality TypedCompleteness
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A C Y : sig.Ty} {l k : sig.LTy}
    {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}
    {T : Specs (model N)}
local notation "D" => Der (extended T) (effects N)
local notation "TE" => TypedEquation (extended T) (effects N)

-- No substitution in client derivations. These are syntax identities.
private theorem rename {p : sig.CTy} (v : LTm sig Γ l p) (ρ : Ren Γ Δ) :
    (realize (model N) v).ren ρ = realize (model N) (v.ren ρ) := by
  induction v generalizing Δ <;> simp! only [*]

private theorem plug {p : sig.CTy} (v : LTm sig Γ l p) (s : Lbl sig Γ k l) :
    (realize (model N) v).ssubst (realize (model N) s) = realize (model N) (v.ssubst s) := by
  induction v <;> simp! only [LTm.wk, RTm.wk, rename, *]

private theorem wk_stoup : (RTm.stoup : RTm (model N) Γ l (.lab l)).wk (A := A) = .stoup := rfl

private theorem ident {p : sig.CTy} (v : RTm (model N) Γ l p) : v.ssubst .stoup = v := by
  induction v <;> simp! only [wk_stoup, *]

private theorem single_wk : (single t).wk (A := Y) = single t.wk := by
  change RTm.slet ((realize (model N) (LTm.unpack l .stoup)).ren Ren.wk) t.wk = _
  rw [rename, LTm.unpack_ren]
  rfl

private theorem round (d : D (.lab .part L t M)) :
    D (.eqLab (L.set .one) (.slet (realize (model N) (LTm.pack l .stoup)) (single t)) t M) := by
  let K := L.set .one
  have a := d.narrowLab (SubD.set_one L)
  have e := unpack_pack (Sg := specs N) K
  have ty := Der.eqEffectLab (WitnessElimination.Proofs.typed e).left (LTyR.set_set ..) e .stoup
  have enc := Der.sletLab (typed_pack L) (Der.sletLab (typed_unpack L) a)
  have p : (single t).ssubst (realize (model N) (LTm.pack l .stoup)) =
      .slet (realize (model N) (LTm.unpack l (LTm.pack l .stoup))) t := by
    change RTm.slet ((realize (model N) (LTm.unpack l .stoup)).ssubst
      (realize (model N) (LTm.pack l .stoup))) t = _
    rw [plug, LTm.unpack_ssubst, LTm.stoup_ssubst]
  have g := Der.stoupBetaLab (s := single t) enc (p.symm ▸ (extend T ty).sletLab a)
  rw [p] at g
  have i : D (.eqLab K (.slet .stoup t) (t.ssubst .stoup) M) :=
    .stoupBetaLab (.sletLab .stoup a) (by rwa [ident])
  rw [ident] at i
  exact g.transLab (((extend T e).congSletLab a.reflLab).transLab i)

private theorem packed {B : LTyR (model N) (Y :: Γ) k} (d : TE L.wk t.wk u.wk B) :
    TE (LTyR.arr (I := model N) (Γ := Γ) l.erase .top .one).wk (single t).wk (single u).wk B := by
  rw [single_wk, single_wk]
  have s : SubD (LTyR.arr (I := model N) (Γ := Γ) l.erase .top .one).wk
      (tagged (L.wk (A := Y))) := .arr (fun _ _ _ => trivial) (Fx.le_refl _)
  have h := ((typed_unpack (m := .part) (Sg := extended T) L.wk).narrowLab s).subLab (SubD.set_one _)
  exact ⟨h.sletLab d.left, h.sletLab d.right, h.reflLab.congSletLab d.equation⟩

private theorem reflect (a : D (.lab .part L t (M.set .none))) (b : D (.lab .part L u (M.set .none)))
    (e : D (.eqLab (.arr l.erase .top .one) (single t) (single u) M)) : D (.eqLab L t u M) := by
  have h := (typed_unpack (m := .part) (Sg := extended T) L).subLab (SubD.set_one L)
  have eq := change_exits (h.sletLab a) (h.sletLab b) e
  have s := (typed_pack (m := .part) (Sg := extended T) L).reflLab.congSletLab
    (eq.effEqLab rfl (LTyR.set_set M .none .none).symm)
  exact ((round a).symmLab.transLab (s.transLab (round b))).effEqLab (LTyR.set_set ..) (LTyR.set_set ..)

private theorem leaves {B : LTyR (model N) (Y :: Γ) k}
    {v w : RTm (model N) Γ (.arr C) (.lab k)}
    (ok : ¬ Test T Γ Y) (d : TE (LTyR.arr (I := model N) (Γ := Γ) C .top .one).wk v.wk w.wk B) :
    D (.eqLab (.arr C .top .one) v w B.ex) := by
  have a := Der.exLab d.left
  have b := Der.exLab d.right
  rw [WitnessElimination.Proofs.forget_ex] at a b
  induction B with
  | top => exact (Der.topEta a .top).transLab (Der.topEta b .top).symmLab
  | prod _ _ r s =>
    apply BaseRecordEquality.record_ext a b
    · exact r ⟨d.left.fst, d.right.fst, d.equation.congFst⟩ a.fst b.fst
    · exact s ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩ a.snd b.snd
  | arr A P φ =>
    by_contra no
    obtain ⟨R, sub, hb, o⟩ := witness_basis P
    have e := shrink sub ⟨d.left, d.right, d.equation.effEqLab rfl rfl⟩
    apply ok
    refine ⟨C, A, v, w, R, hb.symm ▸ basis_antichain _, o, e, fun es r => ?_⟩
    have eq := (core_iff e es).mpr r
    rw [hb] at eq
    exact no (of_framed a b eq (fun γ x => basis_covers (hidden P) (γ, x)))

theorem failure_iff : Failure T Γ Y ↔ Test T Γ Y := by
  constructor
  · rintro ⟨l, k, L, t, u, B, d, f⟩
    by_contra ok
    exact f.fails (reflect f.left f.right (leaves ok (packed d)))
  · rintro ⟨C, A, t, u, P, _, _, d, bad⟩
    refine ⟨_, _, _, _, _, _, d, Der.exLab d.left, Der.exLab d.right, ?_⟩
    exact fun e => bad [] ((core_iff d []).mp e)

end SSA.WitnessElimination.Table.Proofs
