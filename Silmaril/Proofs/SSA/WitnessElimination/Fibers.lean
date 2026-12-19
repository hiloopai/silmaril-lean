module

public import Silmaril.SSA.WitnessElimination.Defs
public import Silmaril.SSA.BaseStructure.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! Finite syntactic witness elimination in Neel Krishnaswami's base calculus.
See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Proofs
open Ref Nom SSA.Std BaseStructure BaseRuleRepair RecordSaturation RecordBasis SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A Y : sig.Ty} {l k : sig.LTy}
  {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
  {P : Assn (model N) (A :: Y :: Γ)} {Sg : Specs (model N)} {E : EffAlg (model N)}

theorem drop (t : RTm (model N) Γ l (.lab k)) (σ : Subst Γ Δ) (v : Tm sig .pure Δ Y) :
    t.wk.subst (σ.cons v) = t.subst σ := by
  rw [wk_eq_subst, subst_subst]
  congr 1
  funext T x
  change (Tm.var (.s x) : Tm sig .pure (Y :: Γ) T).subst (σ.cons v) = σ x
  simp only [Tm.subst, Tm.up_pure]
  rfl

theorem fiber_at (e : Tm sig .pure Γ Y) (γ : (model N).env Γ) (x : (model N).ty A) :
    (fiber P e).sat (γ, x) = P.sat ((γ, (model N).val e γ), x) := by
  change P.sat ((model N).substEnv ((Subst.id Γ).cons e).lift (γ, x)) = _
  rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id]

theorem instance_eq (g : EffectSubst E) (e : Tm sig .pure Γ Y)
    (d : Der Sg E (.eqLab L.wk t.wk u.wk (.arr A P .none))) :
    Der Sg E (.eqLab L t u (.arr A (fiber P e) .none)) := by
  have hs (γ : (model N).env Γ) : supp (𝔸 := N) ((model N).substEnv ((Subst.id Γ).cons e) γ) = supp γ := by
    rw [Model.substEnv_cons, Model.substEnv_id, supp_cons_val]
  have a := der_subst g d ((Subst.id Γ).cons e) hs
  change Der Sg E (.eqLab (L.wk.substS ((Subst.id Γ).cons e)) (t.wk.subst ((Subst.id Γ).cons e))
    (u.wk.subst ((Subst.id Γ).cons e)) ((LTyR.arr A P .none).substS ((Subst.id Γ).cons e))) at a
  rw [LTyR.substS_wk_cons, LTyR.substS_id, drop, drop, RuleCorrespondence.subst_identity,
    RuleCorrespondence.subst_identity] at a
  apply a.subEq (.arr ?_ (Fx.le_refl _))
  rintro ⟨γ, x⟩
  change (fiber P e).sat (γ, x) ⊆ P.sat ((model N).substEnv ((Subst.id Γ).cons e) γ, x)
  rw [fiber_at, Model.substEnv_cons, Model.substEnv_id]

theorem typed {M : LTyR (model N) Γ k} {v w : RTm (model N) Γ l (.lab k)}
    (d : Der (specs N) (HeapTypicality.effects N) (.eqLab L v w M)) :
    TypedEquation (specs N) (HeapTypicality.effects N) L v w M :=
  let p := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  ⟨p.1, p.2, d⟩

private theorem sub {T U : Assn (model N) (A :: Γ)}
    (e : T.Entails U) (h : Der Sg E (.eqLab L t u (.arr A U .none))) :
    Der Sg E (.eqLab L t u (.arr A T .none)) :=
  h.subEq (.arr e (Fx.le_refl _))

-- Drop components with no seed. Use an observable cover, including at
-- tables where arbitrary unions have no known equational derivation.
theorem excise {H U S : Assn (model N) (A :: Γ)} (sub : U.Entails H)
    (a : Der Sg E (.lab .part L t (.arr A U .none))) (b : Der Sg E (.lab .part L u (.arr A U .none)))
    (good : Der Sg E (.eqLab L t u (.arr A (diff U (spread H S)) .none)))
    (rest : Der Sg E (.eqLab L t u (.arr A (U.and (spread H S)) .none))) :
    Der Sg E (.eqLab L t u (.arr A U .none)) := by
  let X := diff U (spread H S)
  let Z := U.and (spread H S)
  have side {V : Assn (model N) (A :: Γ)} (h : V.Entails U)
      (p : Der Sg E (.eqLab L t u (.arr A V .none))) : TypedEquation Sg E L t u (.arr A V .none) :=
    ⟨a.subLab (.arr h (Fx.le_refl _)), b.subLab (.arr h (Fx.le_refl _)), p⟩
  have split : BaseRecordEquality.ObservableCover X Z := by
    refine ⟨X, Z, fun _ _ p => p, fun _ _ p => p, fun _ _ p => p, ?_⟩
    rintro δ x z f g w ⟨q, no⟩ ⟨_, p, r, h, path⟩ i j
    exact no ⟨sub δ q, r, h, path.tail ⟨p, sub δ q, w, g, f, j, i⟩⟩
  have eq := BaseRecordEquality.meet_covered (M := .arr A X .none) (N := .arr A Z .none)
    split (side (fun _ _ p => p.1) good) (side (fun _ _ p => p.1) rest)
  refine eq.equation.subEq (.arr ?_ (Fx.le_none _))
  intro δ w q
  by_cases h : w ∈ (spread H S).sat δ
  · exact .inr ⟨q, h⟩
  · exact .inl ⟨q, h⟩

private theorem complete (g : EffectSubst E) (d : TypedEquation Sg E L.wk t.wk u.wk (.arr A P .none))
    (es : List (Tm sig .pure Γ Y))
    (h : Der Sg E (.eqLab L t u (.arr A (remaining P es) .none))) :
    Der Sg E (.eqLab L t u (.arr A (hidden P) .none)) := by
  have a : Der Sg E (.lab .part L t (.arr A (hidden P) .none)) := .exLab d.left
  have b : Der Sg E (.lab .part L u (.arr A (hidden P) .none)) := .exLab d.right
  induction es with
  | nil => exact sub (U := remaining P []) (fun _ _ z => ⟨z, by simp⟩) h
  | cons e es ih =>
    apply ih
    let X := diff (remaining P es) (missed P e)
    have covered : X.Entails ((fiber P e).star .top) := by
      intro δ w z
      by_contra no
      exact z.2 ⟨z.1.1, w, ⟨z.1.1, no⟩, .refl⟩
    have left : SubD (.arr A (hidden P) .none) (.arr A X .none) :=
      .arr (fun _ _ z => z.1.1) (Fx.le_refl _)
    have sub : (remaining P es).Entails (hidden P) := fun _ _ z => z.1
    apply excise (S := diff (hidden P) ((fiber P e).star .top)) sub
      (a.subLab (.arr sub (Fx.le_refl _))) (b.subLab (.arr sub (Fx.le_refl _)))
    · exact of_framed (a.subLab left) (b.subLab left)
        (instance_eq g e d.equation) (fun γ x => covered (γ, x))
    · refine h.subEq (.arr ?_ (Fx.le_refl _))
      rintro δ w ⟨z, test⟩
      exact ⟨z.1, fun v hv => (List.mem_cons.mp hv).elim (fun eq => eq ▸ test) (z.2 v)⟩

theorem remaining_iff (g : EffectSubst E) (d : TypedEquation Sg E L.wk t.wk u.wk (.arr A P .none))
    (es : List (Tm sig .pure Γ Y)) :
    Der Sg E (.eqLab L t u (.arr A (hidden P) .none)) ↔
      Der Sg E (.eqLab L t u (.arr A (remaining P es) .none)) :=
  ⟨sub (fun _ _ z => z.1), complete g d es⟩

theorem forget_ex (B : LTyR (model N) (Y :: Γ) k) :
    (B.set .none).ex = B.ex.set .none := by
  induction B with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem ex (g : EffectSubst E) {t u : RTm (model N) Γ l (.lab k)}
    {B : LTyR (model N) (Y :: Γ) k}
    (d : TypedEquation Sg E L.wk t.wk u.wk B) (ok : Covered B) :
    TypedEquation Sg E L t u B.ex := by
  have a := Der.exLab d.left
  have b := Der.exLab d.right
  rw [forget_ex] at a b
  refine ⟨a, b, ?_⟩
  induction B with
  | top => exact (Der.topEta a .top).transLab (Der.topEta b .top).symmLab
  | prod r s ih ik =>
    apply BaseRecordEquality.record_ext a b
    · exact ih ⟨d.left.fst, d.right.fst, d.equation.congFst⟩ ok.1 a.fst b.fst
    · exact ik ⟨d.left.snd, d.right.snd, d.equation.congSnd⟩ ok.2 a.snd b.snd
  | arr T W φ =>
    obtain ⟨es, empty⟩ := ok
    have sub : SubD (.arr T (hidden W) .none) (.arr T (remaining W es) .none) :=
      .arr (fun _ _ z => z.1) (Fx.le_refl _)
    have small := arrow_ext (a.subLab sub) (b.subLab sub) (Der.bot.conseq empty)
      (Der.bot.conseq empty) ((Der.botEq _ _).conseqEq empty)
    have big := complete g ⟨d.left, d.right, .effEqLab d.equation rfl rfl⟩ es small
    exact big.effEqLab rfl rfl

end SSA.WitnessElimination.Proofs
