module

public import Silmaril.SSA.ThreadLaws.Commute.Defs

/-! New derivations for Neel Krishnaswami's *SSA v2*, §4.12.
The use of frame and then follows his `CDer.par_of_join` in
`lean/SSA/Conc/MetaDerived.lean` at `80df7eaef18731316a51ccf036a32b6eb662b033`. -/

public section

namespace SSA.Ref.ThreadLaws.Commute

open Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {A B : S.Ty}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {P Q : FmlIn T Γ} {D : CAssn T Γ} {U : CAssn T (A :: Γ)}
  {c : CTm T Γ (.arr .unit) .reg} {d : CTm T Γ (.arr A) .reg}
  {r : CTm T (A :: Γ) l .reg} {εc εd : 𝓔.E Γ} {εr : 𝓔.E (A :: Γ)} {φ ψ : Fx}

/-- The exit of `d` may always be used with an arbitrary continuation by
forgetting effect predicates. `inhale` here is an effect bound only. -/
theorem seq_prefix (hd : CDer Sg 𝓔 Ax (.reg .part (.arr A U ψ) d D εd)) (δ : Fx) :
    CDer Sg 𝓔 Ax (.reg .part (.arr A U δ) d D (𝓔.seq εd 𝓔.inhale)) := by
  refine .narrowReg .part (.thenReg .part hd 𝓔.inhale) (.arr (fun _ => subset_rfl) ?_)
  exact (Fx.le_iff.2 fun π h => (𝓔.not_inhale π (𝓔.has_fx.1 h)).elim).trans
    (Fx.both_le_right _ _)

theorem seq_reg (hd : CDer Sg 𝓔 Ax (.reg .part (.arr A U ψ) d D εd))
    (hr : CDer Sg 𝓔 Ax (.reg .part L.wk r U εr)) :
    CDer Sg 𝓔 Ax (.reg .part L (.slet (.lam r) d) D (𝓔.seq εd 𝓔.inhale)) :=
  .sletReg .part (.lam .part hr) (seq_prefix hd _)

/-- Derive the child judgment by framing the obligation token. -/
theorem child {μ : Mode} (hc : CDer Sg 𝓔 Ax (.reg μ (.arr .unit Q.wk.assn φ) c P.assn εc)) :
    CDer Sg 𝓔 Ax (.reg μ (.arr .unit ((obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
      ((obsA T Γ Q.lv ∅).star P.assn) εc) := by
  rw [Std.star_comm (obsA T (.unit :: Γ) _ _), Std.star_comm (obsA T Γ _ _)]
  exact .frameReg μ hc (obsA T Γ Q.lv ∅)

/-- Frame a region on the left, with a postcondition depending on the result. -/
theorem frame_left (hd : CDer Sg 𝓔 Ax (.reg .part (.arr A U ψ) d D εd)) (F : CAssn T Γ) :
    CDer Sg 𝓔 Ax (.reg .part (.arr A (F.wk.star U) ψ) d (F.star D) εd) := by
  rw [Std.star_comm F.wk, Std.star_comm F]
  exact .frameReg .part hd F

/-- Type the unbound unit sequence after framing the child's part. -/
theorem unit_seq (hlaw : CLaw.SubstClosed 𝓔 Ax)
    (hc : CDer Sg 𝓔 Ax (.reg .part (.arr .unit Q.wk.assn φ) c P.assn εc))
    {k : CTm T Γ l .reg} (hk : CDer Sg 𝓔 Ax (.reg .part L k (Q.assn.star D) εd)) :
    CDer Sg 𝓔 Ax (.reg .part L (.slet (.lam k.wk) c) (P.assn.star D) (𝓔.seq εc 𝓔.inhale)) :=
  seq_reg (.frameReg .part hc D) (hk.wk_reg hlaw .unit)

theorem immediate (hlaw : CLaw.SubstClosed 𝓔 Ax) (hP : ∀ γ, Precise T.sem (P.at γ))
    (hc : CDer Sg 𝓔 Ax (.reg .part (.arr .unit Q.wk.assn φ) c P.assn εc))
    {k : CTm T Γ l .reg} (hk : CDer Sg 𝓔 Ax (.reg .part L k (Q.assn.star D) εd)) :
    CDer Sg 𝓔 Ax (.reg .part L (.fork P Q c (.join (.var .z) k.wk)) (P.assn.star D)
      (𝓔.seq 𝓔.fork (𝓔.par εc (𝓔.seq 𝓔.joinAny εd)))) := by
  refine CDer.forkBoth .part hP (fun h => nomatch h) (child hc) ?_
  refine .subEffectReg .part (.join (Q := Q.wk) (hk.wk_reg hlaw (.base T.tid))) ?_
  rw [𝓔.wk_eq (𝓔.seq _ _), 𝓔.subst_seq, 𝓔.subst_joinAny, ← 𝓔.wk_eq]
  exact 𝓔.seq_mono (𝓔.joinT_le_any _ _) (𝓔.le_refl _ _)

end SSA.Ref.ThreadLaws.Commute
