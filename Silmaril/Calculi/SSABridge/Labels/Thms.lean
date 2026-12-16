module

public import Silmaril.Calculi.SSABridge.Labels.Defs
public import Silmaril.Calculi.SSABridge.Regions.Thms
public import Silmaril.Calculi.SSABridge.Equations.Thms
public import Silmaril.SSA.Krishnaswami.Trans.DEqv.Thms
import Silmaril.Proofs.Calculi.SSABridge.Labels

/-! # Neel Krishnaswami's λ_lab with packed or numbered exits -/

public section

namespace Silmaril.Calculi.SSABridge

open Isotope Isotope.LetIter.LocallyNameless Isotope.LetIter.Semantics
open Isotope.SSA.FiniteSum (sumTy)
open Isotope.Morphism.SSAIter (tagValue)

universe u v

variable {S : SSA.Sig} {Γ Δ K : SSA.Ctx S} {P : S.CTy} {L M : S.LTy} {A : S.Ty}

/-- Value substitutions cross an extra binder precisely for label terms. -/
theorem labelCode_subst (t : SSA.LTm S Γ L P) (σ : SSA.Subst Γ Δ) :
    labelCode (t.subst σ) = (labelCode t).bsubst (substitution (P.extSubst σ)) := by
  rw [labelCode, SSA.LTm.D_subst, toIter_subst, labelCode]

theorem labelCode_ren (t : SSA.LTm S Γ L P) (ρ : SSA.Ren Γ Δ) :
    labelCode (t.ren ρ) = (labelCode t).rename (renMap (P.extRen ρ)) := by
  rw [labelCode, SSA.LTm.D_ren, toIter_ren, labelCode]

theorem labelRegion_typed (t : SSA.LTm S Γ L P) :
    (labelRegion t).HasType (context (P.ext Γ)).toList [typeCode L.erase] :=
  toRegion_typed t.D

theorem labelCode_eqv {t t' : SSA.LTm S Γ L P} (h : SSA.LEqv t t') :
    AbortEquiv false .nil (context (P.ext Γ)) (labelCode t) (labelCode t') (typeCode L.erase) :=
  toIter_eqv (SSA.Eqv.of_LEqv h)

/-- Substitution for a region's stoup sequences the supplied label computation. -/
theorem labelCode_ssubst (r : SSA.Reg S Γ M) (t : SSA.Lbl S Γ L M) :
    AbortEquiv false .nil (context Γ) (labelCode (r.ssubst t))
      (.let₁ (labelCode r) (labelCode t)) (typeCode L.erase) :=
  toIter_eqv (SSA.Eqv.D_ssubst_reg r t)

/-- Source CPS followed by translation agrees with the native let of the continuation. -/
theorem labelCode_C (a : SSA.Tm S .imp Γ A) (r : SSA.Reg S (A :: Γ) L) :
    AbortEquiv false .nil (context Γ) (labelCode (a.C r))
      (.let₁ (toIter a) (labelCode r)) (typeCode L.erase) :=
  toIter_eqv (SSA.Eqv.D_C a r)

/-- With a dispatch continuation the round trip recovers the original program. -/
theorem labelCode_dispatch (a : SSA.Tm S .imp Γ L.erase) :
    AbortEquiv false .nil (context Γ) (labelCode (a.C (SSA.LTm.dispatch L (.var .z) .stoup)))
      (toIter a) (typeCode L.erase) :=
  toIter_eqv (SSA.Eqv.D_C_dispatch L a)

variable {n m : Nat} {Φ : Type}

theorem repack_typed (K : SSA.Ctx S) (β : BoundCtx (Ty S.Base) n) :
    HasType (Op S) .nil (β.snoc (typeCode (SSA.lty K).erase)) (repack K.length n)
      (sumTy (context K).get) :=
  Proofs.repack_typed K β

theorem repack_subst (k : Nat) (σ : Fin n → Tm Empty Φ m) :
    (repack k n).bsubst (Tm.upSub σ) = repack k m :=
  Proofs.repack_subst k σ

theorem recordCode_subst (t : SSA.LTm S Γ (SSA.lty K) P) (σ : SSA.Subst Γ Δ) :
    recordCode (t.subst σ) = (recordCode t).bsubst (substitution (P.extSubst σ)) := by
  simp only [recordCode, labelCode_subst, Tm.bsubst, repack_subst]

theorem recordCode_eqv {t t' : SSA.LTm S Γ (SSA.lty K) P} (h : SSA.LEqv t t') :
    AbortEquiv false .nil (context (P.ext Γ)) (recordCode t) (recordCode t')
      (sumTy (context K).get) :=
  .let₁ (labelCode_eqv h) (.equiv (.refl (repack_typed K _)))

theorem recordRegion_typed (t : SSA.LTm S Γ (SSA.lty K) P) :
    (recordRegion t).HasType (context (P.ext Γ)).toList (context K).toList :=
  Proofs.recordRegion_typed t

variable {α : Type u} {σ : Type v} {s s' : σ} {out : Value α}

/-- Repacking preserves the state and payload and exactly reverses the tag convention. -/
theorem repack_eval_iff {instr : Φ → Value α → σ → Value α → σ → Prop}
    {k : Nat} (i : Fin k) (bound : BoundEnv α (n + 1)) :
    Eval instr Empty.elim bound (repack k n) s (tagValue i out) s' ↔
      bound 0 = recordTag i.val out ∧ s = s' :=
  Proofs.repack_eval_iff i bound

/-- The numbered region jumps to exactly the labels selected by source record tags. -/
theorem recordRegion_eval_iff (t : SSA.LTm S Γ (SSA.lty K) P)
    {instr : Op S → Value α → σ → Value α → σ → Prop}
    {env : LambdaSSA.Semantics.Env α} {bound : BoundEnv α (P.ext Γ).length}
    (h : Morphism.CaseSSA.EnvAgrees env bound) {label : Nat} :
    LambdaSSA.Semantics.Region.Eval instr env (recordRegion t) s label out s' ↔
      label < K.length ∧ Eval instr Empty.elim bound (labelCode t) s (recordTag label out) s' :=
  Proofs.recordRegion_eval_iff t h

end Silmaril.Calculi.SSABridge
