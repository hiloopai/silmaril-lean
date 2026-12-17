module

public import Silmaril.SSA.BaseInsertion.Signature.ActionRules
public import Silmaril.SSA.BaseInsertion.Signature.Redirect
public import Silmaril.SSA.BaseObservations.Vector.Defs

/-! # Base derivations with typed heap equations and fresh vectors

Neel Krishnaswami’s *ssa-v2*, `notes/lab-assertions.md` §§3.10, 4.1,
4.7–4.11, 6.1. See `NOTICES/KrishnaswamiSSA`. The machine, signature
and 16 typed action schemas are those of `BaseInsertion.Signature`.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature
open Nom Ref BaseStructure FreshRefill BaseObservations

variable {N : Type} [DecidableEq N] [Infinite N] {k : sig.LTy} {A : sig.Ty}
local notation "Md" => model N

/-- Insert generated names below the result variable of the caller. -/
def liftCaller : (n : ℕ) → {Γ : Ctx sig} →
    RTm Md (A :: Γ) k .reg → RTm Md (A :: context Md n Γ) k .reg
  | 0, _, r => r
  | n+1, _, r => liftCaller n (r.ren Ren.wk.lift)

/-- The right side of §4.10, with the caller inline. -/
def vectorCall {Γ : Ctx sig} (n : ℕ) (P : Assn Md Γ) (Q : Assn Md (A :: context Md n Γ))
    (r : RTm Md (A :: Γ) k .reg) : RTm Md Γ k .reg :=
  .exhale .unit P.wk (generate n (.inhale A Q (liftCaller n r))).wk

/-- Close the four judgments simultaneously. All endpoint typings can use
the added rules. Replacement includes the precision-only zero-name case. -/
inductive WithVectors : Judg Md (effects N) → Prop
  | infer {X : Judg Md (effects N) → Prop} {c j} :
      Step (specs N) (effects N) X c j → (∀ i, X i → WithVectors i) → WithVectors j
  | equation {Γ : Ctx sig} {k : sig.LTy} {L : LTyR Md Γ k} {P : Assn Md Γ}
      {r s : RTm Md Γ k .reg} {a b : Fx} :
      HeapRule P r s ∨ HavocRule P r s →
      WithVectors (.reg .part L r P a) → WithVectors (.reg .part L s P b) → WithVectors (.eqReg L r s P)
  | total {Γ : Ctx sig} {k : sig.LTy} {A : sig.Ty} {n : ℕ} {L : LTyR Md Γ k}
      {F : Assn Md Γ} {P : Assn Md (A :: context Md n Γ)} {ε : Fx}
      {r : RTm Md (A :: context Md n Γ) k .reg} :
      Available n P → WithVectors (.reg .tot (liftExit n L).wk r (P.star (freshPre n F).wk) ε) →
      WithVectors (.reg .tot L (generate n (.inhale A P r)) F (grade n (Fx.none.both ε)))
  | cancel {Γ : Ctx sig} {k : sig.LTy} {A : sig.Ty} {n : ℕ} {L : LTyR Md Γ k}
      {F : Assn Md Γ} {P : Assn Md (A :: context Md n Γ)} {r : RTm Md Γ k .reg} {a b : Fx} :
      Available n P → Silmaril.SSA.FixIgnores.Precise P →
      WithVectors (.reg .part L (generate n (.inhale A P (.exhale .unit P.wk (liftTail n r).wk.wk))) F a) →
      WithVectors (.reg .part L r F b) →
      WithVectors (.eqReg L (generate n (.inhale A P (.exhale .unit P.wk (liftTail n r).wk.wk))) r F)
  | replace {Γ : Ctx sig} {k : sig.LTy} {A : sig.Ty} {n : ℕ} {L : LTyR Md Γ k}
      {F P : Assn Md Γ} {Q : Assn Md (A :: context Md n Γ)} {ε a b : Fx}
      {c : RTm Md Γ (.arr A) .reg} {r : RTm Md (A :: Γ) k .reg} :
      ((∀ γ, (P.sat γ).Subsingleton) ∨ n = 0 ∧ Silmaril.SSA.FixIgnores.Precise P) →
      (∀ δ, (outputs (Q.fam δ)).Subsingleton) →
      WithVectors (.reg .tot (.arr A (Vector.hidden n Q) .one) c P ε) → ε.nb →
      WithVectors (.reg .part L (.slet (.lam r) c) (P.star F) a) →
      WithVectors (.reg .part L (vectorCall n P Q r) (P.star F) b) →
      WithVectors (.eqReg L (.slet (.lam r) c) (vectorCall n P Q r) (P.star F))
  | meet {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR Md Γ l} {M R : LTyR Md Γ k}
      {t u : RTm Md Γ l (.lab k)} :
      WithVectors (.eqLab L t u M) → WithVectors (.eqLab L t u R) → WithVectors (.eqLab L t u (M.meet R))
  | hide {Γ : Ctx sig} {l k : sig.LTy} {A : sig.Ty} {L : LTyR Md Γ l} {M : LTyR Md (A :: Γ) k}
      {t u : RTm Md Γ l (.lab k)} :
      WithVectors (.eqLab L.wk t.wk u.wk M) → WithVectors (.eqLab L t u M.ex)

end SSA.BaseInsertion.Signature
