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

/-- The part of (F5) observed by the base Lean rules. The effect
order already preserves predicates by `EffAlg.pred_le`. -/
structure FlagLaws (E : EffAlg Md) : Prop where
  one {Γ} : E.fx (E.one (Γ := Γ)) = Fx.one
  seq {Γ} (a b : E.E Γ) : E.fx (E.seq a b) = (E.fx a).both (E.fx b)
  join {Γ} (a b : E.E Γ) : E.fx (E.join a b) = (E.fx a).both (E.fx b)
  wk {Γ} {A : sig.Ty} (a : E.E Γ) : E.fx (E.wk (A := A) a) = E.fx a
  act {Γ} (f : Op) (v : Tm sig .pure Γ (sig.esrc f)) : E.fx (E.act f v) = Std.actFx f.impl
  inhale {Γ} : E.fx (E.inhale (Γ := Γ)) = Fx.none
  exhale {Γ} : E.fx (E.exhale (Γ := Γ)) = Fx.detNb
  observe {Γ} : E.fx (E.observe (Γ := Γ)) = Fx.one
  new {Γ} : E.fx (E.new (Γ := Γ)) = Fx.detNb
  par {Γ} : E.fx (E.par (Γ := Γ)) = Fx.none

/-- Keep the full syntax, assertions, mode and label grades.
Project region effects to the three predicates tested by the calculus. -/
def flags {E : EffAlg Md} : Judg Md E → Judg Md (effects N)
  | .reg m L r P e => .reg m L r P (E.fx e)
  | .lab m L t M => .lab m L t M
  | .eqReg L r s P => .eqReg L r s P
  | .eqLab L t u M => .eqLab L t u M

/-- Weaken an effect across the generated-name binders. -/
def liftGrade (E : EffAlg Md) : (n : ℕ) → {Γ : Ctx sig} → E.E Γ → E.E (context Md n Γ)
  | 0, _, e => e
  | n+1, _, e => liftGrade E n (E.wk e)

/-- The effect of generating names, inhaling, then running the continuation. -/
def newInhaleGrade (E : EffAlg Md) {Γ : Ctx sig} : ℕ → E.E Γ → E.E Γ
  | 0, e => E.seq E.inhale e
  | n+1, e => E.seq E.new (newInhaleGrade E n e)

/-- Close the four judgments simultaneously. All endpoint typings can use
the added rules. Replacement includes the precision-only zero-name case. -/
inductive Graded {E : EffAlg Md} : Judg Md E → Prop
  | infer {X : Judg Md E → Prop} {c j} :
      Step (specs N) E X c j → (∀ i, X i → Graded i) → Graded j
  | equation {Γ : Ctx sig} {k : sig.LTy} {L : LTyR Md Γ k} {P : Assn Md Γ}
      {r s : RTm Md Γ k .reg} {a b : E.E Γ} :
      HeapRule P r s ∨ HavocRule P r s →
      Graded (.reg .part L r P a) → Graded (.reg .part L s P b) → Graded (.eqReg L r s P)
  | total {Γ : Ctx sig} {k : sig.LTy} {A : sig.Ty} {n : ℕ} {L : LTyR Md Γ k}
      {F : Assn Md Γ} {P : Assn Md (A :: context Md n Γ)} {ε : E.E Γ}
      {r : RTm Md (A :: context Md n Γ) k .reg} :
      Available n P → Graded (.reg .tot (liftExit n L).wk r (P.star (freshPre n F).wk) (E.wk (liftGrade E n ε))) →
      Graded (.reg .tot L (generate n (.inhale A P r)) F (newInhaleGrade E n ε))
  | cancel {Γ : Ctx sig} {k : sig.LTy} {A : sig.Ty} {n : ℕ} {L : LTyR Md Γ k}
      {F : Assn Md Γ} {P : Assn Md (A :: context Md n Γ)} {r : RTm Md Γ k .reg} {a b : E.E Γ} :
      Available n P → Silmaril.SSA.FixIgnores.Precise P →
      Graded (.reg .part L (generate n (.inhale A P (.exhale .unit P.wk (liftTail n r).wk.wk))) F a) →
      Graded (.reg .part L r F b) →
      Graded (.eqReg L (generate n (.inhale A P (.exhale .unit P.wk (liftTail n r).wk.wk))) r F)
  | replace {Γ : Ctx sig} {k : sig.LTy} {A : sig.Ty} {n : ℕ} {L : LTyR Md Γ k}
      {F P : Assn Md Γ} {Q : Assn Md (A :: context Md n Γ)} {ε a b : E.E Γ}
      {c : RTm Md Γ (.arr A) .reg} {r : RTm Md (A :: Γ) k .reg} :
      ((∀ γ, (P.sat γ).Subsingleton) ∨ n = 0 ∧ Silmaril.SSA.FixIgnores.Precise P) →
      (∀ δ, (outputs (Q.fam δ)).Subsingleton) →
      Graded (.reg .tot (.arr A (Vector.hidden n Q) .one) c P ε) → E.pred .nb ε →
      Graded (.reg .part L (.slet (.lam r) c) (P.star F) a) →
      Graded (.reg .part L (vectorCall n P Q r) (P.star F) b) →
      Graded (.eqReg L (.slet (.lam r) c) (vectorCall n P Q r) (P.star F))
  | meet {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR Md Γ l} {M R : LTyR Md Γ k}
      {t u : RTm Md Γ l (.lab k)} :
      Graded (.eqLab L t u M) → Graded (.eqLab L t u R) → Graded (.eqLab L t u (M.meet R))
  | hide {Γ : Ctx sig} {l k : sig.LTy} {A : sig.Ty} {L : LTyR Md Γ l} {M : LTyR Md (A :: Γ) k}
      {t u : RTm Md Γ l (.lab k)} :
      Graded (.eqLab L.wk t.wk u.wk M) → Graded (.eqLab L t u M.ex)

/-- Three-flag instance of the same typed rules. -/
abbrev WithVectors : Judg Md (effects N) → Prop := Graded

variable (N)

/-- The extra flag is true on actions, false on ghost operations.
The order allows dropping any guarantee. As in the base port,
labels and semantic validity use only the three predicates in `Fx`. -/
def realEffects : EffAlg (model N) where
  E _ := Fx × Bool
  one := (Fx.one, true)
  seq a b := (a.1.both b.1, a.2 && b.2)
  join a b := (a.1.both b.1, a.2 && b.2)
  star := id
  act f _ := (Std.actFx f.impl, true)
  inhale := (Fx.none, false)
  exhale := (Fx.detNb, false)
  observe := (Fx.one, false)
  new := (Fx.detNb, false)
  par := (Fx.none, false)
  wk := id
  le _ a b := a.1.le b.1 ∧ (b.2 = true → a.2 = true)
  pred π a := a.1.has π
  pred_seq _ _ _ := Fx.has_both.mp
  pred_join _ _ _ := Fx.has_both.mp
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ h := h.1.has
  ro_act f v := (effects N).ro_act f v
  det_act f v := (effects N).det_act f v
  not_inhale π := Fx.not_has_none π
  not_ro_exhale := id
  not_ro_new := id
  not_par π := Fx.not_has_none π

variable {N}

/-- Re-express a judgment in the richer algebra, making no new claim
about the presence of ghost operations. -/
def unmarked : Judg (model N) (effects N) → Judg (model N) (realEffects N)
  | .reg m L r P ε => .reg m L r P (ε, false)
  | .lab m L t M => .lab m L t M
  | .eqReg L r s P => .eqReg L r s P
  | .eqLab L t u M => .eqLab L t u M

end SSA.BaseInsertion.Signature
