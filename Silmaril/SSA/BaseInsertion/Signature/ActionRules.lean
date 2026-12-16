module

public import Silmaril.SSA.BaseInsertion.Signature.Rules
public import Silmaril.SSA.FixIgnores.Defs

/-!
# General action/havoc equations for base derivations

Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions.md` §4.8, (I5) in §5.1.
Both sides must have a partial typing, as for the other heap rules.
-/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature

open Nom Ref

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}

/-- The two §4.8 equations for arbitrary precise assertions and actions. -/
inductive HavocRule (P : Assn (model N) Γ) :
    RTm (model N) Γ k .reg → RTm (model N) Γ k .reg → Prop
  | commute (f : Op) (Q : Assn (model N) Γ) (v : Tm sig .pure Γ (sig.esrc f))
      (e : Tm sig .pure Γ ((specs N).sp f).G) (r : RTm (model N) (sig.etrg f :: Γ) k .reg) :
      f.impl ≠ .free → Silmaril.SSA.FixIgnores.Precise Q → P.Entails ((Q.star (((specs N).sp f).preAt v e)).star .top) →
      HavocRule P (RTm.havoc Q (.op f v r)) (.op f v (RTm.havoc Q.wk r))
  | past (f : Op) (Q : Assn (model N) Γ) (v : Tm sig .pure Γ (sig.esrc f))
      (e : Tm sig .pure Γ ((specs N).sp f).G) (r : RTm (model N) (sig.etrg f :: Γ) k .reg) :
      Silmaril.SSA.FixIgnores.Precise Q → P.Entails ((Q.star (((specs N).sp f).preAt v e)).star .top) →
      HavocRule P (RTm.havoc Q (.op f v (RTm.havoc Q.wk r))) (.op f v (RTm.havoc Q.wk r))

/-- Extend the same mutually generated typing and equality system
with both general action/havoc rules. All equations may be nested. -/
inductive WithActions : Judg (model N) (effects N) → Prop
  | infer {X : Judg (model N) (effects N) → Prop} {c j} :
      BaseStructure.Step (specs N) (effects N) X c j → (∀ i, X i → WithActions i) → WithActions j
  | equation {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (model N) Γ k} {P : Assn (model N) Γ}
      {r s : RTm (model N) Γ k .reg} {a b : Fx} :
      HeapRule P r s ∨ HavocRule P r s →
      WithActions (.reg .part L r P a) → WithActions (.reg .part L s P b) → WithActions (.eqReg L r s P)

end SSA.BaseInsertion.Signature
