module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.Flip.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Conc.Flip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Flip.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- **`flip-discard`**: `let b = flip(); r = r`, for `r` without `b`, at any precondition. -/
theorem agreeAtRuns_flipDiscard (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    SSA.SC.AgreeAtRuns (.op I.flip.op I.flip.unit r.wk) r P :=
  proof_agreeAtRuns_flipDiscard r P

/-- **`flip-discard`**: `let b = flip(); r = r`, for `r` without `b`, at any precondition. -/
theorem _root_.SSA.Ve04d168e.Ref.agreeAt_flipDiscard (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAt (.op I.flip.op I.flip.unit r.wk) r P :=
  (agreeAtRuns_flipDiscard r P).agreeAt

/-- **`r ⊕ r = r`**, at any precondition: the instance of `flip-discard` for the choice. -/
theorem agreeAtRuns_choice_self (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    SSA.SC.AgreeAtRuns (CTm.choice r r) r P :=
  proof_agreeAtRuns_choice_self r P

/-- **`r ⊕ r = r`**, at any precondition: the instance of `flip-discard` for the choice. -/
theorem _root_.SSA.Ve04d168e.Ref.agreeAt_choice_self (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAt (CTm.choice r r) r P :=
  (agreeAtRuns_choice_self r P).agreeAt

/-- **`flip-swap`**: `r ⊕ r' = r' ⊕ r`, at any precondition. -/
theorem agreeAtRuns_flipSwap (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    SSA.SC.AgreeAtRuns (CTm.choice r r') (CTm.choice r' r) P :=
  proof_agreeAtRuns_flipSwap r r' P

/-- **`flip-swap`**: `r ⊕ r' = r' ⊕ r`, at any precondition. -/
theorem _root_.SSA.Ve04d168e.Ref.agreeAt_flipSwap (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAt (CTm.choice r r') (CTm.choice r' r) P :=
  (agreeAtRuns_flipSwap r r' P).agreeAt

/-- **`flip-assoc`**: `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`, at any precondition. -/
theorem agreeAtRuns_flipAssoc (r₁ r₂ r₃ : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    SSA.SC.AgreeAtRuns (CTm.choice (CTm.choice r₁ r₂) r₃) (CTm.choice r₁ (CTm.choice r₂ r₃)) P :=
  proof_agreeAtRuns_flipAssoc r₁ r₂ r₃ P

/-- **`flip-assoc`**: `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`, at any precondition. -/
theorem _root_.SSA.Ve04d168e.Ref.agreeAt_flipAssoc (r₁ r₂ r₃ : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    AgreeAt (CTm.choice (CTm.choice r₁ r₂) r₃) (CTm.choice r₁ (CTm.choice r₂ r₃)) P :=
  (agreeAtRuns_flipAssoc r₁ r₂ r₃ P).agreeAt

/-- **`flip-commute`**: `flip` commutes with any action,
`let b = flip(); let y = g(u); r = let y = g(u); let b = flip(); r`, at any precondition.  The
action `g` may fault from the part, and it may be blocked. -/
theorem agreeAtRuns_flipCommute (g : S.EOp) (u : Tm S .pure ξ.ctx (S.esrc g))
    (r : CTm T (S.etrg g :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (P : CAssn T Γ) :
    SSA.SC.AgreeAtRuns (.op I.flip.op I.flip.unit (.op g u.wk r))
      (.op g u (.op I.flip.op I.flip.unit (r.ren MRen.swap9BA))) P :=
  proof_agreeAtRuns_flipCommute g u r P

/-- **`flip-commute`**: `flip` commutes with any action,
`let b = flip(); let y = g(u); r = let y = g(u); let b = flip(); r`, at any precondition.  The
action `g` may fault from the part, and it may be blocked. -/
theorem _root_.SSA.Ve04d168e.Ref.agreeAt_flipCommute (g : S.EOp) (u : Tm S .pure ξ.ctx (S.esrc g))
    (r : CTm T (S.etrg g :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (P : CAssn T Γ) :
    AgreeAt (.op I.flip.op I.flip.unit (.op g u.wk r))
      (.op g u (.op I.flip.op I.flip.unit (r.ren MRen.swap9BA))) P :=
  (agreeAtRuns_flipCommute g u r P).agreeAt

end SSA.V4b3f8f5b.Ref

namespace SSA.Ref
export _root_.SSA.V4b3f8f5b.Ref (agreeAtRuns_flipDiscard agreeAtRuns_choice_self
  agreeAtRuns_flipSwap agreeAtRuns_flipAssoc agreeAtRuns_flipCommute)
end SSA.Ref
