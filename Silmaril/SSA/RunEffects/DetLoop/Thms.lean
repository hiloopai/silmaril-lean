module

public import Silmaril.SSA.RunEffects.DetLoop.Model
public import Silmaril.SSA.RunEffects.DetLoop.Separation
public import Silmaril.SSA.RunEffects.DetSeq.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Std.SoundOrder.Thms
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Standard

/-!
# Deterministic loops in the standard SC heap

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.10 and `lean/SSA/SC/Conc/EffOrderFix.lean` at
`85c8a51549491e30ec0193ed6b5333229ba071b8`.
This independent proof supplies his `DetLoop` premise. The two clients
apply his soundness theorems with Silmaril's proofs of both determinacy
laws. See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/deterministic-loops.md`.
-/

public section

namespace SSA.RunEffects.DetLoop

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Deterministic feedback at every nominal state and result type.
This is the original hypothesis with no extra support or termination premise. -/
theorem standard : SSA.SC.DetLoop (thr A) := Proofs.standard

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k k' : SSA.Std.sigD16.LTy}
  {L : LTyR (thr A).parts Γ k} {Ax : CAx (thr A)} {R : Bool → SSA.Ref.CRuleD16 → Prop}
  {μ : Mode}

/-- Region effects on runs for both modes, with the source rule exclusions. -/
theorem reg_effR (hRo : ∀ b, ¬ R b .roInv) (hR : ¬ R false .eqEffectReg) (hL : ¬ R false .eqEffectLab)
    {r : CTm (thr A) Γ ξ k .reg} {P : CAssn (thr A) Γ} {ε : (eff A).E Γ}
    (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) Ax R (.reg μ L r P ε)) :
    CEffRegR L r P ((eff A).fx ε) :=
  SSA.SC.Std.CDerOn.reg_effR_std DetSeq.standard standard hRo hR hL h

/-- Label effects on runs with the same exclusions, including partial and total fix. -/
theorem lab_effR (hRo : ∀ b, ¬ R b .roInv) (hR : ¬ R false .eqEffectReg) (hL : ¬ R false .eqEffectLab)
    {t : CTm (thr A) Γ ξ k (.lab k')} {M : LTyR (thr A).parts Γ k'}
    (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) Ax R (.lab μ L t M)) :
    CEffLabR L t M :=
  SSA.SC.Std.CDerOn.lab_effR_std DetSeq.standard standard hRo hR hL h

end SSA.RunEffects.DetLoop
