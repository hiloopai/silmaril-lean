module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.Safety.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.Mach.Thms
public import Silmaril.SSA.Refinement.NoFault.Defs

/-!
# Thread equations for interpreted SC regions

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref.ThreadAxioms

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- Compare the region denotations at each part of the precondition in
the five-observation order, wherever both belong to its no-fault domain. -/
def OnDomain (x y : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Refinement.NoFault.Domain I.Mt T.sem (fun _ => ∅) D (x.den γ) q.1 →
    Refinement.NoFault.Domain I.Mt T.sem (fun _ => ∅) D (y.den γ) q.1 →
    Refinement.NoFault.EquivS I.Mt T.sem (fun _ => ∅) D (x.den γ) (y.den γ) q.1

/-- Sufficient condition for exchanging two acquisitions. If the
names differ, the local part contains a full unheld cell of either
lock. The choice can vary with the valuation and part. -/
def SwapGuard (v w : Tm S .pure ξ.ctx (.base T.lck)) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ,
    let a := T.lckN.nm (I.val v.lg γ)
    let b := T.lckN.nm (I.val w.lg γ)
    a = b ∨ ∃ f R, Join f (cell W a (LCell.full false R)) q.1 ∨
      Join f (cell W b (LCell.full false R)) q.1

/-- The specific form of the only thread axiom that can fail on the
no-fault domain. Failure of the guard alone need not refute the equation. -/
def Unguarded (x y : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∃ v w r, x = .acquire v (.acquire w r) ∧ y = .acquire w (.acquire v r) ∧ ¬ SwapGuard (ξ := ξ) v w P

end Ref.ThreadAxioms

end SSA.Interpreted
