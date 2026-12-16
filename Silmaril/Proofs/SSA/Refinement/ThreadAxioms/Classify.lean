module

public import Silmaril.SSA.Refinement.ThreadAxioms.Defs
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolGoals.Thms
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Handles
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Forks
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Locks
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.First
import Silmaril.Proofs.SSA.Refinement.ThreadAxioms.Past

/-! Eliminate the original SC law constructors of Neel Krishnaswami.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open SC Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref.ThreadAxioms

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

namespace Proofs

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (act : ∀ a, I.mach.LocalAct a)
  {Es : EffSem I} {𝓔 : CEffAlg T}

include he hi hw act

theorem classify {Ax : CAx T} {L : LTyR T.parts Γ l} {x y : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : CLaw 𝓔 Ax (fun j => j.Valid Es) true L x y P) :
    OnDomain x y P ∨ Unguarded x y P ∨ CLaw 𝓔 Ax (fun j => j.Valid Es) false L x y P := by
  cases h with
  | ax h => exact .inr (.inr (.ax h))
  | observe _ _ h1 h2 => exact .inr (.inr (.observe _ _ h1 h2))
  | observeDiscard _ _ => exact .inr (.inr (.observeDiscard _ _))
  | discard _ h1 h2 => exact .inr (.inr (.discard _ h1 h2))
  | duplicate _ h1 h2 => exact .inr (.inr (.duplicate _ h1 h2))
  | commuteRo _ h1 h2 h3 h4 => exact .inr (.inr (.commuteRo _ h1 h2 h3 h4))
  | forkJoin P Q c r => exact .inl (forkJoin he hw P Q c r)
  | forkFork P Q P' Q' c c' r => exact .inl (forkFork he hw P Q P' Q' c c' r)
  | forkFirst P Q d r loc pure ent tot => exact .inl (forkFirst he hi hw act P Q d r loc pure ent tot)
  | forkPast P Q c r loc tot => exact .inl (forkPast he hi hw act P Q c r loc tot)
  | joinJoin v w r => exact .inl (joinJoin he hw v w r)
  | detachFork v P Q c r => exact .inl (detachFork he hw v P Q c r)
  | detachJoin v w r => exact .inl (detachJoin he hw v w r)
  | detachDetach v w r => exact .inl (detachDetach he hw v w r)
  | detachNewlock v R r => exact .inl (detachNewlock he hw v R r)
  | detachAcquire v w r => exact .inl (detachAcquire he hw v w r)
  | detachRelease v w r => exact .inl (detachRelease he hw v w r)
  | detachDestroy v w r => exact .inl (detachDestroy he hw v w r)
  | newlockDestroy R _ => exact .inl (newlockDestroy he hw R y)
  | acquireRelease R v _ => exact .inl (acquireRelease he hw R v y)
  | acquireAcquire v w r =>
    by_cases ok : SwapGuard (ξ := ξ) v w P
    · exact .inl (acquireAcquire he hw v w r ok)
    · exact .inr (.inl ⟨v, w, r, rfl, rfl, ok⟩)

end Proofs

end Ref.ThreadAxioms

end SSA.Interpreted
