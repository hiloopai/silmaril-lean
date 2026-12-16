module

public import Silmaril.SSA.Refinement.Guarded.Laws.Defs
import Silmaril.Proofs.SSA.Refinement.Guarded.Laws
import Silmaril.Proofs.SSA.Refinement.Guarded.Uniform
import Silmaril.Proofs.SSA.Refinement.Guarded.Effects

/-!
# Guarded SC equations and the inner-to-outer bridge

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

variable (H : Conditions I)

include H in
/-- Lift segment equality with monotone posts to all five observations. -/
theorem of_teq {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c d : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : TEqMono T Q Sp D c d p) : Rel T Q Sp D c d p :=
  Proofs.of_teq H h

/-- Both forms of inner equality imply the outer comparison. -/
theorem of_inner {j : CEqJ T} (h : j.Holds (H.inner T)) : j.Holds (H.outer T) :=
  Proofs.of_inner H h

variable {Ax : CAx T} {𝓔 : CEffAlg T} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {x y : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- All six non-thread cases, including the three read-only laws. -/
theorem inherited (input : TypedInput Ax) : (H.outer T).Sat H.eff 𝓔 Ax false :=
  Proofs.inherited H input

/-- The context semantics requires actual partial validity on both sides. -/
theorem onDomain_iff : CEqReg (H.outer T) L x y P ↔
    CValidReg L x P ∧ CValidReg L y P ∧ ThreadAxioms.OnDomain x y P :=
  Proofs.onDomain_iff H

/-- The original SC law rule with the lock-exchange guard. -/
theorem law (input : TypedInput Ax)
    (hl : CLaw 𝓔 Ax (fun j => j.Valid H.eff) true L x y P)
    (ok : ¬ ThreadAxioms.Unguarded x y P) (hx : CValidReg L x P) (hy : CValidReg L y P) :
    CEqReg (H.outer T) L x y P :=
  Proofs.law H input hl ok hx hy

/-- On an acquisition exchange the syntax test is exactly the share guard. -/
theorem swap_iff (v w : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg) :
    ¬ ThreadAxioms.Unguarded (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P ↔
      ThreadAxioms.SwapGuard (ξ := ξ) v w P :=
  Proofs.swap_iff v w r

/-- Uniformity when the state map retains the necessary names. -/
theorem unifN : (H.outer T).UnifN :=
  Proofs.unifN T H.equivariant H.noInvent H.support H.localAct

/-- Even adding the fifth observation cannot justify transferring effects
at the outer flag. A whole-lock round trip is equivalent to returning. -/
theorem noEffectTransfer (Es : EffSem I) (π : Pred) {R : T.Fml} (hP : Precise T.sem R) :
    ¬ (H.outer T).KeepsEffAt Es π :=
  Proofs.noEffectTransfer H Es π hP

end Ref.Guarded

end SSA.Interpreted
