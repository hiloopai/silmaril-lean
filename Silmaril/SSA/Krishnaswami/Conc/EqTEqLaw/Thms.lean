module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqAt.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqLaw.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqTEqLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type satisfies the laws that are not laws of threads
(notes/concurrent/theorems.md (L1), (L3) (c), (G6); (D12))

The laws `CLaw` and the interface of equations meet equality at a type here, and only here: the
statements about the trees are in `Conc/LawAgree.lean` (the fifteen laws of the ghost operations)
and `Conc/EqTEqAt.lean` (the bridge, and the three laws by an effect).

* `ceqReg_ofTEq_iff_teqAt`: an equation holds of the instance `EqSem.ofTEq` if and only if its two
  sides are equal at the type at each part of the precondition (`TEqAt`).
* `teqAt_of_law`: for each instance of a law that is not a law of threads whose two sides are
  valid, the two sides are equal at the type.  `ax` is an assumption on the axioms.  The premise
  of a law by an effect, in `EqSem.Sat`, is that the read-only region is valid at its type and
  effect; its effect clause is what `teqAt_discard`, `teqAt_duplicate` and `teqAt_commuteRo` take
  (`CEffReg.roReg`).
* `sat_ofTEq_inner`: **the instance `EqSem.ofTEq` satisfies the laws that are not laws of
  threads**: `(EqSem.ofTEq T hE hI hW1 hLP).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false`.

What is assumed: the hypotheses on the machine (equivariant, invents no name, local actions),
(W1), and (W2) for the laws of `havoc` and of what is inhaled and exhaled at once; precise
formulas of locks (`hLP`, which the instance takes); and the assumption on the axioms.  There is
no bridge and no hypothesis on loops.  The predicates of effects are those of the model.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
  {𝓔 : CEffAlg T}

/-- An equation holds of the instance for equality at a type if and only if its two sides are
equal at the type, at each part of the precondition. -/
theorem ceqReg_ofTEq_iff_teqAt {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ} :
    CEqReg (EqSem.ofTEq T hE hI hW1 hLP) L r r' P ↔ TEqAt L r r' P :=
  ceqReg_ofTEq_iff hE hI hW1 hLP

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hLP hW2

/-- **The laws that are not laws of threads, for equality at a type.**  For each instance of such
a law whose two sides are valid, the two sides are equal at the type at each part of the
precondition. -/
theorem teqAt_of_law {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : TEqAt L s s' P :=
  proof_teqAt_of_law hE hI hW1 hL hLP hW2 hAx hl hv hv'

/-- **Equality at a type satisfies the laws that are not laws of threads**, given an assumption on
the axioms: (D11) at the flag `false`, for the instance `EqSem.ofTEq`. -/
theorem sat_ofTEq_inner {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P) :
    (EqSem.ofTEq T hE hI hW1 hLP).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  fun hl hv hv' => (ceqReg_ofTEq_iff_teqAt hE hI hW1 hLP).2
    (teqAt_of_law hE hI hW1 hL hLP hW2 hAx hl hv hv')

end Laws

end Ref

end SSA
