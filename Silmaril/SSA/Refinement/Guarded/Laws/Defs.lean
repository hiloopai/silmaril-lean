module

public import Silmaril.SSA.Refinement.Guarded.Model.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqTEqSound.Thms
public import Silmaril.SSA.Refinement.ThreadAxioms.Thms

/-!
# SC law assumptions

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- Krishnaswami’s contract on the *input* axiom family. Equality at a type
compares segments with continuations. No pool equation is assumed. -/
def TypedInput (Ax : CAx T) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
    Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P

/-- The SC model conditions common to typed equations and the P7 bridge.
I0 excludes an empty successful base response set. It still allows fault
and does not rule out blocking thread or lock nodes. -/
structure Conditions (I : Model 𝔸 S W) : Prop where
  equivariant : I.mach.Equivariant
  noInvent : I.mach.NoInvent
  support : NomSepAlg.W1 𝔸 W
  localAct : ∀ a, I.mach.LocalAct a
  progress : ∀ a w, I.Mt.step a w ≠ some ∅

/-- The interpretation of an outer equation. -/
abbrev Conditions.outer (H : Conditions I) (T : ThrModel I.toInterpretation) : EqSem T :=
  model T H.equivariant H.noInvent H.support H.localAct

/-- The input semantics for inherited equations and effect transfer. -/
abbrev Conditions.inner (H : Conditions I) (T : ThrModel I.toInterpretation) : EqSem T :=
  EqSem.ofTEq T H.equivariant H.noInvent H.support

/-- Standard SC predicates on effects. -/
abbrev Conditions.eff (H : Conditions I) : EffSem I :=
  EffSem.std H.equivariant H.noInvent H.support H.localAct

end Ref.Guarded

end SSA.Interpreted
