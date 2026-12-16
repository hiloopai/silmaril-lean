module

public import Silmaril.SSA.MorphismCompleteness.Defs
public import Silmaril.SSA.BaseStructure.Defs

/-!
# Interleaving Neel Krishnaswami's (Ext) with the pinned rules

New definition for the region rule in the ideas note §6.8.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness

open _root_.SSA Ref BaseStructure

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W}

/-- Least closure under every original rule and the proposed region (Ext).
`Step` is generated from `Der`. The recursive premises of an original
rule, including typing premises, can themselves use (Ext). -/
inductive WithExt (sg : Specs I) (e : EffAlg I) : Judg I e → Prop
  | step {c j} {X : Judg I e → Prop} :
      Step sg e X c j → (∀ i, X i → WithExt sg e i) → WithExt sg e j
  | points {Γ l} {L : LTyR I Γ l} {r s : RTm I Γ l .reg} {P : Assn I Γ} {ε δ : e.E Γ} :
      WithExt sg e (.reg .part L r P ε) → WithExt sg e (.reg .part L s P δ) →
      query P r ⊆ query P s → query P s ⊆ query P r → WithExt sg e (.eqReg L r s P)

end Silmaril.SSA.MorphismCompleteness
