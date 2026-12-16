module

public import Silmaril.SSA.OuterSoundness.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.ThreadLaws.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqPoolRoCut.Thms

import Silmaril.Proofs.SSA.OuterSoundness.Laws

/-!
# Typed outer laws
Adaptation of Neel Krishnaswami's assembly in `Conc/EqPoolGoals.lean`
at the reference revision, using individual proofs on the pinned semantics.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {Sg : Specs I}

theorem Law.toCLaw {Ty : CJudg T 𝓔 → Prop} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ l .reg} {P : CAssn T Γ} (h : Law 𝓔 Ax Ty L r r' P) :
    CLaw 𝓔 Ax Ty true L r r' P :=
  Proofs.law_pin h

theorem Der.toCDer {j : CJudg T 𝓔} (h : Der Sg 𝓔 Ax j) : CDer Sg 𝓔 Ax j :=
  Proofs.der_pin h

theorem Law.pool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (hIn : (EqSem.pool T hE hI hW1 hL).Sat Es 𝓔 Ax false)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P₁ : CAssn T Γ}
    {Ty : CJudg T 𝓔 → Prop} (hl : Law 𝓔 Ax Ty L s s' P₁)
    (ht : ∀ j, Ty j → j.Valid Es) (hv : CValidReg L s P₁) (hv' : CValidReg L s' P₁) :
    PoolEqAt s s' P₁ :=
  Proofs.law_pool hE hI hW1 hL hLP hIn hl ht hv hv'

end SSA.OuterSoundness
