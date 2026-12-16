module

public import Silmaril.SSA.KrishnaswamiB387.Conc.Local.Defs
import Silmaril.Proofs.SSA.KrishnaswamiB387.Conc.Local

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Local.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

universe u

open _root_.SSA.Tree in
/-- **A tree of the model, among the trees of threads**: its actions are those of the model. -/
theorem acts_thrF {𝔸 Fml : Type u} {S : ActSig.{u}} {X : Type u}
    {𝒜 : (thrSigF 𝔸 Fml S).Act → Prop} (h𝒜 : ∀ a : S.Act, 𝒜 ⟨.inl a.kind, a.arg⟩)
    (c : Tree S.R X) : Acts 𝒜 (thrF c : Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_acts_thrF h𝒜 c

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- An action of the model is one that does not consult the frame, in the machine of threads. -/
theorem localNode_model (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) (a : I.sig.Act) :
    I.Mt.LocalNode T.Fml (⟨.inl a.kind, a.arg⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) :=
  proof_localNode_model hL hW1 a

namespace CTmD16

/-- **The tree of a local term has only actions of the model**, which do not consult the
frame. -/
theorem den_local (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) :
    {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTmD16 T Γ l P) → t.Local →
    (γ : I.env Γ) → CSemLocal T l P (t.den γ) :=
  @proof_den_local 𝔸 _ _ S W _ I T hL hW1

/-- The tree of a local region has only actions of the model, which do not consult the frame. -/
theorem den_local_reg (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {l : S.LTy} (r : CTmD16 T Γ l .reg) (h : r.Local) (γ : I.env Γ) :
    Machine.Acts (I.Mt.LocalNode T.Fml) (r.den γ) :=
  den_local hL hW1 r h γ

end CTmD16

end Ref

end SSA
