module

public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostOnly.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Par.GhostOnly

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostOnly.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S₀.Ret k)] in
theorem TStepD16.smul {a : (ghostSig 𝔸 S₀ El W).Act} (h : TStepD16 𝔸 S₀ El W a) (π : FinPerm 𝔸) :
    TStepD16 𝔸 S₀ El W (π • a) :=
  TStepD16.proof_smul h π

/-- If the actions of `M₀` are local, a step of a typed term is local: one of `GLocal`. -/
theorem TStepD16.gLocal (hL : ∀ a, M₀.LocalAct a) {a : (ghostSig 𝔸 S₀ El W).Act}
    (h : TStepD16 𝔸 S₀ El W a) : GLocal El M₀ a :=
  TStepD16.proof_gLocal hL h

/-- If the actions of `M₀` are local, a step of a typed term is local. -/
theorem TStepD16.localAct (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W)
    {a : (ghostSig 𝔸 S₀ El W).Act} (h : TStepD16 𝔸 S₀ El W a) : (M₀.withGhost El).LocalAct a :=
  TStepD16.proof_localAct hL hW1 h

theorem TStepD16.persAct (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W)
    {a : (ghostSig 𝔸 S₀ El W).Act} (h : TStepD16 𝔸 S₀ El W a) : (M₀.withGhost El).PersAct a :=
  (h.localAct hL hW1).persAct

theorem TLocal.base (a : S₀.Act) (ha : M₀.LocalAct a) : TLocal El M₀ ⟨.inl a.kind, a.arg⟩ :=
  ⟨GLocal.base a ha, trivial⟩

theorem TLocal.observe {s : Srt} (𝓟 : Fam 𝔸 (El s) W) (h : 𝓟.Functional) :
    TLocal El M₀ ⟨.inr (.observe s), 𝓟⟩ :=
  ⟨GLocal.observe 𝓟 h, h⟩

theorem TLocal.persAct (hW1 : NomSepAlg.W1 𝔸 W) {a : (ghostSig 𝔸 S₀ El W).Act}
    (h : TLocal El M₀ a) : (M₀.withGhost El).PersAct a :=
  (h.1.localAct hW1).persAct

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem withGhostT_subD16 (M₀ : Machine 𝔸 S₀ W) : (M₀.withGhostTD16 El).Sub (M₀.withGhost El) :=
  only_sub _ _

/-- **Every action of the machine is local**, if the actions of `M₀` are. -/
theorem withGhostT_localAct (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W)
    (a : (ghostSig 𝔸 S₀ El W).Act) : (M₀.withGhostTD16 El).LocalAct a :=
  proof_withGhostT_localAct hL hW1 a

/-- Every action of the machine keeps the frame. -/
theorem withGhostT_persActD16 (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W)
    (a : (ghostSig 𝔸 S₀ El W).Act) : (M₀.withGhostTD16 El).PersAct a :=
  only_persAct (fun _ h => h.persAct hL hW1) a

variable {X : Type u} [Nominal 𝔸 X] in
/-- **(A1), in the machine of threads: every tree is local** from a part from which it does not
fault, if the actions of `M₀` are local. -/
theorem withGhostT_localInv (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhostTD16 El).LocalInv (fun (c : Tree (ghostSig 𝔸 S₀ El W).R X) (h : W) =>
      ¬ (M₀.withGhostTD16 El).Faults c h) :=
  proof_withGhostT_localInv hL hW1

theorem withGhostT_equivariantD16 (hE : M₀.Equivariant) : (M₀.withGhostTD16 El).Equivariant :=
  only_equivariant (withGhost_equivariant hE) fun π _ h => h.smul π

theorem withGhostT_noInventD16 (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhostTD16 El).NoInvent :=
  only_noInvent (withGhost_noInvent hI hW1)

end Machine

end SSA
