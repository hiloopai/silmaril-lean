module

public import Silmaril.SSA.Krishnaswami.Par.GhostOnly.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostOnly

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostOnly.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Fam.Determinate.smul {𝓟 : Fam 𝔸 A W} (h : 𝓟.Determinate) (π : FinPerm 𝔸) :
    (π • 𝓟).Determinate :=
  Fam.Determinate.proof_smul h π

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Fam.Functional.smul {𝓟 : Fam 𝔸 A W} (h : 𝓟.Functional) (π : FinPerm 𝔸) :
    (π • 𝓟).Functional :=
  Fam.Functional.proof_smul h π

end Sets

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S₀.Ret k)] in
theorem TStep.smul {a : (ghostSig 𝔸 S₀ El W).Act} (h : TStep 𝔸 S₀ El W a) (π : FinPerm 𝔸) :
    TStep 𝔸 S₀ El W (π • a) :=
  TStep.proof_smul h π

theorem GAct.tStep {a : (ghostSig 𝔸 S₀ El W).Act} (h : GAct El M₀ a) : TStep 𝔸 S₀ El W a :=
  GAct.proof_tStep h

/-- If the actions of `M₀` are local, a step of a typed term is one of `GAct`. -/
theorem TStep.gAct (hL : ∀ a, M₀.LocalAct a) {a : (ghostSig 𝔸 S₀ El W).Act}
    (h : TStep 𝔸 S₀ El W a) : GAct El M₀ a :=
  TStep.proof_gAct hL h

theorem TStep.persAct (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W)
    {a : (ghostSig 𝔸 S₀ El W).Act} (h : TStep 𝔸 S₀ El W a) : (M₀.withGhost El).PersAct a :=
  (h.gAct hL).persAct hW1

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem withGhostT_sub (M₀ : Machine 𝔸 S₀ W) : (M₀.withGhostT El).Sub (M₀.withGhost El) :=
  only_sub _ _

/-- Every action of the machine keeps the frame. -/
theorem withGhostT_persAct (hL : ∀ a, M₀.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W)
    (a : (ghostSig 𝔸 S₀ El W).Act) : (M₀.withGhostT El).PersAct a :=
  only_persAct (fun _ h => h.persAct hL hW1) a

theorem withGhostT_equivariant (hE : M₀.Equivariant) : (M₀.withGhostT El).Equivariant :=
  only_equivariant (withGhost_equivariant hE) fun π _ h => h.smul π

theorem withGhostT_noInvent (hI : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhostT El).NoInvent :=
  only_noInvent (withGhost_noInvent hI hW1)

end Machine

end SSA
