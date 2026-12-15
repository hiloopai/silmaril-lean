module

public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms
public import Silmaril.SSA.Krishnaswami.Par.Only.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostOnly.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The machine with the ghost steps of typed terms (notes/concurrent/model.md 5.8, "the machine of threads")

* `Fam.Determinate.smul`, `Fam.Functional.smul`.
* `TStep a`: `a` is an action of `M₀`, an `inhale`, an `exhale` of a determinate family, an `observe`
  of a functional family, or `new`.  These are the steps that a typed term has.  `TStep.smul`.
* `GAct.tStep`; `TStep.gAct`, `TStep.persAct`: if the actions of `M₀` are local.
* `withGhostT`: the machine with the ghost steps in which any other step faults.
  `withGhostT_persAct`, `withGhostT_equivariant`, `withGhostT_noInvent`, `withGhostT_sub`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

variable (𝔸 S₀ El W) in
/-- The steps of typed terms. -/
def TStep : (ghostSig 𝔸 S₀ El W).Act → Prop
  | ⟨.inl _, _⟩ => True
  | ⟨.inr (.inhale _), _⟩ => True
  | ⟨.inr (.exhale s), 𝓟⟩ => Fam.Determinate (𝓟 : Fam 𝔸 (El s) W)
  | ⟨.inr (.observe s), 𝓟⟩ => Fam.Functional (𝓟 : Fam 𝔸 (El s) W)
  | ⟨.inr .new, _⟩ => True

variable (El) in
/-- The machine with the ghost steps of typed terms: any other ghost step faults. -/
noncomputable def withGhostT (M₀ : Machine 𝔸 S₀ W) : Machine 𝔸 (ghostSig 𝔸 S₀ El W) W :=
  (M₀.withGhost El).only (TStep 𝔸 S₀ El W)

end Machine

end SSA
