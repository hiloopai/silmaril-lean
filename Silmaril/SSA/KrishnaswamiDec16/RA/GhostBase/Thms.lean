module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.GhostBase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/GhostBase.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The machine of a model, from its machine of threads

At an action of `M₀` the machine of threads `M₀.withGhostT El` is `M₀`
(`Machine.withGhostT_step_inl`).  So what holds of all actions of the machine of threads holds of
`M₀`: the converses of `Model.mt_equivariant`, `Model.mt_noInvent`, `Model.mt_localAct`.

An RA machine over the machine of threads of a model makes that machine equivariant, without
invention and local (`Over.sc_equivariant`, `Over.sc_noInvent`, `Over.sc_localAct`).  So it makes
the machine of the model so, and the states have (W1): the four hypotheses on the machine of the
soundness theorems of the SC calculus.

* `Machine.equivariant_of_withGhostT`, `Machine.noInvent_of_withGhostT`,
  `Machine.localAct_of_withGhostT`.
* `Ref.mach_equivariant_of_over`, `Ref.mach_noInvent_of_over`, `Ref.mach_localAct_of_over`, for
  `R : Over I.Mt Mem`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

/-- A machine is equivariant if the machine with the ghost steps of typed terms over it is. -/
theorem equivariant_of_withGhostT (h : (M₀.withGhostTD16 El).Equivariant) : M₀.Equivariant :=
  proof_equivariant_of_withGhostT h

/-- A machine does not invent names if the machine with the ghost steps over it does not. -/
theorem noInvent_of_withGhostT (h : (M₀.withGhostTD16 El).NoInvent) : M₀.NoInvent :=
  proof_noInvent_of_withGhostT h

/-- An action of a machine does not consult the frame if it does not in the machine with the
ghost steps over it. -/
theorem localAct_of_withGhostT {k : S₀.Kind} {a : S₀.Arg k}
    (h : (M₀.withGhostTD16 El).LocalAct (⟨.inl k, a⟩ : (ghostSig 𝔸 S₀ El W).Act)) :
    M₀.LocalAct ⟨k, a⟩ :=
  proof_localAct_of_withGhostT h

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : RAV.Over I.Mt Mem)

include R

/-- The machine of a model is equivariant, if there is an RA machine over its machine of
threads. -/
theorem mach_equivariant_of_over : I.mach.Equivariant :=
  Machine.equivariant_of_withGhostT R.sc_equivariant

/-- The machine of a model does not invent names, if there is an RA machine over its machine of
threads. -/
theorem mach_noInvent_of_over : I.mach.NoInvent :=
  Machine.noInvent_of_withGhostT R.sc_noInvent

/-- No action of the machine of a model consults the frame, if there is an RA machine over its
machine of threads. -/
theorem mach_localAct_of_over (a : (actSigOf S I.base).Act) : I.mach.LocalAct a :=
  Machine.localAct_of_withGhostT (El := TyDen I.base) (R.sc_localAct ⟨.inl a.kind, a.arg⟩)

end Ref

end SSA
