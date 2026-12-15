module

public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Ghost.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The actions of the machine with ghost steps (lab-assertions-par.md 6.4)

In `M₀.withGhost`:

* `persAct_inhale`: an `inhale` has `PersAct`.  It does not have `LocalAct`.
* `localAct_exhale`, for a determinate family; `localAct_observe`, for a functional family;
  `localAct_new`.
* `localAct_base`: an action of `M₀` that has `LocalAct` there has it here.

`GAct`, `GLocal`: the actions of a typed term, and those of a typed term without `inhale`.
`withGhost_persInv`, `withGhost_localInv`: the invariants of `Par/Local.lean` for trees with
such actions, when the actions of `M₀` satisfy (I9).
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

variable (M₀ El) in
/-- The actions of a typed term without `inhale`. -/
inductive GLocal : (ghostSig 𝔸 S₀ El W).Act → Prop
  | base (a : S₀.Act) : M₀.LocalAct a → GLocal ⟨.inl a.kind, a.arg⟩
  | exhale {s : Srt} (𝓟 : Fam 𝔸 (El s) W) : 𝓟.Determinate → GLocal ⟨.inr (.exhale s), 𝓟⟩
  | observe {s : Srt} (𝓟 : Fam 𝔸 (El s) W) : 𝓟.Functional → GLocal ⟨.inr (.observe s), 𝓟⟩
  | new : GLocal ⟨.inr .new, PUnit.unit⟩

variable (M₀ El) in
/-- The actions of a typed term. -/
inductive GAct : (ghostSig 𝔸 S₀ El W).Act → Prop
  | loc {a : (ghostSig 𝔸 S₀ El W).Act} : GLocal El M₀ a → GAct a
  | inhale {s : Srt} (𝓟 : Fam 𝔸 (El s) W) : GAct ⟨.inr (.inhale s), 𝓟⟩

end Machine

end SSA
