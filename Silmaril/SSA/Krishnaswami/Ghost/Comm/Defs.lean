module

public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms
public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Comm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Ghost steps in either order (lab-assertions-theory.md 5.3)

The outcomes of two steps do not depend on their order, for

* `new` and any step (`exitsTo_new_comm`): the name is bound in the outcome, and the step
  invents no name;
* two inhales (`exitsTo_inhale_comm`);
* two exhales of determinate families (`exitsTo_exhale_comm`).

Before that, the representatives of the outcomes of the ghost steps whose private names are
names of the element and avoid what is in play.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Machine

open Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {Z : Type u} [Nominal 𝔸 Z]

variable (𝔸 S₀ El W) in
/-- The action instance `new`. -/
abbrev newA : (ghostSig 𝔸 S₀ El W).Act :=
  ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr .new) PUnit.unit

variable (S₀) in
/-- The action instance `inhale(𝓟)`. -/
abbrev inhA (s : Srt) (𝓟 : Fam 𝔸 (El s) W) : (ghostSig 𝔸 S₀ El W).Act :=
  ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.inhale s)) 𝓟

variable (S₀) in
/-- The action instance `exhale(𝓟)`. -/
abbrev exhA (s : Srt) (𝓟 : Fam 𝔸 (El s) W) : (ghostSig 𝔸 S₀ El W).Act :=
  ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale s)) 𝓟

variable (S₀) in
/-- The action instance `observe(𝓟)`. -/
abbrev obsA (s : Srt) (𝓟 : Fam 𝔸 (El s) W) : (ghostSig 𝔸 S₀ El W).Act :=
  ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.observe s)) 𝓟

end Machine

end SSA
