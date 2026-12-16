module

public import Silmaril.SSA.MixedSafety.Stage.Defs

@[expose] public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV
open scoped ProdAlg

variable {𝔸 F L X I : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  [Nominal 𝔸 L] [Nominal 𝔸 X] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  (i : I) (P : Fam 𝔸 (El i) (State 𝔸 F))

/-- Pair the result so far with the heap observation. -/
noncomputable def probe (x : X) : SSA.Tree (thrSigF 𝔸 L (signature 𝔸 F El)).R (X × El i) :=
  SSA.Tree.node (⟨.inl (.inr (.observe i)), P⟩ : (thrSigF 𝔸 L (signature 𝔸 F El)).Act)
    fun b => Tree.ret (x, b)

/-- Run any program of the atomic stage. On return, take a ghost
observation whose reply contributes to the final answer. -/
noncomputable def readAfter (c : SSA.Tree (thrSigF 𝔸 L (Atomic.asig 𝔸)).R X) :
    SSA.Tree (thrSigF 𝔸 L (signature 𝔸 F El)).R (X × El i) :=
  (Tree.relabel (ghostIncl 𝔸 (Atomic.asig 𝔸) El (State 𝔸 F)) ghostIncl_retBij c).bind
    (probe El i P)

end Silmaril.SSA.MixedSafety
