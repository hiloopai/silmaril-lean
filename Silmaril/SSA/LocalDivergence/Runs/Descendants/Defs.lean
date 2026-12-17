module

public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Defs
public import Silmaril.SSA.Refinement.UniformSwap.Contact.Descendants.Defs

/-!
# A separating name at the return of a marked batch

Independent proofs for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.Ref.RunLimit

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 B W} {T : ThrModel I.toInterpretation N}
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Single-swap evidence at the actual feedback entry. The atom
and its substitute are both new relative to the batch start.
The named observer testing the swap may know both. -/
def SeparatingReturn (T : ThrModel I.toInterpretation N) (J : Set (X × Part 𝔸 W T.Fml))
    (sc : Finset 𝔸) (c : X → T.Tr (Y ⊕ X)) (τ : X → Z)
    (U : Finset 𝔸) (w : X × Part 𝔸 W T.Fml) : Prop :=
  ∃ D i j, U ⊆ D ∧ i ∉ U ∧ j ∉ U ∧ SwapWitness T J sc c τ D w.1 w.2 i j

open UniformSwap.Contact.Descendants

/-- A chain of live contacts with single-swap evidence, starting
from a given entry. Each selected input has its own marked test
against the projected loop. The membership statements use the
original invariant. -/
def SeparatingChain (T : ThrModel I.toInterpretation N) (J : Set (X × Part 𝔸 W T.Fml))
    (sc : Finset 𝔸) (c : X → T.Tr (Y ⊕ X)) (c' : Z → T.Tr (Y ⊕ Z)) (τ : X → Z)
    (v : X × Part 𝔸 W T.Fml) : Prop :=
  ∃ x a m ctx, Chain I.Mt T.sem sc c τ (SeparatingReturn T J sc c τ) v x a m ctx ∧
    ∀ i, x i ∈ J ∧ a i ∈ J ∧
      MarkTest T (sc ∪ supp (x i).1) (Tree.dagger c (x i).1) (Tree.dagger c' (τ (x i).1)) (x i).2

end SSA.Designated.Ref.RunLimit
