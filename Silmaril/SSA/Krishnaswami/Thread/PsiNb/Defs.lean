module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafe.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongCov.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiNb.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `Ψ_nb` along frames (notes/concurrent/model.md 5.8, proofs-laws.md (L3) (a))

`Ψ_nb(c, h)`: for each sequence of frames, if some run of `c` from `h` covers it, then some run
covers it and exits, or covers it and diverges at its last frame.  The frames come from an
environment with names, as for `≈_∥` (`AgreeNom` of `Par/AlongNom.lean`).

* `AEnds E D c h q q'`: beside `E`, from `(c, h)` with `E` at `q`, some run exits with `E` at `q'`, or
  some run goes to `q'` and then diverges with `E` standing still at `q'`.
* `NbAt D c w`: beside every environment with names, from every state `q` of it whose frame fits
  `w` (`Env.Fits`), and for every state `q'` that some run of `c` from `w` reaches, `AEnds` at `q'`.
* `psiNb`: the predicate on segments.  It is asked from `h · g` for every frame `g`, and of a
  tree that does not fault there.  The clause on names of the base note is not part of it.
* `psiNb_out`: in each frame the tree has an outcome, an exit or `⊥`.
* `psiNb_smul`: it is equivariant.
* `AExits.segEnd`: an exit of a run beside an environment, from `h · g`, is an end of the segment
  from `h`.
* `segLaws_nb`: it has the laws of a predicate on segments.

In an environment a state may be reached along several paths, and the run that `AEnds` gives
need not follow the path of the run that reached `q'`.  This is no weaker than asking for the
same path, since the paths of an environment with names are the states of another; that step
is not formalized.  The one place where the path matters is a loop that has come to `q'` and goes
on beside it; there the predicate is used beside `E.still`, in which no state is reached twice.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y Z Z' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Z']

/-- Beside `E`, from `(c, h)` with `E` at `q`: some run exits with `E` at `q'`, or some run goes to
`q'` and then diverges with `E` standing still at `q'`. -/
def AEnds (E : Env 𝔸 W) (D : Finset 𝔸) (c : Tree S.R Z) (h : W) (q q' : E.Q) : Prop :=
  (∃ B N x h', M.AExits E D c h q B N x h' q') ∨
    ∃ B N c' h', M.ARuns E D c h q B N c' h' q' ∧ M.ADiv E.still (D ∪ B ∪ N) c' h' q'

/-- `c` is not blocked from `w`, knowing `D`: beside every environment with names, from a state
whose frame fits `w`, if some run of `c` goes with the environment to a state `q'`, then some run
exits at `q'` or diverges at `q'`. -/
def NbAt (D : Finset 𝔸) (c : Tree S.R Z) (w : W) : Prop :=
  ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q q' : E.Q),
    D ∪ supp w ⊆ D₁ → E.Named D₁ → Supports (↑D₁ : Set 𝔸) q → E.Fits w q →
    ∀ (B N : Finset 𝔸) (c' : Tree S.R Z) (h' : W), M.ARuns E D₁ c w q B N c' h' q' →
      M.AEnds E D₁ c w q q'

/-- `Ψ_nb`, along frames: in every frame, the tree does not fault and is not blocked. -/
def psiNb : M.SegPred := fun _ _ D c h => ∀ g w, Join h g w → ¬ M.Faults c w ∧ M.NbAt D c w

variable {M}

/-! ## Loops -/

section Dagger

variable {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop} {D₀ : Finset 𝔸} {g : W}

local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger f))

/-- A state of the loop beside `E`, in the frame `g`: the part is a part of the invariant with
`g`, the names of the invariant, of the part and of the state of `E` are known, and the frame of
the state of `E` fits the part. -/
def LoopAt (I : Finset 𝔸 → X → W → Prop) (D₀ : Finset 𝔸) (g : W) (E : Env 𝔸 W)
    [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (x : X) (w : W) (q : E.Q) : Prop :=
  ∃ D h, D₀ ⊆ D ∧ I D x h ∧ Join h g w ∧ D ∪ supp w ⊆ D₁ ∧ E.Named D₁ ∧
    Supports (↑D₁ : Set 𝔸) q ∧ E.Fits w q

end Dagger

end Machine

end SSA
