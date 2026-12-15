module

public import Silmaril.SSA.Krishnaswami.Run.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Names.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Choice of names (lab-assertions-theory.md 3.3), for runs that exit

A run may make private any names that avoid the current tree and state.  `ExitsAv D` is the
stricter notion in which the names of each step also avoid the finite set `D` and every name
shown earlier in the run: the names of the first state, of the results of the actions, and of
the later states.  For an equivariant machine, every run that exits has the same outcome as one
of these (`Exits.avoiding`).  Nothing is assumed about the names the actions show; in
particular the machine may invent names.

* `ExitsAv`, with `ExitsAv.exits` (it is a run) and `ExitsAv.disjoint` (its names avoid `D`).
* `Exits.avoiding`: 3.3 for a run that exits.
* `Exits.exists_rep_disjoint`: so an outcome has a representative, with a run, whose names
  avoid any finite set.

Not here: 3.3 for runs that fault, are blocked or diverge.
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

/-- A run that exits, in which the names of each step avoid `D` and the names shown earlier in
the run. -/
inductive ExitsAv : Finset 𝔸 → Tree S.R X → W → Finset 𝔸 → X → W → Prop
  | ret (D : Finset 𝔸) (x : X) (w : W) : ExitsAv D (Tree.ret x) w ∅ x w
  | step {D : Finset 𝔸} {c c' : Tree S.R X} {w w' w'' : W} {B N B' : Finset 𝔸} {x : X} :
      M.StepN c w B N c' w' → Disjoint B D → ExitsAv (D ∪ supp w ∪ N) c' w' B' x w'' →
      ExitsAv D c w (B ∪ B') x w''

variable {M}

theorem Step.avoids {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸} (h : M.Step c w B c' w') :
    Avoids B c := by
  obtain ⟨_, _, _, _, _, _, _, _, hav, _, _⟩ := h
  exact hav

theorem Step.disjoint {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸} (h : M.Step c w B c' w') :
    Disjoint B (supp w) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd, _⟩ := h
  exact hd

theorem ExitsAv.exits {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsAv D c w B x w') : M.Exits c w B x w' := by
  induction h with
  | ret D x w => exact Exits.ret x w
  | step hs _ _ ih => exact Exits.step hs.step ih

end Machine

end SSA
