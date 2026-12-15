module

public import Silmaril.SSA.Krishnaswami.Run.Compose.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/ComposeEnd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Runs compose (lab-assertions-theory.md 3.3, 3.4 (a)), for runs that do not exit

`Halts P c w` says that some run of `c` from `w` reaches a node `a ▹ κ` in a state `w'` with
`P a w'`.  A run that faults and a run that is blocked are the two instances
(`faults_iff_halts`, `blocked_iff_halts`).

For `c ∈ T X`, a finitely supported `d : X → T Y`, and an equivariant `P`:

* `Halts.bind_left`, `Halts.bind_right`, `Halts.of_bind`: `c ; d` has such a run exactly when `c`
  has one, or `c` has a run that exits at `x`, with names avoiding `d`, and `d x` has one from
  there.
* `Diverges.bind_left`, `Diverges.bind_right`, `Diverges.of_bind`: the same for a run that
  diverges.

`Reaches.avoiding` is 3.3 for a finite run that need not exit: the names of each step can be
chosen to avoid a finite set, and the run then ends at a renaming of the configuration.
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A finite run in which the names of each step avoid `D` and the names shown earlier in the
run. -/
inductive ReachesAv : Finset 𝔸 → Tree S.R X → W → Tree S.R X → W → Prop
  | refl (D : Finset 𝔸) (c : Tree S.R X) (w : W) : ReachesAv D c w c w
  | step {D : Finset 𝔸} {c c' c'' : Tree S.R X} {w w' w'' : W} {B N : Finset 𝔸} :
      M.StepN c w B N c' w' → Disjoint B D → ReachesAv (D ∪ supp w ∪ N) c' w' c'' w'' →
      ReachesAv D c w c'' w''

/-- Some run of `c` from `w` reaches a node `a ▹ κ` in a state `w'` with `P a w'`. -/
def Halts (P : S.Act → W → Prop) (c : Tree S.R X) (w : W) : Prop :=
  ∃ c' w' a κ, M.Reaches c w c' w' ∧ c' = Tree.node a κ ∧ P a w'

theorem faults_iff_halts (c : Tree S.R X) (w : W) :
    M.Faults c w ↔ M.Halts (fun a w => M.step a w = none) c w := Iff.rfl

theorem blocked_iff_halts (c : Tree S.R X) (w : W) :
    M.Blocked c w ↔ M.Halts (fun a w => M.step a w = some ∅) c w := Iff.rfl

variable {M}

/-- The property "the step is a fault" is carried by permutations. -/
theorem Equivariant.fault (hE : M.Equivariant) (π : FinPerm 𝔸) (a : S.Act) (w : W)
    (h : M.step a w = none) : M.step (π • a) (π • w) = none := by
  rw [hE π a w, h]; rfl

/-- The property "the step has no outcome" is carried by permutations. -/
theorem Equivariant.block (hE : M.Equivariant) (π : FinPerm 𝔸) (a : S.Act) (w : W)
    (h : M.step a w = some ∅) : M.step (π • a) (π • w) = some ∅ := by
  rw [hE π a w, h]; simp

end Machine

end SSA
