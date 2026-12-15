module

public import Silmaril.SSA.Krishnaswami.Run.ComposeEnd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Defs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two threads: runs with names apart, and pools (lab-assertions-par.md §2, for two threads)

A *pool* here is two trees that run by interleaving on one state.  Definitions and the
facts that do not depend on what the threads own.

* `ExitsD D`, `DivD D`: a run of one tree whose names are *apart*: the names of each step avoid
  the finite set `D`, which then grows by them.  For an equivariant machine these give the
  outcomes of `Exits` (`Exits.exitsD`); for one that also invents no name, the divergence of
  `Diverges` (`divD_iff`).
* `PStep`, `PExits D`, `PDiv D`: a step of a pool is a step of one of its two threads; a
  pool exits when both threads have; it diverges when a thread is `⊥` or the run is
  infinite.  The names of a run of a pool are apart, by definition.

Not here: pools of more than two threads, `par` and `spawn` as nodes of a tree, and the
fact that a run of a pool whose names are not apart has the same outcome as one whose
names are (lab-assertions-par.md 2.4).
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-! ## One tree, names apart -/

/-- A run that exits, in which the names of each step avoid `D` and the names of the earlier
steps. -/
inductive ExitsD : Finset 𝔸 → Tree S.R X → W → Finset 𝔸 → X → W → Prop
  | ret (D : Finset 𝔸) (x : X) (w : W) : ExitsD D (Tree.ret x) w ∅ x w
  | step {D : Finset 𝔸} {c c' : Tree S.R X} {w w' w'' : W} {B B' : Finset 𝔸} {x : X} :
      M.Step c w B c' w' → Disjoint B D → ExitsD (D ∪ B) c' w' B' x w'' →
      ExitsD D c w (B ∪ B') x w''

/-- A finite run with names apart. -/
inductive ReachesD : Finset 𝔸 → Tree S.R X → W → Finset 𝔸 → Tree S.R X → W → Prop
  | refl (D : Finset 𝔸) (c : Tree S.R X) (w : W) : ReachesD D c w ∅ c w
  | step {D : Finset 𝔸} {c c' c'' : Tree S.R X} {w w' w'' : W} {B B' : Finset 𝔸} :
      M.Step c w B c' w' → Disjoint B D → ReachesD (D ∪ B) c' w' B' c'' w'' →
      ReachesD D c w (B ∪ B') c'' w''

/-- A run that diverges, with names apart. -/
def DivD (D : Finset 𝔸) (c : Tree S.R X) (w : W) : Prop :=
  ∃ I : Finset 𝔸 → Tree S.R X → W → Prop, I D c w ∧
    ∀ D c w, I D c w → c = ⊥ ∨ ∃ B c' w', M.Step c w B c' w' ∧ Disjoint B D ∧ I (D ∪ B) c' w'

variable {M}

theorem ExitsD.exits {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c w B x w') : M.Exits c w B x w' := by
  induction h with
  | ret D x w => exact Exits.ret x w
  | step hs _ _ ih => exact Exits.step hs ih

/-! ## Pools of two threads -/

variable (M)

/-- A step of a pool: a step of the first thread or of the second. -/
inductive PStep : Tree S.R X → Tree S.R Y → W → Finset 𝔸 → Tree S.R X → Tree S.R Y → W → Prop
  | left {c₁ c₁' : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W} {B : Finset 𝔸} :
      M.Step c₁ w B c₁' w' → PStep c₁ c₂ w B c₁' c₂ w'
  | right {c₁ : Tree S.R X} {c₂ c₂' : Tree S.R Y} {w w' : W} {B : Finset 𝔸} :
      M.Step c₂ w B c₂' w' → PStep c₁ c₂ w B c₁ c₂' w'

/-- A run of a pool that exits: both threads have.  The names are apart. -/
inductive PExits : Finset 𝔸 → Tree S.R X → Tree S.R Y → W → Finset 𝔸 → X → Y → W → Prop
  | ret (D : Finset 𝔸) (x : X) (y : Y) (w : W) : PExits D (Tree.ret x) (Tree.ret y) w ∅ x y w
  | step {D : Finset 𝔸} {c₁ c₁' : Tree S.R X} {c₂ c₂' : Tree S.R Y} {w w' w'' : W}
      {B B' : Finset 𝔸} {x : X} {y : Y} :
      M.PStep c₁ c₂ w B c₁' c₂' w' → Disjoint B D → PExits (D ∪ B) c₁' c₂' w' B' x y w'' →
      PExits D c₁ c₂ w (B ∪ B') x y w''

/-- A run of a pool that diverges: a thread is `⊥`, or the run is infinite.  The names are
apart. -/
def PDiv (D : Finset 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (w : W) : Prop :=
  ∃ I : Finset 𝔸 → Tree S.R X → Tree S.R Y → W → Prop, I D c₁ c₂ w ∧
    ∀ D c₁ c₂ w, I D c₁ c₂ w → c₁ = ⊥ ∨ c₂ = ⊥ ∨
      ∃ B c₁' c₂' w', M.PStep c₁ c₂ w B c₁' c₂' w' ∧ Disjoint B D ∧ I (D ∪ B) c₁' c₂' w'

/-- A configuration that some run of a pool reaches, with names apart. -/
inductive PReaches : Finset 𝔸 → Tree S.R X → Tree S.R Y → W → Tree S.R X → Tree S.R Y → W → Prop
  | refl (D : Finset 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (w : W) : PReaches D c₁ c₂ w c₁ c₂ w
  | step {D : Finset 𝔸} {c₁ c₁' c₁'' : Tree S.R X} {c₂ c₂' c₂'' : Tree S.R Y} {w w' w'' : W}
      {B : Finset 𝔸} :
      M.PStep c₁ c₂ w B c₁' c₂' w' → Disjoint B D → PReaches (D ∪ B) c₁' c₂' w' c₁'' c₂'' w'' →
      PReaches D c₁ c₂ w c₁'' c₂'' w''

/-- `o` is the outcome of a run of the pool that exits. -/
def PExitsTo (D : Finset 𝔸) (c₁ : Tree S.R X) (c₂ : Tree S.R Y) (w : W)
    (o : Res 𝔸 ((X × Y) × W)) : Prop :=
  ∃ B x y w', M.PExits D c₁ c₂ w B x y w' ∧ o = Res.mk B ((x, y), w')

end Machine

end SSA
