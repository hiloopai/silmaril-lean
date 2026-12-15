module

public import Silmaril.SSA.Krishnaswami.Run.Unique.Thms
public import Silmaril.SSA.Krishnaswami.Run.Op.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Prefix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two programs that differ in a prefix (lab-assertions-proof.md 5.3, first paragraph)

`out_bind_congr`: if `c` and `c'` have the same `out` from `w`, so have `c ; d` and `c' ; d`.
So an equation between two programs with a common continuation is an equation between their
prefixes, from each state.  `ExitsTo.bind` composes outcomes, and `out_eq_of_exits` compares
two trees that neither fault nor diverge.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-! ### Describing the outcomes of a tree -/

/-- From `w` the tree `c` neither faults nor diverges, and its outcomes are the elements of `O`. -/
def OutIs (M : Machine 𝔸 S W) (c : Tree S.R X) (w : W) (O : Set (Res 𝔸 (X × W))) : Prop :=
  ¬ M.Faults c w ∧ ¬ M.Diverges c w ∧ ∀ o, M.ExitsTo c w o ↔ o ∈ O

/-! ### Two steps in either order -/

section Two

variable {Z : Type u} [Nominal 𝔸 Z]

/-- `let x = a; let y = b; ret (f x y)` -/
noncomputable def two (a b : S.Act) (f : S.R a → S.R b → Z) : Tree S.R Z :=
  Tree.bind (Tree.op a) fun x => Tree.bind (Tree.op b) fun y => Tree.ret (f x y)

end Two

end Machine

end SSA
