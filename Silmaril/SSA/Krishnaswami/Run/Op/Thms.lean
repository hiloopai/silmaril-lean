module

public import Silmaril.SSA.Krishnaswami.Run.BehaveIter.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Run.Op

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Op.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The runs of one action

`Tree.op a` is the tree `a ▹ ret`.  Its runs are the steps of `a`:

* `exits_op_iff`, `exitsTo_op_iff`: its outcomes are those of the step;
* `faults_op_iff`, `blocked_op_iff`, `not_diverges_op`.

`Tree.node_eq_bind`: `a ▹ κ` is `op a ; κ`, so the rules for an action followed by a
continuation come from these and the composition of runs.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Tree

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem node_eq_bind (a : S.Act) (κ : S.R a → Tree S.R X) : node a κ = bind (op a) κ :=
  proof_node_eq_bind a κ

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A support of an action supports its tree. -/
theorem supports_op {s : Set 𝔸} {a : S.Act} (h : Supports s a) :
    Supports s (op a : Tree S.R (S.R a)) :=
  proof_supports_op h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_op (π : FinPerm 𝔸) (a : S.Act) :
    π • (op a : Tree S.R (S.R a)) = (op (π • a) : Tree S.R (S.R a)) :=
  proof_smul_op π a

end Tree

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

theorem avoids_op_iff {a : S.Act} {B : Finset 𝔸} :
    Avoids B (Tree.op a : Tree S.R (S.R a)) ↔ Disjoint B (supp a) :=
  proof_avoids_op_iff

theorem step_op_iff {a : S.Act} {w w' : W} {B : Finset 𝔸} {c' : Tree S.R (S.R a)} :
    M.Step (Tree.op a) w B c' w' ↔ ∃ O b, M.step a w = some O ∧ Res.mk B (b, w') ∈ O ∧
      B ⊆ supp (b, w') ∧ Disjoint B (supp a) ∧ Disjoint B (supp w) ∧ c' = Tree.ret b :=
  proof_step_op_iff

theorem exits_op_iff {a : S.Act} {w w' : W} {B : Finset 𝔸} {x : S.R a} :
    M.Exits (Tree.op a) w B x w' ↔ ∃ O, M.step a w = some O ∧ Res.mk B (x, w') ∈ O ∧
      B ⊆ supp (x, w') ∧ Disjoint B (supp a) ∧ Disjoint B (supp w) :=
  proof_exits_op_iff

/-- The outcomes of `op a` are those of the step of `a`. -/
theorem exitsTo_op_iff {a : S.Act} {w : W} {o : Res 𝔸 (S.R a × W)} :
    M.ExitsTo (Tree.op a) w o ↔ ∃ O, M.step a w = some O ∧ o ∈ O :=
  proof_exitsTo_op_iff

theorem reaches_op {a : S.Act} {w w' : W} {c' : Tree S.R (S.R a)}
    (h : M.Reaches (Tree.op a) w c' w') : (c' = Tree.op a ∧ w' = w) ∨ ∃ b, c' = Tree.ret b :=
  proof_reaches_op h

theorem faults_op_iff {a : S.Act} {w : W} : M.Faults (Tree.op a) w ↔ M.step a w = none :=
  proof_faults_op_iff

theorem blocked_op_iff {a : S.Act} {w : W} : M.Blocked (Tree.op a) w ↔ M.step a w = some ∅ :=
  proof_blocked_op_iff

theorem not_diverges_op {a : S.Act} {w : W} : ¬ M.Diverges (Tree.op a) w :=
  proof_not_diverges_op

/-! ### Triples and behavioural properties of one action -/

theorem Triple.op {a : S.Act} {P : Set W} {Q : Set (S.R a × W)}
    (H : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ∃ O, M.step a w = some O ∧
      ∀ o ∈ O, ∃ B₁ x₁ h' w₁, o = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧
        SepAlg.Join h' g w₁ ∧ (x₁, h') ∈ Q) : M.Triple (Tree.op a) P Q :=
  Triple.proof_op H

/-- The converse of `Triple.op`: a triple of one action is a statement about its step. -/
theorem Triple.of_op {a : S.Act} {P : Set W} {Q : Set (S.R a × W)}
    (hT : M.Triple (Tree.op a) P Q) :
    ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ∃ O, M.step a w = some O ∧
      ∀ o ∈ O, ∃ B₁ x₁ h' w₁, o = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧
        SepAlg.Join h' g w₁ ∧ (x₁, h') ∈ Q :=
  Triple.proof_of_op hT

theorem TripleTotal.op {a : S.Act} {P : Set W} {Q : Set (S.R a × W)}
    (H : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ∃ O, M.step a w = some O ∧ O ≠ ∅ ∧
      ∀ o ∈ O, ∃ B₁ x₁ h' w₁, o = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧
        SepAlg.Join h' g w₁ ∧ (x₁, h') ∈ Q) : M.TripleTotal (Tree.op a) P Q :=
  TripleTotal.proof_op H

/-- An action with exactly one outcome has one outcome. -/
theorem oneOut_op {a : S.Act} {w : W} {o : Res 𝔸 (S.R a × W)} (h : M.step a w = some {o}) :
    M.OneOut (Tree.op a) w :=
  proof_oneOut_op h

theorem roOut_op {a : S.Act} {w : W} {x : S.R a} (h : M.step a w = some {Res.mk ∅ (x, w)}) :
    M.RoOut (Tree.op a) w :=
  proof_roOut_op h

theorem Nb.op {a : S.Act} {P : Set W} {D₀ : Finset 𝔸}
    (H : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ∃ O, M.step a w = some O ∧ O ≠ ∅ ∧
      ∀ B x w', Res.mk B (x, w') ∈ O → Disjoint B (D₀ ∪ supp h ∪ supp g) →
        ∃ h', SepAlg.Join h' g w' ∧ supp (x, h') ⊆ D₀ ∪ supp h ∪ B) :
    M.Nb D₀ (Tree.op a) P :=
  Nb.proof_op H

end Machine

end SSA
