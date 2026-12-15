module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Tree.Basic.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Basic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open OmegaCompletePartialOrder

variable {Act : Type u} (R : Act → Type u) {X Y Z : Type u}

namespace Raw

variable {R}

theorem node_wf (a : Act) {κ : R a → Raw R X} (hκ : ∀ r, Wf (κ r)) : Wf (node a κ) :=
  proof_node_wf a hκ

theorem bind_node (k : X → Raw R Y) (a : Act) (κ : R a → Raw R X) (p : Path R) :
    bind k p (node a κ) = node a (fun r q => bind k q (κ r)) p :=
  proof_bind_node k a κ p

end Raw

/-- Trees over the actions `R` with leaves in `X`. -/
def Tree (X : Type u) : Type u := {t : Raw R X // Raw.Wf t}

namespace Tree

variable {R}

noncomputable instance : OmegaCompletePartialOrder (Tree R X) :=
  OmegaCompletePartialOrder.subtype Raw.Wf Raw.wf_ωSup

/-- The tree `⊥`. -/
instance : OrderBot (Tree R X) where
  bot := ⟨fun _ => Part.none, fun _ _ hd => hd.elim⟩
  bot_le _ _ _ hl := (Part.notMem_none _ hl).elim

/-- A well-formed labelling as a tree. -/
def mk (t : Raw R X) (h : Raw.Wf t) : Tree R X := ⟨t, h⟩

/-- The labelling of a tree. -/
def val (t : Tree R X) : Raw R X := t.1

theorem val_wf (t : Tree R X) : Raw.Wf t.val := t.2

@[simp] theorem val_mk (t : Raw R X) (h : Raw.Wf t) : (mk t h).val = t := rfl

theorem ext {t t' : Tree R X} (h : t.val = t'.val) : t = t' := Subtype.ext h

/-- The tree `ret x`. -/
def ret (x : X) : Tree R X := mk (Raw.ret x) (Raw.ret_wf x)

/-- Sequencing. -/
def bind (t : Tree R X) (k : X → Tree R Y) : Tree R Y :=
  mk (fun p => Raw.bind (fun x => (k x).val) p t.val) (Raw.bind_wf t.val_wf fun x => (k x).val_wf)

theorem val_cont : ωScottContinuous (val : Tree R X → Raw R X) :=
  ωScottContinuous.of_monotone_map_ωSup ⟨fun _ _ h => h, fun _ => rfl⟩

/-- A function into trees is ω-continuous if the underlying labelling is. -/
theorem cont_mk {α : Type*} [OmegaCompletePartialOrder α] {f : α → Raw R X}
    (hf : ωScottContinuous f) (hw : ∀ a, Raw.Wf (f a)) :
    ωScottContinuous fun a => mk (f a) (hw a) :=
  ωScottContinuous.of_monotone_map_ωSup
    ⟨fun _ _ h => hf.monotone h, fun c => ext (hf.map_ωSup c)⟩

/-- The tree with the action `a` at the root and the subtree `κ r` at the result `r`. -/
noncomputable def node (a : Act) (κ : R a → Tree R X) : Tree R X :=
  mk (Raw.node a fun r => (κ r).val) (Raw.node_wf a fun r => (κ r).val_wf)

/-- The tree that performs the action `a` and returns its result. -/
noncomputable def op (a : Act) : Tree R (R a) := node a ret

theorem bind_node (a : Act) (κ : R a → Tree R X) (k : X → Tree R Y) :
    bind (node a κ) k = node a fun r => bind (κ r) k :=
  ext (funext fun p => Raw.bind_node (fun x => (k x).val) a (fun r => (κ r).val) p)

/-- The subtree of `t` at the result `r` of the action `a`. -/
def sub (t : Tree R X) (a : Act) (r : R a) : Tree R X :=
  mk (Raw.child t.val ⟨a, r⟩) (t.val_wf.child ⟨a, r⟩)

end Tree

end SSA
