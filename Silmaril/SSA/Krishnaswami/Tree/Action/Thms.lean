module

public import Silmaril.SSA.Krishnaswami.Tree.Action.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Tree.Action

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Action.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom OmegaCompletePartialOrder

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y]

namespace Raw

theorem permStep_one : permStep (1 : FinPerm 𝔸) = (id : (Σ a : S.Act, S.R a) → _) :=
  proof_permStep_one

theorem permStep_mul (π σ : FinPerm 𝔸) :
    permStep (π * σ) = (permStep π ∘ permStep σ : (Σ a : S.Act, S.R a) → _) :=
  proof_permStep_mul π σ

theorem perm_one (t : Raw S.R X) : perm (1 : FinPerm 𝔸) t = t := by
  funext p
  simp only [perm, inv_one, permStep_one, List.map_id]
  exact Part.map_id' (fun l => one_smul _ l) _

theorem perm_mul (π σ : FinPerm 𝔸) (t : Raw S.R X) : perm (π * σ) t = perm π (perm σ t) :=
  proof_perm_mul π σ t

theorem perm_wf (π : FinPerm 𝔸) {t : Raw S.R X} (h : Wf t) : Wf (perm π t) :=
  proof_perm_wf π h

theorem perm_ret (π : FinPerm 𝔸) (x : X) : perm π (ret x : Raw S.R X) = ret (π • x) := by
  funext p
  cases p <;> simp [perm, ret]

theorem perm_child (π : FinPerm 𝔸) (t : Raw S.R X) (s : Σ a : S.Act, S.R a) :
    child (perm π t) s = perm π (child t (permStep π⁻¹ s)) :=
  proof_perm_child π t s

theorem child_perm_permStep (π : FinPerm 𝔸) (t : Raw S.R X) (s : Σ a : S.Act, S.R a) :
    child (perm π t) (permStep π s) = perm π (child t s) :=
  proof_child_perm_permStep π t s

/-- A permutation that fixes an action and one of its results fixes that step. -/
theorem permStep_eq_self (π : FinPerm 𝔸) (a : S.Act) (b : S.R a) (ha : π • a = a)
    (hb : (π • (b : S.Ret a.kind) : S.Ret a.kind) = b) :
    permStep π (⟨a, b⟩ : Σ a : S.Act, S.R a) = ⟨a, b⟩ :=
  proof_permStep_eq_self π a b ha hb

theorem perm_bind (π : FinPerm 𝔸) (k : X → Raw S.R Y) (p : Path S.R) (t : Raw S.R X) :
    (bind k (p.map (permStep π⁻¹)) t).map (π • ·) =
      bind (fun x => perm π (k (π⁻¹ • x))) p (perm π t) :=
  proof_perm_bind π k p t

theorem perm_none (π : FinPerm 𝔸) : perm π (fun _ => Part.none : Raw S.R X) = fun _ => Part.none := by
  funext p; simp [perm]

theorem perm_node (π : FinPerm 𝔸) (a : S.Act) (κ : S.R a → Raw S.R X) :
    perm π (node a κ) = node (π • a) fun r => perm π (κ (π⁻¹ • r : S.Ret a.kind)) :=
  proof_perm_node π a κ

end Raw

namespace Tree

instance instMulAction : MulAction (FinPerm 𝔸) (Tree S.R X) where
  smul π t := mk (Raw.perm π t.val) (Raw.perm_wf π t.val_wf)
  one_smul t := ext (Raw.perm_one t.val)
  mul_smul π σ t := ext (Raw.perm_mul π σ t.val)

@[simp] theorem smul_val (π : FinPerm 𝔸) (t : Tree S.R X) : (π • t).val = Raw.perm π t.val := rfl

theorem smul_ret (π : FinPerm 𝔸) (x : X) : π • (ret x : Tree S.R X) = ret (π • x) :=
  ext (Raw.perm_ret π x)

theorem smul_bot (π : FinPerm 𝔸) : π • (⊥ : Tree S.R X) = ⊥ :=
  ext (Raw.perm_none π)

/-- Sequencing is equivariant. -/
theorem smul_bind (π : FinPerm 𝔸) (t : Tree S.R X) (k : X → Tree S.R Y) :
    π • bind t k = bind (π • t) fun x => π • k (π⁻¹ • x) :=
  ext (funext fun p => Raw.perm_bind π (fun x => (k x).val) p t.val)

/-- A node is carried to the node of the permuted action. -/
theorem smul_node (π : FinPerm 𝔸) (a : S.Act) (κ : S.R a → Tree S.R X) :
    π • node a κ = node (π • a) fun r => π • κ (π⁻¹ • r : S.Ret a.kind) :=
  ext (Raw.perm_node π a fun r => (κ r).val)

/-- The subtree at a result, permuted, is the subtree of the permuted tree at the permuted
result. -/
theorem smul_sub (π : FinPerm 𝔸) (t : Tree S.R X) (a : S.Act) (b : S.R a) :
    π • t.sub a b = (π • t).sub (π • a) (π • (b : S.Ret a.kind) : S.Ret a.kind) :=
  ext (Raw.child_perm_permStep π t.val ⟨a, b⟩).symm

/-- The action respects the order. -/
theorem smul_mono (π : FinPerm 𝔸) {t t' : Tree S.R X} (h : t ≤ t') : π • t ≤ π • t' := by
  intro p l hl
  obtain ⟨l', hl', rfl⟩ := (Part.mem_map_iff _).1 hl
  exact (Part.mem_map_iff _).2 ⟨l', h _ _ hl', rfl⟩

end Tree

end SSA
