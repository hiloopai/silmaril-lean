module

public import Silmaril.SSA.Krishnaswami.Tree.MapSig.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Tree.MapSig.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/MapSig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom OmegaCompletePartialOrder Dom

variable {A A' : Type u} {R : A → Type u} {R' : A' → Type u} {X Y : Type u}

namespace Raw

variable (f : A → A') (g : ∀ a, R' (f a) ≃ R a)

theorem mapSig_wf (t : Raw R X) : Wf (fun p => mapSig f g p t) :=
  proof_mapSig_wf f g t

theorem mapSig_ret (x : X) (p : Path R') : mapSig f g p (ret x : Raw R X) = ret x p := by
  cases p <;> simp [mapSig, ret]

theorem mapSig_none (p : Path R') :
    mapSig f g p (fun _ => Part.none : Raw R X) = Part.none := by
  cases p <;> simp [mapSig]

theorem mapSig_node (a : A) (κ : R a → Raw R X) (p : Path R') :
    mapSig f g p (node a κ) = node (f a) (fun r q => mapSig f g q (κ (g a r))) p :=
  proof_mapSig_node f g a κ p

/-- The map is ω-continuous. -/
theorem mapSig_cont (p : Path R') : ωScottContinuous fun t : Raw R X => mapSig f g p t :=
  proof_mapSig_cont f g p

end Raw

namespace Tree

/-- A tree over `R`, read over `R'`: the action `a` is `f a`, with the same results. -/
noncomputable def mapSig (f : A → A') (g : ∀ a, R' (f a) ≃ R a) (t : Tree R X) : Tree R' X :=
  mk (fun p => Raw.mapSig f g p t.val) (Raw.mapSig_wf f g t.val)

variable (f : A → A') (g : ∀ a, R' (f a) ≃ R a)

theorem mapSig_ret (x : X) : mapSig f g (ret x : Tree R X) = ret x :=
  ext (funext fun p => Raw.mapSig_ret f g x p)

theorem mapSig_bot : mapSig f g (⊥ : Tree R X) = ⊥ :=
  ext (funext fun p => Raw.mapSig_none f g p)

/-- The node `a ▹ κ` is the node `f a ▹ (κ ∘ g a)`. -/
theorem mapSig_node (a : A) (κ : R a → Tree R X) :
    mapSig f g (node a κ) = node (f a) fun r => mapSig f g (κ (g a r)) :=
  ext (funext fun p => Raw.mapSig_node f g a (fun r => (κ r).val) p)

/-- The map is ω-continuous. -/
theorem mapSig_cont : ωScottContinuous (mapSig f g : Tree R X → Tree R' X) :=
  cont_mk (f := fun t : Tree R X => fun p => Raw.mapSig f g p t.val)
    (ωScottContinuous.of_apply₂ fun p => (Raw.mapSig_cont f g p).comp val_cont)
    fun t => Raw.mapSig_wf f g t.val

theorem mapSig_mono {t t' : Tree R X} (h : t ≤ t') : mapSig f g t ≤ mapSig f g t' :=
  (mapSig_cont f g).monotone h

variable {f g}

/-- Two nodes are equal if their actions are equal and their subtrees are equal at equal
results. -/
theorem node_congr {a a' : A} {κ : R a → Tree R X} {κ' : R a' → Tree R X} (h : a = a')
    (hκ : ∀ r r', HEq r r' → κ r = κ' r') : node a κ = node a' κ' := by
  subst h
  exact congrArg (node a) (funext fun r => hκ r r HEq.rfl)

end Tree

end SSA
