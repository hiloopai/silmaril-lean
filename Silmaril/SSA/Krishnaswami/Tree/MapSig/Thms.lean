module

public import Silmaril.SSA.Krishnaswami.Tree.MapSig.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Tree.MapSig.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/MapSig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom OmegaCompletePartialOrder Dom

variable {A A' : Type u} {R : A → Type u} {R' : A' → Type u} {X Y : Type u}

namespace Tree

variable (f : A → A') (g : ∀ a, R' (f a) ≃ R a)

theorem mapSig_op (a : A) :
    mapSig f g (op a : Tree R (R a)) = node (f a) fun r => ret (g a r) :=
  proof_mapSig_op f g a

/-- The map keeps sequencing. -/
theorem mapSig_bind (t : Tree R X) (k : X → Tree R Y) :
    mapSig f g (bind t k) = bind (mapSig f g t) fun x => mapSig f g (k x) :=
  proof_mapSig_bind f g t k

/-- The map keeps loops. -/
theorem mapSig_dagger (c : X → Tree R (Y ⊕ X)) (x : X) :
    mapSig f g (dagger c x) = dagger (fun x => mapSig f g (c x)) x :=
  proof_mapSig_dagger f g c x

variable {f g}

/-- The map is injective if the map of actions is. -/
theorem mapSig_injective (hf : Function.Injective f) :
    Function.Injective (mapSig f g : Tree R X → Tree R' X) :=
  proof_mapSig_injective hf

theorem mapSig_eq_bot_iff {t : Tree R X} : mapSig f g t = ⊥ ↔ t = ⊥ :=
  proof_mapSig_eq_bot_iff

theorem mapSig_eq_ret_iff {t : Tree R X} {x : X} : mapSig f g t = ret x ↔ t = ret x :=
  proof_mapSig_eq_ret_iff

end Tree

/-! ## Equivariance -/

namespace Tree

variable {𝔸 : Type*} {S S' : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] [∀ k, MulAction (FinPerm 𝔸) (S'.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S'.Ret k)] {X : Type u} [MulAction (FinPerm 𝔸) X]
  {f : S.Act → S'.Act} {g : ∀ a, S'.R (f a) ≃ S.R a}

/-- The map is equivariant if the map of actions and the map of results are. -/
theorem smul_mapSig (hf : ∀ (π : FinPerm 𝔸) a, f (π • a) = π • f a)
    (hg : ∀ (π : FinPerm 𝔸) a (r : S.R a),
      HEq ((g (π • a)).symm (π • (r : S.Ret a.kind) : S.Ret a.kind))
        (π • ((g a).symm r : S'.Ret (f a).kind) : S'.Ret (f a).kind))
    (π : FinPerm 𝔸) (c : Tree S.R X) : π • mapSig f g c = mapSig f g (π • c) :=
  proof_smul_mapSig hf hg π c

/-- A support of a tree supports the tree read over other actions. -/
theorem mapSig_supports (hf : ∀ (π : FinPerm 𝔸) a, f (π • a) = π • f a)
    (hg : ∀ (π : FinPerm 𝔸) a (r : S.R a),
      HEq ((g (π • a)).symm (π • (r : S.Ret a.kind) : S.Ret a.kind))
        (π • ((g a).symm r : S'.Ret (f a).kind) : S'.Ret (f a).kind))
    {s : Set 𝔸} {c : Tree S.R X} (hs : Supports s c) : Supports s (mapSig f g c) :=
  fun π hπ => by rw [smul_mapSig hf hg, hs π hπ]

end Tree

end SSA
