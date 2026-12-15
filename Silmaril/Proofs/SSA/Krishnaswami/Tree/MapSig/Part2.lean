module

public import Silmaril.SSA.Krishnaswami.Tree.MapSig.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/MapSig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom OmegaCompletePartialOrder Dom

variable {A A' : Type u} {R : A → Type u} {R' : A' → Type u} {X Y : Type u}

namespace Tree

variable (f : A → A') (g : ∀ a, R' (f a) ≃ R a)

theorem proof_mapSig_op (a : A) :
    mapSig f g (op a : Tree R (R a)) = node (f a) fun r => ret (g a r) := by
  unfold op
  rw [mapSig_node]
  congr 1
  funext r
  exact mapSig_ret f g _

theorem proof_mapSig_bind (t : Tree R X) (k : X → Tree R Y) :
    mapSig f g (bind t k) = bind (mapSig f g t) fun x => mapSig f g (k x) := by
  refine eq_of_bisim (fun u u' => ∃ t : Tree R X,
    u = mapSig f g (bind t k) ∧ u' = bind (mapSig f g t) fun x => mapSig f g (k x)) ?_
    ⟨t, rfl, rfl⟩
  rintro u u' ⟨t, rfl, rfl⟩
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [bot_bind, mapSig_bot], by rw [mapSig_bot, bot_bind]⟩)
  · exact Or.inl (by rw [ret_bind, mapSig_ret, ret_bind])
  · refine Or.inr (Or.inr (Or.inr ⟨f a, fun r => mapSig f g (bind (κ (g a r)) k),
      fun r => bind (mapSig f g (κ (g a r))) fun x => mapSig f g (k x), ?_, ?_,
      fun r => ⟨κ (g a r), rfl, rfl⟩⟩))
    · rw [bind_node, mapSig_node]
    · rw [mapSig_node, bind_node]

theorem proof_mapSig_dagger (c : X → Tree R (Y ⊕ X)) (x : X) :
    mapSig f g (dagger c x) = dagger (fun x => mapSig f g (c x)) x := by
  have h := lfp_fusion (F := dagF c) (G := dagF fun x => mapSig f g (c x))
    (u := fun (φ : X → Tree R Y) (x : X) => mapSig f g (φ x)) (dagF_cont c) (dagF_cont _)
    (ωScottContinuous.of_apply₂ fun x => (mapSig_cont f g).comp (ωScottContinuous.apply x))
    (funext fun _ => mapSig_bot f g) fun φ => by
      funext x
      simp only [dagF]
      rw [proof_mapSig_bind]
      congr 1
      funext z
      cases z with
      | inl y => exact mapSig_ret f g y
      | inr x' => rfl
  exact congrFun h x

variable {f g}

theorem proof_mapSig_injective (hf : Function.Injective f) :
    Function.Injective (mapSig f g : Tree R X → Tree R' X) := by
  intro t t' h
  refine eq_of_bisim (fun t t' : Tree R X => mapSig f g t = mapSig f g t') ?_ h
  intro t t' h
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩ <;>
    rcases Tree.cases t' with rfl | ⟨x', rfl⟩ | ⟨a', κ', rfl⟩
  · exact Or.inl rfl
  · rw [mapSig_bot, mapSig_ret] at h
    exact (bot_ne_ret _ h).elim
  · rw [mapSig_bot, mapSig_node] at h
    exact (bot_ne_node _ _ h).elim
  · rw [mapSig_bot, mapSig_ret] at h
    exact (bot_ne_ret _ h.symm).elim
  · rw [mapSig_ret, mapSig_ret] at h
    exact Or.inl (congrArg ret (ret_inj h))
  · rw [mapSig_ret, mapSig_node] at h
    exact (ret_ne_node _ _ _ h).elim
  · rw [mapSig_bot, mapSig_node] at h
    exact (bot_ne_node _ _ h.symm).elim
  · rw [mapSig_ret, mapSig_node] at h
    exact (ret_ne_node _ _ _ h.symm).elim
  · rw [mapSig_node, mapSig_node] at h
    obtain rfl := hf (node_act_inj h)
    refine Or.inr (Or.inr (Or.inr ⟨a, κ, κ', rfl, rfl, fun b => ?_⟩))
    have := congrFun (node_inj h) ((g a).symm b)
    simpa using this

theorem proof_mapSig_eq_bot_iff {t : Tree R X} : mapSig f g t = ⊥ ↔ t = ⊥ := by
  refine ⟨fun h => ?_, fun h => h ▸ mapSig_bot f g⟩
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rfl
  · rw [mapSig_ret] at h
    exact (bot_ne_ret _ h.symm).elim
  · rw [mapSig_node] at h
    exact (bot_ne_node _ _ h.symm).elim

theorem proof_mapSig_eq_ret_iff {t : Tree R X} {x : X} : mapSig f g t = ret x ↔ t = ret x := by
  refine ⟨fun h => ?_, fun h => h ▸ mapSig_ret f g x⟩
  rcases Tree.cases t with rfl | ⟨x', rfl⟩ | ⟨a, κ, rfl⟩
  · rw [mapSig_bot] at h
    exact (bot_ne_ret _ h).elim
  · rw [mapSig_ret] at h
    rw [ret_inj h]
  · rw [mapSig_node] at h
    exact (ret_ne_node _ _ _ h.symm).elim

end Tree

namespace Tree

variable {𝔸 : Type*} {S S' : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] [∀ k, MulAction (FinPerm 𝔸) (S'.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S'.Ret k)] {X : Type u} [MulAction (FinPerm 𝔸) X]
  {f : S.Act → S'.Act} {g : ∀ a, S'.R (f a) ≃ S.R a}

theorem proof_smul_mapSig (hf : ∀ (π : FinPerm 𝔸) a, f (π • a) = π • f a)
    (hg : ∀ (π : FinPerm 𝔸) a (r : S.R a),
      HEq ((g (π • a)).symm (π • (r : S.Ret a.kind) : S.Ret a.kind))
        (π • ((g a).symm r : S'.Ret (f a).kind) : S'.Ret (f a).kind))
    (π : FinPerm 𝔸) (c : Tree S.R X) : π • mapSig f g c = mapSig f g (π • c) := by
  refine eq_of_bisim (fun u u' => ∃ c : Tree S.R X,
    u = π • mapSig f g c ∧ u' = mapSig f g (π • c)) ?_ ⟨c, rfl, rfl⟩
  rintro u u' ⟨c, rfl, rfl⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [mapSig_bot, smul_bot], by rw [smul_bot, mapSig_bot]⟩)
  · exact Or.inl (by rw [mapSig_ret, smul_ret, smul_ret, mapSig_ret])
  · refine Or.inr (Or.inr (Or.inr ⟨π • f a,
      fun r => π • mapSig f g (κ (g a (π⁻¹ • r : S'.Ret (f a).kind))),
      fun r => mapSig f g (π • κ (π⁻¹ • (π • g a (π⁻¹ • r : S'.Ret (f a).kind) : S.Ret a.kind) :
        S.Ret a.kind)), ?_, ?_, fun r => ⟨_, rfl, ?_⟩⟩))
    · rw [mapSig_node, smul_node]
    · rw [smul_node, mapSig_node]
      refine node_congr (hf π a) fun r r' hr => ?_
      have h1 := hg π a (g a (π⁻¹ • r' : S'.Ret (f a).kind))
      rw [Equiv.symm_apply_apply, smul_inv_smul] at h1
      obtain rfl : r = (g (π • a)).symm (π • g a (π⁻¹ • r' : S'.Ret (f a).kind) : S.Ret a.kind) :=
        eq_of_heq (hr.trans h1.symm)
      rw [Equiv.apply_symm_apply]
    · beta_reduce
      rw [inv_smul_smul]

end Tree

end SSA
