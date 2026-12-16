module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.Relabel.Thms
public import Silmaril.SSA.Krishnaswami.Thread.State.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/Relabel.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

namespace SSA

open Nom SepAlg

universe u

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] [NomSepAlg 𝔸 W]

theorem proof_restrict_step_eq_some_empty (M : Machine 𝔸 S' W) (f : ActSig.Hom 𝔸 S S') (a : S.Act)
    (w : W) : (M.restrict f).step a w = some ∅ ↔ M.step (f.act a) w = some ∅ := by
  rw [restrict_step]
  constructor
  · intro h
    obtain ⟨O, hO, e⟩ := Option.map_eq_some_iff.1 h
    exact hO.trans (congrArg some (Set.image_eq_empty.1 e))
  · intro h
    rw [h]
    exact congrArg some (Set.image_empty _)

end Machine

namespace thrSig

variable {𝔸 : Type u} [DecidableEq 𝔸] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {f : ActSig.Hom 𝔸 S S'}

omit [DecidableEq 𝔸] in
theorem proof_mapAct_smul (π : FinPerm 𝔸) (a : (thrSig 𝔸 S).Act) :
    mapAct f (π • a) = π • mapAct f a := by
  obtain ⟨k, v⟩ := a
  rcases k with k | k
  · exact ActSig.Act.ext rfl (heq_of_eq (f.arg_smul π k v))
  · rfl

theorem proof_mapRetFun_smul (π : FinPerm 𝔸) (k : (thrSig 𝔸 S).Kind)
    (r : (thrSig 𝔸 S').Ret (mapKind f k)) :
    mapRetFun f k (π • r) = π • mapRetFun f k r := by
  rcases k with k | k
  · exact f.ret_smul π k r
  · rfl

theorem proof_mapRet_symm_smul (hf : f.RetBij) (π : FinPerm 𝔸) (a : (thrSig 𝔸 S).Act)
    (r : (thrSig 𝔸 S).R a) :
    HEq ((mapRet hf (π • a)).symm (π • (r : (thrSig 𝔸 S).Ret a.kind) :
        (thrSig 𝔸 S).Ret a.kind))
      (π • ((mapRet hf a).symm r : (thrSig 𝔸 S').Ret (mapAct f a).kind) :
        (thrSig 𝔸 S').Ret (mapAct f a).kind) := by
  refine heq_of_eq ((mapRet hf a).injective ?_)
  have h1 : mapRet hf a ((mapRet hf (π • a)).symm
      (π • (r : (thrSig 𝔸 S).Ret a.kind) : (thrSig 𝔸 S).Ret a.kind)) =
      (π • (r : (thrSig 𝔸 S).Ret a.kind) : (thrSig 𝔸 S).Ret a.kind) :=
    (mapRet hf (π • a)).apply_symm_apply _
  refine h1.trans ?_
  have h2 := proof_mapRetFun_smul (f := f) π a.kind ((mapRet hf a).symm r)
  refine Eq.trans ?_ h2.symm
  exact congrArg (fun x : (thrSig 𝔸 S).Ret a.kind => π • x)
    ((mapRet hf a).apply_symm_apply r).symm

omit [DecidableEq 𝔸] in
theorem proof_mapAct_injective (hi : f.Inj) : Function.Injective (mapAct f) := by
  rintro ⟨k, v⟩ ⟨k', v'⟩ h
  rcases k with k | k <;> rcases k' with k' | k'
  · obtain ⟨hk, hv⟩ := ActSig.Act.mk.inj h
    obtain rfl := hi.1 (Sum.inl.inj hk)
    obtain rfl := hi.2 k (eq_of_heq hv)
    rfl
  · exact (Sum.inl_ne_inr (ActSig.Act.mk.inj h).1).elim
  · exact (Sum.inr_ne_inl (ActSig.Act.mk.inj h).1).elim
  · obtain ⟨hk, hv⟩ := ActSig.Act.mk.inj h
    obtain rfl := Sum.inr.inj hk
    obtain rfl := eq_of_heq hv
    rfl

end thrSig

namespace Tree

section Relabel₀

variable {𝔸 : Type u} [DecidableEq 𝔸] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type u} {f : ActSig.Hom 𝔸 S S'} {hf : f.RetBij}

omit [DecidableEq 𝔸] in
theorem proof_relabel₀_eq_ret {c : Tree (thrSig 𝔸 S).R X} {x : X} :
    relabel₀ f hf c = (ret x : Tree (thrSig 𝔸 S').R X) ↔ c = ret x :=
  mapSig_eq_ret_iff

omit [DecidableEq 𝔸] in
theorem proof_relabel₀_eq_thr {c : Tree (thrSig 𝔸 S).R X} {k : ThrKind.{u}}
    {v : ThrKind.Arg 𝔸 k} {κ' : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S').R X}
    (h : relabel₀ f hf c = node (⟨.inr k, v⟩ : (thrSig 𝔸 S').Act) κ') :
    ∃ κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X,
      c = node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ ∧ κ' = fun r => relabel₀ f hf (κ r) := by
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k₀ | k₀, v₀⟩, κ, rfl⟩
  · rw [relabel₀_bot] at h
    exact (bot_ne_node _ _ h).elim
  · rw [relabel₀_ret] at h
    exact (ret_ne_node _ _ _ h).elim
  · replace h := (relabel₀_act f hf k₀ v₀ κ).symm.trans h
    exact (Sum.inl_ne_inr (ActSig.Act.mk.inj (node_act_inj h)).1).elim
  · replace h := (relabel₀_thr f hf k₀ v₀ κ).symm.trans h
    obtain ⟨hk, hv⟩ := ActSig.Act.mk.inj (node_act_inj h)
    obtain rfl := Sum.inr.inj hk
    obtain rfl := eq_of_heq hv
    exact ⟨κ, rfl, (node_inj h).symm⟩

omit [DecidableEq 𝔸] in
theorem proof_relabel₀_eq_act {c : Tree (thrSig 𝔸 S).R X} {k' : S'.Kind} {v' : S'.Arg k'}
    {κ' : S'.Ret k' → Tree (thrSig 𝔸 S').R X}
    (h : relabel₀ f hf c = node (⟨.inl k', v'⟩ : (thrSig 𝔸 S').Act) κ') :
    ∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSig 𝔸 S).R X),
      c = node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ ∧
        (⟨k', v'⟩ : S'.Act) = (⟨f.kind k, f.arg k v⟩ : S'.Act) ∧
        HEq κ' (fun r : S'.Ret (f.kind k) => relabel₀ f hf (κ (f.ret k r))) := by
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k₀ | k₀, v₀⟩, κ, rfl⟩
  · rw [relabel₀_bot] at h
    exact (bot_ne_node _ _ h).elim
  · rw [relabel₀_ret] at h
    exact (ret_ne_node _ _ _ h).elim
  · replace h := (relabel₀_act f hf k₀ v₀ κ).symm.trans h
    obtain ⟨hk, hv⟩ := ActSig.Act.mk.inj (node_act_inj h)
    obtain rfl := Sum.inl.inj hk
    obtain rfl := eq_of_heq hv
    exact ⟨k₀, v₀, κ, rfl, rfl, heq_of_eq (node_inj h).symm⟩
  · replace h := (relabel₀_thr f hf k₀ v₀ κ).symm.trans h
    exact (Sum.inr_ne_inl (ActSig.Act.mk.inj (node_act_inj h)).1).elim

end Relabel₀

end Tree

section Ended

variable {𝔸 : Type u} {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type u} {f : ActSig.Hom 𝔸 S S'} {hf : f.RetBij}

theorem proof_ended_relabel₀_iff {t : Tree (thrSig 𝔸 S).R X} :
    Ended (Tree.relabel₀ f hf t) ↔ Ended t := by
  constructor
  · rintro (⟨x, e⟩ | ⟨κ', e⟩)
    · exact Or.inl ⟨x, Tree.proof_relabel₀_eq_ret.1 e⟩
    · obtain ⟨κ, rfl, -⟩ := Tree.proof_relabel₀_eq_thr e
      exact Or.inr ⟨κ, rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨κ, rfl⟩)
    · exact Or.inl ⟨x, Tree.relabel₀_ret f hf x⟩
    · exact Or.inr ⟨_, Tree.relabel₀_thr f hf .stop PUnit.unit κ⟩

end Ended

end SSA
