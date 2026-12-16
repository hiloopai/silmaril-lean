module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.Relabel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/Relabel.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

open Nom SepAlg

universe u

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] [NomSepAlg 𝔸 W]

theorem proof_restrict_actStep {M : Machine 𝔸 S' W} {f : ActSig.Hom 𝔸 S S'} (hf : f.RetBij) {a : S.Act}
    {w w' : W} {B : Finset 𝔸} {b' : S'.Ret (f.kind a.kind)} :
    (M.restrict f).ActStep a w B (f.ret a.kind b') w' ↔ M.ActStep (f.act a) w B b' w' := by
  have hs : supp (𝔸 := 𝔸) ((f.ret a.kind b', w') : S.Ret a.kind × W) = supp (b', w') := by
    rw [supp_prod, supp_prod, f.supp_ret hf]
  constructor
  · rintro ⟨O, hstep, hmem, hsub, hd⟩
    rw [restrict_step] at hstep
    obtain ⟨O', hstep', rfl⟩ := Option.map_eq_some_iff.1 hstep
    obtain ⟨o, ho, heq⟩ := hmem
    have hinv : ∀ o : Res 𝔸 (S'.Ret (f.kind a.kind) × W),
        Res.map (Prod.map (f.retInv hf a.kind) id : S.Ret a.kind × W → S'.Ret (f.kind a.kind) × W)
          (fun π x => Prod.ext (f.retInv_smul hf π a.kind x.1) rfl)
          (Res.map (backOut f a.kind) (backOut_smul f a.kind) o) = o := fun o => by
      induction o using Res.ind with
      | h B x =>
        rw [Res.map_mk, Res.map_mk]
        exact congrArg (Res.mk B) (Prod.ext (f.retInv_ret hf a.kind x.1) rfl)
    have ho' : o = Res.mk B (b', w') := by
      rw [← hinv o, heq, Res.map_mk]
      exact congrArg (Res.mk B) (Prod.ext (f.retInv_ret hf a.kind b') rfl)
    exact ⟨O', hstep', ho' ▸ ho, hs ▸ hsub, hd⟩
  · rintro ⟨O', hstep, hmem, hsub, hd⟩
    refine ⟨Res.map (backOut f a.kind) (backOut_smul f a.kind) '' O', ?_,
      ⟨_, hmem, Res.map_mk _ _ _ _⟩, hs.symm ▸ hsub, hd⟩
    rw [restrict_step, hstep]
    rfl

end Machine

namespace thrSigF

variable {𝔸 : Type u} [DecidableEq 𝔸] (Fml : Type u) [Nominal 𝔸 Fml] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] (f : ActSig.Hom 𝔸 S S')

variable {f}

theorem proof_mapAct_smul (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) :
    mapAct Fml f (π • a) = π • mapAct Fml f a := by
  obtain ⟨k, v⟩ := a
  rcases k with k | k
  · exact ActSig.Act.ext rfl (heq_of_eq (f.arg_smul π k v))
  · rfl

omit [Nominal 𝔸 Fml] in
theorem proof_mapRetFun_smul (π : FinPerm 𝔸) (k : (thrSigF 𝔸 Fml S).Kind)
    (r : (thrSigF 𝔸 Fml S').Ret (mapKind Fml f k)) :
    mapRetFun Fml f k (π • r) = π • mapRetFun Fml f k r := by
  rcases k with k | k
  · exact f.ret_smul π k r
  · rfl

theorem proof_mapRet_symm_smul (hf : f.RetBij) (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act)
    (r : (thrSigF 𝔸 Fml S).R a) :
    HEq ((mapRet Fml hf (π • a)).symm (π • (r : (thrSigF 𝔸 Fml S).Ret a.kind) :
        (thrSigF 𝔸 Fml S).Ret a.kind))
      (π • ((mapRet Fml hf a).symm r : (thrSigF 𝔸 Fml S').Ret (mapAct Fml f a).kind) :
        (thrSigF 𝔸 Fml S').Ret (mapAct Fml f a).kind) := by
  refine heq_of_eq ((mapRet Fml hf a).injective ?_)
  have h1 : mapRet Fml hf a ((mapRet Fml hf (π • a)).symm
      (π • (r : (thrSigF 𝔸 Fml S).Ret a.kind) : (thrSigF 𝔸 Fml S).Ret a.kind)) =
      (π • (r : (thrSigF 𝔸 Fml S).Ret a.kind) : (thrSigF 𝔸 Fml S).Ret a.kind) :=
    (mapRet Fml hf (π • a)).apply_symm_apply _
  refine h1.trans ?_
  have h2 := proof_mapRetFun_smul Fml (f := f) π a.kind ((mapRet Fml hf a).symm r)
  refine Eq.trans ?_ h2.symm
  exact congrArg (fun x : (thrSigF 𝔸 Fml S).Ret a.kind => π • x)
    ((mapRet Fml hf a).apply_symm_apply r).symm

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_mapAct_injective (hi : f.Inj) : Function.Injective (mapAct Fml f) := by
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

end thrSigF

namespace Tree

section Relabel

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X Y : Type u} (f : ActSig.Hom 𝔸 S S') (hf : f.RetBij)

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_relabel_ret (x : X) :
    relabel f hf (ret x : Tree (thrSigF 𝔸 Fml S).R X) = (ret x : Tree (thrSigF 𝔸 Fml S').R X) :=
  mapSig_ret _ _ x

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_relabel_bot :
    relabel f hf (⊥ : Tree (thrSigF 𝔸 Fml S).R X) = (⊥ : Tree (thrSigF 𝔸 Fml S').R X) :=
  mapSig_bot _ _

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_relabel_act (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    relabel f hf (node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inl (f.kind k), f.arg k v⟩ : (thrSigF 𝔸 Fml S').Act) fun r =>
        relabel f hf (κ (f.ret k r)) :=
  mapSig_node (thrSigF.mapAct Fml f) (thrSigF.mapRet Fml hf)
    (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_relabel_thr (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) :
    relabel f hf (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S').Act) fun r => relabel f hf (κ r) :=
  mapSig_node (thrSigF.mapAct Fml f) (thrSigF.mapRet Fml hf)
    (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ

variable {f hf}

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_relabel_eq_thr {c : Tree (thrSigF 𝔸 Fml S).R X} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S').R X}
    (h : relabel f hf c = node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S').Act) κ') :
    ∃ κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X,
      c = node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧ κ' = fun r => relabel f hf (κ r) := by
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k₀ | k₀, v₀⟩, κ, rfl⟩
  · rw [proof_relabel_bot] at h
    exact (bot_ne_node _ _ h).elim
  · rw [proof_relabel_ret] at h
    exact (ret_ne_node _ _ _ h).elim
  · replace h := (proof_relabel_act f hf k₀ v₀ κ).symm.trans h
    exact (Sum.inl_ne_inr (ActSig.Act.mk.inj (node_act_inj h)).1).elim
  · replace h := (proof_relabel_thr f hf k₀ v₀ κ).symm.trans h
    obtain ⟨hk, hv⟩ := ActSig.Act.mk.inj (node_act_inj h)
    obtain rfl := Sum.inr.inj hk
    obtain rfl := eq_of_heq hv
    exact ⟨κ, rfl, (node_inj h).symm⟩

end Relabel

end Tree

namespace Tree

section Relabel₀

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type u} (f : ActSig.Hom 𝔸 S S') (hf : f.RetBij)

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_relabel₀_ret (x : X) :
    relabel₀ f hf (ret x : Tree (thrSig 𝔸 S).R X) = (ret x : Tree (thrSig 𝔸 S').R X) :=
  mapSig_ret _ _ x

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_relabel₀_bot :
    relabel₀ f hf (⊥ : Tree (thrSig 𝔸 S).R X) = (⊥ : Tree (thrSig 𝔸 S').R X) :=
  mapSig_bot _ _

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_relabel₀_act (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSig 𝔸 S).R X) :
    relabel₀ f hf (node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ) =
      node (⟨.inl (f.kind k), f.arg k v⟩ : (thrSig 𝔸 S').Act) fun r =>
        relabel₀ f hf (κ (f.ret k r)) :=
  mapSig_node (thrSig.mapAct f) (thrSig.mapRet hf) (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_relabel₀_thr (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X) :
    relabel₀ f hf (node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ) =
      node (⟨.inr k, v⟩ : (thrSig 𝔸 S').Act) fun r => relabel₀ f hf (κ r) :=
  mapSig_node (thrSig.mapAct f) (thrSig.mapRet hf) (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem proof_forget_relabel (c : Tree (thrSigF 𝔸 Fml S).R X) :
    forget (relabel f hf c) = relabel₀ f hf (forget c) := by
  refine eq_of_bisim (fun u u' => ∃ c : Tree (thrSigF 𝔸 Fml S).R X,
    u = forget (relabel f hf c) ∧ u' = relabel₀ f hf (forget c)) ?_ ⟨c, rfl, rfl⟩
  rintro u u' ⟨c, rfl, rfl⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k | k, v⟩, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [proof_relabel_bot, forget_bot], by rw [forget_bot, proof_relabel₀_bot]⟩)
  · exact Or.inl (by rw [proof_relabel_ret, forget_ret, forget_ret, proof_relabel₀_ret])
  · refine Or.inr (Or.inr (Or.inr ⟨(⟨.inl (f.kind k), f.arg k v⟩ : (thrSig 𝔸 S').Act),
      fun r => forget (relabel f hf (κ (f.ret k r))),
      fun r => relabel₀ f hf (forget (κ (f.ret k r))), ?_, ?_, fun r => ⟨_, rfl, rfl⟩⟩))
    · exact (congrArg forget (proof_relabel_act f hf k v κ)).trans
        (forget_node (.inl (f.kind k)) (f.arg k v) _)
    · exact (congrArg (relabel₀ f hf) (forget_node (.inl k) v κ)).trans
        (proof_relabel₀_act f hf k v fun r => forget (κ r))
  · refine Or.inr (Or.inr (Or.inr ⟨(⟨.inr k, ThrKind.forgetArg 𝔸 Fml k v⟩ : (thrSig 𝔸 S').Act),
      fun r => forget (relabel f hf (κ r)),
      fun r => relabel₀ f hf (forget (κ r)), ?_, ?_, fun r => ⟨_, rfl, rfl⟩⟩))
    · exact (congrArg forget (proof_relabel_thr f hf k v κ)).trans (forget_node (S := S') (.inr k) v _)
    · exact (congrArg (relabel₀ f hf) (forget_node (.inr k) v κ)).trans
        (proof_relabel₀_thr f hf k (ThrKind.forgetArg 𝔸 Fml k v) fun r => forget (κ r))

end Relabel₀

end Tree

end SSA
