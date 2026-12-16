module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.Relabel.Defs
import Silmaril.Proofs.SSA.KrishnaswamiBridge.Thread.Relabel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/Relabel.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

universe u

/-! ## The steps of a restriction -/

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] [NomSepAlg 𝔸 W]

/-- **A step of the restriction.**  For a map with the same results, a step of `f*M` with the
result `f.ret b'` is a step of `M` at the image of the action, with the result `b'`. -/
theorem restrict_actStep {M : Machine 𝔸 S' W} {f : ActSig.Hom 𝔸 S S'} (hf : f.RetBij) {a : S.Act}
    {w w' : W} {B : Finset 𝔸} {b' : S'.Ret (f.kind a.kind)} :
    (M.restrict f).ActStep a w B (f.ret a.kind b') w' ↔ M.ActStep (f.act a) w B b' w' :=
  proof_restrict_actStep hf

end Machine

namespace thrSigF

variable {𝔸 : Type u} [DecidableEq 𝔸] (Fml : Type u) [Nominal 𝔸 Fml] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] (f : ActSig.Hom 𝔸 S S')

variable {f}

theorem mapAct_smul (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) :
    mapAct Fml f (π • a) = π • mapAct Fml f a :=
  proof_mapAct_smul Fml π a

omit [Nominal 𝔸 Fml] in
theorem mapRetFun_smul (π : FinPerm 𝔸) (k : (thrSigF 𝔸 Fml S).Kind)
    (r : (thrSigF 𝔸 Fml S').Ret (mapKind Fml f k)) :
    mapRetFun Fml f k (π • r) = π • mapRetFun Fml f k r :=
  proof_mapRetFun_smul Fml π k r

theorem mapRet_symm_smul (hf : f.RetBij) (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act)
    (r : (thrSigF 𝔸 Fml S).R a) :
    HEq ((mapRet Fml hf (π • a)).symm (π • (r : (thrSigF 𝔸 Fml S).Ret a.kind) :
        (thrSigF 𝔸 Fml S).Ret a.kind))
      (π • ((mapRet Fml hf a).symm r : (thrSigF 𝔸 Fml S').Ret (mapAct Fml f a).kind) :
        (thrSigF 𝔸 Fml S').Ret (mapAct Fml f a).kind) :=
  proof_mapRet_symm_smul Fml hf π a r

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
/-- The map of the nodes is injective if `f` is. -/
theorem mapAct_injective (hi : f.Inj) : Function.Injective (mapAct Fml f) :=
  proof_mapAct_injective Fml hi

end thrSigF

namespace Tree

section Relabel

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X Y : Type u} (f : ActSig.Hom 𝔸 S S') (hf : f.RetBij)

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem relabel_ret (x : X) :
    relabel f hf (ret x : Tree (thrSigF 𝔸 Fml S).R X) = (ret x : Tree (thrSigF 𝔸 Fml S').R X) :=
  proof_relabel_ret f hf x

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem relabel_bot :
    relabel f hf (⊥ : Tree (thrSigF 𝔸 Fml S).R X) = (⊥ : Tree (thrSigF 𝔸 Fml S').R X) :=
  proof_relabel_bot f hf

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
/-- A node of an action is the node of its image. -/
theorem relabel_act (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    relabel f hf (node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inl (f.kind k), f.arg k v⟩ : (thrSigF 𝔸 Fml S').Act) fun r =>
        relabel f hf (κ (f.ret k r)) :=
  proof_relabel_act f hf k v κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
/-- A thread node is the same thread node. -/
theorem relabel_thr (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) :
    relabel f hf (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S').Act) fun r => relabel f hf (κ r) :=
  proof_relabel_thr f hf k v κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
/-- The relabelling keeps sequencing. -/
theorem relabel_bind (c : Tree (thrSigF 𝔸 Fml S).R X) (d : X → Tree (thrSigF 𝔸 Fml S).R Y) :
    relabel f hf (bind c d) = bind (relabel f hf c) fun x => relabel f hf (d x) :=
  mapSig_bind _ _ c d

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
/-- The relabelling keeps loops. -/
theorem relabel_dagger (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) (x : X) :
    relabel f hf (dagger c x) = dagger (fun x => relabel f hf (c x)) x :=
  mapSig_dagger _ _ c x

variable {f hf}

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem relabel_eq_ret {c : Tree (thrSigF 𝔸 Fml S).R X} {x : X} :
    relabel f hf c = (ret x : Tree (thrSigF 𝔸 Fml S').R X) ↔ c = ret x :=
  mapSig_eq_ret_iff

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem relabel_eq_bot {c : Tree (thrSigF 𝔸 Fml S).R X} :
    relabel f hf c = (⊥ : Tree (thrSigF 𝔸 Fml S').R X) ↔ c = ⊥ :=
  mapSig_eq_bot_iff

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
/-- A tree whose image is a thread node is the thread node, and the subtrees of the image are the
images of its subtrees. -/
theorem relabel_eq_thr {c : Tree (thrSigF 𝔸 Fml S).R X} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S').R X}
    (h : relabel f hf c = node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S').Act) κ') :
    ∃ κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X,
      c = node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧ κ' = fun r => relabel f hf (κ r) :=
  proof_relabel_eq_thr h

/-- The relabelling is equivariant. -/
theorem smul_relabel (π : FinPerm 𝔸) [MulAction (FinPerm 𝔸) X]
    (c : Tree (thrSigF 𝔸 Fml S).R X) : π • relabel f hf c = relabel f hf (π • c) :=
  smul_mapSig (fun π a => thrSigF.mapAct_smul Fml π a)
    (fun π a r => thrSigF.mapRet_symm_smul Fml hf π a r) π c

/-- A support of a tree supports its image. -/
theorem relabel_supports [MulAction (FinPerm 𝔸) X] {s : Set 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (hs : Supports s c) : Supports s (relabel f hf c) :=
  fun π hπ => by rw [smul_relabel, hs π hπ]

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
/-- The relabelling along an injective map is injective. -/
theorem relabel_injective (hi : f.Inj) :
    Function.Injective (relabel f hf : Tree (thrSigF 𝔸 Fml S).R X → _) :=
  mapSig_injective (thrSigF.mapAct_injective Fml hi)

/-- For an injective map, a tree and its image have the same supports. -/
theorem supports_relabel_iff [MulAction (FinPerm 𝔸) X] (hi : f.Inj) {s : Set 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} : Supports s (relabel f hf c) ↔ Supports s c :=
  ⟨fun hs π hπ => relabel_injective hi (by rw [← smul_relabel, hs π hπ]), relabel_supports⟩

end Relabel

end Tree

namespace Tree

section Relabel₀

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type u} (f : ActSig.Hom 𝔸 S S') (hf : f.RetBij)

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem relabel₀_ret (x : X) :
    relabel₀ f hf (ret x : Tree (thrSig 𝔸 S).R X) = (ret x : Tree (thrSig 𝔸 S').R X) :=
  proof_relabel₀_ret f hf x

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem relabel₀_bot :
    relabel₀ f hf (⊥ : Tree (thrSig 𝔸 S).R X) = (⊥ : Tree (thrSig 𝔸 S').R X) :=
  proof_relabel₀_bot f hf

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem relabel₀_act (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSig 𝔸 S).R X) :
    relabel₀ f hf (node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ) =
      node (⟨.inl (f.kind k), f.arg k v⟩ : (thrSig 𝔸 S').Act) fun r =>
        relabel₀ f hf (κ (f.ret k r)) :=
  proof_relabel₀_act f hf k v κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem relabel₀_thr (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X) :
    relabel₀ f hf (node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ) =
      node (⟨.inr k, v⟩ : (thrSig 𝔸 S').Act) fun r => relabel₀ f hf (κ r) :=
  proof_relabel₀_thr f hf k v κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
/-- **Forgetting the formulas commutes with the relabelling.** -/
theorem forget_relabel (c : Tree (thrSigF 𝔸 Fml S).R X) :
    forget (relabel f hf c) = relabel₀ f hf (forget c) :=
  proof_forget_relabel f hf c

end Relabel₀

end Tree

end SSA
