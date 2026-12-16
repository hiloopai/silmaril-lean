module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Run.Restrict.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/Relabel.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

/-!
# A thread tree read along a map of signatures of actions

A map of signatures of actions `f : S → S'` (`ActSig.Hom`, `Generic/Machine/Run/Restrict.lean`)
whose results are the same (`f.RetBij`: the map of the results is one to one and onto) takes a
thread tree over `S` to a thread tree over `S'`: an action `k(v)` becomes `f.kind k (f.arg k v)`,
and a thread node with its formulas is as it was.  It is `Tree.mapSig` (`Generic/Tree/MapSig.lean`)
at the map of the nodes.

* `ActSig.Hom.RetBij`, `ActSig.Hom.Inj`; `ActSig.Hom.retInv`, `ActSig.Hom.supp_ret`.
* `Machine.restrict_actStep`: a step of the restriction `f*M` with the result `f.ret b'` is a step
  of `M` at the image, with the result `b'`.
* `thrSigF.mapAct`, `thrSigF.mapRet`, `Tree.relabel f hf`: **the relabelling** of a thread tree with
  formulas.  `relabel_ret`, `relabel_bot`, `relabel_act`, `relabel_thr`, `relabel_bind`,
  `relabel_dagger`: it keeps the operations.  `smul_relabel`, `relabel_supports`: it is
  equivariant.  `relabel_injective`, `supports_relabel_iff`: for an injective map.
  `relabel_eq_ret`, `relabel_eq_thr`: a tree whose image is a leaf, a thread node.
* `thrSig.mapAct`, `thrSig.mapRet`, `Tree.relabel₀`: the same for a thread tree without formulas.
  `Tree.forget_relabel`: forgetting the formulas commutes with the relabelling.

RA-safety of the relabelled tree is in `RA/Atomic/Relabel.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

universe u

/-! ## Maps of signatures with the same results -/

namespace ActSig.Hom

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)]

/-- The results of the image of a kind are the results of the kind: the map of the results is one
to one and onto. -/
def RetBij (f : ActSig.Hom 𝔸 S S') : Prop := ∀ k, Function.Bijective (f.ret k)

/-- The map is injective, on the kinds and on the arguments of each kind. -/
def Inj (f : ActSig.Hom 𝔸 S S') : Prop :=
  Function.Injective f.kind ∧ ∀ k, Function.Injective (f.arg k)

variable {f : ActSig.Hom 𝔸 S S'}

/-- A result of a kind, as a result of its image. -/
noncomputable def retInv (f : ActSig.Hom 𝔸 S S') (hf : f.RetBij) (k : S.Kind) (b : S.Ret k) :
    S'.Ret (f.kind k) :=
  (Equiv.ofBijective (f.ret k) (hf k)).symm b

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem ret_retInv (hf : f.RetBij) (k : S.Kind) (b : S.Ret k) : f.ret k (f.retInv hf k b) = b :=
  (Equiv.ofBijective (f.ret k) (hf k)).apply_symm_apply b

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem retInv_ret (hf : f.RetBij) (k : S.Kind) (b' : S'.Ret (f.kind k)) :
    f.retInv hf k (f.ret k b') = b' :=
  (Equiv.ofBijective (f.ret k) (hf k)).symm_apply_apply b'

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem retInv_smul (hf : f.RetBij) (π : FinPerm 𝔸) (k : S.Kind) (b : S.Ret k) :
    f.retInv hf k (π • b) = π • f.retInv hf k b :=
  (hf k).1 (by rw [ret_retInv, f.ret_smul, ret_retInv])

/-- A result and its image have the same names. -/
theorem supp_ret (hf : f.RetBij) (k : S.Kind) (b' : S'.Ret (f.kind k)) :
    supp (𝔸 := 𝔸) (f.ret k b') = supp b' := by
  refine Finset.Subset.antisymm (supp_map_subset (f.ret k) (fun π b => f.ret_smul π k b) b') ?_
  have h := supp_map_subset (f.retInv hf k) (fun π b => retInv_smul hf π k b) (f.ret k b')
  rwa [retInv_ret] at h

end ActSig.Hom

/-! ## The map of the nodes -/

namespace thrSigF

variable {𝔸 : Type u} [DecidableEq 𝔸] (Fml : Type u) [Nominal 𝔸 Fml] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] (f : ActSig.Hom 𝔸 S S')

/-- The kind of a node, along `f`: of an action, its image; of a thread node, itself. -/
def mapKind : (thrSigF 𝔸 Fml S).Kind → (thrSigF 𝔸 Fml S').Kind := Sum.map f.kind id

/-- The argument of a node, along `f`: of an action, its image; of a thread node, itself. -/
def mapArg : (k : (thrSigF 𝔸 Fml S).Kind) → (thrSigF 𝔸 Fml S).Arg k →
    (thrSigF 𝔸 Fml S').Arg (mapKind Fml f k)
  | .inl k, v => f.arg k v
  | .inr _, v => v

/-- A node, along `f`. -/
def mapAct (a : (thrSigF 𝔸 Fml S).Act) : (thrSigF 𝔸 Fml S').Act :=
  ⟨mapKind Fml f a.kind, mapArg Fml f a.kind a.arg⟩

/-- A result of the image of a node, as a result of the node. -/
def mapRetFun : (k : (thrSigF 𝔸 Fml S).Kind) → (thrSigF 𝔸 Fml S').Ret (mapKind Fml f k) →
    (thrSigF 𝔸 Fml S).Ret k
  | .inl k, r => f.ret k r
  | .inr _, r => r

variable {f}

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
theorem mapRetFun_bijective (hf : f.RetBij) (k : (thrSigF 𝔸 Fml S).Kind) :
    Function.Bijective (mapRetFun Fml f k) := by
  rcases k with k | k
  · exact hf k
  · exact Function.bijective_id

/-- The results of the image of a node are the results of the node. -/
noncomputable def mapRet (hf : f.RetBij) (a : (thrSigF 𝔸 Fml S).Act) :
    (thrSigF 𝔸 Fml S').R (mapAct Fml f a) ≃ (thrSigF 𝔸 Fml S).R a :=
  Equiv.ofBijective (mapRetFun Fml f a.kind) (mapRetFun_bijective Fml hf a.kind)

end thrSigF

/-! ## The relabelling of a thread tree with formulas -/

namespace Tree

section Relabel

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X Y : Type u} (f : ActSig.Hom 𝔸 S S') (hf : f.RetBij)

/-- **The relabelling of a thread tree along `f`.**  An action `k(v)` is `f.kind k (f.arg k v)`,
with the same results; a thread node is as it was, with its formulas. -/
noncomputable def relabel (c : Tree (thrSigF 𝔸 Fml S).R X) : Tree (thrSigF 𝔸 Fml S').R X :=
  mapSig (thrSigF.mapAct Fml f) (thrSigF.mapRet Fml hf) c

end Relabel

end Tree

/-! ## The same without formulas -/

namespace thrSig

variable {𝔸 : Type u} [DecidableEq 𝔸] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] (f : ActSig.Hom 𝔸 S S')

/-- The kind of a node without formulas, along `f`. -/
def mapKind : (thrSig 𝔸 S).Kind → (thrSig 𝔸 S').Kind := Sum.map f.kind id

/-- The argument of a node without formulas, along `f`. -/
def mapArg : (k : (thrSig 𝔸 S).Kind) → (thrSig 𝔸 S).Arg k → (thrSig 𝔸 S').Arg (mapKind f k)
  | .inl k, v => f.arg k v
  | .inr _, v => v

/-- A node without formulas, along `f`. -/
def mapAct (a : (thrSig 𝔸 S).Act) : (thrSig 𝔸 S').Act :=
  ⟨mapKind f a.kind, mapArg f a.kind a.arg⟩

/-- A result of the image of a node, as a result of the node. -/
def mapRetFun : (k : (thrSig 𝔸 S).Kind) → (thrSig 𝔸 S').Ret (mapKind f k) →
    (thrSig 𝔸 S).Ret k
  | .inl k, r => f.ret k r
  | .inr _, r => r

variable {f}

omit [DecidableEq 𝔸] in
theorem mapRetFun_bijective (hf : f.RetBij) (k : (thrSig 𝔸 S).Kind) :
    Function.Bijective (mapRetFun f k) := by
  rcases k with k | k
  · exact hf k
  · exact Function.bijective_id

/-- The results of the image of a node are the results of the node. -/
noncomputable def mapRet (hf : f.RetBij) (a : (thrSig 𝔸 S).Act) :
    (thrSig 𝔸 S').R (mapAct f a) ≃ (thrSig 𝔸 S).R a :=
  Equiv.ofBijective (mapRetFun f a.kind) (mapRetFun_bijective hf a.kind)

end thrSig

namespace Tree

section Relabel₀

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type u} (f : ActSig.Hom 𝔸 S S') (hf : f.RetBij)

/-- The relabelling of a thread tree without formulas along `f`. -/
noncomputable def relabel₀ (c : Tree (thrSig 𝔸 S).R X) : Tree (thrSig 𝔸 S').R X :=
  mapSig (thrSig.mapAct f) (thrSig.mapRet hf) c

end Relabel₀

end Tree

end SSA
