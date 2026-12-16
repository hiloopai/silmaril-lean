module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.Relabel.Thms
public import Silmaril.SSA.Krishnaswami.Thread.State.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.Relabel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/Relabel.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

universe u

/-! ## Where a restriction blocks -/

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] [NomSepAlg 𝔸 W]

/-- The restriction blocks where the machine does. -/
theorem restrict_step_eq_some_empty (M : Machine 𝔸 S' W) (f : ActSig.Hom 𝔸 S S') (a : S.Act)
    (w : W) : (M.restrict f).step a w = some ∅ ↔ M.step (f.act a) w = some ∅ :=
  proof_restrict_step_eq_some_empty M f a w

end Machine

/-! ## The laws of the relabelling without formulas -/

namespace thrSig

variable {𝔸 : Type u} [DecidableEq 𝔸] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {f : ActSig.Hom 𝔸 S S'}

omit [DecidableEq 𝔸] in
theorem mapAct_smul (π : FinPerm 𝔸) (a : (thrSig 𝔸 S).Act) :
    mapAct f (π • a) = π • mapAct f a :=
  proof_mapAct_smul π a

theorem mapRetFun_smul (π : FinPerm 𝔸) (k : (thrSig 𝔸 S).Kind)
    (r : (thrSig 𝔸 S').Ret (mapKind f k)) :
    mapRetFun f k (π • r) = π • mapRetFun f k r :=
  proof_mapRetFun_smul π k r

theorem mapRet_symm_smul (hf : f.RetBij) (π : FinPerm 𝔸) (a : (thrSig 𝔸 S).Act)
    (r : (thrSig 𝔸 S).R a) :
    HEq ((mapRet hf (π • a)).symm (π • (r : (thrSig 𝔸 S).Ret a.kind) :
        (thrSig 𝔸 S).Ret a.kind))
      (π • ((mapRet hf a).symm r : (thrSig 𝔸 S').Ret (mapAct f a).kind) :
        (thrSig 𝔸 S').Ret (mapAct f a).kind) :=
  proof_mapRet_symm_smul hf π a r

omit [DecidableEq 𝔸] in
/-- The map of the nodes without formulas is injective if `f` is. -/
theorem mapAct_injective (hi : f.Inj) : Function.Injective (mapAct f) :=
  proof_mapAct_injective hi

end thrSig

namespace Tree

section Relabel₀

variable {𝔸 : Type u} [DecidableEq 𝔸] {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type u} {f : ActSig.Hom 𝔸 S S'} {hf : f.RetBij}

omit [DecidableEq 𝔸] in
theorem relabel₀_eq_ret {c : Tree (thrSig 𝔸 S).R X} {x : X} :
    relabel₀ f hf c = (ret x : Tree (thrSig 𝔸 S').R X) ↔ c = ret x :=
  proof_relabel₀_eq_ret

omit [DecidableEq 𝔸] in
theorem relabel₀_eq_bot {c : Tree (thrSig 𝔸 S).R X} :
    relabel₀ f hf c = (⊥ : Tree (thrSig 𝔸 S').R X) ↔ c = ⊥ :=
  mapSig_eq_bot_iff

omit [DecidableEq 𝔸] in
/-- A tree without formulas whose image is a thread node is the thread node, and the subtrees of
the image are the images of its subtrees. -/
theorem relabel₀_eq_thr {c : Tree (thrSig 𝔸 S).R X} {k : ThrKind.{u}}
    {v : ThrKind.Arg 𝔸 k} {κ' : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S').R X}
    (h : relabel₀ f hf c = node (⟨.inr k, v⟩ : (thrSig 𝔸 S').Act) κ') :
    ∃ κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X,
      c = node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ ∧ κ' = fun r => relabel₀ f hf (κ r) :=
  proof_relabel₀_eq_thr h

omit [DecidableEq 𝔸] in
/-- A tree without formulas whose image is a node of an action `k'(v')` is a node of an action
`k(v)` with `k' = f.kind k` and `v' = f.arg k v`, and the subtrees of the image are the images of
its subtrees. -/
theorem relabel₀_eq_act {c : Tree (thrSig 𝔸 S).R X} {k' : S'.Kind} {v' : S'.Arg k'}
    {κ' : S'.Ret k' → Tree (thrSig 𝔸 S').R X}
    (h : relabel₀ f hf c = node (⟨.inl k', v'⟩ : (thrSig 𝔸 S').Act) κ') :
    ∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSig 𝔸 S).R X),
      c = node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ ∧
        (⟨k', v'⟩ : S'.Act) = (⟨f.kind k, f.arg k v⟩ : S'.Act) ∧
        HEq κ' (fun r : S'.Ret (f.kind k) => relabel₀ f hf (κ (f.ret k r))) :=
  proof_relabel₀_eq_act h

/-- The relabelling of a tree without formulas is equivariant. -/
theorem smul_relabel₀ (π : FinPerm 𝔸) [MulAction (FinPerm 𝔸) X]
    (c : Tree (thrSig 𝔸 S).R X) : π • relabel₀ f hf c = relabel₀ f hf (π • c) :=
  smul_mapSig (fun π a => thrSig.mapAct_smul π a)
    (fun π a r => thrSig.mapRet_symm_smul hf π a r) π c

/-- A support of a tree without formulas supports its image. -/
theorem relabel₀_supports [MulAction (FinPerm 𝔸) X] {s : Set 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} (hs : Supports s c) : Supports s (relabel₀ f hf c) :=
  fun π hπ => by rw [smul_relabel₀, hs π hπ]

omit [DecidableEq 𝔸] in
/-- The relabelling of a tree without formulas along an injective map is injective. -/
theorem relabel₀_injective (hi : f.Inj) :
    Function.Injective (relabel₀ f hf : Tree (thrSig 𝔸 S).R X → _) :=
  mapSig_injective (thrSig.mapAct_injective hi)

/-- For an injective map, a tree without formulas and its image have the same supports. -/
theorem supports_relabel₀_iff [MulAction (FinPerm 𝔸) X] (hi : f.Inj) {s : Set 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} : Supports s (relabel₀ f hf c) ↔ Supports s c :=
  ⟨fun hs π hπ => relabel₀_injective hi (by rw [← smul_relabel₀, hs π hπ]), relabel₀_supports⟩

end Relabel₀

end Tree

section Ended

variable {𝔸 : Type u} {S S' : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type u} {f : ActSig.Hom 𝔸 S S'} {hf : f.RetBij}

/-- The image of a tree has ended exactly if the tree has. -/
theorem ended_relabel₀_iff {t : Tree (thrSig 𝔸 S).R X} :
    Ended (Tree.relabel₀ f hf t) ↔ Ended t :=
  proof_ended_relabel₀_iff

end Ended

end SSA
