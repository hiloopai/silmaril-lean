module

public import Silmaril.SSA.ImplementationMaps.Expansion.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Expansion.Trees
import Silmaril.Proofs.SSA.ImplementationMaps.Expansion.Iteration
import Silmaril.Proofs.SSA.ImplementationMaps.Expansion.Composition

/-! Reindex least expansion over the nominal set of supported trees to compare runs. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom OmegaCompletePartialOrder

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {N : Machine 𝔸 S W} {M : Machine 𝔸 T W} {C : Code S T}

private noncomputable def supportedRound (C : Code S T) (t : FsTree 𝔸 S X) :=
  round C (Tree.fs 𝔸) t.val

omit [Infinite 𝔸] in
private theorem round_support (h : Natural (𝔸 := 𝔸) C) :
    FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (supportedRound (𝔸 := 𝔸) (X := X) C) := by
  intro π _ t
  simp only [supportedRound, FsTree.smul_val]
  rcases Tree.cases t.val with e | ⟨x, e⟩ | ⟨a, k, e⟩
  · simp only [e, Tree.smul_bot, round_bot]
  · simp only [e, Tree.smul_ret, round_ret, Sum.smul_inl]
  · rw [e, Tree.smul_node, round_node, round_node, Tree.smul_bind, h]
    simp only [Tree.smul_ret, Sum.smul_inr, Tree.smul_fs]
    rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem cont_support {a : S.Act} {k : S.R a → Tree S.R X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (Tree.node a k)) : FunSupports (↑s : Set 𝔸) k := by
  rcases a with ⟨i, a⟩
  intro π hp b
  have ha := Tree.supports_node_act hs π hp
  have hv : π • a = a := eq_of_heq (ActSig.Act.mk.inj ha).2
  have ht := hs π hp
  rw [Tree.smul_node] at ht
  change Tree.node (⟨i, π • a⟩ : S.Act) (fun r => π • k (π⁻¹ • r)) = _ at ht
  rw [hv] at ht
  simpa only [inv_smul_smul] using congrFun (Tree.node_inj ht) (π • b)

omit [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)] in
private theorem supported_eq (C : Code S T) (e : FsTree 𝔸 S X) :
    expand C e.val = Tree.dagger (supportedRound C) e := by
  have h := Dom.lfp_fusion (F := Tree.dagF (round C id)) (G := Tree.dagF (supportedRound C))
    (u := fun (φ : Tree S.R X → Tree T.R X) (x : FsTree 𝔸 S X) => φ x.val)
    (Tree.dagF_cont _) (Tree.dagF_cont _)
    (ωScottContinuous.of_apply₂ fun x => ωScottContinuous.apply x.val) rfl (by
      intro φ
      funext t
      change Tree.bind (round C id t.val) _ = Tree.bind (round C (Tree.fs 𝔸) t.val) _
      obtain ⟨s, hs⟩ := t.2
      rcases Tree.cases t.val with g | ⟨x, g⟩ | ⟨a, k, g⟩
      · simp only [g, round_bot, Tree.bot_bind]
      · simp only [g, round_ret, Tree.ret_bind, Sum.elim_inl]
      · rw [g, unfold_node, unfold_node]
        rw [g] at hs
        exact congrArg (Tree.bind (C a)) (funext fun b =>
          congrArg φ (Tree.fs_val ((cont_support hs).apply b)).symm))
  exact congrFun h e

theorem expand_support (h : Natural (𝔸 := 𝔸) C) {e : Tree S.R X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) e) : Supports (↑s : Set 𝔸) (expand C e) := by
  let t : FsTree 𝔸 S X := ⟨e, s, hs⟩
  change Supports _ (expand C t.val)
  rw [supported_eq]
  exact (round_support h).dagger.apply_of (Finset.empty_subset _) (fun π hp => Subtype.ext (hs π hp))

theorem compare {U : ActSig} [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
    {N : Machine 𝔸 U W} {B : Code S U}
    (en : N.Equivariant) (em : M.Equivariant) (hn : N.NoInvent) (hm : M.NoInvent)
    (hb : Natural (𝔸 := 𝔸) B) (h : Natural (𝔸 := 𝔸) C) (op : ∀ a, Preserves M N (B a) (C a))
    {e : Tree S.R X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) e) :
    Preserves M N (expand B e) (expand C e) := by
  let t : FsTree 𝔸 S X := ⟨e, s, hs⟩
  suffices k : Preserves M N (Tree.dagger (supportedRound B) t)
      (Tree.dagger (supportedRound C) t) by
    rw [← supported_eq, ← supported_eq] at k
    exact k
  refine dagger en em hn hm (round_support hb) (round_support h) ?_ t
  intro u
  unfold supportedRound
  obtain ⟨r, hr⟩ := u.2
  rcases Tree.cases u.val with eq | ⟨x, eq⟩ | ⟨a, k, eq⟩
  · rw [eq, round_bot, round_bot]
    exact fun w _ => (N.out_bot w).trans (M.out_bot w).symm
  · rw [eq, round_ret, round_ret]
    exact fun w _ => (N.out_ret _ w).trans (M.out_ret _ w).symm
  · rw [eq, round_node, round_node]
    rw [eq] at hr
    refine bind en em hn hm (natural_support hb a) (natural_support h a)
      (t := r) (t' := r) ?_ ?_ (op a) (fun _ w _ => (N.out_ret _ w).trans (M.out_ret _ w).symm)
    all_goals
      intro π hp b
      simp only [Tree.smul_ret, Sum.smul_inr, Tree.smul_fs, cont_support hr π hp]

/-- The one-node hypothesis also admits unchanged ghost steps, including blocking ones. -/
theorem expansion (en : N.Equivariant) (em : M.Equivariant) (hn : N.NoInvent) (hm : M.NoInvent)
    (h : Natural (𝔸 := 𝔸) C) (op : ∀ a, Preserves M N (Tree.op a) (C a))
    {e : Tree S.R X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) e) :
    Preserves M N e (expand C e) := by
  have hid : Natural (𝔸 := 𝔸) (Tree.op : Code S S) := fun π a => (Tree.smul_op π a).symm
  simpa only [expand_id] using compare en em hn hm hid h op hs

end SSA.Ref.ImplementationMaps.Proofs
