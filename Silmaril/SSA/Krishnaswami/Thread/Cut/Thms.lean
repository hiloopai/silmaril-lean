module

public import Silmaril.SSA.Krishnaswami.Thread.Cut.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Cut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Cut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X Y : Type u} [Nominal 𝔸 X]
  [Nominal 𝔸 Y]

/-- The first segment of a node of the model: the node, and the first segments below it. -/
theorem cut_node (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    cut (node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨k, v⟩ : S.Act) fun r => cut (κ r) :=
  proof_cut_node k v κ

/-- The first segment of a thread node: the node is its one end. -/
theorem cut_thr (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) :
    cut (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      ret (.inr (Tree.fs 𝔸 (node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))) :=
  proof_cut_thr k v κ

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- The cases of a thread tree: `⊥`, an exit, a node of the model, or a thread node. -/
theorem thr_cases (t : Tree (thrSigF 𝔸 Fml S).R X) :
    t = ⊥ ∨ (∃ x, t = ret x) ∨
      (∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X),
        t = node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) ∨
      ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
        (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
        t = node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
  proof_thr_cases t

/-- A tree of the model is its own first segment. -/
theorem cut_thrF (c : Tree S.R X) :
    cut (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = bind c fun x => ret (.inl x) :=
  proof_cut_thrF c

/-- The first segment is equivariant. -/
theorem smul_cut (π : FinPerm 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) : π • cut c = cut (π • c) :=
  proof_smul_cut π c

/-- A support of a thread tree supports its first segment. -/
theorem supports_cut {s : Set 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} (h : Supports s c) :
    Supports s (cut c) := fun π hπ => by rw [smul_cut, h π hπ]

/-- The first segment of `c ; d`, for `c` with a finite support. -/
theorem cut_bind [Infinite 𝔸] {c : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸}
    (hc : Supports (↑s : Set 𝔸) c) (d : X → Tree (thrSigF 𝔸 Fml S).R Y) :
    cut (bind c d) = bind (cut c) (cutThen d) :=
  proof_cut_bind hc d

/-- The first segment of a loop, for rounds with a finite support. -/
theorem cut_dagger [Infinite 𝔸] (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X))
    (hc : ∀ x, ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (c x)) (x : X) :
    cut (dagger c x) = dagger (fun x => bind (cut (c x)) (cutLoop c)) x :=
  proof_cut_dagger c hc x

/-! ## Supports -/

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] in
/-- A support of `ret x` is a support of `x`. -/
theorem supports_ret_iff {s : Set 𝔸} {x : X} :
    Supports s (ret x : Tree S.R X) ↔ Supports s x :=
  proof_supports_ret_iff

/-- What follows the first segment of `c`, in `c ; d`, has the support of `d`. -/
theorem funSupports_cutThen {s : Set 𝔸} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : FunSupports s d) : FunSupports s (cutThen (𝔸 := 𝔸) (Fml := Fml) (S := S) d) :=
  proof_funSupports_cutThen hd

/-- What an end of a round is in a loop has the support of the rounds. -/
theorem funSupports_cutLoop [Infinite 𝔸] {s : Set 𝔸}
    {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} (hc : FunSupports s c) :
    FunSupports s (cutLoop (𝔸 := 𝔸) (Fml := Fml) (S := S) c) :=
  proof_funSupports_cutLoop hc

/-- The first segment of a round, and what its end is in the loop, have the support of the
rounds. -/
theorem funSupports_cutRound [Infinite 𝔸] {s : Set 𝔸}
    {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} (hc : FunSupports s c) :
    FunSupports s fun x => bind (cut (c x)) (cutLoop c) :=
  proof_funSupports_cutRound hc

/-! ## The ends -/

/-- A thread node with a continuation after it, as a tree with a finite support. -/
theorem fs_bind_node {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {k₀ : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k₀} {κ : ThrKind.Ret 𝔸 k₀ → Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d)
    (ht : t.1 = node (⟨.inr k₀, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) :
    (Tree.fs 𝔸 (bind t.1 d)).1 =
      node (⟨.inr k₀, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => bind (κ r) d :=
  proof_fs_bind_node hd ht

/-- The continuations of a thread node with a finite support have finite supports. -/
theorem fs_sub_of_fs [Infinite 𝔸] {t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : t.1 = node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) (r : ThrKind.Ret 𝔸 k) :
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (κ r) :=
  proof_fs_sub_of_fs ht r

/-- The exit, as an end, is equivariant. -/
theorem funSupports_ret_inl (s : Set 𝔸) :
    FunSupports s fun x : X => (ret (Sum.inl x) : Tree S.R (End 𝔸 Fml S X)) :=
  fun π _ x => by rw [smul_ret, Sum.smul_inl]

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {Fml : Type u} [Nominal 𝔸 Fml]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {W : Type u}
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- An end of a run of the first segment of a tree with a finite support, beside an environment,
is an exit or the tree at a thread node. -/
theorem AExits.cut_end {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸}
    {T : Tree S.R (Tree.End 𝔸 Fml S X)} {h h₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸}
    {z : Tree.End 𝔸 Fml S X} (e : M.AExits E D₁ T h q B N z h₁ q₁) :
    ∀ {c : Tree (thrSigF 𝔸 Fml S).R X}, Tree.cut c = T →
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) →
      ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, z = Sum.inr t →
        ∃ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
          (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X),
          t.1 = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
  @AExits.proof_cut_end 𝔸 _ _ Fml _ S _ _ W _ M X _ E _ D₁ T h h₁ q q₁ B N z e

end Machine

end SSA
