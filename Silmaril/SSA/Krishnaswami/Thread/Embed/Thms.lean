module

public import Silmaril.SSA.Krishnaswami.Thread.Embed.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Embed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Embed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-- What `insert a D` supports for each new `a`, `D` supports. -/
theorem supports_of_insert {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α : Type*}
    [MulAction (FinPerm 𝔸) α] {x : α} {D : Finset 𝔸}
    (h : ∀ a ∉ D, Supports (↑(insert a D) : Set 𝔸) x) : Supports (↑D : Set 𝔸) x :=
  proof_supports_of_insert h

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X Y : Type u} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem thr_ret (x : X) : thr (ret x : Tree S.R X) = (ret x : Tree (thrSig 𝔸 S).R X) :=
  proof_thr_ret x

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem thr_bot : thr (⊥ : Tree S.R X) = (⊥ : Tree (thrSig 𝔸 S).R X) :=
  proof_thr_bot

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- A node of the model is the node of the same action. -/
theorem thr_node (a : S.Act) (κ : S.R a → Tree S.R X) :
    thr (node a κ) =
      node (⟨.inl a.kind, a.arg⟩ : (thrSig 𝔸 S).Act) fun b => thr (κ b) :=
  proof_thr_node a κ

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- `thr_node`, for an action given as a kind and an argument. -/
theorem thr_node_mk (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X) :
    thr (node (⟨k, v⟩ : S.Act) κ) =
      node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) fun b => thr (κ b) :=
  proof_thr_node_mk k v κ

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem thr_bind (c : Tree S.R X) (k : X → Tree S.R Y) :
    (thr (bind c k) : Tree (thrSig 𝔸 S).R Y) = bind (thr c) fun x => thr (k x) :=
  mapSig_bind _ _ c k

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem thr_dagger (c : X → Tree S.R (Y ⊕ X)) (x : X) :
    (thr (dagger c x) : Tree (thrSig 𝔸 S).R Y) = dagger (fun x => thr (c x)) x :=
  mapSig_dagger _ _ c x

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem thr_injective : Function.Injective (thr : Tree S.R X → Tree (thrSig 𝔸 S).R X) :=
  proof_thr_injective

omit [Infinite 𝔸] in
/-- The embedding is equivariant. -/
theorem smul_thr (π : FinPerm 𝔸) (c : Tree S.R X) :
    π • (thr c : Tree (thrSig 𝔸 S).R X) = thr (π • c) :=
  proof_smul_thr π c

omit [Infinite 𝔸] in
/-- A support of a tree of the model supports it as a thread tree. -/
theorem thr_supports {s : Set 𝔸} {c : Tree S.R X} (hs : Supports s c) :
    Supports s (thr c : Tree (thrSig 𝔸 S).R X) :=
  proof_thr_supports hs

omit [Infinite 𝔸] in
/-- `detach a; r`, permuted. -/
theorem smul_detach (π : FinPerm 𝔸) (a : 𝔸) (r : Tree (thrSig 𝔸 S).R X) :
    π • Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) (fun _ => r) =
      Tree.node (⟨.inr .detach, π a⟩ : (thrSig 𝔸 S).Act) fun _ => π • r :=
  proof_smul_detach π a r

omit [Infinite 𝔸] in
/-- A set with `a` that supports `r` supports `detach a; r`. -/
theorem supports_detach {s : Set 𝔸} {a : 𝔸} {r : Tree (thrSig 𝔸 S).R X} (ha : a ∈ s)
    (hr : Supports s r) :
    Supports s (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) fun _ => r) :=
  proof_supports_detach ha hr

omit [Infinite 𝔸] in
/-- `spawn` is equivariant. -/
theorem smul_spawn (π : FinPerm 𝔸) (c r : Tree (thrSig 𝔸 S).R X) :
    π • spawn c r = spawn (π • c) (π • r) :=
  proof_smul_spawn π c r

omit [Infinite 𝔸] in
/-- A support of `c` and of `r` supports `spawn c; r`. -/
theorem supports_spawn {s : Set 𝔸} {c r : Tree (thrSig 𝔸 S).R X} (hc : Supports s c)
    (hr : Supports s r) : Supports s (spawn c r) :=
  proof_supports_spawn hc hr

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

/-! ## The bridge from the safety of a tree of the model -/

/-- Outside the total mode, a tree of the model that is safe with nothing shared is safe as a
thread tree, with any tokens, at any level and lockset.  The tokens and the lockset are the same
at the end. -/
theorem Safe.safeT (ht : ¬ tot) {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} (hs : M.Safe {emp} D c h Q) (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ)
    (O : Finset ℕ) :
    M.SafeT tot sem lvl (fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}) Sp D
      (Tree.thr c) ((h, τ) : Part 𝔸 W Fml) m O :=
  Safe.proof_safeT ht hs τ Sp m O

/-! ## The rule of `spawn` -/

section Spawn

variable {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {m : WithTop ℕ} {O : Finset ℕ} {c r : Tree (thrSig 𝔸 S).R X} {Qf : Fml} {pc pp : Part 𝔸 W Fml}

/-- The rule of `spawn`.  The part splits; the child is safe with one side, for a formula at
`stop` that has only the empty part; the rest is safe with the other side. -/
theorem safeT_spawn (hQ : supp Qf ⊆ D) (he : ∀ pq ∈ sem Qf, pq = emp) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (hc : ∀ a ∉ D, M.SafeT tot sem lvl (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) c pc
      (lvl Qf) ∅)
    (hr : ∀ a ∉ D, M.SafeT tot sem lvl Q Sp (insert a D) r pp m O) :
    M.SafeT tot sem lvl Q Sp D (Tree.spawn c r) p m O :=
  proof_safeT_spawn hQ he hj hn hc hr

/-- The rule of `spawn`, with no infinite run. -/
theorem safeTot_spawn (hQ : supp Qf ⊆ D) (he : ∀ pq ∈ sem Qf, pq = emp) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (hc : ∀ a ∉ D, M.SafeTot tot sem lvl (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) c pc
      (lvl Qf) ∅)
    (hr : ∀ a ∉ D, M.SafeTot tot sem lvl Q Sp (insert a D) r pp m O) :
    M.SafeTot tot sem lvl Q Sp D (Tree.spawn c r) p m O :=
  proof_safeTot_spawn hQ he hj hn hc hr

end Spawn

end Machine

end SSA
