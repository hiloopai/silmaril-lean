module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.World.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolParts.Thms
import Silmaril.Proofs.SSA.Krishnaswami599.RA.Atomic.WorldStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldStep.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

/-!
# (RA-K), natively (notes/concurrent/ra/cas.md 4.2, 4.3)

A good configuration of the RA pool does not fault, and each step of it whose new names avoid the
names known leads to a good configuration, beside the same part of the environment, knowing more
names.  For any family of clauses with an extension of the world.

* `Good.not_fault`: no fault.  A race is a fault of the machine.
* `Good.step`: each step keeps the world; `Good.step_base`, `step_fork`, `step_join`,
  `step_detach`, `step_newlock`, `step_acquire`, `step_release`, `step_destroy`: its cases.
* `Good.not_faults`: no run faults.  `Good.done`: at the end the main thread has its
  postcondition.
* `Good.init`: the world of a closed program.
* `rSafeD_good`, `rSafeD_not_faults`: step 1 is the world with no extension.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The names of the views -/

namespace Views

theorem supp_setView_subset (𝒱 : Views 𝔸) (i : Thr 𝔸) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (𝒱.setView i V) ⊆ supp 𝒱 ∪ supp V ∪ supp i :=
  proof_supp_setView_subset 𝒱 i V

theorem supp_setLock_subset (𝒱 : Views 𝔸) (ℓ : 𝔸) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (𝒱.setLock ℓ V) ⊆ insert ℓ (supp 𝒱 ∪ supp V) :=
  proof_supp_setLock_subset 𝒱 ℓ V

theorem supp_dropLock_subset (𝒱 : Views 𝔸) (ℓ : 𝔸) :
    supp (𝔸 := 𝔸) (𝒱.dropLock ℓ) ⊆ supp 𝒱 :=
  proof_supp_dropLock_subset 𝒱 ℓ

theorem supp_dropThr_subset (𝒱 : Views 𝔸) (a : 𝔸) :
    supp (𝔸 := 𝔸) (𝒱.dropThr a) ⊆ supp 𝒱 :=
  proof_supp_dropThr_subset 𝒱 a

end Views

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem₀ Mem : Type} [NomSepAlg 𝔸 Mem₀] [NomSepAlg 𝔸 Mem] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {MR₀ : Machine 𝔸 (S.withView 𝔸) Mem₀} {MR : Machine 𝔸 (S.withView 𝔸) Mem}
  {MB : Beside MR₀ MR} {semR : RSem 𝔸 Mem Fml} {E : XFam 𝔸 S Mem Fml} {W : WExt MB E}
  {Qm : RPostQ 𝔸 Mem Fml X} {Spm : RPostS 𝔸 Mem Fml} {g : Part 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {σ : St 𝔸 S X} {𝒱 : Views 𝔸} {m m' : Mem₀} {d : WData 𝔸 S Mem Fml X} {z : Part 𝔸 Mem Fml}

/-- The id of a thread of the pool is known. -/
theorem Good.supp_thr (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    (hi : i ∈ σ.threads) : supp (𝔸 := 𝔸) i ⊆ D :=
  Good.proof_supp_thr h hi

/-- A thread at a node: its tree in the world is a node of the same kind. -/
theorem Good.node (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    {k : (thrSig 𝔸 S).Kind} {v' : (thrSig 𝔸 S).Arg k}
    {κ' : (thrSig 𝔸 S).Ret k → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node (⟨k, v'⟩ : (thrSig 𝔸 S).Act) κ')) :
    i ∈ σ.threads ∧ ∃ (v : (thrSigF 𝔸 Fml S).Arg k)
      (κ : (thrSigF 𝔸 Fml S).Ret k → Tree (thrSigF 𝔸 Fml S).R X),
      d.ct i = Tree.node (⟨k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧
        thrSigF.forgetArg 𝔸 Fml S k v = v' ∧ κ' = fun r => Tree.forget (κ r) :=
  Good.proof_node h ht

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- The postconditions of a thread are monotone in the names known, if those of the main thread
are. -/
theorem wpostQ_mono (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂) (i : Thr 𝔸) (D₁ D₂ : Finset 𝔸)
    (hD : D₁ ⊆ D₂) : wpostQ Qm i D₁ ⊆ wpostQ Qm i D₂ :=
  proof_wpostQ_mono hQm i D₁ D₂ hD

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] in
theorem WData.postS_mono (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) (d : WData 𝔸 S Mem Fml X)
    (i : Thr 𝔸) (D₁ D₂ : Finset 𝔸) (hD : D₁ ⊆ D₂) :
    d.postS semR Spm i D₁ ⊆ d.postS semR Spm i D₂ :=
  WData.proof_postS_mono hSpm d i D₁ D₂ hD

/-- A thread is RA-safe with more names known. -/
theorem Good.weaken_thr (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) (hD : D ⊆ D') {j : Thr 𝔸} (hj : j ∈ σ.threads) :
    RSafeX MR semR E (wpostQ Qm j) (d.postS semR Spm j) D' (𝒱.view j) (d.ct j) (d.pt j) :=
  Good.proof_weaken_thr hQm hSpm h hD hj

/-- The thread `i` goes on with a tree, a part and a view, and the extension with a part.  The
tokens of the whole are as they were, and so are the other threads and the locks. -/
theorem Good.thr_step (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' x' : Part 𝔸 Mem Fml} {zm' : Mem} {V' : RA.View 𝔸}
    (hD : D ⊆ D')
    (hprod : BigJoin (((d.setThr i c' p').setX x').part g) (wslots σ) (zm', z.2))
    (hInv : W.Inv x' zm') (hmem : MB.mem zm' = m')
    (hsafe : RSafeX MR semR E (wpostQ Qm i) (d.postS semR Spm i) D' V' c' p')
    (hz : supp (𝔸 := 𝔸) zm' ⊆ D') (hV : supp (𝔸 := 𝔸) V' ⊆ D') :
    Good MB semR W Qm Spm g D' (σ.setTree i (Tree.forget c')) (𝒱.setView i V') m'
      ((d.setThr i c' p').setX x') (zm', z.2) :=
  Good.proof_thr_step hQm hSpm h hi hD hprod hInv hmem hsafe hz hV

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- The names known that support a node support its action. -/
theorem supp_act_of_supports {S' : ActSig.{0}} [∀ k, Nominal 𝔸 (S'.Arg k)]
    [∀ k, Nominal 𝔸 (S'.Ret k)] [Infinite 𝔸] {s : Finset 𝔸} {a : S'.Act}
    {κ : S'.R a → Tree S'.R X} (h : Supports (↑s : Set 𝔸) (Tree.node a κ)) :
    supp (𝔸 := 𝔸) a.arg ⊆ s :=
  proof_supp_act_of_supports h

/-! ## An action of the machine -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A node of an action with no clause is old. -/
theorem xOld_of_none {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} (hk : E k = none) :
    XOld E (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) :=
  proof_xOld_of_none hk

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread node is old. -/
theorem xOld_of_thr {k : ThrKind} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} :
    XOld E (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) :=
  proof_xOld_of_thr

/-- A thread at an action of the machine: the action does not fault in the pool. -/
theorem Good.not_fault_base (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {k : S.Kind}
    {v : S.Arg k} {κ' : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ')) :
    MR₀.step (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m ≠ none :=
  Good.proof_not_fault_base h ht

/-- **(RA-K), an action of the machine.**  A step of a thread at an action of the machine, with new
names that avoid the names known, keeps the world. -/
theorem Good.step_base (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ' : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X} {B : Finset 𝔸} {b : S.Ret k}
    {V' : RA.View 𝔸} (ht : σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ'))
    (hstep : MR₀.ActStep (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m B (b, V') m')
    (hB : Disjoint B D) :
    ∃ D' d' z', D ⊆ D' ∧
      Good MB semR W Qm Spm g D' (σ.setTree i (κ' b)) (𝒱.setView i V') m' d' z' :=
  Good.proof_step_base hQm hSpm h ht hstep hB

/-! ## Helpers for the thread nodes -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem supp_hdls_subset (z : Part 𝔸 Mem Fml) : supp (𝔸 := 𝔸) z.2.1 ⊆ supp z :=
  proof_supp_hdls_subset z

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem supp_cells_subset (z : Part 𝔸 Mem Fml) : supp (𝔸 := 𝔸) z.2.2.1 ⊆ supp z :=
  proof_supp_cells_subset z

/-- The trees, after the thread `i` goes on. -/
theorem Good.tree_setTree (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    (hi : i ∈ σ.threads) {c' : Tree (thrSigF 𝔸 Fml S).R X} (hsup : Supports (↑D' : Set 𝔸) c')
    (j : Thr 𝔸) (tr : Tree (thrSig 𝔸 S).R X)
    (hj : (σ.setTree i (Tree.forget c')).tree j = some tr) :
    tr = Tree.forget (Function.update d.ct i c' j) :=
  Good.proof_tree_setTree h hi hsup j tr hj

/-- The threads are RA-safe, after the thread `i` goes on. -/
theorem Good.safe_setTree (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} (hD : D ⊆ D')
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 Mem Fml} {V' : RA.View 𝔸}
    (hsafe : RSafeX MR semR E (wpostQ Qm i) (d.postS semR Spm i) D' V' c' p') (j : Thr 𝔸)
    (hj : j ∈ σ.threads) :
    RSafeX MR semR E (wpostQ Qm j) (d.postS semR Spm j) D' ((𝒱.setView i V').view j)
      (Function.update d.ct i c' j) (Function.update d.pt i p' j) :=
  Good.proof_safe_setTree hQm hSpm h hD hsafe j hj

/-- The threads are RA-safe, after the thread `i` goes on, at views that are those of the other
threads as they were. -/
theorem Good.safe_thr (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} (hD : D ⊆ D')
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 Mem Fml} {V' : RA.View 𝔸} {𝒱' : Views 𝔸}
    (hsafe : RSafeX MR semR E (wpostQ Qm i) (d.postS semR Spm i) D' V' c' p')
    (hvi : 𝒱'.view i = V') (j : Thr 𝔸) (hvo : j ≠ i → 𝒱'.view j = 𝒱.view j)
    (hj : j ∈ σ.threads) :
    RSafeX MR semR E (wpostQ Qm j) (d.postS semR Spm j) D' (𝒱'.view j)
      (Function.update d.ct i c' j) (Function.update d.pt i p' j) :=
  Good.proof_safe_thr hQm hSpm h hD hsafe hvi j hvo hj

/-- A thread with a handle of `a`: `a` is a joinable child, and the handle has its formula. -/
theorem Good.of_hdl (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {a : 𝔸} {Qf : Fml}
    (hz : z.2.1.val a = some ⟨Qf⟩) : σ.mode a = some ThrMode.joinable ∧ d.qf a = Qf :=
  Good.proof_of_hdl h hz

/-- The names of the locks are known. -/
theorem Good.lkD (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) : σ.lk.dom ⊆ D :=
  Good.proof_lkD h

/-- A child that has ended has its part in the formula of its handle, at its view. -/
theorem Good.of_ended (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {a : 𝔸}
    {t : Tree (thrSig 𝔸 S).R X} (ht : σ.tree (Sum.inl a) = some t) (he : Ended t) :
    d.pt (Sum.inl a) ∈ semR (d.qf a) (𝒱.view (Sum.inl a)) :=
  Good.proof_of_ended h ht he

/-! ## `fork` -/

/-- **(RA-K), `fork`.** -/
theorem Good.step_fork (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X} {a : 𝔸}
    (ht : σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ')) (ha : a ∉ D) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' (Sum.inl a))).addThr a (κ' (Sum.inr PUnit.unit)))
      (𝒱.setView (Sum.inl a) (𝒱.view i)) m d' z' :=
  Good.proof_step_fork hW1 hQm hSpm h ht ha

/-! ## `join` and `detach` -/

/-- **(RA-K), `join`.** -/
theorem Good.step_join (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {a : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .join, a⟩ κ')) (hr : σ.JoinReady a) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).dropThr a)
      ((𝒱.setView i (𝒱.view i ⊔ 𝒱.view (Sum.inl a))).dropThr a) m d' z' :=
  Good.proof_step_join hW1 hQm hSpm h ht hr

/-- **(RA-K), `detach`.** -/
theorem Good.step_detach (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {a : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .detach, a⟩ κ')) (hr : σ.Joinable a) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).detach a) 𝒱 m d' z' :=
  Good.proof_step_detach hW1 hQm hSpm h ht hr

/-! ## The locks -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The names of the whole, after a share of a lock is made held or not. -/
theorem supp_cell_flip (hW1 : NomSepAlg.W1 𝔸 Mem) {ℓ : 𝔸} {c c' : LCell Fml}
    {e z z' : Part 𝔸 Mem Fml} (hj : Join e (SSA.cell Mem ℓ c) z) (hj' : Join e (SSA.cell Mem ℓ c') z')
    (hc : c'.fml = c.fml) : supp (𝔸 := 𝔸) z' = supp z :=
  proof_supp_cell_flip hW1 hj hj' hc

/-- **(RA-K), `newlock`.** -/
theorem Good.step_newlock (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X} {ℓ : 𝔸}
    (ht : σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ')) (hℓ : ℓ ∉ D) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' ℓ)).setLock ℓ LockSt.free) (𝒱.setLock ℓ (𝒱.view i)) m d' z' :=
  Good.proof_step_newlock hW1 hQm hSpm h ht hℓ

/-- The cell of a lock of the scheduler, in the whole. -/
theorem Good.cell_of (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {ℓ : 𝔸} {s : LockSt}
    (hl : σ.lk.val ℓ = some s) : z.2.2.1.val ℓ = some (LCell.full s.heldB (d.lf ℓ)) :=
  Good.proof_cell_of h hl

/-- **(RA-K), `acquire`.** -/
theorem Good.step_acquire (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {ℓ : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ'))
    (hfree : σ.lk.val ℓ = some LockSt.free) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).setLock ℓ LockSt.held)
      ((𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ) m d' z' :=
  Good.proof_step_acquire hW1 hQm hSpm h ht hfree

/-- **(RA-K), `release`.** -/
theorem Good.step_release (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {ℓ : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ'))
    (hheld : σ.lk.val ℓ = some LockSt.held) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).setLock ℓ LockSt.free) (𝒱.setLock ℓ (𝒱.view i)) m d' z' :=
  Good.proof_step_release hW1 hQm hSpm h ht hheld

/-- **(RA-K), `destroy`.** -/
theorem Good.step_destroy (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {i : Thr 𝔸} {ℓ : 𝔸}
    {κ' : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ'))
    (hfree : σ.lk.val ℓ = some LockSt.free) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D'
      ((σ.setTree i (κ' PUnit.unit)).dropLock ℓ)
      ((𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ) m d' z' :=
  Good.proof_step_destroy hW1 hQm hSpm h ht hfree

/-! ## (RA-K) -/

/-- **(RA-K), no fault.**  A good configuration does not fault: no action of the machine faults at
the view of its thread, so there is no race; and no thread node fails its check. -/
theorem Good.not_fault (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) :
    ¬ RPoolFault MR₀ (σ, 𝒱) m :=
  Good.proof_not_fault h

/-- **(RA-K), a step.**  A step of the RA pool from a good configuration, with new names that
avoid the names known, leads to a good configuration, beside the same part of the environment,
knowing more names. -/
theorem Good.step (hW1 : NomSepAlg.W1 𝔸 Mem) (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) {c c' : St 𝔸 S X × Views 𝔸} {B : Finset 𝔸}
    (h : Good MB semR W Qm Spm g D c.1 c.2 m d z) (hstep : RPoolStep MR₀ c m B c' m')
    (hB : Disjoint B D) :
    ∃ D' d' z', D ⊆ D' ∧ Good MB semR W Qm Spm g D' c'.1 c'.2 m' d' z' :=
  Good.proof_step hW1 hQm hSpm h hstep hB

/-- From a good configuration no run of the RA pool of `n` steps faults. -/
theorem Good.not_faultsIn (hE : MR₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂) :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem₀) (d : WData 𝔸 S Mem Fml X)
      (z : Part 𝔸 Mem Fml), Good MB semR W Qm Spm g D c.1 c.2 m d z → ¬ RPoolFaultsIn MR₀ n c m :=
  Good.proof_not_faultsIn hE hW1 hQm hSpm

/-- **(RA-K) for a pool.**  From a good configuration no run of the RA pool faults: no run has a
race, and no run fails the check of a thread node. -/
theorem Good.not_faults (hE : MR₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) : ¬ RPoolFaults MR₀ (σ, 𝒱) m := fun hf => by
  obtain ⟨n, hn⟩ := hf.faultsIn
  exact Good.not_faultsIn hE hW1 hQm hSpm n D (σ, 𝒱) m d z h hn

/-- At the end the main thread has its postcondition: its result, its view and its part. -/
theorem Good.done (h : Good MB semR W Qm Spm g D σ 𝒱 m d z) {x : X} (hx : σ.Done x) :
    (x, 𝒱.view Thr.main, d.pt Thr.main) ∈ Qm D ∧ Sub (d.pt Thr.main) z :=
  Good.proof_done h hx

/-! ## A closed program -/

/-- **The world of a closed program.**  One thread, RA-safe with its part, beside the part of the
extension and the part of the environment; no child and no lock.  The formulas `qf` and `lf` are
not read. -/
theorem Good.init (qf lf : 𝔸 → Fml) {c : Tree (thrSigF 𝔸 Fml S).R X} {p x Gx z : Part 𝔸 Mem Fml}
    {V : RA.View 𝔸} (hs : RSafeX MR semR E Qm Spm D V c p) (hx : W.Inv x z.1)
    (hxg : Join x g Gx) (hj : Join p Gx z) (hh : z.2.1 = FMap.empty) (hc : z.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    Good MB semR W Qm Spm g D (St.init (Tree.forget c)) (Views.init V) (MB.mem z.1)
      ⟨fun _ => c, fun _ => p, qf, lf, fun _ => emp, x⟩ z :=
  Good.proof_init qf lf hs hx hxg hj hh hc hz

/-! ## Step 1 as the instance -/

section Step1

variable {Q₁ : RPostQ 𝔸 Mem Fml X} {Sp₁ : RPostS 𝔸 Mem Fml} {g₁ p₁ z₁ : Part 𝔸 Mem Fml}
  {D₁ : Finset 𝔸} {V₁ : RA.View 𝔸} {c₁ : Tree (thrSigF 𝔸 Fml S).R X}

/-- **The world of step 1.**  A closed program that is RA-safe in the sense of step 1 (`RSafeD`) is
a good configuration of the world with no extension: the family with no clause, and the machine
beside itself. -/
theorem rSafeD_good (qf lf : 𝔸 → Fml) (hs : RSafeD MR semR Q₁ Sp₁ D₁ V₁ c₁ p₁)
    (hj : Join p₁ g₁ z₁) (hh : z₁.2.1 = FMap.empty) (hl : z₁.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z₁ ⊆ D₁) :
    Good (Beside.refl MR) semR (WExt.none (Beside.refl MR)) Q₁ Sp₁ g₁ D₁
      (St.init (Tree.forget c₁)) (Views.init V₁) z₁.1
      ⟨fun _ => c₁, fun _ => p₁, qf, lf, fun _ => emp, emp⟩ z₁ :=
  Good.init (MB := Beside.refl MR) (W := WExt.none (Beside.refl MR)) qf lf
    (rSafeX_none_iff.2 hs) trivial (join_comm (join_emp g₁)) hj hh hl hz

/-- **(RA-K) for step 1, natively.**  A closed program that is RA-safe has no run of the RA pool
that faults.  Nothing here is about SC: the machine is any machine at views that is
equivariant. -/
theorem rSafeD_not_faults [Nonempty Fml] (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hQ : ∀ D D', D ⊆ D' → Q₁ D ⊆ Q₁ D') (hSp : ∀ D D', D ⊆ D' → Sp₁ D ⊆ Sp₁ D')
    (hs : RSafeD MR semR Q₁ Sp₁ D₁ V₁ c₁ p₁) (hj : Join p₁ g₁ z₁) (hh : z₁.2.1 = FMap.empty)
    (hl : z₁.2.2.1 = FMap.empty) (hz : supp (𝔸 := 𝔸) z₁ ⊆ D₁) :
    ¬ RPoolFaults MR (St.init (Tree.forget c₁), Views.init V₁) z₁.1 := by
  obtain ⟨F₀⟩ := ‹Nonempty Fml›
  exact Good.not_faults hE hW1 hQ hSp (rSafeD_good (fun _ => F₀) (fun _ => F₀) hs hj hh hl hz)

end Step1

end RAV

end SSA
