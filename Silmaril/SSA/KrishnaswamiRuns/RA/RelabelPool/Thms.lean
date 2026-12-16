module

public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.RA.RelabelPool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/RelabelPool.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type} [Nominal 𝔸 X]

variable {f : ActSig.Hom 𝔸 S S'} {hf : f.RetBij} {σ : St 𝔸 S X} {τ : St 𝔸 S' X}

namespace PRelab

theorem left (h : PRelab f hf σ τ) {i : Thr 𝔸} {t' : Tree (thrSig 𝔸 S').R X}
    (ht' : τ.tree i = some t') : ∃ t, σ.tree i = some t ∧ t' = Tree.relabel₀ f hf t :=
  proof_left h ht'

/-- A thread of `σ` at an action is at the image of the action in `τ`. -/
theorem tree_act (h : PRelab f hf σ τ) {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : S.Ret k → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ)) :
    τ.tree i = some (Tree.node (⟨.inl (f.kind k), f.arg k v⟩ : (thrSig 𝔸 S').Act)
      fun r => Tree.relabel₀ f hf (κ (f.ret k r))) :=
  proof_tree_act h ht

/-- A thread of `σ` at a thread node is at the same thread node in `τ`. -/
theorem tree_thr (h : PRelab f hf σ τ) {i : Thr 𝔸} {k : ThrKind.{0}} {v : ThrKind.Arg 𝔸 k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ)) :
    τ.tree i = some (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S').Act)
      fun r => Tree.relabel₀ f hf (κ r)) :=
  proof_tree_thr h ht

/-- A thread of `τ` at an action `k'(v')` is in `σ` at an action `k(v)` with `k' = f.kind k` and
`v' = f.arg k v`. -/
theorem left_act (h : PRelab f hf σ τ) {i : Thr 𝔸} {k' : S'.Kind} {v' : S'.Arg k'}
    {κ' : S'.Ret k' → Tree (thrSig 𝔸 S').R X}
    (ht' : τ.tree i = some (Tree.node (⟨.inl k', v'⟩ : (thrSig 𝔸 S').Act) κ')) :
    ∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSig 𝔸 S).R X),
      σ.tree i = some (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ) ∧
        (⟨k', v'⟩ : S'.Act) = (⟨f.kind k, f.arg k v⟩ : S'.Act) ∧
        HEq κ' (fun r : S'.Ret (f.kind k) => Tree.relabel₀ f hf (κ (f.ret k r))) :=
  proof_left_act h ht'

/-- A thread of `τ` at a thread node is at the same thread node in `σ`. -/
theorem left_thr (h : PRelab f hf σ τ) {i : Thr 𝔸} {k : ThrKind.{0}} {v : ThrKind.Arg 𝔸 k}
    {κ' : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S').R X}
    (ht' : τ.tree i = some (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S').Act) κ')) :
    ∃ κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X,
      σ.tree i = some (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ) ∧
        κ' = fun r => Tree.relabel₀ f hf (κ r) :=
  proof_left_thr h ht'

theorem lk_val (h : PRelab f hf σ τ) (ℓ : 𝔸) : σ.lk.val ℓ = τ.lk.val ℓ :=
  proof_lk_val h ℓ

/-! ### The updates of a state -/

theorem setTree (h : PRelab f hf σ τ) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) :
    PRelab f hf (σ.setTree i t) (τ.setTree i (Tree.relabel₀ f hf t)) :=
  proof_setTree h hi ht

theorem addThr (h : PRelab f hf σ τ) (a : 𝔸) {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) :
    PRelab f hf (σ.addThr a t) (τ.addThr a (Tree.relabel₀ f hf t)) :=
  proof_addThr h a ht

theorem dropThr (h : PRelab f hf σ τ) (a : 𝔸) : PRelab f hf (σ.dropThr a) (τ.dropThr a) :=
  proof_dropThr h a

theorem detach (h : PRelab f hf σ τ) {a : 𝔸} (ha : Sum.inl a ∈ σ.threads) :
    PRelab f hf (σ.detach a) (τ.detach a) :=
  proof_detach h ha

theorem setLock (h : PRelab f hf σ τ) (ℓ : 𝔸) (s : LockSt) :
    PRelab f hf (σ.setLock ℓ s) (τ.setLock ℓ s) :=
  proof_setLock h ℓ s

theorem dropLock (h : PRelab f hf σ τ) (ℓ : 𝔸) : PRelab f hf (σ.dropLock ℓ) (τ.dropLock ℓ) :=
  proof_dropLock h ℓ

/-- The pools of a tree and of its relabelling. -/
theorem init {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) :
    PRelab f hf (St.init t) (St.init (Tree.relabel₀ f hf t)) :=
  proof_init ht

/-! ### The checks of the thread nodes -/

theorem joinable_iff (h : PRelab f hf σ τ) {a : 𝔸} : σ.Joinable a ↔ τ.Joinable a :=
  proof_joinable_iff h

theorem joinReady_iff (h : PRelab f hf σ τ) {a : 𝔸} : σ.JoinReady a ↔ τ.JoinReady a :=
  proof_joinReady_iff h

theorem joinWait_iff (h : PRelab f hf σ τ) {a : 𝔸} : σ.JoinWait a ↔ τ.JoinWait a :=
  proof_joinWait_iff h

/-- A pool is done exactly if the pool read along `f` is, with the same result. -/
theorem done_iff (h : PRelab f hf σ τ) {x : X} : σ.Done x ↔ τ.Done x :=
  proof_done_iff h

/-- A tree may take a step in `σ` exactly if its image may in `τ`. -/
theorem enabledT_iff (h : PRelab f hf σ τ) (t : Tree (thrSig 𝔸 S).R X) :
    τ.EnabledT (Tree.relabel₀ f hf t) ↔ σ.EnabledT t :=
  proof_enabledT_iff h t

theorem enabled_iff (h : PRelab f hf σ τ) {i : Thr 𝔸} : σ.Enabled i ↔ τ.Enabled i :=
  proof_enabled_iff h

/-! ### The names of the two pools -/

variable [Infinite 𝔸]

/-- A support of a pool supports the pool read along `f`. -/
theorem supports_right (h : PRelab f hf σ τ) {D : Finset 𝔸} (hD : Supports (↑D : Set 𝔸) σ) :
    Supports (↑D : Set 𝔸) τ :=
  proof_supports_right h hD

/-- For an injective `f`, a support of the pool read along `f` supports the pool. -/
theorem supports_left (h : PRelab f hf σ τ) (hi : f.Inj) {D : Finset 𝔸}
    (hD : Supports (↑D : Set 𝔸) τ) : Supports (↑D : Set 𝔸) σ :=
  proof_supports_left h hi hD

/-- The names of the pool read along `f` are names of the pool. -/
theorem supp_le (h : PRelab f hf σ τ) : supp (𝔸 := 𝔸) τ ⊆ supp σ :=
  proof_supp_le h

/-- For an injective `f`, the names of the pool are names of the pool read along `f`. -/
theorem supp_ge (h : PRelab f hf σ τ) (hi : f.Inj) : supp (𝔸 := 𝔸) σ ⊆ supp τ :=
  proof_supp_ge h hi

/-- **For an injective `f` the two pools have the same names.** -/
theorem supp_eq (h : PRelab f hf σ τ) (hi : f.Inj) : supp (𝔸 := 𝔸) σ = supp τ :=
  Finset.Subset.antisymm (h.supp_ge hi) h.supp_le

/-! ### The steps -/

variable {Mem : Type} [NomSepAlg 𝔸 Mem] {M' : Machine 𝔸 (S'.withView 𝔸) Mem}
  {𝒱 : Views 𝔸} {m m' : Mem} {B : Finset 𝔸}

/-- **A step of the first pool on the restriction is a step of the second on the machine**, with
the same new names, the same memory and the same views, to related pools. -/
theorem step_right (h : PRelab f hf σ τ) {c' : St 𝔸 S X × Views 𝔸}
    (hs : RPoolStep (M'.restrict f.withView) (σ, 𝒱) m B c' m') :
    ∃ τ', RPoolStep M' (τ, 𝒱) m B (τ', c'.2) m' ∧ PRelab f hf c'.1 τ' :=
  proof_step_right h hs

/-- **A step of the second pool on the machine is a step of the first on the restriction**, for
an injective `f`: the names that are new for the second pool are new for the first. -/
theorem step_left (h : PRelab f hf σ τ) (hi : f.Inj) {d' : St 𝔸 S' X × Views 𝔸}
    (hs : RPoolStep M' (τ, 𝒱) m B d' m') :
    ∃ σ', RPoolStep (M'.restrict f.withView) (σ, 𝒱) m B (σ', d'.2) m' ∧
      PRelab f hf σ' d'.1 :=
  proof_step_left h hi hs

/-- **The second pool faults on the machine exactly if the first faults on the restriction.** -/
theorem fault_iff (h : PRelab f hf σ τ) :
    RPoolFault M' (τ, 𝒱) m ↔ RPoolFault (M'.restrict f.withView) (σ, 𝒱) m :=
  proof_fault_iff h

/-- **The second pool is stuck on the machine exactly if the first is stuck on the
restriction.** -/
theorem stuck_iff (h : PRelab f hf σ τ) :
    RPoolStuck9BA M' (τ, 𝒱) m ↔ RPoolStuck9BA (M'.restrict f.withView) (σ, 𝒱) m :=
  proof_stuck_iff h

/-! ### The runs -/

/-- A run of the first pool on the restriction is a run of the second on the machine. -/
theorem reaches_right {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    (hr : RPoolReaches (M'.restrict f.withView) c m c' m') :
    ∀ τ : St 𝔸 S' X, PRelab f hf c.1 τ →
      ∃ τ', RPoolReaches M' (τ, c.2) m (τ', c'.2) m' ∧ PRelab f hf c'.1 τ' :=
  proof_reaches_right hr

/-- A run of the second pool on the machine is a run of the first on the restriction, for an
injective `f`. -/
theorem reaches_left (hi : f.Inj) {d d' : St 𝔸 S' X × Views 𝔸} {m m' : Mem}
    (hr : RPoolReaches M' d m d' m') :
    ∀ σ : St 𝔸 S X, PRelab f hf σ d.1 →
      ∃ σ', RPoolReaches (M'.restrict f.withView) (σ, d.2) m (σ', d'.2) m' ∧
        PRelab f hf σ' d'.1 :=
  proof_reaches_left hi hr

/-- A run of the first pool on the restriction that exits is one of the second on the machine,
with the same new names, result, view and memory. -/
theorem exitsV_right {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (he : RPoolExitsV (M'.restrict f.withView) c m B x V m') :
    ∀ τ : St 𝔸 S' X, PRelab f hf c.1 τ → RPoolExitsV M' (τ, c.2) m B x V m' :=
  proof_exitsV_right he

/-- A run of the second pool on the machine that exits is one of the first on the restriction,
for an injective `f`. -/
theorem exitsV_left (hi : f.Inj) {d : St 𝔸 S' X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (he : RPoolExitsV M' d m B x V m') :
    ∀ σ : St 𝔸 S X, PRelab f hf σ d.1 →
      RPoolExitsV (M'.restrict f.withView) (σ, d.2) m B x V m' :=
  proof_exitsV_left hi he

/-- If a run of the first pool on the restriction diverges, a run of the second on the machine
diverges. -/
theorem diverges_right (h : PRelab f hf σ τ)
    (hd : RPoolDiverges (M'.restrict f.withView) (σ, 𝒱) m) : RPoolDiverges M' (τ, 𝒱) m :=
  proof_diverges_right h hd

/-- If a run of the second pool on the machine diverges, a run of the first on the restriction
diverges, for an injective `f`. -/
theorem diverges_left (h : PRelab f hf σ τ) (hi : f.Inj) (hd : RPoolDiverges M' (τ, 𝒱) m) :
    RPoolDiverges (M'.restrict f.withView) (σ, 𝒱) m :=
  proof_diverges_left h hi hd

/-! ### The same runs, the same `out_RA` -/

variable {MR : Machine 𝔸 (S.withView 𝔸) Mem}

/-- **A run of the second pool on the machine faults exactly if a run of the first faults on the
restriction.** -/
theorem faults_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR) :
    RPoolFaults M' (τ, 𝒱) m ↔ RPoolFaults MR (σ, 𝒱) m :=
  proof_faults_iff h hi hM

/-- **The two pools have the same exits**, with the same new names, result, view of the main
thread and memory. -/
theorem exitsV_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR)
    {x : X} {V : RA.View 𝔸} :
    RPoolExitsV M' (τ, 𝒱) m B x V m' ↔ RPoolExitsV MR (σ, 𝒱) m B x V m' :=
  proof_exitsV_iff h hi hM

theorem exits_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR)
    {x : X} : RPoolExits M' (τ, 𝒱) m B x m' ↔ RPoolExits MR (σ, 𝒱) m B x m' :=
  proof_exits_iff h hi hM

/-- **A run of the second pool diverges exactly if a run of the first does.** -/
theorem diverges_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR) :
    RPoolDiverges M' (τ, 𝒱) m ↔ RPoolDiverges MR (σ, 𝒱) m :=
  proof_diverges_iff h hi hM

/-- **A run of the second pool ends in a deadlock exactly if a run of the first does.** -/
theorem deadlocks_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR) :
    RPoolDeadlocks9BA M' (τ, 𝒱) m ↔ RPoolDeadlocks9BA MR (σ, 𝒱) m :=
  proof_deadlocks_iff h hi hM

open Classical in
/-- **The two pools have the same `out_RA`**: the second on the machine, the first on the
restriction, from the same views and the same memory. -/
theorem outR_eq (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR)
    (𝒱 : Views 𝔸) (m : Mem) : outR M' (τ, 𝒱) m = outR MR (σ, 𝒱) m :=
  proof_outR_eq h hi hM 𝒱 m

end PRelab

section Triple

variable [Infinite 𝔸] {Mem : Type} [NomSepAlg 𝔸 Mem]

variable {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
  {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}

/-- The triple of an `Over` is the triple of its machine with views. -/
theorem Over.poolTripleV_iff (R : Over M Mem) :
    R.PoolTripleV σ PR QR ↔ RPoolTripleV R.MR σ PR QR :=
  Iff.rfl

/-- The total triple of an `Over` is the total triple of its machine with views. -/
theorem Over.poolTripleTotalV_iff (R : Over M Mem) :
    R.PoolTripleTotalV σ PR QR ↔ RPoolTripleTotalV R.MR σ PR QR :=
  Iff.rfl

variable {M' : Machine 𝔸 (S'.withView 𝔸) Mem} {MR : Machine 𝔸 (S.withView 𝔸) Mem}

/-- **The two pools have the same triple.** -/
theorem PRelab.poolTripleV_iff (h : PRelab f hf σ τ) (hi : f.Inj)
    (hM : M'.restrict f.withView = MR) :
    RPoolTripleV M' τ PR QR ↔ RPoolTripleV MR σ PR QR :=
  PRelab.proof_poolTripleV_iff h hi hM

/-- **The two pools have the same total triple.** -/
theorem PRelab.poolTripleTotalV_iff (h : PRelab f hf σ τ) (hi : f.Inj)
    (hM : M'.restrict f.withView = MR) :
    RPoolTripleTotalV M' τ PR QR ↔ RPoolTripleTotalV MR σ PR QR :=
  PRelab.proof_poolTripleTotalV_iff h hi hM

end Triple

end RAV

end SSA
