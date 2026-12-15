module

public import Silmaril.SSA.Krishnaswami.Thread.World.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.World

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/World.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Alg

variable {L : Type*} [SepAlg L]

/-- A thread gives `pg` to the others and gets a new token `tk`. -/
theorem give_take {pg p₀ pi e z tk z' : L} (h1 : Join pg p₀ pi) (h2 : Join pi e z)
    (h3 : Join z tk z') : ∃ p' e', Join p₀ tk p' ∧ Join e pg e' ∧ Join p' e' z' :=
  proof_give_take h1 h2 h3

/-- A thread gives up a token `tk`: the whole is without it. -/
theorem drop_tok {p₀ tk pi e z zm : L} (h1 : Join p₀ tk pi) (h2 : Join pi e z)
    (h3 : Join zm tk z) : Join p₀ e zm :=
  proof_drop_tok h1 h2 h3

/-- The others, without the part `rl` of a lock. -/
theorem env_take {r xL e rl xLm : L} (h1 : Join r xL e) (h2 : Join rl xLm xL) :
    ∃ e', Join r xLm e' ∧ Join rl e' e :=
  proof_env_take h1 h2

end Alg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

/-- A node is safe, with nothing shared, if its action does not fault and each step is to a safe
tree. -/
theorem safe_node₀ {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {a : S.Act}
    {κ : S.R a → Tree S.R X} {D : Finset 𝔸} {h : W} {Q : Finset 𝔸 → Set (X × W)}
    (hs : Supports (↑D : Set 𝔸) (Tree.node a κ))
    (H : ∀ g w, Join h g w → M.step a w ≠ none ∧ ∀ B b w', M.ActStep a w B b w' → Disjoint B D →
      ∃ h', Join h' g w' ∧ M.Safe {emp} (D ∪ supp w ∪ supp (b, w')) (κ b) h' Q) :
    M.Safe {emp} D (Tree.node a κ) h Q :=
  proof_safe_node₀ hs H

end Machine

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem postQ_mono (tot : Prop) (𝒬 : Set (X × Part 𝔸 W Fml)) (i : Thr 𝔸) : MonoD (postQ tot 𝒬 i) :=
  proof_postQ_mono tot 𝒬 i

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem postS_mono (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (Qa : 𝔸 → Fml) (i : Thr 𝔸) :
    MonoD (postS tot sem Qa i) :=
  proof_postS_mono tot sem Qa i

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem postS_update (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (Qa : 𝔸 → Fml) {a : 𝔸} (Q : Fml)
    {j : Thr 𝔸} (h : j ≠ Sum.inl a) :
    postS tot sem (Function.update Qa a Q) j = postS tot sem Qa j :=
  proof_postS_update tot sem Qa Q h

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem thrLvl_update (lvl : Fml → ℕ) (Qa : 𝔸 → Fml) {a : 𝔸} (Q : Fml) {j : Thr 𝔸}
    (h : j ≠ Sum.inl a) : thrLvl lvl (Function.update Qa a Q) j = thrLvl lvl Qa j :=
  proof_thrLvl_update lvl Qa Q h

namespace Machine

variable (tot : Prop) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ)
  {ρ : Type*} (Sf : ρ → SafeRel 𝔸 S W Fml X) (lt : ρ → ρ → Prop)

variable {M : Machine 𝔸 S W} {tot sem lvl Sf lt} {𝒬 : Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸} {σ : St 𝔸 S X}
  {k : W} {Qa Rl : 𝔸 → Fml} {P : Thr 𝔸 → Part 𝔸 W Fml} {Rp : 𝔸 → Part 𝔸 W Fml}
  {xT xL : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {Rk : Thr 𝔸 → ρ} {Ob : Thr 𝔸 → Finset ℕ} {μ : Multiset ρ}

/-- The names known support a tree that is safe. -/
theorem Stages.supports (hSt : M.Stages tot sem lvl Sf lt) {r : ρ} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (h : Sf r Q Sp D c p m O) : Supports (↑D : Set 𝔸) c :=
  Stages.proof_supports hSt h

/-- The names known support a good state. -/
theorem GoodAt.supports (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) :
    Supports (↑D : Set 𝔸) σ :=
  GoodAt.proof_supports hSt hG

theorem GoodPool.supports (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) : Supports (↑D : Set 𝔸) σ :=
  GoodPool.proof_supports hSt hG

/-- A state that is good is good knowing more names. -/
theorem GoodAt.mono (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) (hD : D ⊆ D') :
    GoodAt tot sem lvl Sf 𝒬 D' σ k Qa Rl P Rp xT xL τ Rk Ob :=
  GoodAt.proof_mono hSt hG hD

theorem GoodPool.mono (hSt : M.Stages tot sem lvl Sf lt) (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k)
    (hD : D ⊆ D') : GoodPool tot sem lvl Sf 𝒬 μ D' σ k := by
  obtain ⟨Qa, Rl, P, Rp, xT, xL, τ, Rk, Ob, hG, hμ⟩ := hG
  exact ⟨Qa, Rl, P, Rp, xT, xL, τ, Rk, Ob, hG.mono hSt hD, hμ⟩

/-- The threads of the state in which the thread `i` has taken a step are safe. -/
theorem GoodAt.safe_step (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) (hD : D ⊆ D') {i : Thr 𝔸}
    (hi : i ∈ σ.threads) {t : Tree (thrSig 𝔸 S).R X} {rk' : ρ} {p' : Part 𝔸 W Fml}
    {O' : Finset ℕ}
    (hsafe : Sf rk' (postQ tot 𝒬 i) (postS tot sem Qa i) D' t p' (thrLvl lvl Qa i) O')
    (j : Thr 𝔸) (t' : Tree (thrSig 𝔸 S).R X) (hj : (σ.setTree i t).tree j = some t') :
    Sf (Function.update Rk i rk' j) (postQ tot 𝒬 j) (postS tot sem Qa j) D' t'
      (Function.update P i p' j) (thrLvl lvl Qa j) (Function.update Ob i O' j) :=
  GoodAt.proof_safe_step hSt hG hD hi hsafe j t' hj

/-- The locksets, after the thread `i` has taken a step. -/
theorem GoodAt.heldInv_step (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob)
    {i : Thr 𝔸} {p' : Part 𝔸 W Fml} {O' : Finset ℕ} (hp : tot → HeldInv lvl p' O') (htot : tot)
    (j : Thr 𝔸) (hj : j ∈ σ.threads) :
    HeldInv lvl (Function.update P i p' j) (Function.update Ob i O' j) :=
  GoodAt.proof_heldInv_step hG hp htot j hj

/-- The thread `i`, and the others: the part of `i`, with the product `e` of the parts of the other
threads and of the locks, is the whole. -/
theorem GoodAt.focus (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    (hi : i ∈ σ.threads) :
    ∃ r e, BigJoin P (σ.threads.erase i) r ∧ Join r xL e ∧ Join (P i) e (k, τ) :=
  GoodAt.proof_focus hG hi

/-- The whole again, from the part of `i` and the others. -/
theorem rebuild {T : Finset (Thr 𝔸)} {i : Thr 𝔸} {r xL' e' p' z' : Part 𝔸 W Fml}
    (hi : i ∈ T) (hr : BigJoin P (T.erase i) r) (he : Join r xL' e') (hj : Join p' e' z') :
    ∃ xT', BigJoin (Function.update P i p') T xT' ∧ Join xT' xL' z' :=
  proof_rebuild hi hr he hj

/-- The names of a part of a thread are known. -/
theorem GoodAt.supp_thread (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) :
    supp (P i) ⊆ D :=
  GoodAt.proof_supp_thread hW1 hG hi

/-- The names of a part of a lock are known. -/
theorem GoodAt.supp_lock (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {ℓ : 𝔸} (hl : ℓ ∈ σ.lk.dom) :
    supp (Rp ℓ) ⊆ D :=
  GoodAt.proof_supp_lock hW1 hG hl

/-- A good state, at the end of a turn. -/
theorem good_leaf (hSt : M.Stages tot sem lvl Sf lt) {σ' : St 𝔸 S X} {k' : W}
    (hG : ∃ μ', Relation.TransGen (Relation.CutExpand lt) μ' μ ∧
      GoodPool tot sem lvl Sf 𝒬 μ' D σ' k') :
    M.withSched.Safe {emp} D
      (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X)) k'
      (turnPost tot sem lvl Sf lt 𝒬 μ) :=
  proof_good_leaf hSt hG

/-- The names known support the step of a thread. -/
theorem GoodAt.supports_step (hSt : M.Stages tot sem lvl Sf lt)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    (hi : i ∈ σ.threads) :
    Supports (↑D : Set 𝔸) ((SSA.step σ i).bind fun σ' =>
      (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) :=
  GoodAt.proof_supports_step hSt hG hi

/-- An action of the model. -/
theorem GoodAt.step_base (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {k₀ : S.Kind} {v : S.Arg k₀} {κ : (thrSig 𝔸 S).R ⟨.inl k₀, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inl k₀, v⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) :=
  GoodAt.proof_step_base hSt hW1 hG hi ht

/-! ## Reading the tokens -/

omit [Infinite 𝔸] in
/-- A child with a mode has a tree. -/
theorem tree_of_mode {a : 𝔸} {m : ThrMode} (h : σ.mode a = some m) :
    ∃ t, σ.tree (Sum.inl a) = some t :=
  proof_tree_of_mode h

/-- A handle in a part: the child is joinable, and the formula is that of the registry. -/
theorem GoodAt.hdl_of_sub (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {a : 𝔸} {Q : Fml}
    (h : Sub (hdl W a Q) ((k, τ) : Part 𝔸 W Fml)) :
    σ.mode a = some ThrMode.joinable ∧ Qa a = Q :=
  GoodAt.proof_hdl_of_sub hG h

/-- A cell in a part: the lock is in the table; the formula is that of the registry; and the lock
is held if the cell is. -/
theorem GoodAt.cell_of_sub (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {ℓ : 𝔸}
    {c : LCell Fml} (h : Sub (cell W ℓ c) ((k, τ) : Part 𝔸 W Fml)) :
    ∃ s, σ.lk.val ℓ = some s ∧ c.fml = Rl ℓ ∧ (c.held = true → s = LockSt.held) ∧
      τ.2.1.val ℓ = some (LCell.full (decide (s = LockSt.held)) (Rl ℓ)) :=
  GoodAt.proof_cell_of_sub hG h

/-! ## The steps that are no step of the model -/

/-- The names of the tokens, after a token is added. -/
theorem supp_tok_add (hW1 : NomSepAlg.W1 𝔸 W) {k k' : W} {τ τ' : Tok 𝔸 Fml}
    {tk : Part 𝔸 W Fml} {D : Finset 𝔸} (h : Join ((k, τ) : Part 𝔸 W Fml) tk (k', τ'))
    (hk : supp k ⊆ D) (hτ : supp τ ⊆ D) (htk : supp tk ⊆ D) : supp τ' ⊆ D :=
  proof_supp_tok_add hW1 h hk hτ htk

/-- The names of the tokens, after a token is taken away. -/
theorem supp_tok_drop (hW1 : NomSepAlg.W1 𝔸 W) {k k' : W} {τ τ' : Tok 𝔸 Fml}
    {tk : Part 𝔸 W Fml} {D : Finset 𝔸} (h : Join ((k', τ') : Part 𝔸 W Fml) tk (k, τ))
    (hk : supp k ⊆ D) (hτ : supp τ ⊆ D) : supp τ' ⊆ D :=
  proof_supp_tok_drop hW1 h hk hτ

/-- The names of the tokens, after a cell is changed. -/
theorem supp_tok_flip (hW1 : NomSepAlg.W1 𝔸 W) {k k' : W} {τ τ' : Tok 𝔸 Fml}
    {e tk tk' : Part 𝔸 W Fml} {D : Finset 𝔸} (h : Join e tk ((k, τ) : Part 𝔸 W Fml))
    (h' : Join e tk' ((k', τ') : Part 𝔸 W Fml)) (hs : supp (𝔸 := 𝔸) tk' = supp tk)
    (hk : supp k ⊆ D) (hτ : supp τ ⊆ D) : supp τ' ⊆ D :=
  proof_supp_tok_flip hW1 h h' hs hk hτ

/-- `join a`: the child has ended, so its part is in the formula of its handle; the thread takes
it, and the handle and the child are gone. -/
theorem GoodAt.step_join (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {a₀ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .join, a₀⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .join, a₀⟩ κ))
    (hen : σ.EnabledT (Tree.node ⟨.inr .join, a₀⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) :=
  GoodAt.proof_step_join hSt hW1 hG hi ht hen

/-- `detach a`: the handle is gone, and the child is detached. -/
theorem GoodAt.step_detach (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {a₀ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a₀⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .detach, a₀⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) :=
  GoodAt.proof_step_detach hSt hW1 hG hi ht

/-- `acquire ℓ`: the lock is free, so its part is in its formula; the thread takes it, and the
cell is held. -/
theorem GoodAt.step_acquire (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {ℓ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ))
    (hen : σ.EnabledT (Tree.node ⟨.inr .acquire, ℓ⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) :=
  GoodAt.proof_step_acquire hSt hW1 hG hi ht hen

/-- `release ℓ`: the thread gives a part of the formula to the lock, and the cell is not held. -/
theorem GoodAt.step_release (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {ℓ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .release, ℓ⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) :=
  GoodAt.proof_step_release hSt hW1 hG hi ht

/-- `destroy ℓ`: the thread has the whole cell, so the lock is free; it takes the part of the
lock, and the cell and the lock are gone. -/
theorem GoodAt.step_destroy (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads) {ℓ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) :=
  GoodAt.proof_step_destroy hSt hW1 hG hi ht

/-! ## The steps that take a new name -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A step of `fresh`: a name that is new for the state, and the state as it was. -/
theorem fresh_step {w w' : W} {B : Finset 𝔸} {b : 𝔸}
    (h : M.withSched.ActStep ⟨.inr .fresh, PUnit.unit⟩ w B b w') :
    w' = w ∧ B = {b} ∧ b ∉ supp w :=
  proof_fresh_step h

/-- A `fresh` node is safe if what follows is, for each name that is not known. -/
theorem safe_fresh {Y : Type u} [Nominal 𝔸 Y]
    {κ : (schedSig 𝔸 S).R ⟨.inr .fresh, PUnit.unit⟩ → Tree (schedSig 𝔸 S).R Y} {k : W}
    {Q : Finset 𝔸 → Set (Y × W)}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fresh, PUnit.unit⟩ : (schedSig 𝔸 S).Act) κ))
    (H : ∀ g w, Join k g w → ∀ a : 𝔸, a ∉ D →
      M.withSched.Safe {emp} (D ∪ supp w ∪ supp (a, w)) (κ a) k Q) :
    M.withSched.Safe {emp} D (Tree.node ⟨.inr .fresh, PUnit.unit⟩ κ) k Q :=
  proof_safe_fresh hs H

/-- `fork`: the child has a new id and one side of the part; the parent has the other side and
the handle. -/
theorem GoodAt.step_fork (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) :=
  GoodAt.proof_step_fork hSt hW1 hG hi ht

/-- `newlock`: the lock has a new name and a part of its formula; the thread has the whole cell. -/
theorem GoodAt.step_newlock (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ)) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) :=
  GoodAt.proof_step_newlock hSt hW1 hG hi ht

/-! ## The theorem -/

/-- The step of an enabled thread of a good state is safe, and it leads to a good state, with a
measure that is below. -/
theorem GoodAt.step_safe (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    (hen : σ.Enabled i) :
    M.withSched.Safe {emp} D ((SSA.step σ i).bind fun σ' => Tree.ret (Sum.inr σ')) k
      (turnPost tot sem lvl Sf lt 𝒬 (σ.threads.val.map Rk)) :=
  GoodAt.proof_step_safe hSt hW1 hG hen

/-- One turn of the loop, from a good state. -/
theorem GoodPool.body_safe (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) :
    M.withSched.Safe {emp} D (body σ) k (turnPost tot sem lvl Sf lt 𝒬 μ) :=
  GoodPool.proof_body_safe hSt hW1 hG

/-- (4.2 a) `run` of a good state is safe with its part. -/
theorem GoodPool.run_safe (hSt : M.Stages tot sem lvl Sf lt) (hW1 : NomSepAlg.W1 𝔸 W)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) :
    M.withSched.Safe {emp} D (run σ) k (fun _ => plus 𝒬) :=
  GoodPool.proof_run_safe hSt hW1 hG

/-- The state with one thread is good at a part with which the thread is safe. -/
theorem goodPool_init (hSt : M.Stages tot sem lvl Sf lt) [Nonempty Fml]
    {c : Tree (thrSig 𝔸 S).R X} {h : W} {r₀ : ρ}
    (hs : Sf r₀ (retPost tot 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅)
    (hh : supp h ⊆ D) : ∃ μ, GoodPool tot sem lvl Sf 𝒬 μ D (St.init c) h :=
  proof_goodPool_init hSt hs hh

omit [Infinite 𝔸] in
/-- `plus 𝒬` has the supports of `𝒬`. -/
theorem supports_plus {s : Set 𝔸} (h : Supports s 𝒬) : Supports s (plus 𝒬) :=
  proof_supports_plus h

/-- (4.2 b) If the main thread is safe with each part of `Pre` and no token, at the top level and
with no lock, the program of the pool has the triple `Pre ⟶ plus 𝒬`, in the machine with the
actions of a scheduler.  So no run faults, and at an exit every thread has ended and the main
thread has its postcondition. -/
theorem run_triple (hSt : M.Stages tot sem lvl Sf lt) [Nonempty Fml] (hE : M.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬) {Pre : Set W}
    {c : Tree (thrSig 𝔸 S).R X}
    (H : ∀ h ∈ Pre, ∃ D r₀, supp h ⊆ D ∧
      Sf r₀ (retPost tot 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.Triple (run (St.init c)) Pre (plus 𝒬) :=
  proof_run_triple hSt hE hW1 h𝒬 H

/-- (4.2 b) for the greatest relation, in either mode. -/
theorem run_triple_safeT [Nonempty Fml] (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬) {Pre : Set W} {c : Tree (thrSig 𝔸 S).R X}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      M.SafeT tot sem lvl (retPost tot 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.Triple (run (St.init c)) Pre (plus 𝒬) :=
  run_triple stages_safeT hE hW1 h𝒬 fun h hh => by
    obtain ⟨D, hD, hs⟩ := H h hh
    exact ⟨D, PUnit.unit, hD, hs⟩

end Machine

end SSA
