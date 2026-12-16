module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvanceRun.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolAdvanceRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdvanceRun.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X}

/-- A part of a good pool is good, beside the product of the other part. -/
theorem GoodRev.left {D : Finset 𝔸} {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hG : GoodRev M sem D σ g) :
    GoodRev M sem D σ₁ g₁ :=
  GoodRev.proof_left hsp hside hG

variable [MulAction (FinPerm 𝔸) E.Q]

/-- The names of the first component of the whole are known. -/
theorem Known.whole_sub
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} (hK : Known E D σ q)
    (hF : FitsAt sem σ (E.part q) z) : supp z.1 ⊆ D :=
  Known.proof_whole_sub hsem hK hF

/-- **The step at the front.**  The thread takes its step with the outcome `νB₀. (b₀, h')` in a pool
that fits, if the names `B₀` are not known.  The names known after it are those known and `B₀`. -/
theorem SStep.front (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {z : Part 𝔸 W Fml} {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {B₀ : Finset 𝔸} {b₀ : S.Ret k₀} {h' : W} (hL : M.LocalAct ⟨k₀, v₀⟩)
    (hK : Known E D σ q) (hF : FitsAt sem σ (E.part q) z)
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (ho : M.LOut k₀ v₀ p.1 B₀ b₀ h') (hB : Disjoint B₀ D) :
    ∃ D', SStep M sem E s (D, σ, q) (D', σ.setThr s (κ b₀) (h', p.2), q) ∧ D ⊆ D' ∧
      D' ⊆ D ∪ B₀ ∧ supp h' ⊆ D ∪ B₀ :=
  SStep.proof_front hW hI hsem hL hK hF hs ho hB

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
/-- A step of a pool whose one thread is at an action of the model is that action, with an
outcome. -/
theorem BStep.base_inv {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s s' : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (hdom : ∀ a, a ∈ σ₂.pool.dom → a = s) (h : BStep M sem σ₂ s' B N l σ₂') :
    ∃ (b : S.Ret k₀) (h' : W), l = .quiet ∧ σ₂' = σ₂.setThr s (κ b) (h', p.2) ∧
      M.LOut k₀ v₀ p.1 B b h' :=
  BStep.proof_base_inv hs₂ hdom h

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
/-- A step of the others, and a move of `E`, keep the pool of the thread, which has no result,
and know more names. -/
theorem alone_tr_keeps
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hout : ∀ a, v.2.2.1.out.val a = none) (h : (W3 M sem E).alone.tr v v') :
    v'.2.2.1 = v.2.2.1 ∧ v.1 ⊆ v'.1 :=
  proof_alone_tr_keeps hout h

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem alone_reach_keeps
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hout : ∀ a, v.2.2.1.out.val a = none) (h : (W3 M sem E).alone.Reach v v') :
    v'.2.2.1 = v.2.2.1 ∧ v.1 ⊆ v'.1 :=
  proof_alone_reach_keeps hout h

/-- **A pool, as one of its threads beside the others.**  The others have the table; the thread
has its run token. -/
theorem adv_start
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (c, p)) :
    ∃ (σ₁ σ₂ : Cfg 𝔸 S W Fml X) (g₁ : Part 𝔸 W Fml), Split σ σ₁ σ₂ ∧
      σ₂.pool.val s = some (c, p) ∧ σ₁.pool.val s = none ∧ σ₁.tok.val s = none ∧
      (∀ a, σ₂.out.val a = none) ∧ (∀ a, a ∈ σ₂.pool.dom → a = s) ∧
      BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ ∧ Known (E.idle S sem) D σ₁ (σ₂, g₁, q) ∧
      GoodRev M sem D σ₁ g₁ ∧ σ₂.pool.dom ∪ σ₂.out.dom ⊆ D ∧ supp g₁.1 ⊆ D :=
  proof_adv_start hsem hK hG hs

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem AdvR.same {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X}
    {x v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : AdvR M E s k₀ v₀ B₀ b₀ h' c' x v) : v.2.1 = x.2.1 ∧ v.2.2.2.2 = x.2.2.2.2 :=
  AdvR.proof_same h

/-- The state of `E` after is that before, renamed. -/
theorem AdvF.state {D B₀ : Finset 𝔸} {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X} {σ₂ : Cfg 𝔸 S W Fml X}
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : AdvF M E sem D B₀ s k₀ v₀ b₀ h' c' σ₂ u v) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ v.2.2.2.2 = π • u.2.2.2.2 :=
  AdvF.proof_state h

/-- **The run in which the thread takes no step is a run after its step**, renamed. -/
theorem adv_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D B₀ : Finset 𝔸} (hN : E.Named D) {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X} (hL : M.LocalAct ⟨k₀, v₀⟩)
    {σ₂ : Cfg 𝔸 S W Fml X} (hout : ∀ a, σ₂.out.val a = none) :
    Sys.Sim (W3 M sem E).alone (W3 M sem E).alone (AdvF M E sem D B₀ s k₀ v₀ b₀ h' c' σ₂) :=
  proof_adv_sim hW hE hP hsem hN hL hout

/-! ## The steps and moves before the step of the thread -/

/-- **A run of the others up to the step of the thread is a run after the step**, if the names
that the step makes are not known at the end of it. -/
theorem adv_prefix (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hB : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N)
    {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸} {b₀ : S.Ret k₀} {h' : W}
    {c' : Tree (thrSigF 𝔸 Fml S).R X} (hL : M.LocalAct ⟨k₀, v₀⟩)
    {v₀' s₁ w₀ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hr : (W3 M sem E).alone.Reach v₀' s₁)
    (hK : Known (E.idle S sem) v₀'.1 v₀'.2.1 v₀'.2.2) (hG : GoodRev M sem v₀'.1 v₀'.2.1 v₀'.2.2.2.1)
    (hout : ∀ a, v₀'.2.2.1.out.val a = none)
    (hadv : AdvR M E s k₀ v₀ B₀ b₀ h' c' v₀' w₀) :
    Disjoint B₀ s₁.1 → ∃ w₁, (W3 M sem E).alone.Reach w₀ w₁ ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' s₁ w₁ :=
  proof_adv_prefix hW hP hsem hB hL hr hK hG hout hadv

/-! ## The step, at the front -/

section Front

variable {D : Finset 𝔸} {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p g₁ : Part 𝔸 W Fml}

/-- The step of the thread with an outcome whose names are not known: the step of the pool, the
pool after it as the thread beside the others, and the others with the thread after its
step. -/
theorem adv_setup (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) {B₀ : Finset 𝔸} {b₀ : S.Ret k₀} {h' : W}
    (ho : M.LOut k₀ v₀ p.1 B₀ b₀ h') (hB : Disjoint B₀ D) :
    ∃ D' ga, SStep M sem E s (D, σ, q) (D', σ.setThr s (κ b₀) (h', p.2), q) ∧
      JRel sem E (D', σ.setThr s (κ b₀) (h', p.2), q)
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) ∧
      ∀ Dx, D ⊆ Dx → AdvR M E s k₀ v₀ B₀ b₀ h' (κ b₀) (Dx, σ₁, (σ₂, g₁, q))
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) :=
  proof_adv_setup hW hI hsem hL hK hG hs hsp hs₂ hs₁ hk₁ hout₂ hside hg₁ hids ho hB

/-- **The run has a first step of the thread.**  The thread takes the step at the front, with
the same outcome, and the run comes to the state after the step. -/
theorem advance_first (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hdom₂ : ∀ a, a ∈ σ₂.pool.dom → a = s)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D)
    (hK₁ : Known (E.idle S sem) D σ₁ (σ₂, g₁, q)) (hG₁ : GoodRev M sem D σ₁ g₁)
    {s₁ s₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hr : (W3 M sem E).alone.Reach (D, σ₁, (σ₂, g₁, q)) s₁) (hb : (W3 M sem E).b s₁ s₂) :
    ∃ u' u₂, SStep M sem E s (D, σ, q) u' ∧ (sys M sem E).Reach u' u₂ ∧ JRel sem E u₂ s₂ :=
  proof_advance_first hW hI hP hsem hL hK hG hs hsp hs₂ hs₁ hk₁ hout₂ hdom₂ hside hg₁ hids hK₁ hG₁ hr hb

/-- **The thread takes no step in the run.**  It takes its step with some outcome at the front,
and the run of the others is, renamed, a run after the step. -/
theorem advance_none (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D)
    (hK₁ : Known (E.idle S sem) D σ₁ (σ₂, g₁, q)) (hG₁ : GoodRev M sem D σ₁ g₁)
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅) :
    ∃ (B₀ : Finset 𝔸) (b₀ : S.Ret k₀) (h' : W) (D' : Finset 𝔸) (ga : Part 𝔸 W Fml),
      SStep M sem E s (D, σ, q) (D', σ.setThr s (κ b₀) (h', p.2), q) ∧
      JRel sem E (D', σ.setThr s (κ b₀) (h', p.2), q)
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) ∧
      AdvF M E sem D B₀ s k₀ v₀ b₀ h' (κ b₀) σ₂ (D, σ₁, (σ₂, g₁, q))
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) :=
  proof_advance_none hW hI hsem hL hK hG hs hsp hs₂ hs₁ hk₁ hout₂ hside hg₁ hids hK₁ hG₁ htot

end Front

/-! ## What a run shows, after the step -/

section Shows

variable {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

omit [MulAction (FinPerm 𝔸) E.Q] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem JRel.split {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : JRel sem E u v) : Split u.2.1 v.2.1 v.2.2.1 ∧ v.2.2.2.2 = u.2.2 :=
  JRel.proof_split h

/-- **What a finite run shows, after a step of a local thread.**  The thread `s` of a good pool
is at an action that does not consult the frame and always has an outcome.  If a run of the pool
comes to a state in `Φ`, and diverges there if `d`, then after some step of `s` a run comes to a state
that is in `Φ` when renamed, and diverges there if `d`.  The renaming fixes the names known.  `Φ` is
of states with no thread, or of the states of the environment only; if the run is to diverge,
it is of the states of the environment only. -/
theorem advance_fin (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {d : Bool}
    (hΦ : ∀ σ' q', Φ (σ', q') → σ'.pool.dom = ∅ ∨ ∀ σ'', Φ (σ'', q'))
    (hd : d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q'))
    (h : (sys M sem E).Fin (fun w => Φ w.2) d (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧
      (sys M sem E).Fin (fun w => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • w.2)) d u' :=
  proof_advance_fin hW hE hI hP hsem hL hK hG hs htot hΦ hd h

/-- **An infinite run, after a step of a local thread.**  If the pool has an infinite run, it has
one after some step of `s`. -/
theorem advance_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    (h : (sys M sem E).Inf (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧ (sys M sem E).Inf u' :=
  proof_advance_inf hW hE hI hP hsem hL hK hG hs htot h

end Shows

end Pool

end SSA
