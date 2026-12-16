module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkJoin.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The step of a thread at `stop` that the table has running, with its run token. -/
theorem Step.stop_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {Q : Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (hth : σ.th.val s = some (Q, .running)) (htk : σ.tok.val s = some Q) :
    B = ∅ ∧ N = ∅ ∧ p ∈ sem Q ∧
      σ₁ = ((σ.withTbl (σ.toTbl.thIns s (Q, .stopped p))).dropThr s).dropTok s :=
  Step.proof_stop_inv h hs hth htk

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The names known after a move are those known before, and more. -/
theorem sys_move_mono {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {acc : Bool}
    (h : (sys M sem E).move u acc u') : u.1 ⊆ u'.1 :=
  proof_sys_move_mono h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A move that does not make `a` makes no run token of `a`. -/
theorem Move.no_run {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z₂ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {a : 𝔸} (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z)
    (hz' : BigJoin (σ'.part g') σ'.slots z₂) (ha : a ∉ z.2.2.2.dom) (hmade : a ∉ l.made) :
    a ∉ z₂.2.2.2.dom :=
  Move.proof_no_run hm hF hz' ha hmade

/-! ## The pools in the middle of the body: the moves, and the end of the body -/

section Mid

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {pp pp' : Part 𝔸 W Fml} {Z : Type u}
  {x : Tree (thrSigF 𝔸 Fml S).R Z} {px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}
  {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pools at the `fork`. -/
theorem FJMid.start {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R Z} {cf : Tree (thrSigF 𝔸 Fml S).R X}
    {p pc : Part 𝔸 W Fml} (hat : a ≠ t) (hTa : T.th.val a = none) (htk : tk.val a = none)
    (hout : out.val a = none) (hsplit : Join pc pp p) (hd : Join pp (hdl W a Q) pp') :
    FJMid a t Q κs r pp pp' c pc p
      (⟨T, FMap.single t (Tree.bind c fun _ => r, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X)
      (((((⟨T, FMap.single t (cf, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr a
        (Tree.bind c fun _ => stopN κs) pc).withTbl (T.thIns a (Q, .running))).setThr t
          (joinN a r) pp').setTok a Q) :=
  FJMid.proof_start hat hTa htk hout hsplit hd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A move beside the pool that has forked is the move beside the other pool.**  The
environment has no handle of `a` and no run token of `a`. -/
theorem FJThr.move_down (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) {g g' z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {τ' : Cfg 𝔸 S W Fml X} (hF : FitsAt sem τ g z')
    (hm : Move sem τ g l τ' g') :
    ∃ σ', Move sem σ g l σ' g' ∧ FJThr a t Q cs ct ca pp pp' px ps σ' τ' :=
  FJThr.proof_move_down h hF hm

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A move beside the pool that has not forked is the move beside the pool that has**, if it
does not make `a`. -/
theorem FJThr.move_up (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) {g g' z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {σ' : Cfg 𝔸 S W Fml X} (hF : FitsAt sem τ g z')
    (hm : Move sem σ g l σ' g') (hmade : a ∉ l.made) :
    ∃ τ', Move sem τ g l τ' g' ∧ FJThr a t Q cs ct ca pp pp' px ps σ' τ' :=
  FJThr.proof_move_up h hF hm hmade

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- After the body, when the child has stopped and the parent has joined it, the pool is the
other pool. -/
theorem FJMid.stop_join_eq [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {v : Z}
    (h : FJMid a t Q κs r pp pp' (Tree.ret v) px ps σ τ) {τ₁ : Cfg 𝔸 S W Fml X}
    (hτ₁ : τ₁ = ((τ.withTbl (τ.toTbl.thIns a (Q, .stopped px))).dropThr a).dropTok a) :
    (τ₁.withTbl (τ₁.toTbl.thDel a)).setThr t r ps = σ :=
  FJMid.proof_stop_join_eq h hτ₁

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **After the body the child stops and the parent joins it**: two steps to the other pool. -/
theorem FJMid.finish {v : Z} (h : FJMid a t Q κs r pp pp' (Tree.ret v) px ps σ τ) {q : E.Q}
    {z' : Part 𝔸 W Fml} (hF : FitsAt sem τ (E.part q) z') (hpx : px ∈ sem Q) (D' : Finset 𝔸) :
    ∃ (v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (D'' : Finset 𝔸),
      (sys M sem E).step (D', τ, q) v₁ ∧ (sys M sem E).step v₁ (D'', σ, q) ∧
      D'' ⊆ D' ∪ supp z'.1 ∪ supp px :=
  FJMid.proof_finish h hF hpx D'

end Mid

section Sim

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- **The relation is kept.**  The `fork`, the `stop` of the child and the `join` are no steps of the
right. -/
theorem fj_isim (hc : Tree.ChildStops c) :
    (sys M sem E).ISim (sys M sem E) (FJRel M sem E t P Q κs c r p) :=
  proof_fj_isim hc

/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem FJRel.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJRel M sem E t P Q κs c r p n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  FJRel.proof_same h

/-- **What `fork c (a. join a; r)` shows, `c ; r` shows**, at each part with which both are safe, for a body
in which no child of a `fork` returns. -/
theorem LeSRev.fork_join {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  LeSRev.proof_fork_join hc hs hs'

/-! ## From right to left -/

/-- **A pool that comes by steps to a pool above another, knowing more, is above it.**  The pool
`σ'` comes by steps to `σ₂`, knowing `D₂` then, and `σ₂` shows what `σ` shows when both know `D₂`.  A run of
`σ` knowing `D` is, renamed, a run of `σ` knowing `D₂`. -/
theorem PoolLe.of_sreach_le [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W)
    (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₂ : Finset 𝔸} {σ σ' σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hD : D ⊆ D₂)
    (hr : (sys M sem E).SReach (D, σ', q) (D₂, σ₂, q)) (hle : PoolLe M sem E D₂ σ σ₂ q) :
    PoolLe M sem E D σ σ' q :=
  PoolLe.proof_of_sreach_le hW hE hsem hK hK' hD hr hle

/-- **The relation is kept.**  When the body has returned, the child stops and the parent joins
it, before the step of the left. -/
theorem jf_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (JFRel M sem E t Q κs Z r) :=
  proof_jf_isim hW

/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem JFRel.same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : JFRel M sem E t Q κs Z r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  JFRel.proof_same h

/-- **What `c ; r` shows, `fork c (a. join a; r)` shows**, at each part with which both are safe, for a body
in which no child of a `fork` returns. -/
theorem LeSRev.join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p :=
  LeSRev.proof_join_fork hW hE hsem hc hs hs'

/-- **`fork-join`**: `fork[P, Q] c (a. join a; r) ≃ c ; r`, at each part with which both are safe, for a thread
that does not stop and a body in which no child of a `fork` returns. -/
theorem EquivSRev.fork_join (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    EquivSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  ⟨LeSRev.fork_join hc hs hs', LeSRev.join_fork hW hE hsem hc hs hs'⟩

end Sim

end Pool

end SSA
