module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFirst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolLawForkFirst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkFirst.lean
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

/-- A join of two parts with no handle of `a` has none. -/
theorem hdl_none_of_join {a : 𝔸} {u v w : Part 𝔸 W Fml} (h : Join u v w)
    (hu : u.2.1.val a = none) (hv : v.2.1.val a = none) : w.2.1.val a = none :=
  proof_hdl_none_of_join h hu hv

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

section Body

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {x : Tree (thrSigF 𝔸 Fml S).R Zd}
  {pp pp' pq ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} {g z' : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The part of the thread of the other pool has no handle of the child. -/
theorem FJThr.no_hdl_s {cs ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q cs ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z') :
    ps.2.1.val a = none :=
  FJThr.proof_no_hdl_s h hF

/-- The thread of the other pool, which is safe, is not at a `join` of the child. -/
theorem FJThr.not_join {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .join, b⟩ κ) : b ≠ a :=
  FJThr.proof_not_join h hF hsafe hx

/-- The thread of the other pool, which is safe, is not at a `detach` of the child. -/
theorem FJThr.not_detach {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .detach, b⟩ κ) : b ≠ a :=
  FJThr.proof_not_detach h hF hsafe hx

variable {B N : Finset 𝔸} {τ' : Cfg 𝔸 S W Fml X}

/-- **A step of a thread other than the child, in the pool that has forked, is a step of the
other pool**, when the parent is in the middle of `d`: of the same thread, and of the thread of
the other pool for the parent.  The parent is not at the `join`. -/
theorem FJThr.step_down_body
    (h : FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) ca pp pp' pq ps σ τ)
    (hx : Tree.ChildStops x) {D' : Finset 𝔸}
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (x.bind r) ps)
    (hF : FitsAt sem τ g z') {s : 𝔸} (hs : Step M sem τ g s B N τ') (hsa : s ≠ a) (haB : a ∉ B)
    (hd : Disjoint B D') (hret : ∀ v, x = Tree.ret v → s ≠ t) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml) (x' : Tree (thrSigF 𝔸 Fml S).R Zd)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g s B N σ' ∧
        FJThr a t Q (x'.bind r) (x'.bind fun v => joinN a (r v)) ca pp₁ pp₁' pq ps₁ σ' τ' ∧
        Tree.ChildStops x' ∧
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) (D' ∪ N ∪ supp z.1) (x'.bind r) ps₁ :=
  FJThr.proof_step_down_body h hx hsafe hF hs hsa haB hd hret

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread at `⊥` in the pool that has forked, other than the child, gives one in the other
pool. -/
theorem FJThr.bot_down
    (h : FJThr a t Q (x.bind k) (x.bind k') ca pp pp' pq ps σ τ) (hk : ∀ v, k' v ≠ ⊥) {s : 𝔸}
    {p₁ : Part 𝔸 W Fml} (hs : τ.pool.val s = some (⊥, p₁)) (hsa : s ≠ a) : σ.AtBot :=
  FJThr.proof_bot_down h hk hs hsa

end Body

section Sim

variable {t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X}

/-- **The relation is kept.**  The `stop` of the child and the `join` are no steps of the right. -/
theorem fs_isim (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B) :
    (sys M sem E).ISim (sys M sem E) (FSRel M sem E t Q κs r) :=
  proof_fs_isim hfr

/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem FSRel.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FSRel M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  FSRel.proof_same h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pools when `d` has returned are those of `fork-join` after the body. -/
theorem FJThr.mid_ret {a : 𝔸} {pp pp' pq ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} {v : Zd}
    (h : FJThr a t Q ((Tree.ret v : Tree (thrSigF 𝔸 Fml S).R Zd).bind r)
      ((Tree.ret v : Tree (thrSigF 𝔸 Fml S).R Zd).bind fun v => joinN a (r v)) (stopN κs)
      pp pp' pq ps σ τ) :
    FJMid a t Q κs (r v) pp pp' (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1})
      pq ps σ τ :=
  FJThr.proof_mid_ret h

/-- **The relation is kept.**  When `d` has returned, the child stops and the parent joins it,
before the step of the right. -/
theorem bf_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (BFRel M sem E t Q κs r) :=
  proof_bf_isim hW

/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread. -/
theorem BFRel.same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : BFRel M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  BFRel.proof_same h

end Sim

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **Until the `fork` the moves are the same; after it the pool that has forked shows no more
than the other.**  The child runs first, and its steps alone are steps of the thread of the
other pool. -/
theorem fld_lead [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₀
      (Tree.bind c fun _ => Tree.bind d r) p) :
    (sys M sem E).Lead (sys M sem E) (FLd M sem E t P Q κs c d r p D₀)
      (ShLe M sem E) :=
  proof_fld_lead hW hE hI hP hsem hd hloc htot hs'

/-- States in the relation have the same state of the environment, and the pools have a thread. -/
theorem FLd.same {D₀ : Finset 𝔸} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FLd M sem E t P Q κs c d r p D₀ u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) :=
  FLd.proof_same h

/-- **What `fork c (a. d; x. join a; r x)` shows, `c; d; x. r x` shows**, at each part with which both are
safe, for a child of actions of the model that do not consult the frame, safe in the total mode
with its part. -/
theorem LeSRev.fork_first [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
      (Tree.bind c fun _ => Tree.bind d r) p :=
  LeSRev.proof_fork_first hW hE hI hP hsem hd hloc htot hs hs'

/-- **What `c; d; x. r x` shows, `fork c (a. d; x. join a; r x)` shows**, at each part with which both are
safe, for a child of actions of the model that do not consult the frame, safe in the total mode
with its part. -/
theorem LeSRev.first_fork [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.bind c fun _ => Tree.bind d r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p :=
  LeSRev.proof_first_fork hW hE hI hP hsem hd hloc htot hs hs'

/-- **`fork-first`**: `fork[P, Q] c (a. d; x. join a; r x) ≃ c; d; x. r x`, at each part with which both are safe,
for a thread that does not stop, a `d` in which no child of a `fork` returns, and a child `c` of
actions of the model that do not consult the frame, safe in the total mode with each sub-part in
`P`. -/
theorem EquivSRev.fork_first [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    EquivSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
      (Tree.bind c fun _ => Tree.bind d r) p :=
  ⟨LeSRev.fork_first hW hE hI hP hsem hd hloc htot hs hs',
    LeSRev.first_fork hW hE hI hP hsem hd hloc htot hs hs'⟩

end Law

end Pool

end SSA
