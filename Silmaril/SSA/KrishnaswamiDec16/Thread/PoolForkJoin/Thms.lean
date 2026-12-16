module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolForkJoin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolForkJoin.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Z : Type u}

/-- The root of `x ; k`, for `x` that is not a leaf: `x` is at the same node. -/
theorem bind_eq_node {x : Tree R Z} {k : Z → Tree R X} {α : Act} {κ' : R α → Tree R X}
    (hx : ∀ z, x ≠ ret z) (e : bind x k = node α κ') :
    ∃ κ : R α → Tree R Z, x = node α κ ∧ κ' = fun b => bind (κ b) k :=
  proof_bind_eq_node hx e

/-- `x ; k` is not a leaf, for `x` that is not a leaf. -/
theorem bind_ne_ret_of_ne {x : Tree R Z} {k : Z → Tree R X} (hx : ∀ z, x ≠ ret z) (v : X) :
    bind x k ≠ ret v :=
  proof_bind_ne_ret_of_ne hx v

end Tree

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## The continuation of a thread -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step of a thread at `x ; k` is a step of the thread at `x ; k'`**, to the same subtree of `x`.
The tree `x` is not a leaf and is not at `stop`, and the child of a `fork` at its root is the same
with `k` and with `k'`. -/
theorem Step.cont {Z : Type u} {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸} {x : Tree (thrSigF 𝔸 Fml S).R Z} {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g t B N σ') (ht : σ.pool.val t = some (Tree.bind x k, p))
    (hx : ∀ z, x ≠ Tree.ret z) (hstop : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hch : ∀ P Q κ, x = Tree.node ⟨.inr .fork, (P, Q)⟩ κ →
      Tree.bind (κ (Sum.inr PUnit.unit)) k' = Tree.bind (κ (Sum.inr PUnit.unit)) k) :
    ∃ (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (p' : Part 𝔸 W Fml), x = Tree.node α κ ∧ σ'.pool.val t = some (Tree.bind (κ b) k, p') ∧
        Step M sem (σ.setThr t (Tree.bind x k') p) g t B N
          (σ'.setThr t (Tree.bind (κ b) k') p') :=
  Step.proof_cont h ht hx hstop hch

/-! ## The fit of the pool that has forked -/

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A table with no entry of `a` is the table without `a`. -/
theorem Tbl.thDel_of_none {T : Tbl 𝔸 W Fml} {a : 𝔸} (h : T.th.val a = none) : T.thDel a = T :=
  Tbl.proof_thDel_of_none h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **The pool after a `fork` fits where the pool before does.**  The part `ps` of the thread `t` is
split in `px`, for a new thread `a`, and `pp`; `t` gets the handle of `a`, the table the entry, and `a` the
run token.  The formula of the part of the child is not asked for.  The state of the model is
the same. -/
theorem FitsAt.fork {σ : Cfg 𝔸 S W Fml X} {g z ps px pp pp' : Part 𝔸 W Fml} {t a : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {Q : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, ps)) (hsplit : Join px pp ps) (hap : a ∉ σ.pool.dom)
    (hao : a ∉ σ.out.dom) (hth : σ.th.val a = none) (hpp' : Join pp (hdl W a Q) pp')
    (haz : a ∉ z.2.2.2.dom) (ca ct : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ z', FitsAt sem ((((σ.setThr a ca px).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t ct
      pp').setTok a Q) g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ :=
  FitsAt.proof_fork hF ht hsplit hap hao hth hpp' haz ca ct

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **The pool before a `fork` fits where the pool after does**, while the child runs: the part of the
child with the other side of the part of the parent is the part of the thread before.  The state of the model is the same, and the whole
before has no run token of the child. -/
theorem FitsAt.unfork {σ : Cfg 𝔸 S W Fml X} {g z' ps px pp pp' : Part 𝔸 W Fml} {t a : 𝔸}
    {c ca ct : Tree (thrSigF 𝔸 Fml S).R X} {Q : Fml}
    (hF : FitsAt sem ((((σ.setThr a ca px).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t ct
      pp').setTok a Q) g z')
    (ht : σ.pool.val t = some (c, ps)) (hsplit : Join px pp ps) (hat : a ≠ t)
    (hap : σ.pool.val a = none) (hth : σ.th.val a = none) (htk : σ.tok.val a = none)
    (hpp' : Join pp (hdl W a Q) pp') :
    ∃ z, FitsAt sem σ g z ∧ z.1 = z'.1 ∧ z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ ∧
      a ∉ z.2.2.2.dom :=
  FitsAt.proof_unfork hF ht hsplit hat hap hth htk hpp'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A part of a thread goes to the environment**: the pool fits, with the same whole. -/
theorem FitsAt.unframe {σ : Cfg 𝔸 S W Fml X} {g f p pf z : Part 𝔸 W Fml} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hF : FitsAt sem (σ.setThr t c' pf) g z)
    (ht : σ.pool.val t = some (c, p)) (hpf : Join p f pf) :
    ∃ gf, Join g f gf ∧ FitsAt sem σ gf z :=
  FitsAt.proof_unframe hF ht hpf

/-! ## The two pools -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Two pools with the same parts are the same. -/
theorem Cfg.ext' {σ τ : Cfg 𝔸 S W Fml X} (h1 : σ.toTbl = τ.toTbl) (h2 : σ.pool.val = τ.pool.val)
    (h3 : σ.tok.val = τ.tok.val) (h4 : σ.out = τ.out) (h5 : σ.rest = τ.rest) : σ = τ :=
  Cfg.proof_ext' h1 h2 h3 h4 h5

namespace FJ

variable {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem th_a (h : FJ a t Q σ τ) : τ.th.val a = some (Q, .running) :=
  proof_th_a h

theorem withTbl_up (h : FJ a t Q σ τ) {T : Tbl 𝔸 W Fml} (hT : T.th.val a = none) :
    FJ a t Q (σ.withTbl T) (τ.withTbl (T.thIns a (Q, .running))) :=
  proof_withTbl_up h hT

theorem withTbl_down (h : FJ a t Q σ τ) {T : Tbl 𝔸 W Fml}
    (hT : T.th.val a = some (Q, .running)) : FJ a t Q (σ.withTbl (T.thDel a)) (τ.withTbl T) :=
  proof_withTbl_down h hT

theorem setThr (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    FJ a t Q (σ.setThr s c p) (τ.setThr s c p) :=
  proof_setThr h hsa c p

theorem setThr_left (h : FJ a t Q σ τ) (hat : a ≠ t) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : FJ a t Q (σ.setThr t c p) τ :=
  proof_setThr_left h hat c p

theorem setThr_right (h : FJ a t Q σ τ) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    FJ a t Q σ (τ.setThr a c p) :=
  proof_setThr_right h c p

theorem dropThr (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a) :
    FJ a t Q (σ.dropThr s) (τ.dropThr s) :=
  proof_dropThr h hsa

theorem putOut (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a) (x : X) (p : Part 𝔸 W Fml) :
    FJ a t Q (σ.putOut s x p) (τ.putOut s x p) :=
  proof_putOut h hsa x p

theorem dropOut (h : FJ a t Q σ τ) (s : 𝔸) : FJ a t Q (σ.dropOut s) (τ.dropOut s) :=
  proof_dropOut h s

theorem setTok (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a) (Q' : Fml) :
    FJ a t Q (σ.setTok s Q') (τ.setTok s Q') :=
  proof_setTok h hsa Q'

theorem dropTok (h : FJ a t Q σ τ) {s : 𝔸} (hsa : s ≠ a) : FJ a t Q (σ.dropTok s) (τ.dropTok s) :=
  proof_dropTok h hsa

theorem setRest (h : FJ a t Q σ τ) (r : Part 𝔸 W Fml) : FJ a t Q (σ.setRest r) (τ.setRest r) :=
  proof_setRest h r

end FJ

section Carries

variable {a t : 𝔸} {Q : Fml}
  {L : Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) →
      Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) →
      Option (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml) → Prop}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The relation is kept by what the other threads do, from the pool without `a` to the pool
with it. -/
theorem fjl_carries_up :
    CarriesTh (FJL (S := S) (X := X) a t Q L) (fun s => s ≠ t ∧ s ≠ a) a (some (Q, .running)) :=
  proof_fjl_carries_up

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The relation is kept by what the other threads do, from the pool with `a` to the pool
without it. -/
theorem fjl_carries_down :
    CarriesTh (fun τ σ => FJL (S := S) (X := X) a t Q L σ τ) (fun s => s ≠ t ∧ s ≠ a) a none :=
  proof_fjl_carries_down

end Carries

section Mid

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {pp pp' : Part 𝔸 W Fml} {Z : Type u}
  {x : Tree (thrSigF 𝔸 Fml S).R Z} {px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}
  {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.toL (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) :
    FJL a t Q (ThrL cs ct ca pp' px ps) σ τ :=
  FJThr.proof_toL h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJThr.ofL (h : FJL a t Q (ThrL cs ct ca pp' px ps) σ τ) (hsplit : Join px pp ps)
    (hd : Join pp (hdl W a Q) pp') (hne : a ≠ t) : FJThr a t Q cs ct ca pp pp' px ps σ τ :=
  FJThr.proof_ofL h hsplit hd hne

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The second pool is the first after the `fork`. -/
theorem FJThr.eq (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) :
    τ = (((σ.setThr a ca px).withTbl
      (σ.toTbl.thIns a (Q, .running))).setThr t ct pp').setTok a Q :=
  FJThr.proof_eq h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The first pool fits where the second does. -/
theorem FJThr.fits_down (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) {g z' : Part 𝔸 W Fml}
    (hF : FitsAt sem τ g z') :
    ∃ z, FitsAt sem σ g z ∧ z.1 = z'.1 ∧ z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ ∧
      a ∉ z.2.2.2.dom :=
  FJThr.proof_fits_down h hF

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The second pool fits where the first does, if the whole has no run token of `a`. -/
theorem FJThr.fits_up (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) {g z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) (haz : a ∉ z.2.2.2.dom) :
    ∃ z', FitsAt sem τ g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ := by
  rw [h.eq]
  exact hF.fork h.thr_s h.split (FMap.not_mem_dom_iff.2 h.fj.no_a)
    (FMap.not_mem_dom_iff.2 h.fj.no_out) h.fj.na h.hd haz _ _

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread of the second pool other than the parent has no handle of `a`. -/
theorem FJThr.no_hdl (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) {g z' : Part 𝔸 W Fml}
    (hF : FitsAt sem τ g z') {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : τ.pool.val s = some (c, p)) (hst : s ≠ t) : p.2.1.val a = none :=
  FJThr.proof_no_hdl h hF hs hst

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The threads of the second pool are `a` and those of the first. -/
theorem FJ.mem_pool {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X} (h : FJ a t Q σ τ)
    (ht : t ∈ σ.pool.dom) (ht' : t ∈ τ.pool.dom) {b : 𝔸} (hb : b ≠ a) :
    b ∈ τ.pool.dom ↔ b ∈ σ.pool.dom :=
  FJ.proof_mem_pool h ht ht' hb

variable {g z' : Part 𝔸 W Fml} {B N : Finset 𝔸} {τ' σ' : Cfg 𝔸 S W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step of the child, in the pool that has forked, is a step of the thread of the body.**  The
body is not at a leaf or at `stop`. -/
theorem FJThr.step_child {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (Tree.bind x k) ct (Tree.bind x k') pp pp' px ps σ τ)
    (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem τ g a B N τ') (haB : a ∉ B) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' z : Part 𝔸 W Fml), x = Tree.node α κ ∧ FitsAt sem σ g z ∧ z.1 = z'.1 ∧
        Step M sem σ g t B N σ' ∧
        FJThr a t Q (Tree.bind (κ b) k) ct (Tree.bind (κ b) k') pp pp' px' ps' σ' τ' :=
  FJThr.proof_step_child h hx hnr hns hF hs haB

/-- **A step of the thread of the body is a step of the child, in the pool that has forked.**  The
body is not at a leaf or at `stop`, and the child is safe with its part. -/
theorem FJThr.step_body {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (Tree.bind x k) ct (Tree.bind x k') pp pp' px ps σ τ)
    (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Qa : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Spa : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Da : Finset 𝔸} (hsa : M.SafeDRev sem Qa Spa Da (Tree.bind x k') px)
    (hd : Disjoint B Da) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g a B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) ct (Tree.bind (κ b) k') pp pp' px' ps' σ' τ' ∧
        M.SafeDRev sem Qa Spa (Da ∪ N) (Tree.bind (κ b) k') px' :=
  FJThr.proof_step_body h hx hnr hns hF hs haB hsa hd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The same, in the middle of the body of `fork c (a. join a; r)`. -/
theorem FJMid.step_child (h : FJMid a t Q κs r pp pp' x px ps σ τ) (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem τ g a B N τ') (haB : a ∉ B) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' z : Part 𝔸 W Fml), x = Tree.node α κ ∧ FitsAt sem σ g z ∧ z.1 = z'.1 ∧
        Step M sem σ g t B N σ' ∧ FJMid a t Q κs r pp pp' (κ b) px' ps' σ' τ' :=
  FJThr.step_child h hx hnr hns hF hs haB

/-- The same, in the middle of the body of `fork c (a. join a; r)`. -/
theorem FJMid.step_body (h : FJMid a t Q κs r pp pp' x px ps σ τ) (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Qa : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Spa : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Da : Finset 𝔸} (hsa : M.SafeDRev sem Qa Spa Da (Tree.bind x fun _ => stopN κs) px)
    (hd : Disjoint B Da) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g a B N τ' ∧
        FJMid a t Q κs r pp pp' (κ b) px' ps' σ' τ' ∧
        M.SafeDRev sem Qa Spa (Da ∪ N) (Tree.bind (κ b) fun _ => stopN κs) px' :=
  FJThr.step_body h hx hnr hns hF hs haB hsa hd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step of another thread, in the pool that has forked, is its step in the other pool.** -/
theorem FJThr.step_other_down (h : FJThr a t Q cs ct ca pp pp' px ps σ τ)
    (hF : FitsAt sem τ g z') {s : 𝔸} (hs : Step M sem τ g s B N τ') (hst : s ≠ t) (hsa : s ≠ a)
    (haB : a ∉ B) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧
      Step M sem σ g s B N σ' ∧ FJThr a t Q cs ct ca pp pp' px ps σ' τ' :=
  FJThr.proof_step_other_down h hF hs hst hsa haB

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step of another thread is its step in the pool that has forked.** -/
theorem FJThr.step_other_up (h : FJThr a t Q cs ct ca pp pp' px ps σ τ)
    (hF : FitsAt sem τ g z') {s : 𝔸} (hs : Step M sem σ g s B N σ') (hst : s ≠ t)
    (haB : a ∉ B) :
    ∃ τ' : Cfg 𝔸 S W Fml X, Step M sem τ g s B N τ' ∧
      FJThr a t Q cs ct ca pp pp' px ps σ' τ' :=
  FJThr.proof_step_other_up h hF hs hst haB

end Mid

end Pool

end SSA
