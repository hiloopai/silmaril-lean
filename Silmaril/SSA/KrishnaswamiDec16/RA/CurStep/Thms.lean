module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Inv.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Can.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.CurStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/CurStep.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Currency along the steps of a pool (notes/concurrent/ra/plan.md R5b)

`CurAll R t₀ 𝒱 σ m`: the views `𝒱` are current for the parts of the pool `σ` in the memory `m`.  Each
step of a thread of the pool (`Pool.Step`) keeps this, with the views that the step of the RA
scheduler gives (`RA/Sched.lean`).  The hypotheses are the products of the parts of the step, as
`RA/Can.lean` gives them.

* `CurAll.base`: an action of the model, at the view of the thread.  The other parts are parts of
  the frame, and the action leaves the frame.
* `CurAll.fork`: the child has the view of the parent.
* `CurAll.join`: the thread joins the view of the child.
* `CurAll.detach`.
* `CurAll.setLock`, for `newlock` and `release`: the lock gets the view of the thread.
* `CurAll.acquire`, `CurAll.destroy`: the thread joins the view of the lock.
* `CurAll.leave`: a thread that has ended leaves the pool; the views do not change.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace FMap

variable {𝔸 : Type*} [DecidableEq 𝔸] {β : Type*}

/-- A cell of a map with one more cell is that cell, or a cell of the map. -/
theorem insert_cases {m : FMap 𝔸 β} {a x : 𝔸} {b y : β} (h : (m.insert a b).val x = some y) :
    (x = a ∧ y = b) ∨ (x ≠ a ∧ m.val x = some y) :=
  proof_insert_cases h

/-- A cell of a map with one cell less is a cell of the map, at another name. -/
theorem erase_cases {m : FMap 𝔸 β} {a x : 𝔸} {y : β} (h : (m.erase a).val x = some y) :
    x ≠ a ∧ m.val x = some y :=
  proof_erase_cases h

end FMap

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
/-- A view of a thread that grows: no view of the state goes back. -/
theorem Views.le_view_setView (𝒱 : Views 𝔸) (i : Thr 𝔸) {V : RA.View 𝔸} (h : 𝒱.view i ≤ V)
    (j : Thr 𝔸) : 𝒱.view j ≤ (𝒱.setView i V).view j :=
  Views.proof_le_view_setView 𝒱 i h j

open Pool

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X] {R : Over M Mem} {t₀ : 𝔸}
  {𝒱 : Views 𝔸} {σ : Cfg 𝔸 S W Fml X} {m : Mem}

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- The threads of a pool with one more thread. -/
theorem curAt_insert {pool : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)} {t : 𝔸}
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml} {𝒱' : Views 𝔸} {m' : Mem}
    (ht : R.CurAt (𝒱'.view (untid t₀ t)) p'.1 m')
    (hold : ∀ t' c p, t' ≠ t → pool.val t' = some (c, p) →
      R.CurAt (𝒱'.view (untid t₀ t')) p.1 m') :
    ∀ t' c p, (pool.insert t (c', p')).val t' = some (c, p) →
      R.CurAt (𝒱'.view (untid t₀ t')) p.1 m' :=
  proof_curAt_insert ht hold

namespace CurAll

variable {g : Part 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}

omit [Nominal 𝔸 X] in
/-- **An action of the model.**  The view of the thread is current for its part, the action does
not fault from that part, and it takes a step at the view from the memory.  Then the view that
the action returns is current for the new part of the thread, and the other views are current as
before: their parts are parts of the frame. -/
theorem base (hC : CurAll R t₀ 𝒱 σ m) {e : Part 𝔸 W Fml} {k : S.Kind} {v : S.Arg k}
    {B : Finset 𝔸} {b : S.Ret k} {V' : RA.View 𝔸} {m' : Mem} {h' : W}
    (hp : σ.pool.val t = some (c, p))
    (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) (hpe : Join p.1 e.1 (R.erase m))
    (hne : M.step ⟨k, v⟩ p.1 ≠ none)
    (hact : R.MR.ActStep (⟨k, (v, 𝒱.view (untid t₀ t))⟩ : (S.withView 𝔸).Act) m B (b, V') m')
    (hj' : Join h' e.1 (R.erase m')) :
    CurAll R t₀ (𝒱.setView (untid t₀ t) V') (σ.setThr t c' (h', p.2)) m' :=
  proof_base hC hp he hpe hne hact hj'

omit [Nominal 𝔸 X] in
/-- **`fork`.**  The part of the thread is the part of the child and a part of the parent; the
child has the view of the parent. -/
theorem fork (hC : CurAll R t₀ 𝒱 σ m) {a : 𝔸} {ca : Tree (thrSigF 𝔸 Fml S).R X}
    {pc pp : Part 𝔸 W Fml} {Qf : Fml} (hp : σ.pool.val t = some (c, p)) (hsplit : Join pc pp p)
    (hpp' : Join pp (hdl W a Qf) p') (hta : t ≠ a) :
    CurAll R t₀ (𝒱.setView (untid t₀ a) (𝒱.view (untid t₀ t)))
      ((((σ.setThr a ca pc).withTbl (σ.toTbl.thIns a (Qf, .running))).setThr t c' p').setTok
        a Qf) m :=
  proof_fork hC hp hsplit hpp' hta

omit [Nominal 𝔸 X] in
/-- **`join a`.**  The new part is a part of the old one and what the child left; the thread
joins the view of the child, which goes. -/
theorem join (hC : CurAll R t₀ 𝒱 σ m) {a : 𝔸} {p₀ pq : Part 𝔸 W Fml} {Qa : Fml}
    (hp : σ.pool.val t = some (c, p)) (hj : Join p₀ (hdl W a Qa) p)
    (hth : σ.th.val a = some (Qa, .stopped pq)) (hp' : Join p₀ pq p') (hap : a ∉ σ.pool.dom)
    (ha₀ : a ≠ t₀) (hsub : Sub p'.1 (R.erase m)) :
    CurAll R t₀
      ((𝒱.setView (untid t₀ t) (𝒱.view (untid t₀ t) ⊔ 𝒱.view (Sum.inl a))).dropThr a)
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t c' p') m :=
  proof_join hC hp hj hth hp' hap ha₀ hsub

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- **`detach a`.**  The new part is a part of the old one, and the views do not change. -/
theorem detach (hC : CurAll R t₀ 𝒱 σ m) {a : 𝔸} (hp : σ.pool.val t = some (c, p))
    (hs : Sub p'.1 p.1) :
    CurAll R t₀ 𝒱 ((σ.withTbl (σ.toTbl.thDel a)).setThr t c' p') m :=
  proof_detach hC hp hs

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- **`newlock` and `release`.**  The part that the lock keeps and the new part of the thread are
parts of the old part; the lock gets the view of the thread. -/
theorem setLock (hC : CurAll R t₀ 𝒱 σ m) {ℓ : 𝔸} {r : Part 𝔸 W Fml} {Rf : Fml}
    (hp : σ.pool.val t = some (c, p)) (hr : Sub r.1 p.1) (hs : Sub p'.1 p.1) :
    CurAll R t₀ (𝒱.setLock ℓ (𝒱.view (untid t₀ t)))
      ((σ.withTbl (σ.toTbl.lkIns ℓ (Rf, .free r))).setThr t c' p') m :=
  proof_setLock hC hp hr hs

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- The part of a thread that takes what a free lock keeps: a part of its old part, and the part
of the lock.  The join of the two views is current for it. -/
theorem take (hC : CurAll R t₀ 𝒱 σ m) {ℓ : 𝔸} {r : Part 𝔸 W Fml} {Rf : Fml} {h₀ : W}
    (hp : σ.pool.val t = some (c, p)) (hl : σ.lk.val ℓ = some (Rf, .free r)) (hs : Sub h₀ p.1)
    (hj : Join h₀ r.1 p'.1) (hsub : Sub p'.1 (R.erase m)) :
    R.CurAt (𝒱.view (untid t₀ t) ⊔ 𝒱.lock ℓ) p'.1 m :=
  proof_take hC hp hl hs hj hsub

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- **`acquire ℓ`.**  The new part is a part of the old one and what the lock kept; the thread
joins the view of the lock, which is held. -/
theorem acquire (hC : CurAll R t₀ 𝒱 σ m) {ℓ : 𝔸} {r : Part 𝔸 W Fml} {Rf : Fml} {h₀ : W}
    (hp : σ.pool.val t = some (c, p)) (hl : σ.lk.val ℓ = some (Rf, .free r)) (hs : Sub h₀ p.1)
    (hj : Join h₀ r.1 p'.1) (hsub : Sub p'.1 (R.erase m)) :
    CurAll R t₀ ((𝒱.setView (untid t₀ t) (𝒱.view (untid t₀ t) ⊔ 𝒱.lock ℓ)).dropLock ℓ)
      ((σ.withTbl (σ.toTbl.lkIns ℓ (Rf, .held))).setThr t c' p') m :=
  proof_acquire hC hp hl hs hj hsub

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- **`destroy ℓ`.**  The new part is a part of the old one and what the lock kept; the thread
joins the view of the lock, which goes. -/
theorem destroy (hC : CurAll R t₀ 𝒱 σ m) {ℓ : 𝔸} {r : Part 𝔸 W Fml} {Rf : Fml} {h₀ : W}
    (hp : σ.pool.val t = some (c, p)) (hl : σ.lk.val ℓ = some (Rf, .free r)) (hs : Sub h₀ p.1)
    (hj : Join h₀ r.1 p'.1) (hsub : Sub p'.1 (R.erase m)) :
    CurAll R t₀ ((𝒱.setView (untid t₀ t) (𝒱.view (untid t₀ t) ⊔ 𝒱.lock ℓ)).dropLock ℓ)
      ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t c' p') m :=
  proof_destroy hC hp hl hs hj hsub

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- **A thread leaves the pool.**  The pool has one thread less, the locks are the same, and a
thread that the table has stopped was stopped before, or it is a thread of the pool before, with
the part that it leaves.  The views do not change. -/
theorem leave (hC : CurAll R t₀ 𝒱 σ m) {σ' : Cfg 𝔸 S W Fml X}
    (hpool : σ'.pool = σ.pool.erase t) (hlk : σ'.lk = σ.lk)
    (hth : ∀ a Q p, σ'.th.val a = some (Q, .stopped p) →
      σ.th.val a = some (Q, .stopped p) ∨ ∃ c, σ.pool.val a = some (c, p)) :
    CurAll R t₀ 𝒱 σ' m :=
  proof_leave hC hpool hlk hth

end CurAll

end RAV

end SSA
