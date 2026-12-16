module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolTrich

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTrich.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {D : Finset 𝔸} {o : Option Fml}

/-! ## A thread with no fault takes the step of its node -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- An action of the model: each outcome from the whole, with new names apart from the names
known, is a step of the thread. -/
theorem step_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {B : Finset 𝔸} {b : S.Ret k} {w' : W} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o)
    (hact : M.ActStep ⟨k, v⟩ z.1 B b w') (hd : Disjoint B D) :
    ∃ h' : W, Step M sem σ g t B (supp z.1 ∪ supp (b, w')) (σ.setThr t (κ b) (h', p.2)) ∧
      FitsAt sem (σ.setThr t (κ b) (h', p.2)) g (w', z.2) :=
  proof_step_base hF ht hs hact hd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `fork[P, Q]`, with an id that is new for the pool, the outbox, the table and the run tokens. -/
theorem step_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {a : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p o)
    (hap : a ∉ σ.pool.dom) (hao : a ∉ σ.out.dom) (hath : σ.th.val a = none)
    (haz : a ∉ z.2.2.2.dom) :
    ∃ pc pp' : Part 𝔸 W Fml, Step M sem σ g t {a} {a}
      ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl (σ.toTbl.thIns a (Qf, .running))).setThr t
        (κ (Sum.inl a)) pp').setTok a Qf) :=
  proof_step_fork hF ht hs hap hao hath haz

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `stop`: the thread has its run token, and the table has it running with the formula of the
token, or has no entry for it. -/
theorem step_stop {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p (σ.tok.val t)) :
    ∃ σ', Step M sem σ g t ∅ ∅ σ' :=
  proof_step_stop hF ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- At `join a` the table has `a`, with the formula of the handle. -/
theorem entry_of_join {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .join, a⟩ κ) p o) :
    ∃ (Qa : Fml) (e : ThrE (Part 𝔸 W Fml)), σ.th.val a = some (Qa, e) :=
  proof_entry_of_join hF ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `join a`, of a thread that the table has stopped. -/
theorem step_join {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p pq : Part 𝔸 W Fml} {Qa : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .join, a⟩ κ) p o)
    (hth : σ.th.val a = some (Qa, .stopped pq)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp pq)
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_step_join hF ht hs hth

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `detach a`: the table has `a`, and the thread takes its step. -/
theorem step_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .detach, a⟩ κ) p o) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t (κ PUnit.unit) p') :=
  proof_step_detach hF ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `newlock[R]`, with a name that is not a lock of the table. -/
theorem step_newlock {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {ℓ : 𝔸} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, R⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .newlock, R⟩ κ) p o)
    (hl : σ.lk.val ℓ = none) :
    ∃ r p' : Part 𝔸 W Fml, Step M sem σ g t {ℓ} {ℓ}
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p') :=
  proof_step_newlock hF ht hs hl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- At a node whose part has a cell of `ℓ`, the table has the lock `ℓ`, with the formula of the
cell; and it has it held if the cell is held. -/
theorem lock_of_cell {c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ : Part 𝔸 W Fml} {ℓ : 𝔸}
    {cl : LCell Fml} (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (hj : Join p₀ (cell W ℓ cl) p) :
    ∃ e : LockE (Part 𝔸 W Fml), σ.lk.val ℓ = some (cl.fml, e) ∧
      (cl.held = true → e.isHeld = true) :=
  proof_lock_of_cell hF ht hj

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `acquire ℓ`, of a lock that the table has free. -/
theorem step_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p r : Part 𝔸 W Fml} {R : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p o)
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p' : Part 𝔸 W Fml, Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t (κ PUnit.unit) p') :=
  proof_step_acquire hF ht hs hl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `release ℓ`: the table has the lock held, and the thread takes its step. -/
theorem step_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .release, ℓ⟩ κ) p o) :
    ∃ (R : Fml) (r p' : Part 𝔸 W Fml), Step M sem σ g t ∅ ∅
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ PUnit.unit) p') :=
  proof_step_release hF ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `destroy ℓ`: the table has the lock free, and the thread takes its step. -/
theorem step_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hs : ¬ ThrFault M sem D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p o) :
    ∃ (r p' : Part 𝔸 W Fml), Step M sem σ g t ∅ (supp r)
      ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t (κ PUnit.unit) p') :=
  proof_step_destroy hF ht hs

/-! ## One unfolding of safety -/

/-- **A thread with no fault has one unfolding of safety**, of its part, with nothing asked after
the step: the clauses of `SafeDFRev` for the relation that always holds.  The pool fits, for the
formula of a lock at `release`, which the table has precise.  At `ret` and at `stop` the part is as
`Q` and `Sp` ask. -/
theorem safeDF_of_not_thrFault {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (hs : ¬ ThrFault M sem D c p o) (hsup : Supports (↑D : Set 𝔸) c)
    (hret : ∀ x, c = Tree.ret x → (x, p) ∈ Q D)
    (hstop : ∀ κ, c = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ → p ∈ Sp D) :
    M.SafeDFRev sem (fun _ _ _ _ _ => True) Q Sp D c p :=
  proof_safeDF_of_not_thrFault hF ht hs hsup hret hstop

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **(T), the trichotomy.**  In a pool that fits, a thread is at `⊥`, or faults, or waits, or has
a step whose new names avoid the names known and those of the whole. -/
theorem trichotomy (hF : FitsAt sem σ g z) {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (D : Finset 𝔸) :
    c = ⊥ ∨ ThrFault M sem D c p (σ.tok.val t) ∨ Waits M D σ z c ∨
      ∃ B N σ', Step M sem σ g t B N σ' ∧ Disjoint B (D ∪ supp z.1) :=
  proof_trichotomy hF ht D

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A thread that waits has no step** whose new names avoid the names known. -/
theorem Waits.not_step {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {B N : Finset 𝔸}
    {σ' : Cfg 𝔸 S W Fml X} (hw : Waits M D σ z c) (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (hst : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    False :=
  Waits.proof_not_step hw hF ht hst hd

/-! ## A dead state -/

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A dead state with no fault is one where every thread waits.**  The fault is that of a thread,
said of its part: a thread at an action with an outcome that does not keep the frame faults,
and so does not make a state dead. -/
theorem waits_of_dead {q : E.Q} (hd : (sys M sem E).Dead (D, σ, q))
    (hF : FitsAt sem σ (E.part q) z) (hn : ¬ LFault M sem D σ)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    Waits M D σ z c :=
  proof_waits_of_dead hd hF hn ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The thread that steps is a thread of the pool. -/
theorem step_thread {B N : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} (hst : Step M sem σ g t B N σ') :
    ∃ c p, σ.pool.val t = some (c, p) :=
  proof_step_thread hst

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A pool whose threads all wait has no step** beside any environment. -/
theorem not_step_of_waits {q : E.Q} (hF : FitsAt sem σ (E.part q) z)
    (hw : ∀ t c p, σ.pool.val t = some (c, p) → Waits M D σ z c)
    (s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : ¬ (sys M sem E).step (D, σ, q) s' :=
  proof_not_step_of_waits hF hw s'

end Pool

end SSA
