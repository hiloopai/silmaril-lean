module

public import Silmaril.Process.PthreadCSL.Thread
import Silmaril.Proofs.Process.PthreadCSL.Join

/-! # Exit, blocking join and result retrieval in thread-modular CSL -/

public section

namespace Silmaril.Process.PthreadCSL

open Mt.Csl Mt.Pthread

variable {A V : Type} {Q : Nat → HProp A V} {t u old v : Nat} {h : Heap A V}

theorem exit_ok (ready : Q v h) :
    PrimOk (S := threadStore t u) (JoinInvariant Q) (lift Mt.Pthread.exit)
      (fun r w => r = 0 ∧ w = Heap.empty) u [v] (working h) :=
  Proofs.exit_ok ready

theorem join_ok (other : u ≠ t) :
    PrimOk (S := threadStore t u) (JoinInvariant Q) (lift Mt.Pthread.join)
      (fun r w => r = 0 ∧ ∃ v h, Q v h ∧ w = collected v h) t [u] (waiting old) :=
  Proofs.join_ok other

theorem joined_ok :
    PrimOk (S := threadStore t u) (JoinInvariant Q) (lift joined)
      (fun r w => r = v ∧ w = collected v h) t [] (collected v h) :=
  Proofs.joined_ok

/-- A real create transition admits the three disjoint initial parts.
The worker can start with an arbitrary payload heap. -/
theorem created {m n : PSt} (create : createRel u m n) (payload : Heap A V) :
    ∃ i, JoinInvariant Q i ∧ Heap.Disjoint (working payload) (waiting (n.jret t)) ∧
      Heap.Disjoint (Heap.union (working payload) (waiting (n.jret t))) i ∧
      (threadStore t u).Agrees (Heap.union (Heap.union (working payload) (waiting (n.jret t))) i)
        (n, payload) :=
  Proofs.created create payload

/-- A concrete create/exit/join schedule for any fresh ID and return value. -/
theorem join_run (m : PSt) (fresh : m.thr u = none) (other : u ≠ t) (v : Nat) :
    ∃ n p z, createRel u m n ∧ Mt.Pthread.exit.step u [v] n 0 p ∧
      Mt.Pthread.join.step t [u] p 0 z ∧ joined.step t [] z v z ∧ z.thr u = none :=
  Proofs.join_run m fresh other v

end Silmaril.Process.PthreadCSL
