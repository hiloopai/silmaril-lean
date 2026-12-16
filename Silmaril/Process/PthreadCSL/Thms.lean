module

public import Silmaril.Process.PthreadCSL.Defs
import Silmaril.Proofs.Process.PthreadCSL.Thms

/-! # Disjoint ownership, primitive safety and linear join -/

public section

namespace Silmaril.Process.PthreadCSL

open Mt.Csl Mt.Pthread

variable {A V : Type} {L : HProp A V} {h g : Heap A V} {k t u : Nat} {kind : Kind}

/-- Retain any disjoint private heap across a primitive. A primitive can
change only its original domain, so it cannot steal the frame. -/
theorem prim_frame {M : Type} {S : Store M A V} {p : PrimSpec M}
    {K : Nat → Heap A V → Prop} {args : List Nat} {f : Heap A V}
    (ok : PrimOk (S := S) L p K t args h) (sep : Heap.Disjoint h f) :
    PrimOk (S := S) L p
      (fun r w => ∃ h', K r h' ∧ Heap.Disjoint h' f ∧ w = Heap.union h' f)
      t args (Heap.union h f) :=
  Proofs.prim_frame ok sep

/-- Disjoint parts cannot both claim the mutex, even with empty payloads. -/
theorem unique_ticket : ¬ Heap.Disjoint (held kind t h) (held kind u g) :=
  Proofs.unique_ticket

/-- Blocking lock and trylock, for NORMAL and ERRORCHECK. -/
theorem acquire_ok (nr : kind ≠ .recursive) (poll : Bool) :
    PrimOk (S := store k) (Invariant kind L) (lift (acquireSpec poll))
      (obtained kind poll L t) t [k] Heap.empty :=
  Proofs.acquire_ok nr poll

/-- The ticket rules out undefined NORMAL unlock and ERRORCHECK permission failure. -/
theorem release_ok (restored : L h) :
    PrimOk (S := store k) (Invariant kind L) (lift mutexUnlock)
      (fun r w => r = 0 ∧ w = Heap.empty) t [k] (held kind t h) :=
  Proofs.release_ok restored

/-- Successful join collects the value, removes the entry, and preserves
all other thread entries. A second join before reuse is invalid. -/
theorem join_collect {m n : PSt} (step : Mt.Pthread.join.step t [u] m 0 n) :
    ∃ v, m.thr u = some ⟨.exited v, false⟩ ∧ joined.step t [] n v n ∧
      n.thr u = none ∧ Mt.Pthread.join.fault t [u] n ∧ ∀ a ≠ u, n.thr a = m.thr a :=
  Proofs.join_collect step

end Silmaril.Process.PthreadCSL
