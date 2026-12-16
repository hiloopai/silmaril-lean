module

public import Silmaril.SSA.SQLiteCSL.Defs

import Silmaril.Proofs.SSA.SQLiteCSL.Status

public section

namespace Silmaril.SSA.SQLiteCSL

open Silmaril.Logic.Separation
open Silmaril.Logic.Separation.FirstOrder
open Silmaril.SSA.SeparationInstitution

variable {S : Type} {h f w : Fields} {a d : Nat} {x : Word}
  {I : S → Set heap.carrier}

theorem visible (j : Join h f w) (ha : h a ≠ none) : w a = h a ∧ f a = none :=
  Proofs.SSA.SQLiteCSL.visible j ha

theorem put_join (j : Join h f w) (hd : h d ≠ none) (v : Word) :
    Join (put h d v) f (put w d v) :=
  Proofs.SSA.SQLiteCSL.put_join j hd v

theorem assign_object (ha : h a = some x) (hd : h d ≠ none) :
    (assign d a).Triple I (object h) (fun _ => object (put h d x)) :=
  Proofs.SSA.SQLiteCSL.assign_object ha hd

theorem state_split (b : Status) (n p : Word) :
    object (b.state n p) = heap.sep (field b.now n) (field b.peak p) :=
  Proofs.SSA.SQLiteCSL.state_split b n p

theorem exclusive (b : Status) (J : Word → Word → Prop) :
    heap.sep (b.protected J) (b.protected J) = ∅ :=
  Proofs.SSA.SQLiteCSL.exclusive b J

theorem status_body (b : Status) (r : Request) (n p : Word) (out : Fields)
    (hw : r.writable out) :
    (b.body r).Triple I (heap.sep (object (b.state n p)) (object out))
      (fun _ => heap.sep (object (b.state n (if r.reset then n else p)))
        (object (r.result out n p))) :=
  Proofs.SSA.SQLiteCSL.status_body b r n p out hw

theorem protected_body (b : Status) (J : Word → Word → Prop) (r : Request) (out : Fields)
    (hw : r.writable out) (reset : r.reset = true → ∀ n p, J n p → J n n) :
    (b.body r).Triple I (heap.sep (b.protected J) (object out))
      (fun _ => heap.sep (b.protected J) (r.reported out J)) :=
  Proofs.SSA.SQLiteCSL.protected_body b J r out hw reset

/-- An alternative statement at individual field granularity. -/
theorem status_fields (b : Status) (r : Request) (n p : Word) (out : Fields)
    (hw : r.writable out) :
    (b.body r).Triple I (heap.sep (heap.sep (field b.now n) (field b.peak p)) (object out))
      (fun _ => heap.sep (heap.sep (field b.now n) (field b.peak (if r.reset then n else p)))
        (object (r.result out n p))) := by
  rw [← state_split, ← state_split]
  exact status_body b r n p out hw

theorem Request.highwater_result (r : Request) (out : Fields) (n p : Word) :
    r.result out n p r.highwater = some p := by
  simp [Request.result, put]

theorem Request.current_result (r : Request) (out : Fields) (n p : Word) :
    r.result out n p r.current = some (if r.current = r.highwater then p else n) := by
  by_cases e : r.current = r.highwater <;> simp [Request.result, put, e]

theorem status64 (b : Status) (J : Word → Word → Prop) (r : Request) (out : Fields)
    (hw : r.writable out) (reset : r.reset = true → ∀ n p, J n p → J n n) :
    (Mutex.critical heap (b.body r)).Triple (Mutex.bank heap (b.protected J))
      (object out) (fun _ => r.reported out J) :=
  Mutex.critical_triple (exclusive b J) (protected_body b J r out hw reset)

theorem Institution.status64 (b : Status) (J : Word → Word → Prop) (r : Request) (out : Fields)
    (hw : r.writable out) (reset : r.reset = true → ∀ n p, J n p → J n n) :
    (Institution.contract b J r out).Satisfies (Institution.model b) := by
  have eq : _ = Mutex.bank heap (b.protected J) :=
    MutexLogic.bank_denote (Institution.model b) (.atom (b.protected J))
  have h := SQLiteCSL.status64 b J r out hw reset
  rw [← eq] at h
  exact h

/-- Two concurrent clients may both reset. Each receives a coherent pair,
provided it uses distinct output locations. -/
theorem concurrent_status64 (b : Status) (r t : Request) (u v : Fields)
    (hr : r.writable u) (ht : t.writable v) :
    ((Mutex.critical heap (b.body r)).forkJoin (Mutex.critical heap (b.body t))).Triple
      (Mutex.bank heap (b.protected (fun n p => n.toInt ≤ p.toInt)))
      (heap.sep (object u) (object v))
      (fun _ => heap.sep (r.reported u (fun n p => n.toInt ≤ p.toInt))
        (t.reported v (fun n p => n.toInt ≤ p.toInt))) :=
  (status64 b (fun n p => n.toInt ≤ p.toInt) r u hr (fun _ _ _ _ => le_rfl)).forkJoin
    (status64 b (fun n p => n.toInt ≤ p.toInt) t v ht (fun _ _ _ _ => le_rfl))

theorem aliased_run (n p : Word) :
    let b : Status := ⟨0, 1, by decide⟩
    let r : Request := ⟨2, 2, false⟩
    let w := put (b.state n p) 2 0
    let m := b.body (S := Bool) r
    w ∈ heap.sep (object (b.state n p)) (field 2 0) ∧
      ∃ z, m.Reaches (m.start, true, w) z ∧ m.exits z.1 () ∧ z.2.2 2 = some p :=
  Proofs.SSA.SQLiteCSL.aliased_run n p

end Silmaril.SSA.SQLiteCSL
