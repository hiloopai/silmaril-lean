module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Cell
import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Comparison

/-! Erasure at every matched request of Neel Krishnaswami's non-atomic machine.
The ledger masks retired bytes on the continuous backing history. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs

open Silmaril.X86.MemoryModel.Tso
open LifetimeOwnership RaceUB
open SchedulerRA (value agrees)
open _root_.SSA.RAV (erase)

variable {l : Ledger} {m : Mem} {s z : Data} {e : Event}

private theorem byte_write (a x : Nat) (b : Byte) :
    writeMem m a [b] x = if x = a then some b else m x := by
  change (entryByte a [b] x).or (m x) = _
  by_cases eq : x = a
  · subst x
    change (if a ≤ a then [b][a - a]? else none).or (m a) = _
    simp
  · have miss := (RA.entry_none a [b] x).mpr (by unfold RA.InSpan; simp; omega)
    simp [miss, eq]

private theorem put {b : Byte} {a : Nat} (eq : agrees (l.heap m).bytes (erase s.mem))
    (live : a ∉ l.retired) (update : erase z.mem = (erase s.mem).set a (value b)) :
    agrees (l.heap (writeMem m a [b])).bytes (erase z.mem) := by
  rw [update]
  intro x
  change (if x = a then some (value b) else (erase s.mem).val x) =
    (if x ∈ l.retired then none else writeMem m a [b] x).map value
  rw [byte_write]
  by_cases h : x = a
  · subst x; simp [live]
  · rw [ite_eq_right h, ite_eq_right h]; exact eq x

private theorem reply_step (eq : agrees (l.heap m).bytes (erase s.mem)) (ok : l.admits e)
    (ans : Reply s e z) :
    ∃ n, Protocol.step m e.action n ∧ agrees ((l.next e).heap n).bytes (erase z.mem) := by
  cases e with
  | sync t op =>
    refine ⟨m, rfl, ?_⟩
    cases op with
    | spawn => rw [ans.2.2]; exact eq
    | join | finish => rw [ans]; exact eq
    | _ => exact ans.elim
  | alloc t c b =>
    obtain ⟨_, _, ⟨_, phase, hit, sub, _⟩, _⟩ := ans
    obtain ⟨_, _, _, _, _, _, _, out⟩ := SSA.RAV.alloc_mem phase hit sub
    exact ⟨_, SCStep.store .., put eq ok.1 (by rw [out, SSA.RAV.erase_wr])⟩
  | write t c b =>
    obtain ⟨_, ⟨_, phase, hit, sub, _⟩, _⟩ := ans
    obtain ⟨_, entry, _⟩ := SSA.RAV.write_ne_none (phase.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, _, _, _, _, out⟩ := SSA.RAV.write_mem entry phase hit sub
    exact ⟨_, SCStep.store .., put eq ok.1 (by rw [out, SSA.RAV.erase_wr])⟩
  | read t c b =>
    obtain ⟨_, ⟨_, phase, hit, sub, _⟩, _⟩ := ans
    obtain ⟨_, entry, _⟩ := SSA.RAV.read_ne_none (phase.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, reply, _, out⟩ := SSA.RAV.read_mem entry phase hit sub
    have atByte := eq c.addr
    rw [SSA.RAV.erase_val_some entry, ← reply] at atByte
    change some (value b) = (if c.addr ∈ l.retired then none else m c.addr).map value at atByte
    rw [ite_eq_right ok.1] at atByte
    cases seen : m c.addr with
    | none => rw [seen] at atByte; cases atByte
    | some d =>
      rw [seen] at atByte
      have same : b = d := BitVec.eq_of_toNat_eq (SSA.Val.num.inj (Option.some.inj atByte))
      subst d
      refine ⟨m, SCStep.load m t c.addr [b] ?_, out ▸ eq⟩
      change (match m c.addr, (some [] : Option (List Byte)) with
        | some byte, some bs => some (byte :: bs)
        | _, _ => none) = some [b]
      rw [seen]
  | free t c =>
    obtain ⟨_, ⟨_, phase, hit, sub, _⟩, _⟩ := ans
    obtain ⟨_, entry, _⟩ := SSA.RAV.free_ne_none (phase.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, out⟩ := SSA.RAV.free_mem entry phase hit sub
    refine ⟨_, SCStep.store .., ?_⟩
    rw [out, SSA.RAV.erase_remove]
    intro x
    change (if x = c.addr then none else (erase s.mem).val x) =
      (if x ∈ insert c.addr l.retired then none else writeMem m c.addr [0] x).map value
    rw [byte_write]
    by_cases h : x = c.addr
    · subst x; simp
    · simp only [Finset.mem_insert, h, false_or, ↓reduceIte]; exact eq x

variable {X : Type} [SSA.Nom.Nominal Nat X] {q r : Cut X} {σ τ : Pool X} {es : List Event}
  {h k : Alloc.Heap}

theorem couple (eq : agrees (q.ledger.heap m).bytes (erase s.mem))
    (offers : Execution (Offer 0) q es r) (run : Runs σ s es τ z) :
    ∃ n, Coupled q (q.ledger.heap m) σ s es r (r.ledger.heap n) τ z := by
  obtain ⟨req, rep⟩ := run
  induction offers generalizing m σ s with
  | nil => cases req; cases rep; exact ⟨m, .nil eq⟩
  | cons o _ ih =>
    cases req with
    | cons cmd more =>
      cases rep with
      | cons ans rest =>
        obtain ⟨n, sc, ok⟩ := reply_step eq o.admits ans
        rw [← o.next] at ok
        obtain ⟨u, tail⟩ := ih ok more rest
        exact ⟨u, .cons eq o ((calls_iff o.admits).2 ⟨n, sc, by rw [o.next]⟩) cmd ans tail⟩

theorem forget (go : Coupled q h σ s es r k τ z) :
    Execution (Offer 0) q es r ∧ Execution Calls h es k ∧ Runs σ s es τ z ∧
      agrees k.bytes (erase z.mem) := by
  induction go with
  | nil eq => exact ⟨.nil _, .nil _, ⟨.nil _, .nil _⟩, eq⟩
  | cons _ o call cmd ans _ ih =>
    obtain ⟨offers, calls, ⟨req, rep⟩, eq⟩ := ih
    exact ⟨.cons o offers, .cons call calls, ⟨.cons cmd req, .cons ans rep⟩, eq⟩

/-- The intermediate allocator and RAV configurations witness both halves of the same path. -/
theorem split_path {xs ys : List Event} (go : Coupled q h σ s (xs ++ ys) r k τ z) :
    ∃ u l ρ d, Coupled q h σ s xs u l ρ d ∧ Coupled u l ρ d ys r k τ z := by
  induction xs generalizing q h σ s with
  | nil =>
    have start : agrees h.bytes (erase s.mem) := by cases go <;> assumption
    exact ⟨q, h, σ, s, .nil start, go⟩
  | cons _ _ ih =>
    cases go with
    | cons eq o m req rep rest =>
      obtain ⟨u, l, ρ, d, pre, post⟩ := ih rest
      exact ⟨u, l, ρ, d, .cons eq o m req rep pre, post⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
