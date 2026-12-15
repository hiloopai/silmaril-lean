module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Mutex.Ownership

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs

open Silmaril.X86.MemoryModel.Tso
open V2.X86 Control

variable {T S V Q : Type} {x k : Nat}

theorem entry_of_read {m : Mem} {a : Nat} {bs : List Byte}
    (h : readMem m a bs.length = some bs) (hx : RA.InSpan a bs.length x) :
    entryByte a bs x = m x := by
  induction bs generalizing a with
  | nil => simp [RA.InSpan] at hx; omega
  | cons b bs ih =>
    simp only [List.length_cons, readMem] at h
    cases ha : m a <;> cases ht : readMem m (a + 1) bs.length <;> simp [ha, ht] at h
    obtain ⟨eqHead, eqTail⟩ := h
    rw [eqHead] at ha
    rw [eqTail] at ht
    by_cases eq : x = a
    · simp [entryByte, eq, ha]
    · have hc : RA.InSpan (a + 1) bs.length x := by
        unfold RA.InSpan at *
        simp only [List.length_cons] at hx
        omega
      rw [← ih ht hc]
      simp [entryByte, hx.1, hc.1, show x - a = (x - (a + 1)) + 1 by omega]

/-- Use the shared scheduler factorization to recover the underlying transition. -/
theorem machine_effect {H : Handler x86Interface T (XEvent T) S}
    {step : S → XEvent T → S → Prop} {env : S → S → Prop}
    (factors : ∀ P : Program x86Interface T Unit,
      Factors (P.run H env) P.schedule (memory step env))
    {t : T} {c : x86Interface.Cmd} {r : x86Interface.Reply c} {e : XEvent T}
    {s u : S} (h : H t c r e s u) : step s e u := by
  let P : Program x86Interface T Unit := ⟨fun _ _ _ => False, fun _ _ _ _ _ => True⟩
  exact ((factors P ((), s) (.effect t e) ((), u)).mp ⟨c, r, trivial, h⟩).2.2

variable [DecidableEq T] {H : Handler x86Interface T (XEvent T) S}
    {env : S → S → Prop} {vis : Visibility T S V} {P : Program interface T Q}

/-- Follow the abstract byte through the actual schedule, including hidden steps. -/
theorem track (R : S → Locks T V → Option Byte → Prop)
    (propagate : ∀ {s u l v}, env s u → R s l v → R u l v)
    (access : ∀ {t c r e s u l v}, H t c r e s u → R s l v →
      (RaceUB.Covers e x → l.owner k = some e.thread) →
      ∃ v', ByteStep x v (.inl e) v' ∧ R u l v')
    (transfer : ∀ {e s u l l' v}, Transfer l.owner e l'.owner →
      vis e.1 e.2 s l.published u l'.published → R s l v → R u l' v)
    {a b : Q × (S × Locks T V)} {es : List (WordEvent T)} {v : Option Byte}
    (run : Visible.Runs (P.run (extend H env vis).handle (extend H env vis).base.env) a es b)
    (guard : Protected k x (a.2.2.owner k) es) (inv : R a.2.1 a.2.2 v) :
    ∃ v', Execution (ByteStep x) v es v' ∧ R b.2.1 b.2.2 v' := by
  obtain ⟨zs, hz, rfl⟩ := run
  induction zs generalizing a v with
  | nil => cases hz; exact ⟨v, .nil _, inv⟩
  | cons z zs ih =>
    obtain ⟨d, h, rest⟩ := Cslib.LTS.MTr.cons_iff.mp hz
    cases z with
    | silent _ =>
      rw [h.2] at guard inv
      exact ih inv rest guard
    | env =>
      rw [h.2.2] at guard inv
      exact ih (propagate h.2.1 inv) rest guard
    | effect t e =>
      cases e with
      | inl e =>
        obtain ⟨⟨c, r, hm⟩, keep⟩ := mem_effect h
        obtain ⟨w, step, next⟩ := access hm inv guard.1
        rw [keep] at next guard
        obtain ⟨_, tail, last⟩ := ih next rest guard.2
        exact ⟨_, .cons step tail, last⟩
      | inr e =>
        obtain ⟨own, hv⟩ := sync_effect h
        change Protected k x (ownerAfter k _ (.inr e)) _ at guard
        rw [← owner_after own] at guard
        obtain ⟨_, tail, last⟩ := ih (transfer own hv inv) rest guard
        exact ⟨_, .cons rfl tail, last⟩

theorem sc_publication {m : Mem} {q q' : Q} {u : Mem × Locks T Unit} {es : List (WordEvent T)}
    (run : Visible.Runs (P.run sc.handle sc.base.env) (q, scInitial m) es (q', u))
    (guard : Protected k x none es) :
    Execution (ByteStep x) (m x) es (u.1 x) := by
  suffices ∃ v, Execution (ByteStep x) (m x) es v ∧ u.1 x = v by
    obtain ⟨_, path, rfl⟩ := this
    exact path
  refine track (fun s _ v => s x = v) (fun h => h.elim) ?_ ?_ run guard rfl
  · intro t c r e s u l v hm hv _
    subst v
    refine ⟨u x, ?_, rfl⟩
    cases machine_effect sc_factors hm with
    | load _ _ _ hr => exact ⟨entry_of_read hr, rfl⟩
    | store => rfl
    | fence => rfl
    | rmw => cases hm.1
  · intro e s u l l' v _ eq hv
    exact eq.symm ▸ hv

end Silmaril.Machine.MemInterface.V2.Sail.Mutex.Proofs
