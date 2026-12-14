module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls.Defs

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls.Proofs
open Calls

theorem projection (n : Nat) (bs : List Block) :
    raw (rounds n bs) = Normalize.rounds n (raw bs) := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [rounds, ih, Normalize.rounds]
    congr 1
    simp only [round, Normalize.round, raw, List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply]
    by_cases e : Normalize.pivot (bs.map Block.raw) b.raw = b.raw.address <;> simp [e]

theorem raw_normalize (bs : List Block) :
    (normalize bs).map raw = Normalize.normalize (raw bs) := by
  unfold normalize Normalize.normalize
  simp only [show (raw bs).length = bs.length by simp [raw]]
  split <;> simp [projection]

private theorem active (l : Codec.Layout) (bs : List Block) (f : Nat) (s : Machine)
    (h : s.expected ≠ []) :
    execute l bs (f+1) s = (fetch l bs s.guest.rip s).bind (execute l bs f) := by
  unfold execute
  rw [run]
  simp [h, fetch]

private theorem terminal (l : Codec.Layout) (bs : List Block) (f : Nat) (s : Machine)
    (h : s.expected = []) : execute l bs f s = .ok s := by
  unfold execute
  rw [run.eq_def]
  simp [h]

theorem simulate {l : Codec.Layout} {src dst : List Block} (h : Compatible l src dst)
    (f : Nat) (s : Machine) :
    ∃ k, f ≤ k ∧ k ≤ 2*f ∧ execute l dst k s = execute l src f s := by
  induction f generalizing s with
  | zero => exact ⟨0, by omega, by omega, by simp [execute, run]⟩
  | succ f ih =>
    by_cases done : s.expected = []
    · exact ⟨f+1, by omega, by omega, by rw [terminal _ _ _ _ done, terminal _ _ _ _ done]⟩
    have finish (t : Machine) (live : t.expected ≠ [])
        (eq : fetch l dst t.guest.rip t = fetch l src s.guest.rip s) :
        ∃ k, f ≤ k ∧ k ≤ 2*f ∧ execute l dst (k+1) t = execute l src (f+1) s := by
      simp only [active _ _ _ _ live, active _ _ _ _ done, eq]
      cases fetch l src s.guest.rip s with
      | error => exact ⟨f, by omega, by omega, rfl⟩
      | ok u => exact ih u
    rcases h s done with eq | ⟨t,first,stack,eq⟩
    · obtain ⟨k,p,q,r⟩ := finish s done eq
      exact ⟨k+1, by omega, by omega, r⟩
    · obtain ⟨k,p,q,r⟩ := finish t (stack ▸ done) eq
      exact ⟨k+2, by omega, by omega, by rw [active _ _ _ _ done, first]; exact r⟩

private theorem persists (l : Codec.Layout) (bs : List Block) (f k : Nat) (s : Machine)
    (le : f ≤ k) (h : execute l bs f s ≠ .error (.vex .exhausted)) :
    execute l bs k s = execute l bs f s := by
  induction f generalizing k s with
  | zero =>
    by_cases done : s.expected = []
    · rw [terminal _ _ _ _ done, terminal _ _ _ _ done]
    · simp [execute, run, done] at h
  | succ f ih =>
    by_cases done : s.expected = []
    · rw [terminal _ _ _ _ done, terminal _ _ _ _ done]
    cases k with
    | zero => omega
    | succ k =>
      simp only [active _ _ _ _ done] at h ⊢
      cases eq : fetch l bs s.guest.rip s with
      | error => rfl
      | ok t =>
        rw [eq] at h
        exact ih k t (by omega) h

theorem round_iff {l : Codec.Layout} {src dst : List Block} (h : Compatible l src dst)
    (s : Machine) (r : Except Error Machine) (hr : r ≠ .error (.vex .exhausted)) :
    (∃ f, execute l src f s = r) ↔ (∃ k, execute l dst k s = r) := by
  constructor
  · rintro ⟨f,eq⟩
    obtain ⟨k,_,_,same⟩ := simulate h f s
    exact ⟨k,same.trans eq⟩
  · rintro ⟨k,eq⟩
    obtain ⟨j,le,_,same⟩ := simulate h k s
    exact ⟨k,same.symm.trans ((persists l dst k j s le (eq ▸ hr)).trans eq)⟩

theorem result_iff {l : Codec.Layout} {bs out : List Block}
    (ok : normalize bs = some out) (h : Certified l bs.length bs)
    (s : Machine) (r : Except Error Machine) (hr : r ≠ .error (.vex .exhausted)) :
    (∃ f, execute l bs f s = r) ↔ (∃ k, execute l out k s = r) := by
  have iter (n : Nat) (xs : List Block) (cert : Certified l n xs) :
      (∃ f, execute l xs f s = r) ↔ (∃ k, execute l (rounds n xs) k s = r) := by
    induction n generalizing xs with
    | zero => rfl
    | succ n ih => exact (round_iff cert.1 s r hr).trans (ih _ cert.2)
  unfold normalize at ok
  cases eq : Normalize.normalize (raw bs) <;> simp [eq] at ok
  rw [← ok]
  exact iter _ _ h

theorem splitStep {l : Codec.Layout} {tail : Block} {xs : List Vex.Raw.Stmt}
    {s t : Machine} (valid : l.valid) (ip : tail.raw.ipOffset = Vex.offRIP)
    (lo : s.guest.rip < Vex.bitMod 64) (hi : tail.raw.address < Vex.bitMod 64)
    (ready : Ready l tail xs s t) :
    step l (prefixBlock s.guest.rip xs tail) s = .ok t ∧
    step l tail t = step l (joined s.guest.rip xs tail) s := by
  obtain ⟨stack, rip, runBody⟩ := ready
  constructor
  · have pre := fun finish => runBody finish []
    simp only [List.append_nil, body] at pre
    simp [step, prefixBlock, Vex.offRIP, valid, lo, pre]
    simp [hint, transfer, Vex.evalExpr, hi, Vex.validWidth, Except.mapError, commit, bind, Except.bind, ← stack]
    rw [← rip]
    rfl
  · simp [step, joined, valid, ip, lo, hi, rip, stack, runBody]
