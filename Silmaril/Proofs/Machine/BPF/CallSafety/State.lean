module

public import Silmaril.Machine.BPF.CallSafety.Defs
import Silmaril.Machine.BPF.Safety.Thms
import Silmaril.Proofs.Machine.BPF.CallSafety.Memory

public section
namespace Silmaril.Proofs.Machine.BPF.CallSafety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.CallSafety
open Extended ISA ISA.Extended
variable {H K σ : Type} {a : Facts} {s : State σ} {r : Reg} {v : Word}

theorem start (policy : Policy H K) (cfg : Config) (p : Program H K) (env : Environment H K σ)
    (hs : (system policy cfg p env).initial s) : Covers (entry policy) s := by
  obtain ⟨w, ctx, hc, rfl⟩ := hs
  refine ⟨(Safety.models cfg p env).start _ ⟨w, ctx, rfl⟩, ?_⟩
  intro r k mem v hv
  simp [entry] at mem
  obtain ⟨rfl, rfl⟩ := mem
  change Except.ok ctx = Except.ok v at hv
  cases hv
  exact initial_kind hc

theorem kind (h : Covers a s) (get : s.regs.get r = .ok v) :
    (a.kind r).holds s.world.memory v := by
  unfold Facts.kind
  cases e : a.tags.find? (fun t => t.1 == r) with
  | none => trivial
  | some pair =>
    obtain ⟨q, k⟩ := pair
    have hit := List.find?_some e
    have same : q = r := eq_of_beq hit
    subst q
    exact h.tagged r k (List.mem_of_find?_eq_some e) v get

theorem source (h : Covers a s) {src : Source} (ok : a.base.source src) :
    ∃ w, s.regs.source src = .ok w ∧ (a.sourceKind src).holds s.world.memory w := by
  cases src with
  | imm x => exact ⟨_, rfl, rfl⟩
  | reg r =>
    obtain ⟨w, hw⟩ := h.base.ready r (of_decide_eq_true ok)
    exact ⟨w, hw, kind h hw⟩

private theorem retag (h : Covers a s) {b : Safety.Facts} {t : State σ}
    (hb : Safety.Covers b t) (mem : t.world.memory = s.world.memory)
    (other : ∀ q, q ≠ r → t.regs.get q = s.regs.get q)
    (get : t.regs.get r = .ok v) {k : Kind} (valid : k.holds s.world.memory v) :
    Covers ⟨b, a.retag r k⟩ t := by
  refine ⟨hb, ?_⟩
  intro q l member x hx
  rw [mem]
  simp only [Facts.retag, List.mem_cons, Prod.mk.injEq, List.mem_filter, bne_iff_ne] at member
  rcases member with ⟨rfl, rfl⟩ | ⟨old, ne⟩
  · rw [get] at hx
    cases hx
    exact valid
  · exact h.tagged q l old x ((other q ne).symm.trans hx)

theorem write (h : Covers a s) (dst : r.toNat < 10) {k : Kind}
    (valid : k.holds s.world.memory v) (delta : Int) :
    Covers (a.write r k delta) { s with pc := s.pc + delta, regs := s.regs.put r v } := by
  have notFp : (10 : Reg) ≠ r := by intro e; subst r; contradiction
  have get : (s.regs.put r v).get r = .ok v := by
    simp [Registers.get, Registers.put, show ¬ r.toNat > 10 by omega]
  have other : ∀ q, q ≠ r → (s.regs.put r v).get q = s.regs.get q := by
    intro q ne
    simp only [Registers.get, Registers.put, ite_eq_right ne]
  refine retag (t := { s with pc := s.pc + delta, regs := s.regs.put r v })
    h ?_ rfl other get valid
  refine ⟨by simp [Safety.Facts.write, Safety.Facts.advance, h.base.pc],
    h.base.top, ?_, ?_, h.base.writable, h.base.written⟩
  · simp only [Registers.put, ite_eq_right notFp, h.base.fp]
  intro q hq
  by_cases same : q = r
  · subst q
    exact ⟨v, get⟩
  have old : q ∈ a.base.ready := by
    simp only [Safety.Facts.write] at hq
    split at hq <;> simpa [same] using hq
  simpa only [other q same] using h.base.ready q old

theorem branch (h : Covers a s) (get : s.regs.get r = .ok v) {n : Nat}
    (tag : a.kind r = .nullable n) (isNull : Bool) (test : isNull = true ↔ v = 0)
    (delta : Int) : Covers (a.branch r n isNull delta) { s with pc := s.pc + delta } := by
  have valid := kind h get
  rw [tag] at valid
  apply retag (t := { s with pc := s.pc + delta }) h _ rfl (fun _ _ => rfl) get
  · split
    · exact test.mp ‹_›
    · exact valid.resolve_left (mt test.mpr ‹_›)
  · exact ⟨by simp [Safety.Facts.advance, h.base.pc], h.base.top, h.base.fp,
      h.base.ready, h.base.writable, h.base.written⟩

end Silmaril.Proofs.Machine.BPF.CallSafety
