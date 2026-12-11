module

public import Silmaril.Process.Mt.MaurerPGA.Defs
public import Silmaril.Semantics.Maurer.Thms
public import Silmaril.Semantics.ITree.Thms

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.MaurerPGA

open Silmaril.Process Silmaril.Process.Mt Silmaril.Process.Mt.MaurerPGA
open Silmaril.Semantics
open Silmaril.Elgot.ITree (vis ret out_vis)
open Silmaril.X86.MemEvent (Event)

variable {H γ : Type} {size : H → Nat}

theorem address_injective (p : Placement size) : Function.Injective p.address := by
  intro ⟨h, i⟩ ⟨k, j⟩ e
  have hi := i.isLt
  have hj := j.isLt
  change p.base h + i.val = p.base k + j.val at e
  by_cases eq : h = k
  · subst k
    have : i = j := Fin.ext (by omega)
    subst j
    rfl
  · rcases p.disjoint h k eq with h | h <;> omega

theorem decode_address (p : Placement size) (a : Addr size) : p.decode (p.address a) = some a := by
  have h : ∃ b, p.address b = p.address a := ⟨a, rfl⟩
  unfold Placement.decode
  rw [dite_eq_left h]
  exact congrArg some (address_injective p (Classical.choose_spec h))

theorem address_decode (p : Placement size) {w : Nat} {a : Addr size}
    (h : p.decode w = some a) : p.address a = w := by
  unfold Placement.decode at h
  split at h
  next he =>
    rw [← Option.some.inj h]
    exact Classical.choose_spec he
  next => contradiction

theorem checkSpan_relocate {p q : Placement size} {m m' : Memory}
    (agree : p.Agrees q m m') (access : Access) (a : Span size) :
    m.checkSpan access (p.address a.start) a.width =
      m'.checkSpan access (q.address a.start) a.width := by
  have bound (r : Placement size) :
      r.address a.start < addressLimit ∧ r.address a.start + a.width ≤ addressLimit := by
    have := r.bounded a.handle
    have := a.fits
    have := a.positive
    change r.base a.handle + a.offset < addressLimit ∧
      r.base a.handle + a.offset + a.width ≤ addressLimit
    omega
  rw [Bool.eq_iff_iff, Memory.checkSpan_iff, Memory.checkSpan_iff]
  simp only [bound p, bound q, true_and]
  have eq i (hi : i < a.width) :
      m.permits access (p.address a.start + i) = m'.permits access (q.address a.start + i) := by
    simpa [Placement.address, Span.start, Span.cell, Nat.add_assoc] using
      agree.2 access (a.cell ⟨i, hi⟩)
  exact ⟨fun h i hi => (eq i hi).symm.trans (h i hi), fun h i hi => (eq i hi).trans (h i hi)⟩

theorem read_relocate {p q : Placement size} {m m' : Memory}
    (agree : p.Agrees q m m') (a : Span size) :
    m.readBytes (p.address a.start) a.width = m'.readBytes (q.address a.start) a.width := by
  have backing (a₁ a₂ length : Nat) (he : ∀ i < length,
      m.bytes.get? (a₁ + i) = m'.bytes.get? (a₂ + i)) :
      Memory.readBacking m.bytes a₁ length = Memory.readBacking m'.bytes a₂ length := by
    induction length generalizing a₁ a₂ with
    | zero => rfl
    | succ n ih =>
      have tail := ih (a₁ + 1) (a₂ + 1) fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using he (i + 1) (by omega)
      simp only [Memory.readBacking, tail,
        show m.bytes.get? a₁ = m'.bytes.get? a₂ from by simpa using he 0 (by omega)]
  have he i (hi : i < a.width) :
      m.bytes.get? (p.address a.start + i) = m'.bytes.get? (q.address a.start + i) := by
    simpa [Placement.bytes, Placement.address, Span.start, Span.cell, Nat.add_assoc] using
      congrFun agree.1 (a.cell ⟨i, hi⟩)
  unfold Memory.readBytes Memory.readWith
  rw [checkSpan_relocate agree .read a, backing _ _ _ he]

theorem event_covers (p : Placement size) (a : Span size) (kind : X86.MemEvent.Kind) (w : Nat) :
    (a.event p kind).Covers w ↔ ∃ x ∈ a.footprint, p.address x = w := by
  change (p.address a.start ≤ w ∧ w < p.address a.start + a.width) ↔ _
  constructor
  · rintro ⟨hl, hu⟩
    have hi : w - p.address a.start < a.width := by omega
    refine ⟨a.cell ⟨_, hi⟩, ⟨⟨_, hi⟩, rfl⟩, ?_⟩
    change p.base a.handle + (a.offset + (w - p.address a.start)) = w
    change p.base a.handle + a.offset ≤ w at hl
    change p.base a.handle + (a.offset + (w - (p.base a.handle + a.offset))) = w
    omega
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    have := i.isLt
    change p.base a.handle + a.offset ≤ p.base a.handle + (a.offset + i.val) ∧
      p.base a.handle + (a.offset + i.val) < p.base a.handle + a.offset + a.width
    omega

theorem write_relocate {p q : Placement size} {m m' out : Memory}
    (agree : p.Agrees q m m') {a : Span size} {bs : List Byte} (len : bs.length = a.width)
    (hw : m.writeBytes (p.address a.start) bs = some out) :
    ∃ out', m'.writeBytes (q.address a.start) bs = some out' ∧ p.Agrees q out out' := by
  have perm := Memory.writeBytes_permitted hw
  unfold Memory.Permitted at perm
  rw [len, checkSpan_relocate agree .write a, ← len] at perm
  let out' : Memory := { m' with bytes := Memory.install m'.bytes (q.address a.start) bs }
  have hw' : m'.writeBytes (q.address a.start) bs = some out' := by
    simp [Memory.writeBytes, perm, out']
  have frame := Memory.writeBytes_writesOnly hw
  have frame' := Memory.writeBytes_writesOnly hw'
  refine ⟨out', hw', ?_, ?_⟩
  · funext x
    by_cases inside : x ∈ a.footprint
    · rcases inside with ⟨i, rfl⟩
      have hi : i.val < bs.length := by rw [len]; exact i.isLt
      simpa [Placement.bytes, Placement.address, Span.start, Span.cell, Nat.add_assoc] using
        (Memory.writeBytes_get hw i hi).trans (Memory.writeBytes_get hw' i hi).symm
    · have outside (r : Placement size) :
          r.address x < r.address a.start ∨ r.address a.start + bs.length ≤ r.address x := by
        have hn : ¬ (a.event r .store).Covers (r.address x) := by
          rw [event_covers]
          rintro ⟨y, hy, e⟩
          exact inside (address_injective r e ▸ hy)
        change ¬ (r.address a.start ≤ r.address x ∧ r.address x < r.address a.start + a.width) at hn
        omega
      exact (frame.2 _ (outside p)).trans ((congrFun agree.1 x).trans (frame'.2 _ (outside q)).symm)
  · intro access x
    unfold Memory.permits
    rw [frame.1, frame'.1]
    exact agree.2 access x

theorem head_vis (a : Action size γ) (next : Bool → Thread size γ) :
    head (cursorEquiv (vis (.action a) next)) = .action a next := by
  simp [head, out_vis]

theorem head_ret (r : PUnit) :
    head (cursorEquiv (ret r : Thread size γ)) = .done := by
  simp [head, Equiv.symm_apply_apply]

theorem head_diverge : head (cursorEquiv (Silmaril.Elgot.ITree.diverge : Thread size γ)) = .silent := by
  simp [head]
theorem plain_relocate {s : State size γ} {q : Placement size} {m mq m' : Memory}
    {l : Local size} {next : Bool → Thread size γ} {t : Nat} {g : γ}
    {s' : State size γ} {es : List Event} (agree : s.placement.Agrees q m mq)
    (hc : head s.cursor = .action (.local l) next)
    (step : (isa size γ).step t s m g (.step s' (some es) m')) :
    ∃ mq', s.placement.Agrees q m' mq' ∧
      (isa size γ).step t (s.relocate q) mq g
        (.step (s'.relocate q) (some (es.map (relocateEvent s.placement q))) mq') := by
  have newHead : head (s.relocate q).cursor = .action (.local l) next := hc
  have ev (a : Span size) (k : X86.MemEvent.Kind) :
      relocateEvent s.placement q (a.event s.placement k) = a.event q k := by
    change { a.event s.placement k with
      addr := ((s.placement.decode (s.placement.address a.start)).map q.address).getD
        (s.placement.address a.start) } = _
    rw [decode_address]
    rfl
  simp only [isa, hc, actionStep] at step
  simp only [isa, newHead, actionStep]
  cases l with
  | regs op test =>
    simp [Local.effect, Plain.run] at step
    rcases step with ⟨rfl, rfl, rfl⟩
    exact ⟨mq, agree, rfl⟩
  | load dst a test =>
    cases hr : m.readBytes (s.placement.address a.start) a.width <;>
      simp [Local.effect, Plain.run, hr] at step
    rcases step with ⟨rfl, rfl, rfl⟩
    rw [read_relocate agree] at hr
    refine ⟨mq, agree, ?_⟩
    simp [Local.effect, Plain.run, State.relocate, State.resume, hr, ev]
  | store a v =>
    cases w : m.writeBytes (s.placement.address a.start) (le a.width (v s.regs)) <;>
      simp [Local.effect, Plain.run, w] at step
    rcases step with ⟨rfl, rfl, rfl⟩
    have len : (le a.width (v s.regs)).length = a.width := by simp [le]
    obtain ⟨out, h, he⟩ := write_relocate agree len w
    refine ⟨out, he, ?_⟩
    simp [Local.effect, Plain.run, State.relocate, State.resume, h, ev]

theorem register_prefix_step (t : Nat) (s : State size γ) (m : Memory) (g : γ) (op : Maurer.Op Nat X86.Word) :
    (isa size γ).step t (s.prefixRegisters op) m g
      (.step { s with regs := op s.regs } (some []) m) := by
  simp [State.prefixRegisters, isa, head_vis, actionStep, Local.effect, Plain.run, State.resume]

theorem commute_register_prefixes (t : Nat) (s : State size γ) (m : Memory) (g : γ)
    {first second : Maurer.Op Nat X86.Word} {I₁ O₁ I₂ O₂ : Set Nat}
    (h₁ : Maurer.RespectsFootprint first I₁ O₁) (h₂ : Maurer.RespectsFootprint second I₂ O₂)
    (out : Disjoint O₁ O₂) (cross₁ : Disjoint O₁ I₂) (cross₂ : Disjoint O₂ I₁) :
    let finish := { s with regs := second (first s.regs) }
    RegisterPair t s m g first second finish ∧ RegisterPair t s m g second first finish := by
  have pair (a b : Maurer.Op Nat X86.Word) :
      RegisterPair t s m g a b { s with regs := b (a s.regs) } := by
    refine ⟨(⟨s.placement, a s.regs, (s.prefixRegisters b).cursor⟩ : State size γ), ?_, ?_⟩
    · exact register_prefix_step t (s.prefixRegisters b) m g a
    · exact register_prefix_step t { s with regs := a s.regs } m g b
  have eq : first (second s.regs) = second (first s.regs) :=
    congrFun (Maurer.commute h₁ h₂ out cross₁ cross₂) s.regs
  refine ⟨pair first second, ?_⟩
  rw [← eq]
  exact pair second first

end Silmaril.Proofs.Process.Mt.MaurerPGA
