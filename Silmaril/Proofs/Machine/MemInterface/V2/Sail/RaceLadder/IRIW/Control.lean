module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Defs
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open RaceUB (Action)

variable {addr : Bool → BitVec 64} {q q' : State} {es : List (XEvent Thread)}

/-- The observable projection of the three typed requests. -/
inductive Step (addr : Bool → BitVec 64) : State → XEvent Thread → State → Prop
  | store (q i) (h : q.posted i = false) :
      Step addr q (.store (.writer i) (addr i).toNat [1]) (q.post i)
  | first (q i b) (h : q.regs i = .ready) :
      Step addr q (.load (.reader i) (addr i).toNat [b]) (q.receive i (.first b))
  | second (q i b c) (h : q.regs i = .first b) :
      Step addr q (.load (.reader i) (addr (!i)).toNat [c]) (q.receive i (.both b c))

theorem steps (h : Visible.Runs (program addr).schedule q es q') :
    Execution (Step addr) q es q' := by
  obtain ⟨zs, h, rfl⟩ := h
  induction h with
  | refl => exact .nil _
  | @stepL q z v zs q' tr _ ih =>
    cases z with
    | silent t => exact tr.elim
    | env => cases tr; exact ih
    | effect t e =>
      obtain ⟨c, r, hi, ho⟩ := tr
      refine .cons ?_ ih
      cases hi <;> cases ho
      · exact .store _ _ (by assumption)
      · exact .first _ _ _ (by assumption)
      · exact .second _ _ _ _ (by assumption)

private def reply (b : Byte) : ReadResult 1 0 := ⟨fun _ => UInt8.ofBitVec b, Fin.elim0⟩

theorem schedule (h : Execution (Step addr) q es q') :
    Visible.Runs (program addr).schedule q es q' := by
  induction h with
  | nil => exact ⟨[], .refl, rfl⟩
  | @cons q q₁ q' e es first _ ih =>
    obtain ⟨zs, hrest, he⟩ := ih
    refine ⟨.effect e.thread e :: zs, .stepL ?_ hrest, congrArg (e :: ·) he⟩
    cases first with
    | store i h => exact ⟨_, _, .store _ _ h, .store _ _ rfl _ _⟩
    | first i b h => exact ⟨_, _, .first _ _ h (reply b), .load _ _ rfl _⟩
    | second i b c h => exact ⟨_, _, .second _ _ b h (reply c), .load _ _ rfl _⟩

private theorem writer {e : XEvent Thread} {x : Nat} (h : Execution (Step address) q es q')
    (he : e ∈ es) (hw : RaceUB.writes e = true) (hx : RaceUB.Covers e x) :
    e.thread = .writer (x == 1) := by
  induction h with
  | nil => cases he
  | cons step rest ih =>
    rcases List.mem_cons.mp he with rfl | he
    · cases step with
      | store i _ =>
        have : x = (address i).toNat := by
          simp only [RaceUB.Covers, RaceUB.span, List.length_singleton] at hx
          omega
        subst x
        cases i <;> rfl
      | first | second => cases hw
    · exact ih he

private theorem no_ww {S : Type} (step : S → XEvent Thread → S → Prop) (s : S) :
    ¬ RaceUB.Fault (program address).schedule Action.mem .writesOnly step start s := by
  rintro ⟨pre, e, _, _, ctrl, _, _, bad⟩
  obtain ⟨as, f, between, eq, conflicts, unordered⟩ := (RaceUB.detects_iff ..).mp bad
  obtain ⟨both, x, hf, he⟩ := (RaceUB.conflicts_iff ..).mp conflicts
  simp only [RaceUB.Policy.matches, Bool.and_eq_true] at both
  have mem : Action.mem f ∈ pre.map Action.mem := by rw [eq]; simp
  have hf' : f ∈ pre := by simpa using mem
  have first := writer (steps ctrl) (List.mem_append_left _ hf') both.1 hf
  have last := writer (steps ctrl) (List.mem_append_right _ (List.mem_singleton_self e)) both.2 he
  exact unordered (RaceUB.hb_same_thread between (first.trans last.symm))

theorem no_ww_fault (b : Model) (m : Mem) : ¬ Fault b .writesOnly (program address) start m := by
  cases b <;> exact no_ww _ _

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Proofs
