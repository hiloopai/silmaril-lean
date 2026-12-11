module

public import Silmaril.Machine.ArchFragment.X86.X87State.Memory.Transfer

/-! # Exact exchanges of a whole operand -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Memory

open Silmaril.Machine.ArchFragment.X87State
open Silmaril.Machine.MemInterface
open V2.X86 Supported

variable (H : V2.StepCat.StepModel x86Interface) (s : H.State)

private theorem single (c : x86Interface.Cmd) (k : x86Interface.Reply c → Tree)
    (hk : ∀ r, ∃ o, k r = .ret o) :
    (run (Logged.instrument H) (.request c k) (s, [])).2.2 = [⟨c, (H.step s c).1⟩] := by
  change (run (Logged.instrument H) (k (H.step s c).1)
    ((H.step s c).2, [⟨c, (H.step s c).1⟩])).2.2 = _
  obtain ⟨o, ho⟩ := hk (H.step s c).1
  rw [ho]
  rfl

theorem whole_trace (t : Transfer) (a : Silmaril.X86.Word) :
    (run (Logged.instrument H) (t.lower .whole a) (s, [])).2.2 =
      (t.command a).toList.map (fun c => ⟨c, (H.step s c).1⟩) := by
  cases t with
  | done => rfl
  | read n k =>
    apply single H s (readCmd a n)
    intro r
    cases r <;> exact ⟨_, rfl⟩
  | write bs k =>
    apply single H s (writeCmd a bs)
    intro r
    cases r <;> exact ⟨_, rfl⟩

private theorem run_write (a : Silmaril.X86.Word) (bs : List Silmaril.X86.Byte) (k : Tree)
    (xs : List (Logged.Exchange x86Interface)) :
    run (Logged.instrument H) (writeRange a bs k) (s, xs) =
      let c := writeCmd a bs
      let r := H.step s c
      run (Logged.instrument H) (match r.1 with | .error _ => .ret dataFault | .ok _ => k)
        (r.2, xs ++ [⟨c, r.1⟩]) := rfl

/-- Two handler steps suffice. Even effects of the failing step survive. -/
theorem cut_write_fault (H : V2.StepCat.StepModel x86Interface) (s t u : H.State)
    (a : Silmaril.X86.Word) (bs : List Silmaril.X86.Byte) (o : Outcome) (g : Access) (n : Nat)
    (h : g.splitAt a bs.length = some n)
    (lo : H.step s (writeCmd a (bs.take n)) = (.ok (), t))
    (hi : H.step t (writeCmd (a + BitVec.ofNat 64 n) (bs.drop n)) = (.error (), u)) :
    Supported.run (Logged.instrument H) ((Transfer.write bs o).lower g a) (s, []) =
      (dataFault, u, [⟨writeCmd a (bs.take n), .ok ()⟩,
        ⟨writeCmd (a + BitVec.ofNat 64 n) (bs.drop n), .error ()⟩]) := by
  simp only [Transfer.lower, h]
  rw [run_write]
  simp only [lo]
  rw [run_write]
  simp only [hi]
  rfl

end Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Memory
