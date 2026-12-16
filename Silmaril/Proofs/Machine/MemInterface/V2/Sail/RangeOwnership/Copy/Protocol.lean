module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Bytes

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}

open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (Start)
open Silmaril.X86.MemoryModel.Tso (Mem)
open Silmaril.SSA.RangeCSL (In)
variable {γ : (model Nat).env Γ} {s : Start Nat} {m : Mem}

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Ready)
variable {r t k : Nat}

private theorem addr (x : Nat) (h : x < 2 ^ 64) : ∃ a : BitVec 64, a.toNat = x :=
  ⟨BitVec.ofNat 64 x, Nat.mod_eq_of_lt h⟩

private theorem live {w : Protocol.World Nat} (hc : w.status t = .active)
    (fits : Fits j (k + 1)) : Ready w (load j t k) w ∧ Ready w (store j t k) w := by
  unfold Fits at fits
  exact ⟨⟨hc, addr _ (by omega), rfl⟩, ⟨hc, addr _ (by omega), rfl⟩⟩

private theorem active {w : Protocol.World Nat} (hc : w.status t = .active)
    (fits : Fits j k) : Execution Ready w (moves j t k) w := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    obtain ⟨rd, wr⟩ := live hc fits
    exact .cons rd (.cons wr (ih (by unfold Fits at *; omega)))

-- Acknowledgement is a real protocol turn before the parent's join.
theorem ready (fresh : t ≠ s.root) (fits : Fits j (k + 1)) :
    ∃ y, Execution Ready (initial l j (k + 1) γ s).2 (word j s.root t k) y ∧ y.status t = .joined := by
  let init := Protocol.initial (fun a => a == s.root)
  let w := {init with status := Function.update init.status t .active}
  let x := {w with status := Function.update w.status t .finished}
  let y := {x with status := Function.update x.status t .joined}
  have spawn : Ready init (.sync s.root (.spawn t)) w := by
    simp [Ready, Protocol.next, init, Protocol.initial, w, fresh]
  have hm : w.status s.root = .active := by simp [w, fresh.symm, init, Protocol.initial]
  have hc : w.status t = .active := by simp [w]
  obtain ⟨rd, wr⟩ := live hc fits
  have peer : Ready w (.mem (.store s.root j.peer [j.put])) w := ⟨hm, addr _ fits.2.2, rfl⟩
  have rest := active hc (show Fits j k by unfold Fits at *; omega)
  have finish : Ready w (.sync t .finish) x := by simp [Ready, Protocol.next, x, hc]
  have join : Ready x (.sync s.root (.join t)) y := by simp [Ready, Protocol.next, x, y, fresh.symm, hm]
  exact ⟨y, .cons spawn (.cons rd (.cons peer (.cons wr (rest.append (.cons finish (.cons join (.nil _))))))),
    by simp [y]⟩

-- Prove feasibility only. The typed postcondition gives the result
-- for this witness by the same argument as for every other schedule.
private def Reads (j : Job) (n : Nat) (u : Mem) : Prop :=
  ∀ x, In j.src n x → u x = some (j.before x)

private theorem saved {x : Nat} {b : Byte} (h : Reads j n m) (no : ¬ In j.src n x) :
    Reads j n (writeMem m x [b]) := by
  intro y hy
  have diff : y ≠ x := fun e => no (e ▸ hy)
  have miss : entryByte x [b] y = none :=
    (RA.entry_none ..).mpr (by unfold RA.InSpan; simp; omega)
  simp [writeMem, miss, h y hy]

private theorem readStep (h : Reads j n m) (lt : k < n) : Protocol.step m (load j t k) m :=
  .load _ _ _ _ (by simp [readMem, h (j.src + k) (by unfold In; omega)])

private theorem feasible (h : Reads j n m) (len : k ≤ n) (sep : j.src + n ≤ j.dst ∨ j.dst + n ≤ j.src) :
    ∃ u, Execution Protocol.step m (moves j t k) u := by
  induction k generalizing m with
  | zero => exact ⟨_, .nil _⟩
  | succ k ih =>
    have outside : ¬ In j.src n (j.dst + k) := by unfold In; omega
    obtain ⟨u, rest⟩ := ih (saved (b := j.before (j.src + k)) h outside) (by omega)
    exact ⟨u, .cons (readStep h (by omega)) (.cons (SCStep.store _ _ _ _) rest)⟩

theorem memory (i : Input l j (k + 1) γ s m) :
    ∃ u, Execution Protocol.step m (word j s.root t k) u := by
  obtain ⟨sep, away, _⟩ := separated i
  have h : Reads j (k + 1) m := fun _ hx => input_byte i (.inl hx)
  have h' := saved (b := j.put) h away
  have outside : ¬ In j.src (k + 1) (j.dst + k) := by unfold In; omega
  have h'' := saved (b := j.before (j.src + k)) h' outside
  obtain ⟨u, rest⟩ := feasible (k := k) (t := t) h'' (by omega) sep
  exact ⟨u, .cons rfl (.cons (readStep h (by omega)) (.cons (SCStep.store _ _ _ _)
    (.cons (SCStep.store _ _ _ _) (rest.append (.cons rfl (.cons rfl (.nil _)))))))⟩

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
