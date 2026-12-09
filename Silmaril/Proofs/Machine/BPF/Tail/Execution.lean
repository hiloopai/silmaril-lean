module

public import Silmaril.Machine.BPF.Tail.Defs
import Silmaril.Machine.BPF.Extended.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Tail
open Silmaril.Machine.BPF
open Silmaril.Machine.BPF.Tail
open ISA (Imm)
open ISA.Extended (Concrete KfuncId)
open Extended (State)
variable {n : Nat} {σ : Type} {p : Platform n σ} {c : Cursor n} {s : State σ}
  {a : ProgArray n} {index : Imm} {choose : Extended.Oracle Imm KfuncId σ}
  {env : Extended.Environment Imm KfuncId σ} {d : Extended.Driver Imm KfuncId σ}

theorem arguments_ok (h : arguments p c s = .ok (a, index)) :
    s.regs 1 = some p.ctx ∧ s.callers = [] ∧ a.owner = (p.image c.active).owner ∧
    p.admit c.active s = true ∧
    ∃ handle i, s.regs 2 = some handle ∧ p.arrays handle = some a ∧
      s.regs 3 = some i ∧ i.setWidth 32 = index := by
  unfold arguments at h
  cases h1 : s.regs 1#4 <;> simp [Extended.Registers.get, h1, bind, Except.bind] at h
  cases h2 : s.regs 2#4 <;> simp [h2] at h
  cases h3 : s.regs 3#4 <;> simp [h3] at h
  rename_i ctx handle i
  cases ha : p.arrays handle <;> simp [ha] at h
  split at h
  · contradiction
  · cases h; simp_all

theorem step_effect :
    let edge := step p choose c s
    edge.1 = c ∨ (c.charged < limit ∧
      (edge = ({ c with charged := c.charged + 1 }, .next (fallthrough s)) ∨
       ∃ dst, (p.image dst).owner = (p.image c.active).owner ∧
         edge = (⟨dst, c.charged + 1, c.jumps + 1⟩, .next (Extended.initial s.world p.ctx)))) := by
  unfold step
  dsimp only
  split
  · exact .inl rfl
  · split
    · unfold tailCall
      split
      · exact .inl rfl
      · rename_i args
        have owner := (arguments_ok args).2.2.1
        unfold probe
        split
        · rename_i inside
          split
          · dsimp only
            split
            · exact .inr ⟨inside.2, .inl rfl⟩
            · exact .inl rfl
          · split
            · rename_i compatible
              exact .inr ⟨inside.2, .inr ⟨_, compatible.trans owner, rfl⟩⟩
            · exact .inl rfl
        · exact .inl rfl
    · exact .inl rfl

theorem step_bounded (h : c.Bounded) : (step p choose c s).1.Bounded := by
  rcases step_effect (p := p) (choose := choose) (c := c) (s := s) with
    same | ⟨room, miss | ⟨dst, _, hit⟩⟩
  · rw [same]; exact h
  · rw [miss]; simp only [Cursor.Bounded] at *; omega
  · rw [hit]; simp only [Cursor.Bounded] at *; omega

theorem run_bounded (fuel : Nat) (h : c.Bounded) : (run p d fuel c s).1.Bounded := by
  induction fuel generalizing d c s with
  | zero => exact h
  | succ fuel ih =>
    have bound := step_bounded (p := p) (choose := d 0) (s := s) h
    rw [run]
    split <;> rename_i edge <;> rw [edge] at bound
    · exact bound
    · exact ih bound

theorem step_owner : (p.image (step p choose c s).1.active).owner = (p.image c.active).owner := by
  rcases step_effect (p := p) (choose := choose) (c := c) (s := s) with
    same | ⟨_, miss | ⟨dst, owner, hit⟩⟩
  · rw [same]
  · rw [miss]
  · rw [hit]; exact owner

theorem run_owner (fuel : Nat) :
    (p.image (run p d fuel c s).1.active).owner = (p.image c.active).owner := by
  induction fuel generalizing d c s with
  | zero => rfl
  | succ fuel ih =>
    have same := step_owner (p := p) (choose := d 0) (c := c) (s := s)
    rw [run]
    split <;> rename_i edge <;> rw [edge] at same
    · exact same
    · exact ih.trans same

theorem step_ordinary (h : Extended.fetch (p.image c.active).code s.pc ≠ some (.helper helperId)) :
    step p choose c s =
      (c, Extended.step (p.image c.active).config (p.image c.active).code choose s) := by
  unfold step Extended.step Extended.dispatch
  cases hf : Extended.fetch (p.image c.active).code s.pc with
  | none => simp [hf]
  | some insn =>
    cases insn <;> simp_all [Extended.request]

private theorem fetch_mem {code : List Concrete} {pc : Int} {i : Concrete}
    (h : Extended.fetch code pc = some i) : i ∈ code := by
  induction code generalizing pc with
  | nil => contradiction
  | cons x xs ih =>
    rw [Extended.fetch] at h
    split at h
    · simp_all
    · split at h
      · contradiction
      · exact List.mem_cons_of_mem _ (ih h)

theorem run_no_tail (fuel : Nat) (h : .helper helperId ∉ (p.image c.active).code) :
    run p d fuel c s = (c, Extended.run (p.image c.active).config (p.image c.active).code d fuel s) := by
  induction fuel generalizing s d with
  | zero => rfl
  | succ fuel ih =>
    rw [run, Extended.run, step_ordinary (fun hf => h (fetch_mem hf))]
    cases Extended.step (p.image c.active).config (p.image c.active).code (d 0) s with
    | next t => exact ih
    | stop why t => rfl

private theorem follows_no_tail (fuel : Nat) (h : .helper helperId ∉ (p.image c.active).code) :
    Follows p env d fuel c s ↔
      Extended.Follows (p.image c.active).config (p.image c.active).code env d fuel s := by
  induction fuel generalizing s d with
  | zero => rfl
  | succ fuel ih =>
    have no : Extended.fetch (p.image c.active).code s.pc ≠ some (.helper helperId) :=
      fun hf => h (fetch_mem hf)
    rw [Follows, Extended.Follows, step_ordinary no]
    cases Extended.step (p.image c.active).config (p.image c.active).code (d 0) s <;> simp [no, ih]

theorem Run_no_tail (fuel : Nat) (h : .helper helperId ∉ (p.image c.active).code)
    (c' : Cursor n) (r : Extended.RunResult σ) :
    Run p env fuel c s (c', r) ↔
      c = c' ∧ Extended.Run (p.image c.active).config (p.image c.active).code env fuel s r := by
  rw [Run, Extended.run_iff]
  simp only [follows_no_tail fuel h, run_no_tail fuel h, Prod.mk.injEq]
  constructor
  · rintro ⟨d, allowed, same, result⟩
    exact ⟨same, d, allowed, result⟩
  · rintro ⟨same, d, allowed, result⟩
    exact ⟨d, allowed, same, result⟩

end Silmaril.Proofs.Machine.BPF.Tail
