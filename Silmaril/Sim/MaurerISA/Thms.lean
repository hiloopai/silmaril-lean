module

public import Silmaril.Sim.MaurerISA.Defs
public import Silmaril.Machine.Execution
public import Silmaril.Semantics.MaurerMachine.Thms
import Silmaril.Proofs.Sim.MaurerISA.Execution

/-! Fidelity of the memory representation, decoded words and PC-driven runs. -/

public section

namespace Silmaril.Sim.MaurerISA

open Silmaril.Semantics.MaurerMachine

variable {α σ ω : Type} (f : α → Config σ ω → Config σ ω)

@[simp] theorem read_pack (c : Config σ ω) (b : Bool) : read (pack c b) = c := rfl
@[simp] theorem bit_pack (c : Config σ ω) (b : Bool) : bit (pack c b) = b := rfl
@[simp] theorem read_store (c : Config σ ω) : read (store c) = c := rfl

theorem pack_read_bit (v : Memory σ ω) : pack (read v) (bit v) = v := by
  apply Subtype.ext; funext i; cases i
  · exact Sum.inl_getLeft _ _
  · exact Sum.inr_getRight _ _

theorem step_eq (a : α) (v : Memory σ ω) :
    (machine f).step a v = store (f a (read v)) := rfl

theorem reply_eq (a : α) (v : Memory σ ω) :
    (machine f).reply a v = (f a (read v)).live?.isSome :=
  ((machine f).reply_eq_iff a v _).mpr rfl

/-- Projection works even for noncanonical incoming reply bits. -/
theorem read_run (w : List α) (v : Memory σ ω) :
    read ((machine f).run w v) = Word.run f w (read v) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => exact ih (store (f a (read v)))

theorem run_store (w : List α) (c : Config σ ω) :
    (machine f).run w (store c) = store (Word.run f w c) := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih => exact ih (f a c)

/-- The original four-tuple executes the same word of interpreted operations. -/
theorem computer_run_store (w : List α) (c : Config σ ω) :
    (computer f).run (w.map (machine f).op) (store c) = store (Word.run f w c) :=
  ((machine f).run_eq w (store c)).symm.trans (run_store f w c)

namespace Bridge

variable (D : Bridge α σ ω)

theorem step_live (a : α) (s : σ) :
    D.decoded.step a (store (.live s)) = store (advance D.next (D.exec a) (.live s)) := rfl

theorem run_halt (w : List α) (s : σ) (o : ω) :
    D.decoded.run w (store (.halt s o)) = store (.halt s o) := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem step_of_fetched (a : α) (s : σ) (h : D.fetched a s) :
    D.clocked.step () (store (.live s)) = D.decoded.step a (store (.live s)) := by
  change store (D.clock () (.live s)) = store (D.step a (.live s))
  simp only [clock, step, advance, D.agrees a s h]

theorem run_of_fetches (w : List α) (v : Memory σ ω) (h : D.Fetches w (read v)) :
    D.clocked.run (List.replicate w.length ()) v = D.decoded.run w v :=
  Proofs.run_of_fetches D w v h

/-- Forget the reason for stopping only when comparing with a retirement-only API. -/
theorem run_clocked (stepOpt : σ → Option σ) (h : ∀ s, D.next (D.tick s) = stepOpt s)
    (n : Nat) (s : σ) :
    (read (D.clocked.run (List.replicate n ()) (store (.live s)))).live? =
      Silmaril.Machine.Execution.run stepOpt n s :=
  Proofs.run_clocked D stepOpt h n (store (.live s))

/-- A terminal observation is reachable exactly after a finite retirement
prefix followed by the corresponding non-retiring tick. -/
theorem reaches_halt (stepOpt : σ → Option σ) (h : ∀ s, D.next (D.tick s) = stepOpt s)
    (s t : σ) (o : ω) (terminal : D.next o = none) :
    (∃ n, read (D.clocked.run (List.replicate n ()) (store (.live s))) = .halt t o) ↔
      ∃ k, Silmaril.Machine.Execution.run stepOpt k s = some t ∧ D.tick t = o := by
  refine (exists_congr fun n => ?_).trans (Proofs.reaches_halt D stepOpt h s t o terminal)
  exact iff_of_eq (congrArg (· = Config.halt t o)
    (read_run D.clock (List.replicate n ()) (store (.live s))))

end Bridge
end Silmaril.Sim.MaurerISA
