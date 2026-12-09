module

public import Silmaril.Machine.BPF.Translation.Profile
public import Silmaril.Proofs.Machine.BPF.Translation.Layout
public import Silmaril.Proofs.Machine.BPF.Translation.Scratch

@[expose] public section
namespace Silmaril.Proofs.Machine.BPF.Translation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Translation
open Silmaril.Machine.BPF.Extended
open ISA.Extended (Core)

variable {H K σ : Type}

def Single (i : Core) : Prop := (ISA.Extended.Insn.core i : ISA.Extended.NoExternal).slots = 1

theorem lower_single (d : Nat → Nat) (i : ISA.Classic.Insn) :
    ∀ j ∈ lower d i, Single j := by
  cases i <;> simp [lower, Single, mov, ISA.Extended.Insn.slots]
  split <;> simp

theorem code_single (p : List ISA.Classic.Insn) :
    ∀ j ∈ prologue ++ (blocks p).flatten, Single j := by
  have body : ∀ j ∈ (blocks p).flatten, Single j := by
    induction p with
    | nil => simp [blocks]
    | cons i is ih =>
      simp only [blocks, List.flatten_cons, List.mem_append]
      exact fun j h => h.elim (lower_single _ _ j) (ih j)
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · simp [prologue] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · exact body _ h

theorem fetch_single (code : List Core) (hc : ∀ j ∈ code, Single j) (n : Nat) :
    fetch (H := H) (K := K) (code.map .core) ↑n = code[n]?.map .core := by
  induction code generalizing n with
  | nil => simp [fetch]
  | cons i is ih =>
    have hslot : (ISA.Extended.Insn.core i : ISA.Extended.Insn H K).slots = 1 := by
      have h := hc i (by simp)
      cases i <;> first | rfl | exact h
    cases n with
    | zero => simp [fetch]
    | succ n =>
      have h := ih (fun j hj => hc j (by simp [hj])) n
      simp [fetch, hslot, h, show (n : Int) + 1 ≠ 0 by omega]
      omega

def Located (q : Program H K) (base : Int) (b : List Core) : Prop :=
  ∀ (n : Nat) (i : Core), b[n]? = some i → fetch q (base + n) = some (.core i)

theorem located (pre b post : List Core) (hc : ∀ j ∈ pre ++ b ++ post, Single j) :
    Located (H := H) (K := K) ((pre ++ b ++ post).map .core) pre.length b := by
  intro n i hi
  obtain ⟨hn, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← Int.natCast_add, fetch_single _ hc]
  simp [List.getElem?_append, hn, he]

def Finishes (cfg : Config) (q : Program H K) (v : Word) (bound : Nat) :
    StepResult σ → Prop
  | .stop why _ => why = .exit v
  | .next t => ∀ fuel, bound ≤ fuel → ∀ driver, (run cfg q driver fuel t).reason? = some (.exit v)

theorem visits_run {cfg : Config} {base : Int} {b : List Core} {ns : List Nat}
    {r : StepResult σ} {v : Word} {k : Nat} {q : Program H K} {post : StepResult σ → Prop}
    (loc : Located q base b) (done : ∀ r, post r → Finishes cfg q v k r)
    (path : Visits cfg base b post ns r) : Finishes cfg q v (ns.length + k) r := by
  induction ns generalizing r with
  | nil => simpa using done r path
  | cons n ns ih =>
    cases r with
    | stop why t => exact done (.stop why t) path
    | next t =>
      obtain ⟨pc, path⟩ := path
      cases hi : b[n]? with
      | none => simp [hi] at path
      | some i =>
        rw [hi] at path
        have rest := ih path
        intro fuel hf driver
        cases fuel with
        | zero => simp at hf
        | succ fuel =>
          simp only [run, step, dispatch, pc, loc n i hi]
          cases hs : coreStep cfg i t with
          | stop why u =>
            rw [hs] at rest
            exact congrArg some rest
          | next u =>
            rw [hs] at rest
            exact rest fuel (by simp only [List.length_cons] at hf; omega) driver.tail

end Silmaril.Proofs.Machine.BPF.Translation
