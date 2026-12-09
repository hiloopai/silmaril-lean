module

public import Silmaril.Proofs.Machine.BPF.PlatformTranslation.Layout
public import Silmaril.Machine.BPF.Translation.Thms

@[expose] public section
namespace Silmaril.Proofs.Machine.BPF.PlatformTranslation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.PlatformTranslation
open Silmaril.Machine.BPF.Extended
variable {σ : Type}

theorem lower_single (pc : Nat) (d : Nat → Nat) (i : ISA.Classic.Insn) :
    ∀ j ∈ lower pc d i, j.slots = 1 := by
  cases hp : Translation.usesPacket i
  · rw [core_lower _ _ _ hp]
    intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    have h := Translation.lower_single d i a ha
    cases a <;> first | rfl | exact h
  · cases i <;> simp [Translation.usesPacket] at hp <;>
      simp [lower, Translation.mov, ISA.Extended.Insn.slots]

theorem code_single (p : List ISA.Classic.Insn) : ∀ j ∈ emit p, j.slots = 1 := by
  have body (pc : Nat) : ∀ j ∈ (blocks pc p).flatten, j.slots = 1 := by
    induction p generalizing pc with
    | nil => simp [blocks]
    | cons i is ih =>
      simp only [blocks, List.flatten_cons, List.mem_append]
      exact fun j h => h.elim (lower_single _ _ _ j) (ih _ j)
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · simp [prologue, Translation.prologue] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · exact body _ _ h

private theorem fetch_single (code : List Symbolic) (hc : ∀ j ∈ code, j.slots = 1) (n : Nat) :
    fetch code ↑n = code[n]? := by
  induction code generalizing n with
  | nil => rfl
  | cons i is ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have h := ih (fun j hj => hc j (by simp [hj])) n
      simp [fetch, hc i (by simp), h, show (n : Int) + 1 ≠ 0 by omega]
      omega

def Located (q : List Symbolic) (base : Int) (b : List Symbolic) : Prop :=
  ∀ (n : Nat) (i : Symbolic), b[n]? = some i → fetch q (base + n) = some i

theorem located (pre b post : List Symbolic) (hc : ∀ j ∈ pre ++ b ++ post, j.slots = 1) :
    Located (pre ++ b ++ post) pre.length b := by
  intro n i hi
  obtain ⟨hn, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← Int.natCast_add, fetch_single _ hc]
  simp [List.getElem?_append, hn, he]

def edge (cfg : Config) (e : Classic.Env) (t : State σ) : Symbolic → StepResult σ
  | .core i => coreStep cfg i t
  | .helper id => resume t (host e 0 (request (.inl id) t))
  | .kfunc j => j.elim

def Visits (cfg : Config) (e : Classic.Env) (base : Int) (b : List Symbolic)
    (post : StepResult σ → Prop) : List Nat → StepResult σ → Prop
  | [], t => post t
  | _ :: _, .stop why t => post (.stop why t)
  | n :: ns, .next t =>
    t.pc = base + n ∧ match b[n]? with
      | none => False
      | some i => Visits cfg e base b post ns (edge cfg e t i)

variable {cfg : Config} {e : Classic.Env} {base : Int} {post : StepResult σ → Prop}
  {ns : List Nat} {r : StepResult σ}

theorem visits_core {b : List ISA.Extended.Core} (h : Translation.Visits cfg base b post ns r) :
    Visits cfg e base (b.map .core) post ns r := by
  induction ns generalizing r with
  | nil => exact h
  | cons n ns ih =>
    cases r with
    | stop _ _ => exact h
    | next t =>
      obtain ⟨pc, path⟩ := h
      refine ⟨pc, ?_⟩
      cases hi : b[n]? with
      | none => simp [hi] at path
      | some i =>
        rw [hi] at path
        simpa [hi, edge] using ih path

def Finishes (cfg : Config) (e : Classic.Env) (q : List Symbolic) (v : Word) (bound : Nat) :
    StepResult σ → Prop
  | .stop why _ => why = .exit v
  | .next t => ∀ fuel, bound ≤ fuel → (run cfg q (host e) fuel t).reason? = some (.exit v)

theorem visits_run {b q : List Symbolic} {v : Word} {k : Nat}
    (loc : Located q base b) (done : ∀ r, post r → Finishes cfg e q v k r)
    (path : Visits cfg e base b post ns r) : Finishes cfg e q v (ns.length + k) r := by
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
        have eq : step cfg q (host e 0) t = edge cfg e t i := by
          simp only [step, dispatch, pc, loc n i hi]
          cases i with
          | core _ | helper _ => rfl
          | kfunc j => exact j.elim
        intro fuel hf
        cases fuel with
        | zero => simp at hf
        | succ fuel =>
          rw [run, eq]
          cases hs : edge cfg e t i with
          | stop why u =>
            rw [hs] at rest
            exact congrArg some rest
          | next u =>
            rw [hs] at rest
            exact rest fuel (by simp only [List.length_cons] at hf; omega)

end Silmaril.Proofs.Machine.BPF.PlatformTranslation
