module

public import Silmaril.Machine.BPF.Verifier.Defs

public section

namespace Silmaril.Proofs.Machine.BPF.Verifier.Fragment
open Silmaril.Machine.BPF.Verifier Silmaril.Machine.BPF.Verifier.Fragment

variable {a : Shape} {s : State}

private theorem start (input : Word) : Covers entry (initial input) := by
  refine ⟨rfl, rfl, ?_, by simp [entry]⟩
  intro i
  by_cases fp : i = 10
  · simp [initial, Shape.read, fp, Value.kind]
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      simp [initial, Shape.read, fp, entry, Value.kind]
      change (List.replicate 8 Kind.unset)[i]?.getD .unset = .unset
      rw [List.getElem?_replicate]
      split <;> rfl

private theorem branch (h : Covers a s) (pc : Int) :
    Covers { a with pc } { s with pc } :=
  ⟨rfl, h.size, h.regs, h.written⟩

private theorem write (h : Covers a s) (dst : Dst) (v : Value) :
    Covers (a.write dst v.kind) (s.write dst v) := by
  refine ⟨by simp [Shape.write, State.write, h.pc], by simp [Shape.write, h.size], ?_, h.written⟩
  intro i
  by_cases hi : i = dst.val
  · subst i
    have hlt : dst.val < a.regs.length := by rw [h.size]; exact dst.isLt
    have hfp : dst.val ≠ 10 := Nat.ne_of_lt dst.isLt
    simp [Shape.read, Shape.write, State.write, hfp, hlt]
  · simpa [Shape.read, Shape.write, State.write, hi, Ne.symm hi] using h.regs i

private theorem store (h : Covers a s) (i : Int) (w : Word) :
    Covers (a.store i) (s.store i w) := by
  refine ⟨by simp [Shape.store, State.store, h.pc], h.size, h.regs, ?_⟩
  intro j hj
  by_cases he : j = i
  · exact ⟨w, by simp [State.store, he]⟩
  have old : j ∈ a.written := by
    simp only [Shape.store] at hj
    split at hj <;> simpa [he] using hj
  simpa [State.store, he] using h.written j old

/-- A successful analysis covers any continuation of the concrete instruction. -/
private def Simulates (bs : List Shape) : Outcome → Prop
  | .fault => False
  | .next t => ∃ b ∈ bs, Covers b t
  | .halt _ => True

private theorem writeNext (h : Covers a s) (dst : Dst) (v : Value) :
    Simulates [a.write dst v.kind] (.next (s.write dst v)) :=
  ⟨_, .head _, write h dst v⟩

private theorem analyze_sound (h : Covers a s) (insn : Insn) {bs : List Shape}
    (ok : analyze a insn = some bs) : Simulates bs (eval s insn) := by
  cases insn with
  | movImm dst imm =>
    cases ok
    exact writeNext h dst (.scalar _)
  | mov dst src =>
    simp only [analyze, h.regs, eval] at ok ⊢
    cases e : s.regs src.val <;> simp [e, Value.kind] at ok
    case scalar w => subst bs; exact writeNext h dst (.scalar w)
    case frame x => subst bs; exact writeNext h dst (.frame x)
    case context => subst bs; exact writeNext h dst .context
  | addImm dst imm =>
    simp only [analyze, h.regs, eval] at ok ⊢
    cases e : s.regs dst.val <;> simp [e, Value.kind] at ok
    case scalar w => subst bs; exact writeNext h dst (.scalar _)
    case frame x =>
      obtain ⟨valid, rfl⟩ := ok
      simp only [valid, ↓reduceIte]
      exact writeNext h dst (.frame _)
  | store base off src =>
    simp only [analyze, h.regs, eval] at ok ⊢
    cases eb : s.regs base.val <;> simp [eb, Value.kind] at ok
    cases es : s.regs src.val <;> simp [es] at ok
    obtain ⟨valid, rfl⟩ := ok
    simp only [valid, ↓reduceIte]
    exact ⟨_, .head _, store h _ _⟩
  | load dst base off =>
    simp only [analyze, h.regs, eval] at ok ⊢
    cases e : s.regs base.val <;> simp [e, Value.kind] at ok
    case context =>
      obtain ⟨valid, rfl⟩ := ok
      simp only [valid]
      exact writeNext h dst (.scalar _)
    case frame x =>
      obtain ⟨⟨valid, written⟩, rfl⟩ := ok
      obtain ⟨w, hw⟩ := h.written _ written
      simp only [valid, hw, ↓reduceIte]
      exact writeNext h dst (.scalar w)
  | ja off =>
    cases ok
    simp only [eval, h.pc]
    exact ⟨_, .head _, branch h _⟩
  | jeqImm src imm off =>
    simp only [analyze, h.regs, eval] at ok ⊢
    cases e : s.regs src.val <;> simp [e, Value.kind, h.pc] at ok
    subst bs
    dsimp only
    split
    · exact ⟨_, .head _, branch h _⟩
    · exact ⟨_, .tail _ (.head _), branch h _⟩
  | exit =>
    simp only [analyze, h.regs, eval] at ok ⊢
    cases e : s.regs 0 <;> simp [e, Value.kind] at ok
    trivial

theorem models (p : Program) : Models (system p) Covers entry (transfer p) := by
  constructor
  · rintro _ ⟨w, rfl⟩
    exact start w
  · intro a s bs h ok
    simp only [transfer, h.pc] at ok
    cases e : fetch p s.pc with
    | none => simp [e] at ok
    | some insn =>
      simp only [e, Option.bind_some] at ok
      have sim := analyze_sound h insn ok
      simp only [system, exec, e]
      cases result : eval s insn <;> simp_all [Simulates]

end Silmaril.Proofs.Machine.BPF.Verifier.Fragment
