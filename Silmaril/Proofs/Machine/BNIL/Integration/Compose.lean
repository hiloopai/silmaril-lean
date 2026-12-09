module

public import Silmaril.Machine.BNIL.Integration.Defs
public import Silmaril.Machine.BNIL.Agreement.Thms
public import Silmaril.Machine.BNIL.Ninja.Thms
import Silmaril.Proofs.Machine.BNIL.Integration.Length
import Silmaril.Proofs.Machine.BNIL.Integration.Put

namespace Silmaril.Machine.BNIL.Integration.Proofs

open Ninja

variable {src ll ml hl : Lift} {l : MemoryLayout}

private theorem emit_lengthLL : lengthLL.emit = Agreement.lengthLL := by
  simp [lengthLL, Routine.emit, Agreement.lengthLL]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem emit_lengthML : lengthML.emit = Agreement.lengthML := by
  simp [lengthML, Routine.emit, Agreement.lengthML]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem emit_lengthHL : lengthHL.emit = Agreement.lengthHL := by
  simp [lengthHL, Routine.emit, Agreement.lengthHL]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem emit_putLL : putLL.emit = Agreement.putLL := by
  simp [putLL, Routine.emit, Agreement.putLL]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem emit_putML : putML.emit = Agreement.putML := by
  simp [putML, Routine.emit, Agreement.putML]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem emit_putHL : putHL.emit = Agreement.putHL := by
  simp [putHL, Routine.emit, Agreement.putHL]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Totality on the source and determinism on the target turn a forward
simulation into equality of finite outcome relations. -/
private theorem reflect {α : Type} {a b : α → Prop}
    (total : ∃ x, a x) (forward : ∀ {x}, a x → b x)
    (unique : ∀ {x y}, b x → b y → x = y) (r : α) : a r ↔ b r := by
  obtain ⟨x, hx⟩ := total
  exact ⟨forward, fun hr => (unique (forward hx) hr) ▸ hx⟩

private theorem forward {c : Invocation} {s : State} {r : Except String (UInt64 × State)}
    (safe : src.safe = true) (valid : l.valid = true) (ran : Exec src l c s r) :
    Agreement.Exec src.emit l c s r := by
  obtain ⟨finite, n, h⟩ := exec_sound safe valid ran
  exact ⟨n, h n (Nat.le_refl _), finite⟩

public theorem length_pair (safe : src.safe = true) (valid : l.valid = true)
    (hp : src.functions[3]? = some lengthLL ∨ src.functions[3]? = some lengthML ∨
      src.functions[3]? = some lengthHL) (tag x sp : UInt64) (s : State) :
    let c := Invocation.mk tag 3 [x, sp]
    ExactPair (Exec src l c s) (Agreement.Exec src.emit l c s) (.ok (Agreement.measured x, s)) := by
  have core : src.emit.functions[3]? = some Agreement.lengthLL ∨
      src.emit.functions[3]? = some Agreement.lengthML ∨
      src.emit.functions[3]? = some Agreement.lengthHL := by
    simp only [Lift.emit, Array.getElem?_map]
    rcases hp with h | h | h <;> simp [h, emit_lengthLL, emit_lengthML, emit_lengthHL]
  intro c r
  have eq := Agreement.length_exec_iff _ _ tag x sp s valid core r
  have total := length_exists src l tag x sp s hp
  exact ⟨(reflect total (forward safe valid) Agreement.exec_unique r).trans eq, eq⟩

public theorem put_pair (safe : src.safe = true) (valid : l.valid = true)
    (hp : src.functions[0]? = some putLL ∨ src.functions[0]? = some putML ∨
      src.functions[0]? = some putHL) (tag addr x sp : UInt64) (s : State) (hx : x ≤ 16383) :
    let c := Invocation.mk tag 0 [addr, x, sp]
    ExactPair (Exec src l c s) (Agreement.Exec src.emit l c s) (Agreement.putShort l tag addr x s) := by
  have core : src.emit.functions[0]? = some Agreement.putLL ∨
      src.emit.functions[0]? = some Agreement.putML ∨
      src.emit.functions[0]? = some Agreement.putHL := by
    simp only [Lift.emit, Array.getElem?_map]
    rcases hp with h | h | h <;> simp [h, emit_putLL, emit_putML, emit_putHL]
  intro c r
  have total := put_exists src l tag addr x sp s hx hp
  obtain ⟨out, ran⟩ := total
  obtain ⟨_, n, h⟩ := exec_sound safe valid ran
  have eq : out = Agreement.putShort l tag addr x s :=
    (h (n + 10) (by omega)).symm.trans (Agreement.put_eq _ _ tag addr x sp s _ (by omega) hx core)
  have target := forward safe valid ran
  have spec : Agreement.Exec src.emit l c s r ↔ r = Agreement.putShort l tag addr x s := by
    rw [← eq]
    exact ⟨fun hr => Agreement.exec_unique hr target, fun e => e.symm ▸ target⟩
  exact ⟨(reflect ⟨out, ran⟩ (forward safe valid) Agreement.exec_unique r).trans spec, spec⟩

public theorem linked_emit (len : LengthLinked ll ml hl) (put : PutLinked ll ml hl) :
    Agreement.Linked ll.emit ml.emit hl.emit := by
  simp only [Agreement.Linked, Lift.emit, Array.getElem?_map, len.1, len.2.1, len.2.2,
    put.1, put.2.1, put.2.2, Option.map_some, emit_lengthLL, emit_lengthML, emit_lengthHL,
    emit_putLL, emit_putML, emit_putHL, and_self, eq_self]

public theorem execs_iff (safe : src.safe = true) (valid : l.valid = true)
    (len : src.functions[3]? = some lengthLL ∨ src.functions[3]? = some lengthML ∨
      src.functions[3]? = some lengthHL)
    (put : src.functions[0]? = some putLL ∨ src.functions[0]? = some putML ∨
      src.functions[0]? = some putHL)
    (cs : List Invocation) (hc : ∀ c ∈ cs, Agreement.Covered c) (s : State)
    (r : Except String RunResult) : Execs src l cs s r ↔ Agreement.Execs src.emit l cs s r := by
  apply reflect _ _ Agreement.execs_unique
  · induction cs generalizing s with
    | nil => exact ⟨_, .nil⟩
    | cons c cs ih =>
      have head : ∃ out, Exec src l c s out := by
        cases hc c (by simp) with
        | length tag x sp => exact length_exists src l tag x sp s len
        | put tag addr x sp small => exact put_exists src l tag addr x sp s small put
      obtain ⟨(_ | ⟨x, mid⟩), ran⟩ := head
      · exact ⟨_, .fault ran⟩
      · obtain ⟨_, tail⟩ := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha)) mid
        exact ⟨_, .cons ran tail⟩
  · intro out ran
    obtain ⟨finite, n, h⟩ := execs_sound safe valid ran
    exact ⟨n, h n (Nat.le_refl _), finite⟩

end Silmaril.Machine.BNIL.Integration.Proofs
