module

public import Silmaril.Wasm.Wax.Full.Parse.Alias.Thms
import Silmaril.Wasm.Wax.Full.LexInt.Steps.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias.Trivia

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Alias
open Silmaril.Wasm.Wax.Full.LexInt.Steps

variable {a : Array Char} {i w : Nat} {cs : List Char} {ts : List LToken}

public theorem gap (hi : i ≤ a.size) (h : a.toList.drop i = spaces w ++ cs)
    (hs : cs.head? ≠ some ' ') (ht : cs.head? ≠ some '\t') (hw : i < i+w) :
    Lex.best a i = some (.white, i+w-i) := by
  have pre : (a.toList.take i).length = i := by simp [hi]
  have split : a.toList = a.toList.take i ++ List.replicate w ' ' ++ cs := by
    rw [List.append_assoc, ← spaces, ← h, List.take_append_drop]
  simpa [pre] using spaces_rule (by omega) split hs ht

public theorem winners_eof (hi : i ≤ a.size) (h : a.toList.drop i = spaces w) :
    Winners a i [⟨.eof, ⟨i+w, i+w⟩⟩] := by
  have len := congrArg List.length h
  simp [spaces] at len
  refine ⟨gap (cs := []) hi (by simpa using h) (by simp) (by simp), ?_, trivial⟩
  simpa [rule] using end_rule (cs := a) (i := i+w) (by omega)

public theorem winners_semi (hi : i ≤ a.size) (h : a.toList.drop i = spaces w ++ ';' :: cs) :
    Winners a i (⟨.semi, ⟨i+w, i+w+1⟩⟩ :: ts) ↔ Winners a (i+w+1) ts := by
  have hit : a[i+w]? = some ';' := by
    rw [← Array.getElem?_toList, ← List.getElem?_drop, h]
    simp [spaces]
  exact ⟨fun hw => hw.2.2, fun hw =>
    ⟨gap hi h (by simp) (by simp), by simpa [rule] using semi_rule hit, hw⟩⟩

public theorem winners_empty (g : Source i cs ts []) (hi : i ≤ a.size)
    (h : a.toList.drop i = cs) : Winners a i ts := by
  generalize he : ([] : Module Loc) = fs at g
  induction g with
  | eof => exact winners_eof hi h
  | semi i w _ ih =>
    apply (winners_semi hi h).2
    have len := congrArg List.length h
    simp [spaces] at len
    apply ih (by omega) _ he
    rw [Nat.add_assoc, ← List.drop_drop, h, ← List.drop_drop]
    simp [spaces]
  | decl => cases he

/-- Accumulate leading spaces until a semicolon or EOF completes a constructor. -/
private theorem source (h : ∀ c ∈ cs, c = ' ' ∨ c = ';') (i w : Nat) :
    ∃ ts, Source i (spaces w ++ cs) ts [] := by
  induction cs generalizing i w with
  | nil => exact ⟨_, by simpa using Source.eof i w⟩
  | cons c cs ih =>
    have rest := ih (fun d hd => h d (by simp [hd]))
    rcases h c (by simp) with rfl | rfl
    · simpa [spaces, List.replicate_succ'] using rest i (w+1)
    · obtain ⟨ts, g⟩ := rest (i+w+1) 0
      exact ⟨_, Source.semi i w g⟩

public theorem parseString_empty {s : String} (h : ∀ c ∈ s.toList, c = ' ' ∨ c = ';') :
    parseString s = .ok [] := by
  obtain ⟨ts, g⟩ := source h 0 0
  exact parseString_of_winners g (winners_empty g (by simp) (by simp [spaces]))

public theorem parseBytes_empty {b : ByteArray} (h : ∀ v ∈ b.data.toList, v = 32 ∨ v = 59) :
    parseBytes b = .ok [] := by
  let cs := b.data.toList.map (fun v => if v = 32 then ' ' else ';')
  have chars : ∀ c ∈ cs, c = ' ' ∨ c = ';' := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    split <;> simp
  have bytes : b.data.toList = cs.map (fun c => c.toNat.toUInt8) := by
    simp only [cs, List.map_map]
    conv => lhs; rw [← List.map_id b.data.toList]
    apply List.map_congr_left
    intro v hv
    rcases h v hv with rfl | rfl <;> decide
  obtain ⟨ts, g⟩ := source chars 0 0
  exact parseBytes_of_winners g bytes (winners_empty g (by simp) (by simp))

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias.Trivia
