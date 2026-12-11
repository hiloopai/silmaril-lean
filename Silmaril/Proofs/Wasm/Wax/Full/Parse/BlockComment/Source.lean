module

public import Silmaril.Wasm.Wax.Full.Parse.BlockComment.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Step

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Fields
open Silmaril.Wasm.Wax.Full.Parse.BlockComment

variable {src : LexSource} {i j : Nat} {xs : List LToken} {b : ByteArray} {cs rest : List Char}

public theorem append {k : Nat} {ys : List LToken} (left : Steps src i j xs)
    (right : Steps src j k ys) : Steps src i k (xs ++ ys) := by
  induction left with
  | done => exact right
  | skip lt hit _ ih => exact .skip lt hit (ih right)
  | emit lt ne hit _ ih => exact .emit lt ne hit (ih right)

private theorem le (steps : Steps src i j xs) : i ≤ j := by induction steps <;> omega

/-- Each productive step spends one iteration and advances at least one scalar.
There is still an iteration for the terminal step, even at the final cursor. -/
private theorem run (steps : Steps src i j xs) (n : Nat) (enough : j < i+n) (acc : Array LToken) :
    ∃ m, Lex.run src n i acc = Lex.run src (m+1) j (acc ++ xs.toArray) := by
  induction steps generalizing n acc with
  | done =>
    cases n with
    | zero => omega
    | succ n => exact ⟨n, by simp⟩
  | skip _ hit more ih =>
    cases n with
    | zero => have := le more; omega
    | succ n =>
      obtain ⟨m,eq⟩ := ih n (by omega) acc
      exact ⟨m, by simp [Lex.run, hit, bind, Except.bind, eq]⟩
  | @emit _ _ _ t _ _ ne hit more ih =>
    cases n with
    | zero => have := le more; omega
    | succ n =>
      obtain ⟨m,eq⟩ := ih n (by omega) (acc.push t)
      refine ⟨m, ?_⟩
      simp [Lex.run, hit, bind, Except.bind, ne, ← Array.append_singleton, Array.append_assoc] at eq ⊢
      exact eq

private theorem consume (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (steps : Steps (source cs) 0 i xs) (bound : i ≤ cs.length) :
    (∃ m, lex b = Lex.run (source cs) (m+1) i xs.toArray) ∧
    (source cs).loc (source cs).chars.size (source cs).chars.size = ⟨b.size,b.size⟩ := by
  have fst (cs : List Char) (n : Nat) : (indexed n cs).map Prod.fst = cs := by
    induction cs generalizing n with
    | nil => rfl
    | cons c cs ih => simp [indexed, ih]
  have len : (indexed 0 cs).length = cs.length := by simpa using congrArg List.length (fst cs 0)
  have size : b.size = (cs.flatMap String.utf8EncodeChar).length := by
    simpa using congrArg List.length h
  obtain ⟨m,eq⟩ := run steps (cs.length+2) (by omega) #[]
  refine ⟨⟨m, ?_⟩, ?_⟩
  · simpa [lex, decode_eq h, bind, Except.bind, fst, len, size, source] using eq
  · simp [source, LexSource.loc, LexSource.off, len, size]

public theorem lex_eq (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (steps : Steps (source cs) 0 cs.length xs)
    (eof : Lex.best cs.toArray cs.length = some (.eof,0)) :
    lex b = .ok (xs ++ [LToken.mk .eof ⟨b.size,b.size⟩]).toArray := by
  obtain ⟨⟨m,eq⟩,loc⟩ := consume h steps (Nat.le_refl _)
  have endLoc : (source cs).loc cs.length cs.length = ⟨b.size,b.size⟩ := by
    simpa only [source, List.size_toArray] using loc
  change Lex.best (source cs).chars cs.length = _ at eof
  rw [eq, Lex.run]
  simp [Lex.step, eof, endLoc, bind, Except.bind]

public theorem lex_error (h : b.data.toList = cs.flatMap String.utf8EncodeChar)
    (steps : Steps (source cs) 0 i xs) (openAt : cs.drop i = '/' :: '*' :: rest)
    (bad : ¬ ∃ part tail, Closes 0 part ∧ rest = part ++ tail) :
    lex b = .error ⟨⟨b.size,b.size⟩, "Malformed comment."⟩ := by
  have len := congrArg List.length openAt
  simp at len
  obtain ⟨⟨m,eq⟩,loc⟩ := consume h steps (by omega)
  have err := malformed (src := source cs) (i := i) (by simpa [source] using openAt) bad
  rw [eq, Lex.run, err]
  simp [LexSource.err, loc, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment
