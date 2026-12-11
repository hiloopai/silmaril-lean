module

public import Silmaril.Wasm.Wax.Full.Parse.Fields.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Utf8
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Quoted

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Fields

private theorem fst (cs : List Char) (i : Nat) : (indexed i cs).map Prod.fst = cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [indexed, ih]

private theorem le {src : LexSource} {i : Nat} {ts : List LToken} (g : Lexemes src i ts) :
    i ≤ src.chars.size := by
  induction g with
  | quoted q _ ih => exact Nat.le_trans (Nat.le_of_lt (progress q)) ih
  | _ => omega

private theorem scan {src : LexSource} {i : Nat} {ts : List LToken}
    (g : Lexemes src i ts) (n : Nat) (enough : src.chars.size < i+n) (acc : Array LToken) :
    Lex.run src n i acc = .ok (acc.toList ++ ts ++
      [LToken.mk .eof (src.loc src.chars.size src.chars.size)]).toArray := by
  have bound := le g
  induction g generalizing n acc with
  | eof he hw =>
    subst_vars
    cases n with
    | zero => omega
    | succ n => simp [Lex.run, Lex.step, hw, bind, Except.bind, ← Array.toList_push]
  | skip hr pos hw rest ih =>
    cases n with
    | zero => omega
    | succ n =>
      have next := ih n (by omega) acc (le rest)
      rcases hr with rfl | rfl | rfl <;> simp [Lex.run, Lex.step, hw, bind, Except.bind, next]
  | fixed ne pos hw rest ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp [Lex.run, Lex.step, hw, bind, Except.bind, ne, ih n (by omega) _ (le rest)]
  | ident pos hw valid rest ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Lex.run, Lex.step, hw, valid, bind, Except.bind]
      simp [LexSource.text, ih n (by omega) _ (le rest)]
  | @quoted _ _ t _ q rest ih =>
    have ne : t ≠ .eof := by cases q <;> simp
    have := progress q
    cases n with
    | zero => omega
    | succ n => simp [Lex.run, quoted q, ne, bind, Except.bind, ih n (by omega) _ (le rest)]
  | int pos hw rest ih | float pos hw rest ih =>
    cases n with
    | zero => omega
    | succ n => simp [Lex.run, Lex.step, hw, bind, Except.bind, ih n (by omega) _ (le rest)]

public theorem lex_eq {cs : List Char} {ts : List LToken} {b : ByteArray}
    (h : b.data.toList = cs.flatMap String.utf8EncodeChar) (g : Lexemes (source cs) 0 ts) :
    lex b = .ok (ts ++ [LToken.mk .eof ⟨b.size,b.size⟩]).toArray := by
  have len : (indexed 0 cs).length = cs.length := by simpa using congrArg List.length (fst cs 0)
  have size := congrArg List.length h
  simp only [Array.length_toList] at size
  change b.size = _ at size
  have step := scan g (cs.length+2) (by simp [source]) #[]
  have endLoc : (source cs).loc (source cs).chars.size (source cs).chars.size = ⟨b.size,b.size⟩ := by
    simp [source, LexSource.loc, LexSource.off, len, size]
  rw [endLoc] at step
  simp [lex, decode h, bind, Except.bind, fst, len, size, source] at step ⊢
  exact step

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields
