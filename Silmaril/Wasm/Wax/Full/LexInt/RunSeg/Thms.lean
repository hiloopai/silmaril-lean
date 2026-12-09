module

public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg

/-! # Composing run segments

A single production step that emits a non-`eof` token, or skips trivia, is a one-step segment
(`tok`, `skip`). Segments chain end to start (`seq`, with the meeting index allowed two
spellings). `finish` closes a segment that reaches the end of input with the production `eof`
step: the run then returns the segment's kinds followed by `eof`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt.RunSeg

open Silmaril.Wasm.Wax.Full

variable {src : LexSource}

theorem refl (i : Nat) : RunSeg src i i 0 [] := Proofs.Wasm.Wax.Full.LexInt.RunSeg.refl i

theorem tok {i j : Nat} {lt : LToken} (hs : Lex.step src i = .ok (some lt, j)) (hij : i < j)
    (hne : lt.tok ≠ .eof) : RunSeg src i j 1 [lt.tok] :=
  Proofs.Wasm.Wax.Full.LexInt.RunSeg.tok hs hij hne

theorem skip {i j : Nat} (hs : Lex.step src i = .ok (none, j)) (hij : i < j) :
    RunSeg src i j 1 [] :=
  Proofs.Wasm.Wax.Full.LexInt.RunSeg.skip hs hij

/-- Chain two segments; the meeting index may be spelled differently on each side. -/
theorem seq {i j j' k n m : Nat} {ks ks' : List Token} (h1 : RunSeg src i j n ks)
    (h2 : RunSeg src j' k m ks') (e : j = j') : RunSeg src i k (n + m) (ks ++ ks') :=
  Proofs.Wasm.Wax.Full.LexInt.RunSeg.trans h1 (e ▸ h2)

theorem congr {i j n i' j' n' : Nat} {ks ks' : List Token} (h : RunSeg src i j n ks)
    (hi : i = i') (hj : j = j') (hn : n = n') (hk : ks = ks') : RunSeg src i' j' n' ks' := by
  subst hi hj hn hk; exact h

/-- A segment that reaches the end of input, closed by the production `eof` step. -/
theorem finish {i j n : Nat} {ks : List Token} (h : RunSeg src i j n ks)
    (hend : j = src.chars.size) (f : Nat) :
    ∃ ts : Array LToken, Lex.run src (f + 1 + n) i #[] = .ok ts ∧
      ts.toList.map (·.tok) = ks ++ [.eof] :=
  Proofs.Wasm.Wax.Full.LexInt.RunSeg.finish h hend f

end Silmaril.Wasm.Wax.Full.LexInt.RunSeg
