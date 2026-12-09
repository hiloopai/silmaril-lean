module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyParse
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the production operator loop's body, shared by every expression family

`Parse.exprTail`'s loop body as elaborated (`etBody`, `exprTail_eq`), the infix-operator facts it
needs (`bop`, `binOpOf_binTok`, `binBody_nonrot`, `binLvl_ne4`, `binLvl_le`), and the identifier
operand (`IdentEnd`, `frun_operand_param`). Nothing here mentions a tree family. `ExprLoop`
builds the generic item loop on top, and `ArgListParse` builds the argument list.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (range_cons size_of_drop)

/-! ## The loop body -/

theorem binLvl_le (o : Silmaril.Wasm.IntBinOp) (h : isRot o = false) : binLvl o ≤ 10 := by
  cases o <;> simp_all [isRot, binLvl]


abbrev St := Instr Loc × Kind

/-- The infix operator of a non-rotation. -/
def bop : Silmaril.Wasm.IntBinOp → BinOp
  | .add => .add | .sub => .sub | .mul => .mul
  | .div s => .div (some (Convert.signage s)) | .rem s => .rem (Convert.signage s)
  | .and => .and | .or => .or | .xor => .xor | .shl => .shl
  | .shr s => .shr (Convert.signage s)
  | .rotl | .rotr => .add

theorem binOpOf_binTok (o : Silmaril.Wasm.IntBinOp) (h : isRot o = false) :
    binOpOf? (binTok o) = some (binLvl o, bop o) := by
  cases o <;> (try rename_i s; cases s) <;> simp_all [isRot] <;> rfl

theorem binBody_nonrot (o : Silmaril.Wasm.IntBinOp) (h : isRot o = false) (a c : Instr Loc) :
    binBody o a c = Convert.mk (.binOp (Convert.L (bop o)) a c) := by
  cases o <;> (try rename_i s; cases s) <;> simp_all [isRot] <;> rfl

theorem binLvl_ne4 (o : Silmaril.Wasm.IntBinOp) : (binLvl o == 4) = false := by
  cases o <;> rfl

/-- The loop body of `exprTail` at minimum level `p` (not under a dispatch index), as elaborated. -/
def etBody (ts : Array LToken) (n p s : Nat) : Nat → St → P (ForInStep St) :=
  fun _ st => do
    let t ← peekAt ts 0
    match binOpOf? t.tok with
      | some (lvl, op) =>
        if lvl < p then pure (ForInStep.done (st.1, st.2))
        else do
          let _ ← advance ts
          let y1 ← expr ts (n) (lvl + 1) false
          let dl ← spanFrom ts s
          if (lvl == 4) = true then do
              let dl1 ← peek ts
              match binOpOf? dl1 with
                | some (4, _) => do
                  failHere ts "Comparison operators are not associative; add parentheses."
                  pure
                      (ForInStep.yield
                        (mkI (InstrDesc.binOp { desc := op, loc := t.loc } st.1 y1.1) dl,
                          Kind.plain))
                | _ =>
                  pure
                    (ForInStep.yield
                      (mkI (InstrDesc.binOp { desc := op, loc := t.loc } st.1 y1.1) dl, Kind.plain))
            else
              pure
                (ForInStep.yield
                  (mkI (InstrDesc.binOp { desc := op, loc := t.loc } st.1 y1.1) dl, Kind.plain))
      | none =>
        match t.tok with
        | Token.questionmark =>
          if 3 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let y1 ← expr ts (n) 0 false
            let _ ← expect ts Token.colon "':'"
            let y2 ← expr ts (n) 3 false
            let dl ← spanFrom ts s
            pure (ForInStep.yield (mkI (InstrDesc.select st.1 y1.1 y2.1) dl, Kind.plain))
        | Token.as =>
          if 11 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let dl ← peek ts
            match dl with
              | Token.questionmark => do
                let nullable ← accept ts Token.questionmark
                let d ← descOperand ts (n)
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.castDesc st.1 nullable d) dl, Kind.plain))
              | Token.descriptor => do
                let nullable ← accept ts Token.questionmark
                let d ← descOperand ts (n)
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.castDesc st.1 nullable d) dl, Kind.plain))
              | _ => do
                let ct ← castType ts
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.cast st.1 ct) dl, Kind.plain))
        | Token.is =>
          if 11 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let rt ← refType ts
            let dl ← spanFrom ts s
            pure (ForInStep.yield (mkI (InstrDesc.test st.1 rt) dl, Kind.plain))
        | Token.on_ =>
          if 11 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let _ ← expect ts Token.lbracket "'['"
            let hs ← bracketList ts (onClause ts) Token.rbracket
            let dl ← spanFrom ts s
            pure (ForInStep.yield (mkI (InstrDesc.on st.1 hs) dl, Kind.plain))
        | Token.bang =>
          if 13 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let dl ← spanFrom ts s
            pure (ForInStep.yield (mkI (InstrDesc.nonNull st.1) dl, Kind.plain))
        | Token.dot => do
          let _ ← advance ts
          let dl ← accept ts Token.descriptor
          if dl = true then do
              let dl ← spanFrom ts s
              pure (ForInStep.yield (mkI (InstrDesc.getDescriptor st.1) dl, Kind.plain))
            else do
              let x ← ident ts
              let dl ← accept ts Token.equal
              if dl = true then do
                  let y1 ← expr ts (n) 2 false
                  let dl ← spanFrom ts s
                  pure (ForInStep.yield (mkI (InstrDesc.structSet st.1 x y1.1) dl, Kind.plain))
                else do
                  let dl ← spanFrom ts s
                  pure (ForInStep.yield (mkI (InstrDesc.structGet st.1 x) dl, Kind.plain))
        | Token.lparen => do
          let _ ← advance ts
          let args ← argList ts (n)
          let dl ← spanFrom ts s
          pure (ForInStep.yield (mkI (InstrDesc.call st.1 args) dl, Kind.call))
        | Token.lbracket =>
          if false = true then do
            let t2 ← peek2 ts
            if (t2 == Token.quote || t2 == Token.else_) = true then pure (ForInStep.done (st.1, st.2))
              else do
                let _ ← advance ts
                let y1 ← expr ts (n) 0 false
                let _ ← expect ts Token.rbracket "']'"
                let dl ← accept ts Token.equal
                if dl = true then do
                    let y2 ← expr ts (n) 2 false
                    let dl ← spanFrom ts s
                    pure
                        (ForInStep.yield (mkI (InstrDesc.arraySet st.1 y1.1 y2.1) dl, Kind.plain))
                  else do
                    let dl ← spanFrom ts s
                    pure (ForInStep.yield (mkI (InstrDesc.arrayGet st.1 y1.1) dl, Kind.plain))
          else do
            let _ ← advance ts
            let y1 ← expr ts (n) 0 false
            let _ ← expect ts Token.rbracket "']'"
            let dl ← accept ts Token.equal
            if dl = true then do
                let y2 ← expr ts (n) 2 false
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.arraySet st.1 y1.1 y2.1) dl, Kind.plain))
              else do
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.arrayGet st.1 y1.1) dl, Kind.plain))
        | _ => pure (ForInStep.done (st.1, st.2))

theorem exprTail_eq (ts : Array LToken) (n p s : Nat) (lhs : Instr Loc) (k : Kind) :
    exprTail ts (n + 1) p false s lhs k =
      (forIn (List.range' 0 (ts.size + 1)) (lhs, k) (etBody ts n p s) >>= fun a => pure (a.1, a.2)) := by
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  simp only [exprTail, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rfl


/-- Tokens after which an identifier is a plain variable reference. -/
def IdentEnd (v : Token) : Prop := v ≠ .coloncolon ∧ v ≠ .colonequal ∧ v ≠ .sharp

theorem frun_operand_param {ts : Array LToken} {i n : Nat} {x : String} {v : Token}
    {rest : List Token} (h : (KL ts).drop i = .ident x :: v :: rest) (hv : IdentEnd v) :
    ∃ l, frun (operand ts (n + 1)) i = .ok ((mkI (.get ⟨x, l⟩) l, .plain), i + 1) := by
  obtain ⟨s0, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨l, hi⟩ := frun_ident h
  have h1 := fdrop_succ h
  refine ⟨l, ?_⟩
  obtain ⟨h1', h2', h3'⟩ := hv
  simp only [operand, frun_bind, hs0, hpk, htok, hi, frun_peek h1]
  cases v <;> first
    | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h3' | rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop
