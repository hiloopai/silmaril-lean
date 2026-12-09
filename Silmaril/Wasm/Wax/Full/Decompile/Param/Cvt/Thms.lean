module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Cvt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IntUn.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCvt

@[expose] public section

/-! # Numeric conversions: production reification

A conversion `.convert c` on a reified operand of type `c.source` is reified at type `c.target`
(`reifiesW_cvt`, `reifiesP_cvt`), for every `ConvertOp` `c`. The statements are about production's
own functions:
* **validation (`checkSeq`):** production types it `[c.source] → [c.target]`, with no other guard
  (`checkInstr_convert`). An operand of any other numeric type makes validation fail
  (`checkInstr_convert_mismatch`, `checkSeq_cvt_mismatch`);
* **fold (`Fold.foldSeq Stack.oracle`):** one node over the operand's tree;
* **conversion (`Convert.term`):** production's hazard cut through `unPre`/`unArg`, with the
  expression `cvtWax` (`node_cvt`).

**What `cvtWax` does and does not check.** `cvtWax` is defined through production's table
`Convert.convert`. So these theorems reuse that table and do not independently verify its contents.
They show only that production's node, fold, validation and cut agree with it. The wrap/extend
facts below (`cvtWax_wrap`, `cvtWax_extend`) pin those table entries to concrete casts, checked
by evaluation.

**Hoisting.**
* A cast result is `Convert.foldable` (`foldable_cvt_cast`), so an enclosing conversion or
  integer unary operator hoists it (`exWrapExtend`, `exWrapClz`).
* A method result (`to_bits`, `from_bits`) is not foldable (`foldable_cvt_method`) and stays
  inline (`exToBitsWrap`).
* A literal operand is hoisted (`exExtendLit`).

These are structural claims about production validation, the typed fold and conversion only.
There is no semantic preservation and no text or byte round trip. The module-level profile that
includes conversions is `XTrees` (`XTree.cvt`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full

/-- **Production validation of a conversion**: `[c.source] → [c.target]`. -/
theorem checkInstr_convert (C : Context) (S : List CValType) (c : Silmaril.Wasm.ConvertOp) :
    checkInstr atomC tyOkC C (S ++ [Ty.num c.source]) (.convert c) =
      some (.normal 1 [] [Ty.num c.target]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CvtP.checkInstr_convert C S c

/-- **On an operand of another numeric type, production validation fails.** -/
theorem checkInstr_convert_mismatch (C : Context) (S : List CValType)
    (c : Silmaril.Wasm.ConvertOp) (nt : Silmaril.Wasm.NumType) (h : nt ≠ c.source) :
    checkInstr atomC tyOkC C (S ++ [Ty.num nt]) (.convert c) = none :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CvtP.checkInstr_convert_mismatch C S c nt h

/-- **Production's node is `cvtWax`.** -/
theorem node_cvt (tys : List Silmaril.Wasm.SubType) (d : Nat) (c : Silmaril.Wasm.ConvertOp)
    (a : Instr Loc) : Convert.node tys d (.convert c) [a] [] = .ok (cvtWax c a, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CvtP.node_cvt tys d c a

/-- A cast result is `Convert.foldable`. -/
theorem foldable_cvt_cast (c : Silmaril.Wasm.ConvertOp) (a : Instr Loc) (t : CastType)
    (h : Convert.convert c = .inl t) : Convert.foldable (cvtWax c a) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CvtP.foldable_cvt_cast c a t h

/-- A method result is not `Convert.foldable`. -/
theorem foldable_cvt_method (c : Silmaril.Wasm.ConvertOp) (a : Instr Loc) (m : String)
    (h : Convert.convert c = .inr m) : Convert.foldable (cvtWax c a) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CvtP.foldable_cvt_method c a m h

/-- **A conversion on an operand with writes is reified**, with production's hazard cut. -/
theorem reifiesW_cvt {C : Context} (c : Silmaril.Wasm.ConvertOp) {ca : List Silmaril.Wasm.Instr}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)} {wa : Instr Loc}
    (ha : ReifiesW C ca c.source ws xa pa wa) :
    ReifiesW C (ca ++ [.convert c]) c.target ws (.node (Fold.head (.convert c)) 0 [xa] [])
      (unPre pa wa) (cvtWax c (unArg wa)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CvtP.reifiesW_cvt c ha

/-- **A conversion on a prefixed operand is reified.** -/
theorem reifiesP_cvt {C : Context} (c : Silmaril.Wasm.ConvertOp) {ca : List Silmaril.Wasm.Instr}
    {xa : Fold.Term} {pa : List (Instr Loc)} {wa : Instr Loc}
    (ha : ReifiesP C ca c.source xa pa wa) :
    ReifiesP C (ca ++ [.convert c]) c.target (.node (Fold.head (.convert c)) 0 [xa] [])
      (unPre pa wa) (cvtWax c (unArg wa)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CvtP.reifiesP_cvt c ha

/-- **A conversion after a reified operand of the wrong type fails production validation.** -/
theorem checkSeq_cvt_mismatch {C : Context} (c : Silmaril.Wasm.ConvertOp)
    {nt : Silmaril.Wasm.NumType} (h : nt ≠ c.source) {ca : List Silmaril.Wasm.Instr}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)} {wa : Instr Loc}
    (ha : ReifiesW C ca nt ws xa pa wa) (S : List CValType) (g : Option (List CValType))
    (rest : List Silmaril.Wasm.Instr) :
    checkSeq atomC tyOkC C S false g (ca ++ [.convert c] ++ rest) = none :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CvtP.checkSeq_cvt_mismatch c h ha S g rest

/-! ## Wrap and extend: concrete table entries -/

/-- `i32.wrap_i64` is the cast `a as i32`. -/
theorem cvtWax_wrap (a : Instr Loc) : cvtWax .wrap a = Convert.mk (.cast a (.valtype .i32)) :=
  rfl

/-- `i64.extend_i32_s` and `i64.extend_i32_u` are the casts `a as i64_s` and `a as i64_u`. -/
theorem cvtWax_extend (a : Instr Loc) :
    cvtWax (.extend .signed) a = Convert.mk (.cast a (.signedtype .i64 .signed false)) ∧
      cvtWax (.extend .unsigned) a = Convert.mk (.cast a (.signedtype .i64 .unsigned false)) :=
  ⟨rfl, rfl⟩

/-- The types of wrap and extend. -/
theorem wrap_extend_types :
    Silmaril.Wasm.ConvertOp.wrap.source = .int .i64 ∧
      Silmaril.Wasm.ConvertOp.wrap.target = .int .i32 ∧
      ∀ s, (Silmaril.Wasm.ConvertOp.extend s).source = .int .i32 ∧
        (Silmaril.Wasm.ConvertOp.extend s).target = .int .i64 :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Kernel-checked instances -/

/-- A context with an `i32` local 0, an `i64` local 1 and an `f64` local 2, all initialized. -/
def exCtxC : Context :=
  { locals := [⟨.set, Ty.num (.int .i32)⟩, ⟨.set, Ty.num (.int .i64)⟩,
    ⟨.set, Ty.num (.float .f64)⟩] }

/-- `x_k` as a Wax expression. -/
def cx (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))

/-- **Wrap, inline**: `i32.wrap_i64 x_1` is `x_1 as i32`. -/
theorem exWrap : ∃ x, ReifiesP exCtxC [.localGet ⟨⟨1, by decide⟩⟩, .convert .wrap]
    (.int .i32) x [] (Convert.mk (.cast (cx 1) (.valtype .i32))) :=
  ⟨_, reifiesP_cvt .wrap
    (reifiesP_of_reifies (reifies_local exCtxC 1 (by decide) (.int .i64) rfl))⟩

/-- **Extend, inline**: `i64.extend_i32_s x_0` is `x_0 as i64_s`, and `i64.extend_i32_u x_0` is
`x_0 as i64_u`. -/
theorem exExtend :
    (∃ x, ReifiesP exCtxC [.localGet ⟨⟨0, by decide⟩⟩, .convert (.extend .signed)]
      (.int .i64) x [] (Convert.mk (.cast (cx 0) (.signedtype .i64 .signed false)))) ∧
    (∃ x, ReifiesP exCtxC [.localGet ⟨⟨0, by decide⟩⟩, .convert (.extend .unsigned)]
      (.int .i64) x [] (Convert.mk (.cast (cx 0) (.signedtype .i64 .unsigned false)))) :=
  ⟨⟨_, reifiesP_cvt (.extend .signed)
      (reifiesP_of_reifies (reifies_local exCtxC 0 (by decide) (.int .i32) rfl))⟩,
   ⟨_, reifiesP_cvt (.extend .unsigned)
      (reifiesP_of_reifies (reifies_local exCtxC 0 (by decide) (.int .i32) rfl))⟩⟩

/-- **Hoisted literal**: `i64.extend_i32_s 5` gives the statement `5`, then `_ as i64_s`. -/
theorem exExtendLit : ∃ x, ReifiesP exCtxC [.intConst .i32 5, .convert (.extend .signed)]
    (.int .i64) x [litWax .i32 5]
    (Convert.mk (.cast Convert.hole (.signedtype .i64 .signed false))) :=
  ⟨_, reifiesP_cvt (.extend .signed) (reifiesP_of_reifies (reifies_int exCtxC .i32 5))⟩

/-- **A cast hoisted by an enclosing conversion**: `i64.extend_i32_s (i32.wrap_i64 x_1)` gives the
statement `x_1 as i32`, then `_ as i64_s`. -/
theorem exWrapExtend : ∃ x, ReifiesP exCtxC
    [.localGet ⟨⟨1, by decide⟩⟩, .convert .wrap, .convert (.extend .signed)] (.int .i64) x
    [Convert.mk (.cast (cx 1) (.valtype .i32))]
    (Convert.mk (.cast Convert.hole (.signedtype .i64 .signed false))) :=
  ⟨_, reifiesP_cvt (.extend .signed) (reifiesP_cvt .wrap
    (reifiesP_of_reifies (reifies_local exCtxC 1 (by decide) (.int .i64) rfl)))⟩

/-- **A cast hoisted by an enclosing integer unary operator**: `i32.clz (i32.wrap_i64 x_1)` gives
the statement `x_1 as i32`, then `_.clz()`. -/
theorem exWrapClz : ∃ x, ReifiesP exCtxC
    [.localGet ⟨⟨1, by decide⟩⟩, .convert .wrap, .intUnOp .i32 .clz] (.int .i32) x
    [Convert.mk (.cast (cx 1) (.valtype .i32))] (Convert.method "clz" Convert.hole []) :=
  ⟨_, reifiesP_iunop .clz rfl (reifiesP_cvt .wrap
    (reifiesP_of_reifies (reifies_local exCtxC 1 (by decide) (.int .i64) rfl)))⟩

/-- **A method result stays inline**: `i32.wrap_i64 (i64.reinterpret_f64 x_2)` is
`x_2.to_bits() as i32`, with no statements. -/
theorem exToBitsWrap : ∃ x, ReifiesP exCtxC
    [.localGet ⟨⟨2, by decide⟩⟩, .convert (.reinterpretInt .f64), .convert .wrap]
    (.int .i32) x
    [] (Convert.mk (.cast (Convert.method "to_bits" (cx 2) []) (.valtype .i32))) :=
  ⟨_, reifiesP_cvt .wrap (reifiesP_cvt (.reinterpretInt .f64)
    (reifiesP_of_reifies (reifies_local exCtxC 2 (by decide) (.float .f64) rfl)))⟩

/-- **Width mismatch is rejected**: `i32.wrap_i64` needs an `i64` operand, so production validation
of `x_0; i32.wrap_i64` (with `x_0 : i32`) against `i32` fails. -/
theorem exWrapMismatch :
    checkSeq atomC tyOkC exCtxC [] false (some [Ty.num (.int .i32)])
      [.localGet ⟨⟨0, by decide⟩⟩, .convert .wrap] = none :=
  checkSeq_cvt_mismatch .wrap (nt := .int .i32) (by decide)
    (reifiesW_of_reifiesP (reifiesP_of_reifies
      (reifies_local exCtxC 0 (by decide) (.int .i32) rfl)))
    [] _ []

end Silmaril.Wasm.Wax.Full.Decompile.Param
