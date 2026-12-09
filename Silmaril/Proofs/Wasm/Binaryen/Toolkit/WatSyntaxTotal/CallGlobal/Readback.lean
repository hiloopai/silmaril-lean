module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LoopBranch.Readback

@[expose] public section

/-! # Read-back of `return`, `call` and global access

Context-independent leaves, reusing #8605/#8613/#8618 unchanged:

* `return_prefix`: #8605's `nullary_prefix`, with `NullaryDecode.decode_of_nullaryName`;
* `call_prefix`, `globalGet_prefix`, `globalSet_prefix`: `PrefixInverse` for every index, from
  `index_inverse` (production prints and reads the raw index);
* `callInstr_bounded`: induction through #8613's `block_bounded`/`if_bounded` and #8618's
  `loop_bounded`; assembly through #8613's `bodyFunction_inverse`.

`ScopeOK` is never a premise here.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-! ## Leaves -/

theorem return_prefix : PrefixInverse .return_ := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .return_) rfl
  refine nullary_prefix (.nullary .return_) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    simp [immediateHeads, Text.Core.memOps]

theorem call_prefix (x : FuncIdx) : PrefixInverse (.call x) := by
  refine ⟨.call x, [K "call", K (toString x.toNat)], by simp,
    by simp [instructionSyntax?, (index_inverse x).1], fun fuel rest => ?_⟩
  have hx : parseIndex? (K x.toNat.repr) = some x := (index_inverse x).2
  simp [parseInstructionsFuel?, hx, Option.map_eq_bind]

theorem globalGet_prefix (x : GlobalIdx) : PrefixInverse (.globalGet x) := by
  refine ⟨.globalGet x, [K "global.get", K (toString x.toNat)], by simp,
    by simp [instructionSyntax?, (index_inverse x).1], fun fuel rest => ?_⟩
  have hx : parseIndex? (K x.toNat.repr) = some x := (index_inverse x).2
  simp [parseInstructionsFuel?, hx, Option.map_eq_bind]

theorem globalSet_prefix (x : GlobalIdx) : PrefixInverse (.globalSet x) := by
  refine ⟨.globalSet x, [K "global.set", K (toString x.toNat)], by simp,
    by simp [instructionSyntax?, (index_inverse x).1], fun fuel rest => ?_⟩
  have hx : parseIndex? (K x.toNat.repr) = some x := (index_inverse x).2
  simp [parseInstructionsFuel?, hx, Option.map_eq_bind]

theorem callInstr_bounded {i : Instr} (h : CallInstr i) : BoundedPrefixInverse i := by
  induction h with
  | leaf h => exact bounded_of_prefix (localStraightInstr_prefix h)
  | intRelOp t op => exact bounded_of_prefix (intRelOp_prefix t op)
  | br l => exact bounded_of_prefix (br_prefix l)
  | brIf l => exact bounded_of_prefix (brIf_prefix l)
  | return_ => exact bounded_of_prefix return_prefix
  | call x => exact bounded_of_prefix (call_prefix x)
  | globalGet x => exact bounded_of_prefix (globalGet_prefix x)
  | globalSet x => exact bounded_of_prefix (globalSet_prefix x)
  | block hbt _ ih => exact block_bounded hbt ih
  | loop hbt _ ih => exact loop_bounded hbt ih
  | if_ hbt _ _ ihl ihr => exact if_bounded hbt ihl ihr

theorem callInstr_ok {m : Wasm.Module} {i : Instr} (h : CallInstr i) : InstrOK m i := by
  induction h with
  | leaf h => exact .leaf (localStraightInstr_prefix h).1
  | intRelOp t op => exact .leaf (intRelOp_prefix t op).1
  | br l => exact .leaf (.br l)
  | brIf l => exact .leaf (.brIf l)
  | return_ => exact .leaf (.nullary .return_)
  | call x => exact .leaf (.call x)
  | globalGet x => exact .leaf (.globalGet x)
  | globalSet x => exact .leaf (.globalSet x)
  | block hbt _ ih => exact .block (blockOK_of hbt) ih
  | loop hbt _ ih => exact .loop (blockOK_of hbt) ih
  | if_ hbt _ _ ihl ihr => exact .if_ (blockOK_of hbt) ihl ihr

/-! ## Functions and modules -/

theorem callFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : CallFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _)
    (exportsModule_typeDefinition_params (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) hx)
  obtain ⟨parts, hbody, hparse⟩ := bbody_parse (fun i hi => callInstr_bounded (hb i hi))
  exact bodyFunction_inverse hbody hparse hl hll
    ⟨_, hft, ((anon_moduleContextAll _).append (anon_localContext _ _)).ok⟩

theorem callFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : CallFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  exact ⟨⟨true, [], _, exportsModule_typeDefinition_params hx⟩, hll,
    fun i hi => callInstr_ok (hb i hi)⟩

theorem callFunctionsExports_member {m : Wasm.Module} (h : CallFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨callFunction_funcOK (hf f hmem),
      callFunction_funcInverse (hf f hmem)⟩⟩

theorem callInstr_of_loop {i : Instr} (h : LoopInstr i) : CallInstr i := by
  induction h with
  | leaf h => exact .leaf h
  | intRelOp t op => exact .intRelOp t op
  | br l => exact .br l
  | brIf l => exact .brIf l
  | block hbt _ ih => exact .block hbt ih
  | loop hbt _ ih => exact .loop hbt ih
  | if_ hbt _ _ ihl ihr => exact .if_ hbt ihl ihr

/-- #8618's profile is included. -/
theorem callFunctionsExports_of_loop {m : Wasm.Module} (h : LoopFunctionsExports m) :
    CallFunctionsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  refine ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, fun f hmem => ?_, he, rfl⟩
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := hf f hmem
  exact ⟨hl, hll, fun i hi => callInstr_of_loop (hb i hi), ps, rs, hx⟩

/-! ## Index scope outside the profile -/

theorem not_scopeOK_brTable {nf ng nl n : Nat} {ls : List LabelIdx} {l : LabelIdx} :
    ¬ ScopeOK nf ng nl n (.brTable ls l) := by
  intro h
  cases h with
  | num h => cases h

/-- A call to a function index at or beyond `nf` is out of scope. -/
theorem not_scopeOK_call {nf ng nl n : Nat} {x : FuncIdx} (hx : nf ≤ x.toNat) :
    ¬ ScopeOK nf ng nl n (.call x) := by
  intro h
  cases h with
  | call h => omega
  | num h => cases h

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
