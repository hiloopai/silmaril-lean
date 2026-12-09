module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LoopBranch.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.BlockBody.Readback

@[expose] public section

/-! # Read-back of `loop`, branches and integer comparisons

All context-independent, reusing #8613's `BoundedPrefixInverse` unchanged:

* `br_prefix`, `brIf_prefix`: #8605 `PrefixInverse` leaves for every relative depth, from
  `index_inverse` (production prints and reads the raw depth);
* `intRelOp_prefix`: every integer comparison, both widths, through #8605's `nullary_step`;
* `loop_bounded`: #8613's `block_bounded` with the production `loop` parser case
  (`parseStructured_loop`), `d = Σ + 2`;
* `loopInstr_bounded`: induction over arbitrary nesting; module assembly through #8613's
  `bodyFunction_inverse` and #8595's `ReadbackGlobalsFuncsExports`.

No branch-scope hypothesis enters these theorems; `InScope` is separate.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-! ## Leaves -/

theorem br_prefix (l : LabelIdx) : PrefixInverse (.br l) := by
  refine ⟨.br l, [K "br", K (toString l.toNat)], by simp,
    by simp [instructionSyntax?, (index_inverse l).1], fun fuel rest => ?_⟩
  have hx : parseIndex? (K l.toNat.repr) = some l := (index_inverse l).2
  simp [parseInstructionsFuel?, hx, Option.map_eq_bind]

theorem brIf_prefix (l : LabelIdx) : PrefixInverse (.brIf l) := by
  refine ⟨.brIf l, [K "br_if", K (toString l.toNat)], by simp,
    by simp [instructionSyntax?, (index_inverse l).1], fun fuel rest => ?_⟩
  have hx : parseIndex? (K l.toNat.repr) = some l := (index_inverse l).2
  simp [parseInstructionsFuel?, hx, Option.map_eq_bind]

set_option maxHeartbeats 1000000 in
theorem intRelOp_prefix (t : IntType) (op : IntRelOp) : PrefixInverse (.intRelOp t op) := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .intRelOp t op) rfl
  refine nullary_prefix (.nullary (.intRelOp t op)) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    cases_type* IntType IntRelOp Signedness <;>
    simp [immediateHeads, Text.Core.memOps, Text.Core.itName, Text.Core.intRelName,
      Text.Core.sxName]

/-! ## `loop` -/

theorem parseStructured_loop (g : Nat) (hdr : Text.SExp) (toks : List Text.SExp) :
    parseStructuredFuel? (g + 1) (L (K "loop" :: hdr :: toks)) =
      (parseBlockHeader? hdr).bind fun bt =>
        (parseInstructionsFuel? g toks).map (.loop bt ·) := by
  unfold parseStructuredFuel?
  rw [toList?_listOf]
  simp [Option.map_eq_bind]

theorem loop_bounded {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
    (h : ∀ j ∈ body, BoundedPrefixInverse j) : BoundedPrefixInverse (.loop bt body) := by
  obtain ⟨hdr, hsyn, hpar⟩ := blockType_inverse hbt
  obtain ⟨parts, -, hfuel, hparse⟩ := bbody_inverse h
  refine ⟨[L (K "loop" :: hdr :: parts.flatten)], tokenNodes parts.flatten + 2, ?_, ?_,
    fun f J hf => ?_, fun fuel rest hd => ?_⟩
  · simp only [tokenNodes_cons, tokenNodes_nil, syntaxNodes_listOf, List.length_cons]
    omega
  · simp only [tokenNodes_cons, tokenNodes_nil, syntaxNodes_listOf]
    omega
  · simp only [instructionDepth] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [instructionTreeAtFuel?, hsyn J, hfuel g _ (by omega), Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, List.singleton_append]
  · obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
    rw [List.singleton_append, listOf_cons, parseFuel_folded, ← listOf_cons,
      parseStructured_loop, hpar, Option.bind_some, hparse g (by omega)]
    rfl

theorem loopInstr_bounded {i : Instr} (h : LoopInstr i) : BoundedPrefixInverse i := by
  induction h with
  | leaf h => exact bounded_of_prefix (localStraightInstr_prefix h)
  | intRelOp t op => exact bounded_of_prefix (intRelOp_prefix t op)
  | br l => exact bounded_of_prefix (br_prefix l)
  | brIf l => exact bounded_of_prefix (brIf_prefix l)
  | block hbt _ ih => exact block_bounded hbt ih
  | loop hbt _ ih => exact loop_bounded hbt ih
  | if_ hbt _ _ ihl ihr => exact if_bounded hbt ihl ihr

theorem blockOK_of {m : Wasm.Module} {bt : BlockType} (h : BlockTypeOK bt) : BlockOK m bt := by
  rcases h with rfl | ⟨t, -, rfl⟩
  · exact .empty
  · exact .value t

theorem loopInstr_ok {m : Wasm.Module} {i : Instr} (h : LoopInstr i) : InstrOK m i := by
  induction h with
  | leaf h => exact .leaf (localStraightInstr_prefix h).1
  | intRelOp t op => exact .leaf (intRelOp_prefix t op).1
  | br l => exact .leaf (.br l)
  | brIf l => exact .leaf (.brIf l)
  | block hbt _ ih => exact .block (blockOK_of hbt) ih
  | loop hbt _ ih => exact .loop (blockOK_of hbt) ih
  | if_ hbt _ _ ihl ihr => exact .if_ (blockOK_of hbt) ihl ihr

/-! ## Functions and modules -/

theorem loopFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : LoopFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _)
    (exportsModule_typeDefinition_params (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) hx)
  obtain ⟨parts, hbody, hparse⟩ := bbody_parse (fun i hi => loopInstr_bounded (hb i hi))
  exact bodyFunction_inverse hbody hparse hl hll
    ⟨_, hft, ((anon_moduleContextAll _).append (anon_localContext _ _)).ok⟩

theorem loopFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : LoopFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  exact ⟨⟨true, [], _, exportsModule_typeDefinition_params hx⟩, hll,
    fun i hi => loopInstr_ok (hb i hi)⟩

theorem loopFunctionsExports_member {m : Wasm.Module} (h : LoopFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨loopFunction_funcOK (hf f hmem),
      loopFunction_funcInverse (hf f hmem)⟩⟩

theorem loopInstr_of_block {i : Instr} (h : BlockInstr i) : LoopInstr i := by
  induction h with
  | leaf h => exact .leaf h
  | block hbt _ ih => exact .block hbt ih
  | if_ hbt _ _ ihl ihr => exact .if_ hbt ihl ihr

/-- #8613's profile is included. -/
theorem loopFunctionsExports_of_block {m : Wasm.Module} (h : BlockFunctionsExports m) :
    LoopFunctionsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  refine ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, fun f hmem => ?_, he, rfl⟩
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := hf f hmem
  exact ⟨hl, hll, fun i hi => loopInstr_of_block (hb i hi), ps, rs, hx⟩

/-! ## Branch scope outside the profile

`InScope` has no constructor for instructions outside `LoopInstr`'s forms, so it fails there. -/

theorem not_inScope_brTable {n : Nat} {ls : List LabelIdx} {l : LabelIdx} :
    ¬ InScope n (.brTable ls l) := by
  intro h
  cases h with
  | leaf h => cases h with
    | num h => cases h

theorem not_inScope_return {n : Nat} : ¬ InScope n .return_ := by
  intro h
  cases h with
  | leaf h => cases h with
    | num h => cases h

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
