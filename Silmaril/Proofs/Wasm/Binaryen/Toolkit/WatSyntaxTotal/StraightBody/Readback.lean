module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.I64Function.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse

@[expose] public section

/-! # Read-back of straight-line function bodies

* **composition** (`body_parseFuel`, `body_parse`, `body_tree`): a body of `PrefixInverse`
  instructions has canonical tokens `parts.flatten`, which `parseInstructions?` reads back as the
  body; the parser's fuel budget is bounded below by the token count (`foldl_budget`).
* **function inverse** (`straightFunction_inverse`): the float lane's one-leaf
  `leafFunction_inverse`, generalised to such bodies.
* **instances**: every numeric constant (`i32Const_prefix`, `i64Const_prefix`, `f32Const_prefix`,
  `f64Const_prefix`) and every `intBinOp`/`floatBinOp` (`intBinOp_prefix`, `floatBinOp_prefix`),
  the operators through one symbolic step for nullary keywords (`nullary_step`), which
  `NullaryDecode.decode_of_nullaryName` inverts.
* **module**: `StraightFunctionsExports` is included in #8595's `ReadbackGlobalsFuncsExports`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-! ## Composition -/

theorem parseInstructionsFuel_nil (fuel : Nat) :
    parseInstructionsFuel? (fuel + 1) [] = some [] := by
  simp [parseInstructionsFuel?]

theorem body_parseFuel {is : List Instr} (h : ∀ i ∈ is, PrefixInverse i) :
    ∃ parts, is.mapM instructionSyntax? = some parts ∧ is.length ≤ parts.flatten.length ∧
      ∀ fuel, is.length < fuel → parseInstructionsFuel? fuel parts.flatten = some is := by
  induction is with
  | nil =>
    refine ⟨[], rfl, le_refl _, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    exact parseInstructionsFuel_nil f
  | cons i is ih =>
    obtain ⟨-, xs, hne, hsyn, hstep⟩ := h i List.mem_cons_self
    obtain ⟨parts, hp, hlen, hparse⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨xs :: parts, by simp [List.mapM_cons, hsyn, hp], ?_, fun fuel hf => ?_⟩
    · have := List.length_pos_of_ne_nil hne
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
      rw [List.flatten_cons, hstep, hparse f (by simp at hf; omega)]
      rfl

theorem foldl_budget (l : List Text.SExp) (a : Nat) :
    a + l.length ≤ l.foldl (fun budget x => budget + syntaxNodes x + 1) a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (a + syntaxNodes x + 1)
    omega

/-- **Body read-back.** The flattened canonical tokens of a `PrefixInverse` body parse back to
the body. -/
theorem body_parse {is : List Instr} (h : ∀ i ∈ is, PrefixInverse i) :
    ∃ parts, is.mapM instructionSyntax? = some parts ∧
      parseInstructions? parts.flatten = some is := by
  obtain ⟨parts, hp, hlen, hparse⟩ := body_parseFuel h
  refine ⟨parts, hp, hparse _ ?_⟩
  have := foldl_budget parts.flatten 1
  omega

theorem leaf_treeAt {i : Instr} (h : Leaf i) (J : Text.Core.IdCtx) :
    instructionTreeAt? J i = instructionSyntax? i := by
  change instructionTreeAtFuel? (instructionDepth i) J i = _
  rw [depth_leaf h, treeAt_leaf h 0 J]

theorem body_tree {is : List Instr} (h : ∀ i ∈ is, Leaf i) (J : Text.Core.IdCtx) :
    is.mapM (instructionTreeAt? J) = is.mapM instructionSyntax? := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mapM_cons, leaf_treeAt (h i List.mem_cons_self),
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- **Function inverse** for a straight-line body, generalising `leafFunction_inverse`. -/
theorem straightFunction_inverse {I : Text.Core.IdCtx} {type : TypeIdx} {is : List Instr}
    (h : ∀ i ∈ is, PrefixInverse i)
    (hft : ∃ ft, functionType? I type = some ft ∧ ft.params = [] ∧
      (I ++ { locals := List.replicate ft.params.length none }).Ok) :
    FuncInverse I ⟨type, [], is⟩ := by
  obtain ⟨ft, hft, hparams, hctx⟩ := hft
  obtain ⟨parts, hp, hparse⟩ := body_parse h
  have hi : indexSyntax? type = some (K (toString type.toNat)) ∧
      parseIndex? (k := .type_) (K (toString type.toNat)) = some type :=
    index_inverse type
  have hpyi : parseTypeUse? (L [K "type", K (toString type.toNat)]) = some type := by
    unfold parseTypeUse?
    rw [toList?_listOf]
    exact hi.2
  have hbody : ∀ J, is.mapM (instructionTreeAt? J) = some parts := fun J => by
    rw [body_tree (fun i hi => (h i hi).1) J, hp]
  let y := L (K "func" :: L [K "type", K (toString type.toNat)] :: L [K "local"] :: parts.flatten)
  refine ⟨y, ?_, ?_, ⟨_, by rw [toList?_listOf]⟩⟩
  · unfold functionSyntax?
    change (functionType? I type >>= fun ft => _) = some y
    rw [hft]
    have hctx' : (I ++ ({} : Text.Core.IdCtx)).Ok := by
      simpa [hparams] using hctx
    simp [hparams, hctx', hi.1, hbody, y]
  · unfold parseFunction?
    rw [toList?_listOf]
    change ((do
      let typ ← parseTypeUse? (L [K "type", K (toString type.toNat)])
      let locals ← parseLocals? (L [K "local"])
      let body ← parseInstructions? parts.flatten
      pure { type := typ, locals := locals, body := body }) =
      some (⟨type, [], is⟩ : Func))
    rw [hpyi]
    simp only [parseLocals?, toList?_listOf]
    rw [hparse]
    rfl

/-! ## Constants -/

theorem i32Const_syntax (b : BitVec IntType.i32.width) :
    instructionSyntax? (.intConst .i32 b) = some [K "i32.const", K (toString b.toNat)] := by
  change (bitsSyntax? (width := IntType.i32.width) b >>= fun x =>
    pure [K "i32.const", x]) = _
  rw [bitsSyntax?_eq (width := IntType.i32.width) b]
  rfl

theorem i32Const_prefix (b : BitVec IntType.i32.width) : PrefixInverse (.intConst .i32 b) := by
  refine ⟨.intConst .i32 b, _, by simp, i32Const_syntax b, fun fuel rest => ?_⟩
  have hb : b.toNat < 2 ^ 32 := b.isLt
  simp only [List.cons_append, List.nil_append, parseInstructionsFuel?, parseNat?, K, kw,
    Cli.Text.toNat?_toString, hb, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
    BitVec.ofNat_toNat, Option.pure_def, Option.map_eq_bind]
  have hw : BitVec.setWidth 32 b = b := BitVec.setWidth_eq (x := (b : BitVec 32))
  rw [hw]
  rfl

theorem i64Const_prefix (b : BitVec IntType.i64.width) : PrefixInverse (.intConst .i64 b) := by
  refine ⟨.intConst .i64 b, _, by simp, i64Const_syntax b, fun fuel rest => ?_⟩
  have hb : b.toNat < 2 ^ 64 := b.isLt
  simp only [List.cons_append, List.nil_append, parseInstructionsFuel?, parseNat?, K, kw,
    Cli.Text.toNat?_toString, hb, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
    BitVec.ofNat_toNat, Option.pure_def, Option.map_eq_bind]
  have hw : BitVec.setWidth 64 b = b := BitVec.setWidth_eq (x := (b : BitVec 64))
  rw [hw]
  rfl

theorem f32Const_prefix (b : BitVec 32) : PrefixInverse (.floatConst .f32 b) := by
  refine ⟨.floatConst .f32 b, _, by simp, (f32Const_roundTrip b).1, fun fuel rest => ?_⟩
  simp [parseInstructionsFuel?, FloatParse.parseFloat_f32, Option.map_eq_bind]
  rfl

theorem f64Const_prefix (b : BitVec 64) : PrefixInverse (.floatConst .f64 b) := by
  refine ⟨.floatConst .f64 b, _, by simp, (f64Const_roundTrip b).1, fun fuel rest => ?_⟩
  simp [parseInstructionsFuel?, FloatParse.parseFloat_f64, Option.map_eq_bind]
  rfl

/-! ## Nullary operators -/

/-- The keywords the sequence parser matches before its generic nullary case. -/
def immediateHeads : List String :=
  ["i32.const", "i64.const", "f32.const", "f64.const", "local.get", "local.set", "local.tee",
   "global.get", "global.set", "call", "br", "br_if", "call_indirect", "return_call_indirect",
   "memory.init", "data.drop", "memory.size", "memory.grow", "select", "return_call"]

/-- **One symbolic step** for a keyword that is neither an immediate head nor a memory operator:
the sequence parser decodes it with `parseNullary?` and continues on the rest. -/
theorem nullary_step {s : String} (hs : s ∉ immediateHeads)
    (hm : Text.Core.memOps.find? (fun e => e.1 == s) = none) (fuel : Nat)
    (rest : List Text.SExp) :
    parseInstructionsFuel? (fuel + 1) (K s :: rest) =
      (parseNullary? s).bind fun j => (parseInstructionsFuel? fuel rest).map (j :: ·) := by
  simp only [immediateHeads, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20⟩ := hs
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp [parseInstructionsFuel?, parseMemoryOp?, Option.map_eq_bind, *]

theorem nullary_prefix {i : Instr} {s : String} (hleaf : Leaf i)
    (hsyn : instructionSyntax? i = some [K s]) (hn : parseNullary? s = some i)
    (hs : s ∉ immediateHeads) (hm : Text.Core.memOps.find? (fun e => e.1 == s) = none) :
    PrefixInverse i := by
  refine ⟨hleaf, _, by simp, hsyn, fun fuel rest => ?_⟩
  rw [List.singleton_append, nullary_step hs hm, hn, Option.bind_some]

set_option maxHeartbeats 1000000 in
theorem intBinOp_prefix (t : IntType) (op : IntBinOp) : PrefixInverse (.intBinOp t op) := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .intBinOp t op) rfl
  refine nullary_prefix (.nullary (.intBinOp t op)) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    cases_type* IntType IntBinOp Signedness <;>
    simp [immediateHeads, Text.Core.memOps, Text.Core.itName, Text.Core.intBinName,
      Text.Core.sxName]

set_option maxHeartbeats 1000000 in
theorem floatBinOp_prefix (t : FloatType) (op : FloatBinOp) :
    PrefixInverse (.floatBinOp t op) := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .floatBinOp t op) rfl
  refine nullary_prefix (.nullary (.floatBinOp t op)) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    cases_type* FloatType FloatBinOp <;>
    simp [immediateHeads, Text.Core.memOps, Text.Core.ftName, Text.Core.floatBinName]

theorem numStraightInstr_prefix {i : Instr} (h : NumStraightInstr i) : PrefixInverse i := by
  cases h with
  | intConst t b => cases t with
    | i32 => exact i32Const_prefix b
    | i64 => exact i64Const_prefix b
  | floatConst t b => cases t with
    | f32 => exact f32Const_prefix b
    | f64 => exact f64Const_prefix b
  | intBinOp t op => exact intBinOp_prefix t op
  | floatBinOp t op => exact floatBinOp_prefix t op

/-! ## Module assembly -/

theorem straightFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : StraightFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hb, rs, hx⟩ := h
  change locals = [] at hl
  subst hl
  have hft := functionType?_exact (moduleContextAll_typedefs _) (exportsModule_typeDefinition
    (ims := ims) (ms := ms) (gs := gs) (fs := fs) (es := es) hx)
  exact straightFunction_inverse (fun i hi => numStraightInstr_prefix (hb i hi))
    ⟨_, hft, rfl, ((anon_moduleContextAll _).append anon_noLocals).ok⟩

theorem straightFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : StraightFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hb, rs, hx⟩ := h
  change locals = [] at hl
  subst hl
  exact ⟨⟨true, [], _, exportsModule_typeDefinition hx⟩, by simp [U32Len],
    fun i hi => .leaf (numStraightInstr_prefix (hb i hi)).1⟩

theorem straightFunctionsExports_member {m : Wasm.Module} (h : StraightFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨straightFunction_funcOK (hf f hmem),
      straightFunction_funcInverse (hf f hmem)⟩⟩

/-- Every constant function of #8599's profile is a straight-line function. -/
theorem straightFunctionIn_of_numConst {ds : List NumericDecl} {f : Func}
    (h : NumConstFunctionIn ds f) : StraightFunctionIn ds f := by
  rcases h with (⟨x, b, rs, rfl, hx⟩ | ⟨x, t, b, rs, rfl, hx⟩) | ⟨x, b, rs, rfl, hx⟩
  · refine ⟨rfl, fun i hi => ?_, rs, hx⟩
    rw [show i = .intConst .i32 b from List.mem_singleton.mp hi]
    exact .intConst .i32 b
  · refine ⟨rfl, fun i hi => ?_, rs, hx⟩
    rw [show i = .floatConst t b from List.mem_singleton.mp hi]
    exact .floatConst t b
  · refine ⟨rfl, fun i hi => ?_, rs, hx⟩
    rw [show i = .intConst .i64 b from List.mem_singleton.mp hi]
    exact .intConst .i64 b

/-- #8599's profile is included. -/
theorem straightFunctionsExports_of_numFunctions {m : Wasm.Module} (h : NumFunctionsExports m) :
    StraightFunctionsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg,
    fun f hmem => straightFunctionIn_of_numConst (hf f hmem), he, rfl⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
