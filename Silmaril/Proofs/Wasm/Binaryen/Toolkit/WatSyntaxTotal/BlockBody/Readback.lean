module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.BlockBody.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Readback

@[expose] public section

/-! # Read-back of structured `block` and `if` bodies

Fuel accounting, against production's recurrences:

* `syntaxNodes (L l) = 1 + tokenNodes l + l.length` (`syntaxNodes_listOf`), and
  `parseInstructions?` starts at fuel `1 + tokenNodes xs + xs.length` (`budget_eq`);
* **body invariant** (`bbody_inverse`): for instructions with local bounds `dⱼ ≤ Nⱼ` and `Nⱼ ≥ 1`
  (`Nⱼ` the token nodes of instruction `j`), the body parses back from fuel `> Σ Nⱼ`: after a
  step `f + 1`, `f ≥ N₀ + Σ_{j>0} Nⱼ` meets both `d₀` and the strict suffix bound;
* **folded overhead**: `parseInstructionsFuel?` and `parseStructuredFuel?` each take one unit
  before a block body, so a block needs `d = Σ Nⱼ + 2`, at most its folded node count
  `4 + nodes header + |tokens| + Σ Nⱼ` (`block_bounded`); `if` needs `max Bₗ Bᵣ + 2`
  (`if_bounded`).

Builder fuel is separate: `instructionTreeAtFuel? f` for every `f ≥ instructionDepth`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-! ## Node counts -/

theorem syntaxNodes_pos (x : Text.SExp) : 0 < syntaxNodes x := by
  cases x <;> simp [syntaxNodes]

theorem tokenNodes_nil : tokenNodes [] = 0 := rfl

theorem tokenNodes_cons (x : Text.SExp) (xs : List Text.SExp) :
    tokenNodes (x :: xs) = syntaxNodes x + tokenNodes xs := by
  simp [tokenNodes]

theorem tokenNodes_append (xs ys : List Text.SExp) :
    tokenNodes (xs ++ ys) = tokenNodes xs + tokenNodes ys := by
  simp [tokenNodes]

theorem tokenNodes_flatten (parts : List (List Text.SExp)) :
    tokenNodes parts.flatten = (parts.map tokenNodes).sum := by
  induction parts with
  | nil => rfl
  | cons p ps ih => simp [List.flatten_cons, tokenNodes_append, ih]

theorem tokenNodes_pos_of_ne_nil {xs : List Text.SExp} (h : xs ≠ []) : 0 < tokenNodes xs := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
  have := syntaxNodes_pos x
  rw [tokenNodes_cons]
  omega

theorem syntaxNodes_listOf (l : List Text.SExp) :
    syntaxNodes (L l) = 1 + tokenNodes l + l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change syntaxNodes (.cons x (L l)) = _
    simp only [syntaxNodes, ih, tokenNodes_cons, List.length_cons]
    omega

theorem budget_eq (l : List Text.SExp) (a : Nat) :
    l.foldl (fun budget x => budget + syntaxNodes x + 1) a = a + tokenNodes l + l.length := by
  induction l generalizing a with
  | nil => simp [tokenNodes]
  | cons x l ih =>
    simp only [List.foldl_cons, ih, tokenNodes_cons, List.length_cons]
    omega

/-! ## Leaves -/

theorem bounded_of_prefix {i : Instr} (h : PrefixInverse i) : BoundedPrefixInverse i := by
  obtain ⟨hleaf, xs, hne, hsyn, hstep⟩ := h
  refine ⟨xs, 0, Nat.zero_le _, tokenNodes_pos_of_ne_nil hne, fun f J hf => ?_,
    fun fuel rest _ => hstep fuel rest⟩
  rw [depth_leaf hleaf] at hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [treeAt_leaf hleaf g J, hsyn]

/-! ## Bodies -/

/-- **Body induction**, builder and parser fuel kept apart. -/
theorem bbody_inverse {is : List Instr} (h : ∀ i ∈ is, BoundedPrefixInverse i) :
    ∃ parts, (∀ J, is.mapM (instructionTreeAt? J) = some parts) ∧
      (∀ f J, instructionDepths is ≤ f → is.mapM (instructionTreeAtFuel? f J) = some parts) ∧
      ∀ fuel, tokenNodes parts.flatten < fuel →
        parseInstructionsFuel? fuel parts.flatten = some is := by
  induction is with
  | nil =>
    refine ⟨[], fun _ => rfl, fun _ _ _ => rfl, fun fuel hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    exact parseInstructionsFuel_nil f
  | cons i is ih =>
    obtain ⟨xs, d, hd, hpos, htree, hstep⟩ := h i List.mem_cons_self
    obtain ⟨parts, hat, hfuel, hparse⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨xs :: parts, fun J => ?_, fun f J hf => ?_, fun fuel hf => ?_⟩
    · simp only [List.mapM_cons, instructionTreeAt?, htree _ J (le_refl _), hat J]
      rfl
    · rw [instructionDepths] at hf
      simp only [List.mapM_cons, htree f J (le_of_max_le_left hf),
        hfuel f J (le_of_max_le_right hf)]
      rfl
    · rw [List.flatten_cons, tokenNodes_append] at hf
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [List.flatten_cons, hstep f _ (by omega), hparse f (by omega)]
      rfl

/-- **Body read-back** through the production budget of `parseInstructions?`. -/
theorem bbody_parse {is : List Instr} (h : ∀ i ∈ is, BoundedPrefixInverse i) :
    ∃ parts, (∀ J, is.mapM (instructionTreeAt? J) = some parts) ∧
      parseInstructions? parts.flatten = some is := by
  obtain ⟨parts, hat, -, hparse⟩ := bbody_inverse h
  refine ⟨parts, hat, hparse _ ?_⟩
  rw [budget_eq]
  omega

/-! ## Folded tokens: production steps -/

theorem listOf_cons (x : Text.SExp) (xs : List Text.SExp) : L (x :: xs) = .cons x (L xs) := rfl

/-- A folded token costs one unit of `parseInstructionsFuel?` and goes to `parseStructuredFuel?`. -/
theorem parseFuel_folded (fuel : Nat) (a b : Text.SExp) (rest : List Text.SExp) :
    parseInstructionsFuel? (fuel + 1) (.cons a b :: rest) =
      (parseStructuredFuel? fuel (.cons a b)).bind fun s =>
        (parseInstructionsFuel? fuel rest).map (s :: ·) := by
  simp [parseInstructionsFuel?, Option.map_eq_bind]

theorem parseStructured_block (g : Nat) (hdr : Text.SExp) (toks : List Text.SExp) :
    parseStructuredFuel? (g + 1) (L (K "block" :: hdr :: toks)) =
      (parseBlockHeader? hdr).bind fun bt =>
        (parseInstructionsFuel? g toks).map (.block bt ·) := by
  unfold parseStructuredFuel?
  rw [toList?_listOf]
  simp [Option.map_eq_bind]

theorem parseStructured_if (g : Nat) (hdr : Text.SExp) (lt rt : List Text.SExp) :
    parseStructuredFuel? (g + 1)
        (L [K "if", hdr, L (K "then" :: lt), L (K "else" :: rt)]) =
      (parseBlockHeader? hdr).bind fun bt => (parseInstructionsFuel? g lt).bind fun l =>
        (parseInstructionsFuel? g rt).map (.if_ bt l ·) := by
  unfold parseStructuredFuel?
  rw [toList?_listOf]
  simp only [K, kw, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [toList?_listOf, toList?_listOf]
  simp [Option.map_eq_bind]

theorem blockType_inverse {bt : BlockType} (h : BlockTypeOK bt) :
    ∃ hdr, (∀ I, blockTypeSyntaxAt? I bt = some [hdr]) ∧ parseBlockHeader? hdr = some bt := by
  rcases h with rfl | ⟨t, ht, rfl⟩
  · refine ⟨L [K "result"], fun I => rfl, ?_⟩
    unfold parseBlockHeader?
    rw [toList?_listOf]
    rfl
  · obtain ⟨v, hv, hpv⟩ := value_inverse ht
    refine ⟨L [K "result", v], fun I => ?_, ?_⟩
    · simp [blockTypeSyntaxAt?, blockTypeSyntax?, hv]
    · unfold parseBlockHeader?
      rw [toList?_listOf]
      simp [hpv]

/-! ## `block` and `if` -/

theorem block_bounded {bt : BlockType} {body : List Instr} (hbt : BlockTypeOK bt)
    (h : ∀ j ∈ body, BoundedPrefixInverse j) : BoundedPrefixInverse (.block bt body) := by
  obtain ⟨hdr, hsyn, hpar⟩ := blockType_inverse hbt
  obtain ⟨parts, -, hfuel, hparse⟩ := bbody_inverse h
  refine ⟨[L (K "block" :: hdr :: parts.flatten)], tokenNodes parts.flatten + 2, ?_, ?_,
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
      parseStructured_block, hpar, Option.bind_some, hparse g (by omega)]
    rfl

theorem if_bounded {bt : BlockType} {l r : List Instr} (hbt : BlockTypeOK bt)
    (hl : ∀ j ∈ l, BoundedPrefixInverse j) (hr : ∀ j ∈ r, BoundedPrefixInverse j) :
    BoundedPrefixInverse (.if_ bt l r) := by
  obtain ⟨hdr, hsyn, hpar⟩ := blockType_inverse hbt
  obtain ⟨ls, -, hlf, hlp⟩ := bbody_inverse hl
  obtain ⟨rs, -, hrf, hrp⟩ := bbody_inverse hr
  refine ⟨[L [K "if", hdr, L (K "then" :: ls.flatten), L (K "else" :: rs.flatten)]],
    max (tokenNodes ls.flatten) (tokenNodes rs.flatten) + 2, ?_, ?_,
    fun f J hf => ?_, fun fuel rest hd => ?_⟩
  · simp only [tokenNodes_cons, tokenNodes_nil, syntaxNodes_listOf, List.length_cons]
    omega
  · simp only [tokenNodes_cons, tokenNodes_nil, syntaxNodes_listOf]
    omega
  · simp only [instructionDepth] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [instructionTreeAtFuel?, hsyn J, hlf g _ (by omega), hrf g _ (by omega),
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.singleton_append]
  · obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by omega⟩
    rw [List.singleton_append, listOf_cons, parseFuel_folded, ← listOf_cons,
      parseStructured_if, hpar, Option.bind_some, hlp g (by omega), Option.bind_some,
      hrp g (by omega)]
    rfl

theorem blockInstr_bounded {i : Instr} (h : BlockInstr i) : BoundedPrefixInverse i := by
  induction h with
  | leaf h => exact bounded_of_prefix (localStraightInstr_prefix h)
  | block hbt _ ih => exact block_bounded hbt ih
  | if_ hbt _ _ ihl ihr => exact if_bounded hbt ihl ihr

/-! ## Functions and modules -/

/-- **Function inverse** for any body whose canonical tokens `parts` the builder produces in every
context and `parseInstructions?` reads back: #8609's `localFunction_inverse` with its body facts
taken as hypotheses. -/
theorem bodyFunction_inverse {I : Text.Core.IdCtx} {type : TypeIdx} {ls : List ValType}
    {is : List Instr} {parts : List (List Text.SExp)}
    (hbody : ∀ J, is.mapM (instructionTreeAt? J) = some parts)
    (hparse : parseInstructions? parts.flatten = some is) (hl : ∀ t ∈ ls, NumVal t)
    (hll : ls.length < 2 ^ 32)
    (hft : ∃ ft, functionType? I type = some ft ∧
      (I ++ { locals := List.replicate ft.params.length none ++ ls.map (fun _ => none) }).Ok) :
    FuncInverse I ⟨type, ls, is⟩ := by
  obtain ⟨ft, hft, hctx⟩ := hft
  obtain ⟨vs, hvs, hpvs⟩ := values_inverse hl
  have hi : indexSyntax? type = some (K (toString type.toNat)) ∧
      parseIndex? (k := .type_) (K (toString type.toNat)) = some type :=
    index_inverse type
  have hpyi : parseTypeUse? (L [K "type", K (toString type.toNat)]) = some type := by
    unfold parseTypeUse?
    rw [toList?_listOf]
    exact hi.2
  let y := L (K "func" :: L [K "type", K (toString type.toNat)] :: L (K "local" :: vs) ::
    parts.flatten)
  refine ⟨y, ?_, ?_, ⟨_, by rw [toList?_listOf]⟩⟩
  · unfold functionSyntax?
    change (functionType? I type >>= fun ft => _) = some y
    rw [hft]
    have hctx' : (I ++ { locals := List.replicate (ft.params.length + ls.length) none }).Ok := by
      simpa using hctx
    have hll' : ls.length < 4294967296 := hll
    simp [hll', hctx', hi.1, hvs, hbody, y]
  · unfold parseFunction?
    rw [toList?_listOf]
    change ((do
      let typ ← parseTypeUse? (L [K "type", K (toString type.toNat)])
      let locals ← parseLocals? (L (K "local" :: vs))
      let body ← parseInstructions? parts.flatten
      pure { type := typ, locals := locals, body := body }) =
      some (⟨type, ls, is⟩ : Func))
    rw [hpyi]
    simp only [parseLocals?, toList?_listOf, K, kw, Option.bind_eq_bind, Option.bind_some]
    rw [hpvs, hparse]
    rfl

theorem blockInstr_ok {m : Wasm.Module} {i : Instr} (h : BlockInstr i) : InstrOK m i := by
  induction h with
  | leaf h => exact .leaf (localStraightInstr_prefix h).1
  | block hbt _ ih =>
    refine .block ?_ ih
    rcases hbt with rfl | ⟨t, -, rfl⟩
    · exact .empty
    · exact .value t
  | if_ hbt _ _ ihl ihr =>
    refine .if_ ?_ ihl ihr
    rcases hbt with rfl | ⟨t, -, rfl⟩
    · exact .empty
    · exact .value t

theorem blockFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : BlockFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _)
    (exportsModule_typeDefinition_params (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) hx)
  obtain ⟨parts, hbody, hparse⟩ := bbody_parse (fun i hi => blockInstr_bounded (hb i hi))
  exact bodyFunction_inverse hbody hparse hl hll
    ⟨_, hft, ((anon_moduleContextAll _).append (anon_localContext _ _)).ok⟩

theorem blockFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : BlockFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  exact ⟨⟨true, [], _, exportsModule_typeDefinition_params hx⟩, hll,
    fun i hi => blockInstr_ok (hb i hi)⟩

theorem blockFunctionsExports_member {m : Wasm.Module} (h : BlockFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨blockFunction_funcOK (hf f hmem),
      blockFunction_funcInverse (hf f hmem)⟩⟩

/-- #8609's profile is included. -/
theorem blockFunctionsExports_of_local {m : Wasm.Module} (h : LocalFunctionsExports m) :
    BlockFunctionsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  refine ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, fun f hmem => ?_, he, rfl⟩
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := hf f hmem
  exact ⟨hl, hll, fun i hi => .leaf (hb i hi), ps, rs, hx⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
