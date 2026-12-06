module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ValueParser

@[expose] public section

/-! # Read-back of straight-line bodies with parameters, locals and local access

* **indexed instructions** (`localGet_prefix`, `localSet_prefix`, `localTee_prefix`): #8605's
  `PrefixInverse` for every index, from `index_inverse`.
* **function inverse with parameters and locals** (`localFunction_inverse`): #8605's
  `straightFunction_inverse` with any declared parameters and numeric locals; the locals are
  read back by `values_inverse`, and the function's identifier context is anonymous.
* **module**: `LocalFunctionsExports` is included in #8595's `ReadbackGlobalsFuncsExports`.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-! ## Local access -/

theorem localGet_prefix (x : LocalIdx) : PrefixInverse (.localGet x) := by
  refine ⟨.localGet x, [K "local.get", K (toString x.toNat)], by simp,
    by simp [instructionSyntax?, (index_inverse x).1], fun fuel rest => ?_⟩
  have hx : parseIndex? (K x.toNat.repr) = some x := (index_inverse x).2
  simp [parseInstructionsFuel?, hx, Option.map_eq_bind]

theorem localSet_prefix (x : LocalIdx) : PrefixInverse (.localSet x) := by
  refine ⟨.localSet x, [K "local.set", K (toString x.toNat)], by simp,
    by simp [instructionSyntax?, (index_inverse x).1], fun fuel rest => ?_⟩
  have hx : parseIndex? (K x.toNat.repr) = some x := (index_inverse x).2
  simp [parseInstructionsFuel?, hx, Option.map_eq_bind]

theorem localTee_prefix (x : LocalIdx) : PrefixInverse (.localTee x) := by
  refine ⟨.localTee x, [K "local.tee", K (toString x.toNat)], by simp,
    by simp [instructionSyntax?, (index_inverse x).1], fun fuel rest => ?_⟩
  have hx : parseIndex? (K x.toNat.repr) = some x := (index_inverse x).2
  simp [parseInstructionsFuel?, hx, Option.map_eq_bind]

theorem localStraightInstr_prefix {i : Instr} (h : LocalStraightInstr i) : PrefixInverse i := by
  cases h with
  | num h => exact numStraightInstr_prefix h
  | localGet x => exact localGet_prefix x
  | localSet x => exact localSet_prefix x
  | localTee x => exact localTee_prefix x

/-! ## Functions with parameters and locals -/

/-- **Function inverse** with any parameters, numeric locals and a straight-line body. -/
theorem localFunction_inverse {I : Text.Core.IdCtx} {type : TypeIdx} {ls : List ValType}
    {is : List Instr} (h : ∀ i ∈ is, PrefixInverse i) (hl : ∀ t ∈ ls, NumVal t)
    (hll : ls.length < 2 ^ 32)
    (hft : ∃ ft, functionType? I type = some ft ∧
      (I ++ { locals := List.replicate ft.params.length none ++ ls.map (fun _ => none) }).Ok) :
    FuncInverse I ⟨type, ls, is⟩ := by
  obtain ⟨ft, hft, hctx⟩ := hft
  obtain ⟨parts, hp, hparse⟩ := body_parse h
  obtain ⟨vs, hvs, hpvs⟩ := values_inverse hl
  have hi : indexSyntax? type = some (K (toString type.toNat)) ∧
      parseIndex? (k := .type_) (K (toString type.toNat)) = some type :=
    index_inverse type
  have hpyi : parseTypeUse? (L [K "type", K (toString type.toNat)]) = some type := by
    unfold parseTypeUse?
    rw [toList?_listOf]
    exact hi.2
  have hbody : ∀ J, is.mapM (instructionTreeAt? J) = some parts := fun J => by
    rw [body_tree (fun i hi => (h i hi).1) J, hp]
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

theorem anon_localContext (n : Nat) (ls : List ValType) :
    Anon ({ locals := List.replicate n none ++ ls.map (fun _ => none) } : Text.Core.IdCtx) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp⟩

theorem exportsModule_typeDefinition_params {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {x : TypeIdx}
    {ps rs : List ValType} (hx : ds[x.toNat]? = some (ps, rs)) :
    (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es).typeDefinitions[x.toNat]? =
      some ⟨true, [], .func { params := ps, results := rs }⟩ := by
  have h := typeImportModule_typeDefinitions ds []
  change (typeImportModule ds []).typeDefinitions[x.toNat]? = _
  rw [h, List.getElem?_map, hx]
  rfl

theorem localFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : LocalFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _)
    (exportsModule_typeDefinition_params (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) hx)
  exact localFunction_inverse (fun i hi => localStraightInstr_prefix (hb i hi)) hl hll
    ⟨_, hft, ((anon_moduleContextAll _).append (anon_localContext _ _)).ok⟩

theorem localFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : LocalFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  exact ⟨⟨true, [], _, exportsModule_typeDefinition_params hx⟩, hll,
    fun i hi => .leaf (localStraightInstr_prefix (hb i hi)).1⟩

theorem localFunctionsExports_member {m : Wasm.Module} (h : LocalFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨localFunction_funcOK (hf f hmem),
      localFunction_funcInverse (hf f hmem)⟩⟩

/-- Every straight-line function of #8605's profile is in the local profile. -/
theorem localFunctionIn_of_straight {ds : List NumericDecl} {f : Func}
    (h : StraightFunctionIn ds f) : LocalFunctionIn ds f := by
  obtain ⟨hl, hb, rs, hx⟩ := h
  refine ⟨by simp [hl], by simp [hl], fun i hi => .num (hb i hi), [], rs, hx⟩

/-- #8605's profile is included. -/
theorem localFunctionsExports_of_straight {m : Wasm.Module} (h : StraightFunctionsExports m) :
    LocalFunctionsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg,
    fun f hmem => localFunctionIn_of_straight (hf f hmem), he, rfl⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
