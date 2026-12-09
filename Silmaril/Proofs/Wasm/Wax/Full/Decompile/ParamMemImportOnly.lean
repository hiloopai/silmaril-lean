module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Instr.Thms
public import Silmaril.Wasm.Validation.Check.Validate

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemImportOnly

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

variable (md nm : String) (mt : Silmaril.Wasm.MemoryType) (s : Spans)

open Silmaril.Wasm.Validation in
private theorem checked (hv : mt.Valid) (C : Context) :
    importCheck? tyOkC C ⟨md, nm, .memory mt⟩ = some (.mem mt) := by
  change (if decide mt.Valid then some _ else none) = _
  simp [hv]

theorem validate (hv : mt.Valid) :
    Silmaril.Wasm.Validation.validate? (core md nm mt) = some ⟨[.mem mt], []⟩ := by
  open Silmaril.Wasm.Validation in
  simp [validate?, checkModule?, defaultCheckers, core, checked md nm mt hv]
  with_unfolding_all rfl

theorem decompile (hv : mt.Valid) :
    Convert.decompile (core md nm mt) = .ok (ast md nm mt {}) := by
  have hI : ∃ v, Input.ofModule (core md nm mt) = .ok v := by
    unfold Input.ofModule
    split
    · exact ⟨_, rfl⟩
    · rename_i h; rw [validate md nm mt hv] at h; cases h
  obtain ⟨v, hi⟩ := hI
  unfold Convert.decompile
  rw [hi]
  have hf := Convert.importField_memory (core md nm mt) 0 0 md nm mt rfl rfl
  have hfold : Stack.foldModule? (core md nm mt) = some [] := by
    simp [Stack.foldModule?, Stack.moduleContext?, core, Silmaril.Wasm.Validation.defaultCheckers,
      checked md nm mt hv]
    with_unfolding_all rfl
  have he : Convert.loweredExports (core md nm mt) 0 0 = [] := by with_unfolding_all rfl
  have hn : (core md nm mt).importedFunctions = [] := rfl
  simp only [core] at hf hfold he hn ⊢
  simp [hf, hfold, he, hn, ast, waxAddr, Convert.L, Convert.ident, Convert.noLoc,
    Convert.stringAttr, Convert.mk, Instr.noLoc]
  rfl

/-- The source AST uses `ByteArray.toList`; both name decoders rebuild an array. -/
private theorem bytes (b : ByteArray) : b.toList = b.data.toList := by
  have aux (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    fun_induction ByteArray.toList.loop b i r
    · rename_i i r h ih
      have hi : i < b.data.toList.length := h
      rw [ih, List.drop_eq_getElem_cons hi]
      simp [ByteArray.get!, getElem!_pos b.data i (show i < b.data.size from h)]
    · rename_i i r h
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt h : b.data.toList.length ≤ i), List.append_nil]
  simpa [ByteArray.toList] using aux 0 []

private theorem decode (s : String) : String.fromUTF8? ⟨s.toUTF8.toList.toArray⟩ = some s := by
  simp [bytes, String.fromUTF8?, s.isValidUTF8]

private def lim : Target.Limits :=
  Lower.limitsOf (waxAddr mt.address) (some (UInt64.ofNat mt.limits.min.val,
    mt.limits.max.map fun x => UInt64.ofNat x.val)) none false

private def out : Target.Text.ModuleField :=
  .import_ md nm (some (Convert.memName 0)) (.memory (lim mt)) []

private def lowered : Target.Text.Module := { fields := [out md nm mt] }

private def payload : Target.Module := { imports := [⟨md, nm, .memory (lim mt)⟩] }

private theorem expand : Lower.expandSplices (ast md nm mt s) = .ok (ast md nm mt s) := by
  with_unfolding_all rfl

private theorem flatten : Lower.flattenConditionals (ast md nm mt s) = ast md nm mt s := by
  with_unfolding_all rfl

/-- The environment `collectEnv` returns: the memory and the synthesized `<string>` type. -/
private def env : Elab.ModuleEnv :=
  { types := [("<string>", Lower.stringType)], recGroups := [["<string>"]]
    memories := [(Convert.memName 0, waxAddr mt.address, none, false)] }

private theorem collect :
    Lower.collectEnv (ast md nm mt s) = .ok ([("<string>", Lower.stringType)], env mt) := by
  with_unfolding_all rfl

private theorem checkModule_eq (h : mt.Valid) :
    Lower.Check.checkModule (ast md nm mt s) = .ok () := by
  unfold Lower.Check.checkModule
  have hm := checkMemory_of_valid mt h
  simp at hm
  simp [ast, hm, Lower.Check.checkTypeNames, Lower.Check.reservedTypeNames]
  with_unfolding_all rfl

/-- Either field pass, in any context: the memory step emits the one lowered field. -/
private theorem pass (C : Lower.FieldCtx) (E : Elab.ModuleEnv) :
    Lower.lowerFields C (ast md nm mt s) { env := E } =
      .ok { env := E, out := [out md nm mt], prov := [.leaf C.run] } := by
  have host : Lower.wasmName "an import module name" md.toUTF8.toList = .ok md := by
    unfold Lower.wasmName
    rw [show Lower.SourceBytes.bytes md.toUTF8.toList = md.toUTF8.toList from rfl, decode]
  have name (i : Ident) (k : ImportKind) : Lower.importName
      ⟨i, k, [⟨"import", some (.ofDesc (.string none nm.toUTF8.toList) s.value),
        none, s.attr⟩]⟩ = .ok nm := by
    change (match String.fromUTF8? ⟨nm.toUTF8.toList.toArray⟩ with
      | some n => Except.ok n | none => .error "a name is not valid UTF-8") = _
    rw [decode]
  simp only [Lower.lowerFields, Lower.lowerFieldsRec, Lower.lowerLocatedRec, Lower.lowerField,
    ast, host, name]
  with_unfolding_all rfl

private theorem sigs : Lower.Reuse.sigsOf (ast md nm mt s) = [] := by
  with_unfolding_all rfl

private theorem synth (r : String → String) (c : Bool) :
    Lower.synthesizedFields r [] [out md nm mt] c = [] := by
  have ht : Lower.fieldTypeRefs (out md nm mt) = [] := by with_unfolding_all rfl
  have hi : Lower.fieldInstrs (out md nm mt) = [] := by with_unfolding_all rfl
  have ho : Lower.HashOrder.foldOrder [] = [] := by with_unfolding_all rfl
  simp only [Lower.synthesizedFields, List.flatMap_cons, List.flatMap_nil, ht, hi]
  simp [out, ho]

private theorem lowerModule_eq (h : mt.Valid) :
    Lower.lowerModule (ast md nm mt s) = .ok (lowered md nm mt) := by
  unfold Lower.lowerModule Lower.lowerModuleProv Lower.lowerModuleAll
  have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
    fun _ _ => rfl
  simp only [expand, hb, checkModule_eq md nm mt s h, flatten, collect, pass]
  simp only [sigs, synth, List.append_nil]
  with_unfolding_all rfl

private theorem resolve :
    (Resolve.module_ {} (lowered md nm mt)).map (·.payload) =
      .ok (payload md nm mt) := by
  with_unfolding_all rfl

private theorem limits : Bridge.toCoreLimits (lim mt) = .ok (mt.address, mt.limits) := by
  apply Bridge.toCoreLimits_eq_ok.mpr
  obtain ⟨ad, ⟨mi, ma⟩⟩ := mt
  cases ad <;> cases ma <;>
    simp [lim, waxAddr, Lower.limitsOf, Lower.addrType, Bridge.toTargetLimits, Bridge.toTargetAddr]

private theorem bridge :
    Bridge.toCoreModule (payload md nm mt) = .ok (core md nm mt, { tableInit := [] }) := by
  simp only [payload, Bridge.toCoreModule, Bridge.mapRes, Bridge.toCoreImport,
    Bridge.toCoreExternType, Bridge.toCoreMem, limits]
  with_unfolding_all rfl

theorem compileCore (hv : mt.Valid) :
    RoundTrip.compileCore (ast md nm mt s) = .ok (core md nm mt) := by
  have hr := resolve md nm mt
  unfold RoundTrip.compileCore
  rw [lowerModule_eq md nm mt s hv]
  cases hm : Resolve.module_ {} (lowered md nm mt) with
  | error e => rw [hm] at hr; cases hr
  | ok o =>
    rw [hm] at hr
    have hp : o.payload = payload md nm mt := by simpa [Except.map] using hr
    simp only [bind, Except.bind, hm, hp, bridge]; rfl

theorem ast_of_reloc {p : Module Loc} (h : relocModule Loc.dummy p = ast md nm mt {}) :
    ∃ s, p = ast md nm mt s := by
  rcases p with _ | ⟨⟨f, lf⟩, _ | ⟨f2, ps⟩⟩ <;>
    simp [relocModule, relocLocatedFields, relocLocatedField, ast] at h
  cases f <;> simp [relocField] at h
  rename_i host decl
  obtain ⟨b, lb⟩ := host
  obtain ⟨⟨⟨x, lx⟩, k, attrs⟩, ld⟩ := decl
  cases k <;> simp [relocImportDecl, relocImportKind, relocLocated, relocIdent] at h
  rcases attrs with _ | ⟨⟨n, v, g, la⟩, _ | ⟨a2, as⟩⟩ <;> simp [relocAttribute] at h
  cases v <;> simp [relocOptInstr] at h
  rename_i ins
  obtain ⟨d, lv, hints⟩ := ins
  simp [relocInstr, Instr.ofDesc] at h
  obtain ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨hd, hh⟩, rfl⟩ := h
  cases hints
  simp [relocHints] at hh
  obtain ⟨rfl, rfl, rfl⟩ := hh
  cases d <;> simp [relocDesc] at hd
  obtain ⟨rfl, rfl⟩ := hd
  refine ⟨⟨lf, lb, ld, lx, la, lv⟩, ?_⟩
  simp [ast, Instr.ofDesc]

theorem render : Render.render (ast md nm mt s) = .ok (text md nm mt) := by
  have hx : Convert.memName 0 = "m_0" := by
    show "m_" ++ Nat.repr 0 = "m_0"
    apply String.ext
    rw [String.toList_append, Nat.toList_repr, Nat.toDigits_of_lt_base (by decide),
      show Nat.digitChar 0 = '0' from Nat.digitChar_eq_zero.mpr rfl]
    rfl
  simp only [ast, hx, Render.render, List.mapM_cons, List.mapM_nil, Render.field,
    Render.importDecl, Render.attributes, Render.attr, Instr.ofDesc, Render.expr]
  have str (v : String) : toString v = v := rfl
  unfold text
  cases waxAddr mt.address <;> cases mt.limits.max.map (fun x => UInt64.ofNat x.val) <;>
    apply congrArg Except.ok <;> apply String.ext <;>
    simp [str, Render.memoryDecl, memText, limText, atName, String.toList_append]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemImportOnly
