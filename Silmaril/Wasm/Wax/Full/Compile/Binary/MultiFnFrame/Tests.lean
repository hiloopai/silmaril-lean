module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms

@[expose] public section

/-! # A three-function shell through the production writer

The payload `P3` has two types (`[i32] → [i32]` and `[] → [i64]`), three functions (types
`0, 1, 0`), two exports and declared locals in several runs: none, `[i64]` and
`[i32, i32, i64, i64, i64]`. Every body is `local.get 0`.
* `shell_P3`, `fits_P3`: the premises `Shell` and `Fits` hold, so the general theorems apply to a
  module with several functions and declared locals.
* `moduleBytes_P3`: the general writer equation `moduleBytes_shell` at `P3`, and `shellBytes_P3`
  lists the bytes.
* `decodeModule_P3`: the certified decoder returns exactly the bridged module `m3`. This is
  checked by the kernel, independently of the general theorems.
* `encodes_P3`, `decode_moduleBytes_P3`: the general `shell_encodes` and
  `decode_moduleBytes_shell` at `P3`. The per-body grammar premise comes from the public
  `CoreGrammar.expr_core` (#9842); determinism of `Emits` identifies its bytes with `bb`. -/

namespace Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

/-- `local.get 0`. -/
def body : List BInstr := [.localGet 0]

/-- The payload. -/
def P3 : Target.Module where
  types := [shellRec [.i32] [.i32], shellRec [] [.i64]]
  functions := [0, 1, 0]
  exports := [⟨"id", .func, 0⟩, ⟨"mix", .func, 2⟩]
  code := [⟨[], body⟩, ⟨[.i64], body⟩, ⟨[.i32, .i32, .i64, .i64, .i64], body⟩]

/-- The body bytes: `local.get 0`, `end`. -/
def bb : List UInt8 := [0x20, 0, 0x0B]

/-- The production writer's bytes. -/
def bytes3 : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0,
   1, 10, 2, 0x60, 1, 0x7F, 1, 0x7F, 0x60, 0, 1, 0x7E,
   3, 4, 3, 0, 1, 0,
   7, 12, 2, 2, 105, 100, 0, 0, 3, 109, 105, 120, 0, 2,
   10, 22, 3, 4, 0, 0x20, 0, 0x0B, 6, 1, 1, 0x7E, 0x20, 0, 0x0B,
   8, 2, 2, 0x7F, 3, 0x7E, 0x20, 0, 0x0B]

theorem emits_body : Binary.Decode.Emits (Binary.expr body) bb := by
  have hf : Binary.Decode.Fits.instrs body := by
    simp [body, Binary.Decode.Fits.instrs, Binary.Decode.Fits.instr]
  obtain ⟨bs, he, -⟩ := Binary.Decode.rb_expr body hf
  have hrun : ((Binary.expr body).run {}).map (·.2.bytes.toList) = .ok bb := by kernel_rfl
  rw [he {}] at hrun
  have : bs = bb := by simpa [Except.map] using hrun
  exact this ▸ he

theorem shell_P3 : Shell P3 where
  imports := rfl
  tables := rfl
  memories := rfl
  tags := rfl
  globals := rfl
  start := rfl
  elem := rfl
  data := rfl
  types := by
    intro r hr
    simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨[.i32], [.i32], rfl, by decide, by decide⟩
    · exact ⟨[], [.i64], rfl, by decide, by decide⟩
  exports := by
    intro e he
    simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  locals := by
    intro c hc
    simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide

theorem fits_P3 : Fits P3 [bb, bb, bb] where
  types_len := by decide
  arity := by
    intro r hr s hs ft hft
    simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
    · simp only [shellRec, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      cases hft
      decide
  functions_len := by decide
  fun_idx := by decide
  exports_len := by decide
  names := by
    intro e he
    simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [show "id".toUTF8.size = 2 by kernel_rfl]; decide
    · rw [show "mix".toUTF8.size = 3 by kernel_rfl]; decide
  export_idx := by decide
  code_len := by decide
  locals := by decide
  bodies := by
    intro p hp
    simp only [P3, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [show (funcBytes [] bb).length = 4 by kernel_rfl]; decide
    · rw [show (funcBytes [.i64] bb).length = 6 by kernel_rfl]; decide
    · rw [show (funcBytes [.i32, .i32, .i64, .i64, .i64] bb).length = 8 by kernel_rfl]; decide
  type_sec := by rw [show (typeContent P3).length = 10 by kernel_rfl]; decide
  func_sec := by rw [show (funcContent P3).length = 4 by kernel_rfl]; decide
  export_sec := by rw [show (exportContent P3).length = 12 by kernel_rfl]; decide
  code_sec := by rw [show (codeContent P3 [bb, bb, bb]).length = 22 by kernel_rfl]; decide

theorem shellBytes_P3 : shellBytes P3 [bb, bb, bb] = bytes3 := by
  kernel_rfl

/-- The general writer equation at `P3`. -/
theorem moduleBytes_P3 : Binary.moduleBytes P3 = .ok ⟨bytes3.toArray⟩ := by
  rw [← shellBytes_P3]
  refine moduleBytes_shell shell_P3 (.cons emits_body (.cons emits_body (.cons emits_body .nil)))
    ?_ fits_P3
  intro c hc
  simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- The bridged Core module of `P3`. -/
def m3 : Silmaril.Wasm.Module :=
  match Bridge.toCoreModule P3 with
  | .ok p => p.1
  | .error _ => {}

theorem toCoreModule_P3 : (Bridge.toCoreModule P3).map Prod.fst = .ok m3 := by
  kernel_rfl

theorem decodeModule_P3 : Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bytes3.toArray⟩ = .ok m3 := by
  kernel_rfl

theorem toCoreModule_P3' : Bridge.toCoreModule P3 = .ok (m3, { tableInit := [] }) := by
  kernel_rfl

/-- Two byte strings emitted by the same writer step are equal. -/
theorem emits_det {e : Binary.Enc Unit} {b₁ b₂ : List UInt8} (h₁ : Binary.Decode.Emits e b₁)
    (h₂ : Binary.Decode.Emits e b₂) : b₁ = b₂ := by
  have h := (h₁ {}).symm.trans (h₂ {})
  simpa using h

/-- The per-body grammar premise, from the public `CoreGrammar.expr_core`. -/
theorem body_core : ∀ e, Bridge.toCoreInstrs body = .ok e →
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb e := by
  intro e h
  obtain ⟨b, he, hg⟩ := CoreGrammar.expr_core (F := Silmaril.Wasm.Binary.Core.Forms.all)
    (l := body) (by decide) h
  exact emits_det he emits_body ▸ hg

theorem hb_P3 : List.Forall₂ (fun c bb' => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb' e) P3.code [bb, bb, bb] :=
  .cons body_core (.cons body_core (.cons body_core .nil))

theorem hd_P3 : ∀ f ∈ m3.funcs, Silmaril.Wasm.Binary.Core.Expr.dataIdxs f.body = [] := by
  have h : m3.funcs.all (fun f => (Silmaril.Wasm.Binary.Core.Expr.dataIdxs f.body).isEmpty) = true := by
    kernel_rfl
  intro f hf
  exact List.isEmpty_iff.mp (List.all_eq_true.mp h f hf)

theorem hmax_P3 : ∀ c ∈ P3.code, c.locals.length ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals := by
  intro c hc
  simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

/-- The general Core grammar theorem at `P3`. -/
theorem encodes_P3 : Silmaril.Wasm.Binary.Core.Encodes bytes3 m3 := by
  rw [← shellBytes_P3]
  exact shell_encodes shell_P3 fits_P3 toCoreModule_P3' hb_P3 hd_P3

/-- The general writer-to-decoder theorem at `P3`. -/
theorem decode_moduleBytes_P3 :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bytes3.toArray⟩ = .ok m3 := by
  refine decode_moduleBytes_shell shell_P3
    (.cons emits_body (.cons emits_body (.cons emits_body .nil))) ?_ fits_P3 toCoreModule_P3' hb_P3
    hd_P3 hmax_P3 moduleBytes_P3
  intro c hc
  simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl⟩

/-! ### With names -/

/-- Function and type names. -/
def N3 : Target.Names where
  functions := [(0, "id"), (1, "k"), (2, "mix")]
  types := [(0, "t_0"), (1, "t_1")]

/-- The writer's bytes with names: the payload, then the `name` section. -/
def namedBytes3 : List UInt8 :=
  bytes3 ++
  [0, 33, 4, 110, 97, 109, 101,
   1, 13, 3, 0, 2, 105, 100, 1, 1, 107, 2, 3, 109, 105, 120,
   4, 11, 2, 0, 3, 116, 95, 48, 1, 3, 116, 95, 49]

theorem nameMapOk_nil : NameMapOk [] where
  sorted := List.Pairwise.nil
  len := by decide
  entries := by simp
  size := by rw [show (nameMapBytes []).length = 1 by kernel_rfl]; decide

theorem nameMapOk_fns : NameMapOk N3.functions where
  sorted := by decide
  len := by decide
  entries := by
    intro p hp
    simp only [N3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, by rw [show "id".toUTF8.size = 2 by kernel_rfl]; decide⟩
    · exact ⟨by decide, by rw [show "k".toUTF8.size = 1 by kernel_rfl]; decide⟩
    · exact ⟨by decide, by rw [show "mix".toUTF8.size = 3 by kernel_rfl]; decide⟩
  size := by rw [show (nameMapBytes N3.functions).length = 13 by kernel_rfl]; decide

theorem nameMapOk_types : NameMapOk N3.types where
  sorted := by decide
  len := by decide
  entries := by
    intro p hp
    simp only [N3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, by rw [show "t_0".toUTF8.size = 3 by kernel_rfl]; decide⟩
    · exact ⟨by decide, by rw [show "t_1".toUTF8.size = 3 by kernel_rfl]; decide⟩
  size := by rw [show (nameMapBytes N3.types).length = 11 by kernel_rfl]; decide

theorem emits_names3 (labels : Bool) : Binary.Decode.Emits (nameBody N3 labels) (directNameBytes N3) := by
  refine emits_nameBody_direct rfl rfl rfl rfl ?_
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h | h <;> rw [h]
  · exact nameMapOk_fns
  · exact nameMapOk_types
  all_goals exact nameMapOk_nil

theorem namedBytes3_eq : shellBytes P3 [bb, bb, bb] ++ nameSecBytes (directNameBytes N3) = namedBytes3 := by
  kernel_rfl

theorem names3_len : (directNameBytes N3).length + 5 < 2 ^ 32 := by
  rw [show (directNameBytes N3).length = 28 by kernel_rfl]; decide

theorem hh_P3 : ∀ c ∈ P3.code, Binary.hasHints c.body = false ∧ Target.attachHints [] c.body = .ok c.body := by
  intro c hc
  simp only [P3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl⟩

/-- The general named writer equation at `P3` with names `N3`. -/
theorem outputBytes_named_P3 (labels : Bool) :
    Binary.outputBytes { payload := P3, metadata := { names := N3 }, encoding := { labelNames := labels } } =
      .ok ⟨namedBytes3.toArray⟩ := by
  rw [← namedBytes3_eq]
  exact outputBytes_named_shell shell_P3 (.cons emits_body (.cons emits_body (.cons emits_body .nil)))
    hh_P3 fits_P3 (emits_nameSection (emits_names3 labels) names3_len)

/-- The general named read-back at `P3`. -/
theorem decode_named_P3 :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨namedBytes3.toArray⟩ = .ok m3 :=
  decode_outputBytes_named_shell shell_P3 (.cons emits_body (.cons emits_body (.cons emits_body .nil)))
    hh_P3 fits_P3 toCoreModule_P3' hb_P3 hd_P3 hmax_P3 (emits_names3 true) names3_len
    (outputBytes_named_P3 true)

/-- The named bytes, decoded by the kernel independently of the general theorems. -/
theorem decodeModule_named_P3 :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨namedBytes3.toArray⟩ = .ok m3 := by
  kernel_rfl

/-! ### With local names -/

/-- Function, local and type names. -/
def L3 : Target.Names where
  functions := [(0, "id"), (1, "k"), (2, "mix")]
  locals := [(0, [(0, "x")]), (2, [(0, "a"), (1, "b"), (5, "z")])]
  types := [(0, "t_0"), (1, "t_1")]

/-- The writer's bytes with function, local and type names. -/
def localBytes3 : List UInt8 :=
  bytes3 ++
  [0, 52, 4, 110, 97, 109, 101,
   1, 13, 3, 0, 2, 105, 100, 1, 1, 107, 2, 3, 109, 105, 120,
   2, 17, 2, 0, 1, 0, 1, 120, 2, 3, 0, 1, 97, 1, 1, 98, 5, 1, 122,
   4, 11, 2, 0, 3, 116, 95, 48, 1, 3, 116, 95, 49]

theorem nameMapOk_abz : NameMapOk [(0, "a"), (1, "b"), (5, "z")] where
  sorted := by decide
  len := by decide
  entries := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, by rw [show "a".toUTF8.size = 1 by kernel_rfl]; decide⟩
    · exact ⟨by decide, by rw [show "b".toUTF8.size = 1 by kernel_rfl]; decide⟩
    · exact ⟨by decide, by rw [show "z".toUTF8.size = 1 by kernel_rfl]; decide⟩
  size := by rw [show (nameMapBytes [(0, "a"), (1, "b"), (5, "z")]).length = 10 by kernel_rfl]; decide

theorem nameMapOk_x : NameMapOk [(0, "x")] where
  sorted := List.pairwise_singleton _ _
  len := by decide
  entries := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨by decide, by rw [show "x".toUTF8.size = 1 by kernel_rfl]; decide⟩
  size := by rw [show (nameMapBytes [(0, "x")]).length = 4 by kernel_rfl]; decide

theorem indirectOk_nil : IndirectMapOk [] where
  sorted := List.Pairwise.nil
  len := by decide
  entries := by simp
  size := by rw [show (indirectMapBytes []).length = 1 by kernel_rfl]; decide

theorem indirectOk_L3 : IndirectMapOk L3.locals where
  sorted := by decide
  len := by decide
  entries := by
    intro p hp
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, nameMapOk_x⟩
    · exact ⟨by decide, nameMapOk_abz⟩
  size := by rw [show (indirectMapBytes L3.locals).length = 17 by kernel_rfl]; decide

theorem namesOk_L3 : NamesOk L3 where
  direct := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h | h | h | h | h | h <;> rw [h]
    · exact nameMapOk_fns
    · exact nameMapOk_types
    all_goals exact nameMapOk_nil
  indirect := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h <;> rw [h]
    · exact indirectOk_L3
    all_goals exact indirectOk_nil

theorem localBytes3_eq :
    shellBytes P3 [bb, bb, bb] ++ nameSecBytes (nameContentBytes L3 true) = localBytes3 := by
  kernel_rfl

theorem localNames3_len : (nameContentBytes L3 true).length + 5 < 2 ^ 32 := by
  rw [show (nameContentBytes L3 true).length = 47 by kernel_rfl]; decide

/-- The general named writer equation at `P3` with local names. -/
theorem outputBytes_local_P3 :
    Binary.outputBytes { payload := P3, metadata := { names := L3 } } = .ok ⟨localBytes3.toArray⟩ := by
  rw [← localBytes3_eq]
  exact outputBytes_named_shell (labels := true) shell_P3
    (.cons emits_body (.cons emits_body (.cons emits_body .nil))) hh_P3 fits_P3
    (emits_nameSection (emits_nameBody rfl namesOk_L3) localNames3_len)

/-- The general named read-back at `P3` with local names. -/
theorem decode_local_P3 :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨localBytes3.toArray⟩ = .ok m3 :=
  decode_outputBytes_named_shell (labels := true) shell_P3
    (.cons emits_body (.cons emits_body (.cons emits_body .nil))) hh_P3 fits_P3 toCoreModule_P3' hb_P3
    hd_P3 hmax_P3 (emits_nameBody rfl namesOk_L3) localNames3_len outputBytes_local_P3

/-- The bytes with local names, decoded by the kernel independently of the general theorems. -/
theorem decodeModule_local_P3 :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨localBytes3.toArray⟩ = .ok m3 := by
  kernel_rfl

end Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame.Tests
