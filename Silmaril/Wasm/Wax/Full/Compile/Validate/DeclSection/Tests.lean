module

import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclSection.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDesc.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclSection.Thms

/-! # Declarations, declaratively: a module with every kind of declaration

`declMod` has one function type `[] → []` (type 0) and imports an immutable `i32` global
(global 0). It defines one function, a nullable `funcref` table initialized with
`ref.null func`, a memory, an `i32` global initialized with `global.get 0` (global 1), an
active element segment `(ref func)` with offset `i32.const 0`, an active data segment with
offset `i32.const 0`, two exports and a start function.

* `declMod_declsOk` derives `DeclsOk` from the checker through `checkDecls_ok_iff`.
* `globalInit_constOk` and `offset_constOk` are hand-written `ConstOk` proofs, each with a
  `BodyB` derivation; `checkConst_ok_iff` turns them into checker acceptance.
* Negative controls: `mutMod` imports a mutable global, which the global initializer
  reads; `dupMod` exports two items under one name. Neither is `DeclsOk`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate.DeclSectionTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def fnT : BSubType where
  typ := .func { params := #[], results := #[] }
  supertype := none
  final := true
  descriptor := none
  describes := none

/-- A nullable `funcref` table initialized with `ref.null func`. -/
def funcTable : Table where
  type := ⟨{ min := 1, max := none }, ⟨true, .func⟩⟩
  init := some [.refNull .func]

def gExport : Export := { name := "g", kind := .global, index := 1 }

/-- An active `(ref func)` segment at offset `i32.const 0`. -/
def funcElem : Elem where
  type := ⟨false, .func⟩
  init := [[.refFunc 0]]
  mode := .active 0 [.const (.i32 0)]

def declMod : Module where
  types := [#[(none, fnT)]]
  imports := [{ module := "env", name := "g", desc := .global ⟨false, .i32⟩ }]
  functions := [0]
  tables := [funcTable]
  memories := [{ min := 1, max := none }]
  globals := [{ type := ⟨false, .i32⟩, init := [.globalGet 0] }]
  exports := [{ name := "f", kind := .func, index := 0 }, gExport]
  start := some 0
  elem := [funcElem]
  code := [{ locals := [], body := [] }]
  data := [{ init := ByteArray.empty, mode := .active 0 [.const (.i32 0)] }]

/-- The module context. -/
abbrev C : Ctx := moduleCtx declMod true

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem ne_ok_of_toBool {e : Except String Unit} (h : e.toBool = false) : e ≠ .ok () := by
  rintro rfl; simp [Except.toBool] at h

theorem declMod_types : checkTypes declMod.types = .ok () := ok_of_toBool (by decide +kernel)

theorem declMod_decls : checkDecls declMod C = .ok () := ok_of_toBool (by decide +kernel)

/-- **`DeclsOk`, from the checker.** -/
theorem declMod_declsOk : DeclsOk declMod C := (checkDecls_ok_iff declMod_types).1 declMod_decls

/-- One field of the derived judgement: the export names are distinct. -/
example : (declMod.exports.map (·.name)).Nodup := declMod_declsOk.exportNames

theorem L : C.SubLaws :=
  moduleCtx_subLaws ((TypeEnv.checkWf_iff _).1 (by decide +kernel))

theorem R : C.RefUp := moduleCtx_refUp declMod true
theorem N : C.NullLaws := moduleCtx_nullLaws declMod true
theorem D : C.DescLaws := moduleCtx_descLaws declMod_types

/-- The context of the global initializer: the imported global only. -/
abbrev Cg : Ctx := { C with globals := C.globals.extract 0 1 }

/-- **A hand-written `ConstOk`**: the initializer `global.get 0` reads the immutable
import. -/
theorem globalInit_constOk : ConstOk Cg [.i32] [.globalGet 0] where
  const := by decide
  globals x hx := by
    simp only [List.mem_singleton, Instr.globalGet.injEq] at hx
    subst hx
    exact ⟨⟨false, .i32⟩, by decide +kernel, rfl⟩
  typed := ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (a := []) (b := [.i32]) (.plain rfl (by decide +kernel)) trivial rfl) .nil)
    ⟨.inl rfl, trivial⟩⟩

/-- **A hand-written `ConstOk`**: the offset `i32.const 0`. -/
theorem offset_constOk : ConstOk C [.i32] [.const (.i32 0)] where
  const := by decide
  globals x hx := by simp at hx
  typed := ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [.i32]) (.plain rfl rfl) trivial rfl) .nil) ⟨.inl rfl, trivial⟩⟩

/-- The checker accepts the global initializer, from `ConstOk`. -/
theorem globalInit_checked : checkConst Cg [.i32] [.globalGet 0] = .ok () :=
  (checkConst_ok_iff (subLaws_globals L _) (refUp_globals R _) (nullLaws_globals N _)
    (descLaws_globals D _)).2 globalInit_constOk

/-- The checker accepts the offset, from `ConstOk`. -/
theorem offset_checked : checkConst C [.i32] [.const (.i32 0)] = .ok () :=
  (checkConst_ok_iff L R N D).2 offset_constOk

/-! ## Negative controls -/

/-- The imported global is mutable: the global initializer reads a mutable global. -/
def mutMod : Module :=
  { declMod with imports := [{ module := "env", name := "g", desc := .global ⟨true, .i32⟩ }] }

/-- Two exports named `f`. -/
def dupMod : Module :=
  { declMod with exports := [{ name := "f", kind := .func, index := 0 },
    { name := "f", kind := .global, index := 1 }] }

theorem mutMod_not : ¬ DeclsOk mutMod (moduleCtx mutMod true) := fun h =>
  ne_ok_of_toBool (by decide +kernel) ((checkDecls_ok_iff (m := mutMod) declMod_types).2 h)

/-- The reason, declaratively: the initializer's read is not `ConstOk`. -/
theorem mutInit_not :
    ¬ ConstOk { moduleCtx mutMod true with globals := (moduleCtx mutMod true).globals.extract 0 1 }
      [.i32] [.globalGet 0] := fun h => by
  obtain ⟨g, hg, hm⟩ := h.globals 0 (by simp)
  have : g = ⟨true, .i32⟩ := by
    have h' : (moduleCtx mutMod true).globals.extract 0 1 = #[⟨true, .i32⟩] := by decide +kernel
    simp only [h'] at hg
    simpa using hg.symm
  subst this
  cases hm

theorem dupMod_not : ¬ DeclsOk dupMod (moduleCtx dupMod true) := fun h =>
  absurd h.exportNames (by decide)

meta section

#guard (checkDecls declMod (moduleCtx declMod true)).toBool
#guard !(checkDecls mutMod (moduleCtx mutMod true)).toBool
#guard !(checkDecls dupMod (moduleCtx dupMod true)).toBool
#guard (checkConst C [.i32] [.const (.i32 0)]).toBool

end

end Silmaril.Wasm.Wax.Full.Validate.DeclSectionTests
