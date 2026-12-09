module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

/-! # The `ktreesAst`-profile module at arbitrary locations, with arbitrary bodies

The pipeline lowers the freshly parsed AST, which carries the parser's locations. The lowering
obligation `Task.lowerKTrees` is therefore about every module relocation-equal to `ktreesAst fs`.
This file names the shape of those modules:

* `ktypeAt t L`: the type field `type $t_k = fn(T, T) -> T`, with every location in `L`.
* `kfnAt i f name L`: function `i`'s field, with every location in `L` and the body `L.body`.
  The body is arbitrary here. How it relates to `f.2.wax` is a separate condition.
* `ktreesAstAt fs T0 T1 Ls`: both type fields, then function `i`'s field at `Ls[i]`.

With every location `Loc.dummy` and every body `[f.2.wax]`, `ktreesAstAt` is `ktreesAst fs`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The locations of a type field. -/
structure KTyLocs where
  field : Loc
  entry : Loc
  id : Loc
  p0 : Loc
  p1 : Loc

/-- The locations and body of a function field. -/
structure KFnLocs where
  field : Loc
  id : Loc
  ty : Loc
  x0 : Loc
  x1 : Loc
  p0 : Loc
  p1 : Loc
  attrVal : Loc
  attrSpan : Loc
  body : List (Instr Loc)

/-- The type field of width `t`, at the locations `L`. -/
def ktypeAt (t : Silmaril.Wasm.IntType) (L : KTyLocs) : Located (ModuleField Loc) :=
  let vt := Convert.numType (.int t)
  ⟨.type_ [⟨(⟨Convert.typeName (tyNum t), L.id⟩,
      (⟨.func ⟨[⟨(none, vt), L.p0⟩, ⟨(none, vt), L.p1⟩], [vt]⟩, none, true, none, none⟩ :
        SubType)), L.entry⟩], L.field⟩

/-- Function `i`'s field, at the locations and with the body of `L`. -/
def kfnAt (i : Nat) (f : KFn) (name : String) (L : KFnLocs) : Located (ModuleField Loc) :=
  let vt := Convert.numType (.int f.1)
  ⟨.func ⟨Convert.funcName i, L.id⟩ (some ⟨Convert.typeName (tyNum f.1), L.ty⟩)
    (some ⟨[⟨(some ⟨Convert.localName 0, L.x0⟩, vt), L.p0⟩,
      ⟨(some ⟨Convert.localName 1, L.x1⟩, vt), L.p1⟩], [vt]⟩)
    (none, L.body)
    [{ name := "export", value := some (.mk (.string none name.toUTF8.toList) L.attrVal {}),
       guard := none, span := L.attrSpan }], L.field⟩

/-- The profile module at the locations `T0`, `T1` and `Ls`. -/
def ktreesAstAt (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs) : Module Loc :=
  ktypeAt .i32 T0 :: ktypeAt .i64 T1 ::
    (fs.zipIdx.zip Ls).map fun ((p, i), L) => kfnAt i p.2 p.1 L

/-- The body condition: each located body relocates to its tree's expression. -/
def BodiesOk (fs : List (String × KFn)) (Ls : List KFnLocs) : Prop :=
  ∀ x ∈ fs.zip Ls, relocInstrs Loc.dummy x.2.body = [x.1.2.2.wax]

/-- The elaboration signature `(T, T) → T` of a function of width `t`. -/
def kSig (t : Silmaril.Wasm.IntType) : Elab.FuncSig :=
  ⟨[Convert.numType (.int t), Convert.numType (.int t)], [Convert.numType (.int t)]⟩

/-- The declared subtype of width `t`, at the locations `L`. -/
def kSubAt (t : Silmaril.Wasm.IntType) (L : KTyLocs) : SubType :=
  ⟨.func ⟨[⟨(none, Convert.numType (.int t)), L.p0⟩, ⟨(none, Convert.numType (.int t)), L.p1⟩],
    [Convert.numType (.int t)]⟩, none, true, none, none⟩

/-- The types `collectEnv` collects: both declared types, then the synthesized `<string>`. -/
def kTypesAt (T0 T1 : KTyLocs) : List (String × SubType) :=
  [(Convert.typeName 0, kSubAt .i32 T0), (Convert.typeName 1, kSubAt .i64 T1),
    ("<string>", Lower.stringType)]

/-- The module environment `collectEnv` builds: the types, one recursion group each, and every
function's signature in order. -/
def kEnvAt (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs) : Elab.ModuleEnv :=
  { types := kTypesAt T0 T1
    recGroups := [[Convert.typeName 0], [Convert.typeName 1], ["<string>"]]
    functions := (fs.zipIdx.zip Ls).map fun y => (Convert.funcName y.1.2, kSig y.1.1.2.1) }

end Silmaril.Wasm.Wax.Full.Decompile.Param
