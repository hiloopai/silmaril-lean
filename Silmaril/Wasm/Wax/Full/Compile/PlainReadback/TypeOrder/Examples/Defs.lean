module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Plain.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder.Examples

def simple := "tag e(i32);\nfn f() {}\n".toUTF8

def nested := "tag e(i32);\nfn f(x: i32) -> (i32, i32) { do () -> (i32, i32) { unreachable; } }\n".toUTF8

def tagSig : Wasm.FuncType := ⟨[.i32], []⟩
def blockSig : Wasm.FuncType := ⟨[], [.i32, .i32]⟩
def funSig : Wasm.FuncType := ⟨[.i32], [.i32, .i32]⟩

def simpleFields (e f : Option String) : List Field :=
  [.tag e tagSig, .func f { signature := ⟨[], []⟩ }]

/-- Three different signatures. The block moves from index 2 to index 1. -/
def nestedFields (e f : Option String) : List Field :=
  [.tag e tagSig, .func f {
    signature := funSig, uses := [blockSig]
    body := [.block (.typeIdx ⟨2⟩) [.unreachable]]
    code := [.block () (some (.typeUse 1)) [.unreachable]] }]

def simpleTarget (e f : Option String) : Target.Text.Module :=
  { fields := [.tag e (none, some ⟨#[(none, .i32)], #[]⟩) [],
      .func f (none, some ⟨#[], #[]⟩) [] [] [] none] }

def nestedTarget (e f x : Option String) : Target.Text.Module :=
  { fields := [.tag e (none, some ⟨#[(none, .i32)], #[]⟩) [],
      .func f (none, some ⟨#[(x, .i32)], #[.i32, .i32]⟩) []
        [.block none (some (.typeUse (none, some ⟨#[], #[.i32, .i32]⟩))) [.unreachable]] [] none] }

/-- A successful binary run, a Core-only plain profile and distinct actual type
tables, alongside the structural readback relation. -/
def Regression (src : ByteArray) (fs : List Field) : Prop :=
  (Pipeline.compile {} src).toOption.isSome = true ∧
  ((frontEnd {} src).toOption.bind fun p =>
    (Lower.lowerModule p (Pipeline.moduleOptions {})).toOption.bind fun t =>
      (Wat.plainProfile (Pipeline.resolveOptions {}) t).toOption.map Wat.PlainProfile.isCore) =
      some true ∧
  (textOrder fs).map Wasm.Text.Core.funcRec ≠ (binaryOrder fs).map Wasm.Text.Core.funcRec ∧
  Readback {} src fs

/-- `g` names the type, `h` reuses it implicitly, and `f` needs a fresh slot. -/
def explicitSource := "type t = fn();\ntag e(i32);\nfn g: t {}\nfn h() {}\nfn f(x: i64) {}\n".toUTF8

def explicitWat := r#"(type $t (func))
(tag $e (param i32))
(func $g (type $t))
(func $h)
(func $f (param $x i64))
"#

def emptySig : Wasm.FuncType := ⟨[], []⟩
def wideSig : Wasm.FuncType := ⟨[.i64], []⟩

/-- All declarations, including both uses of slot zero. -/
def explicitCore (ts : List Wasm.FuncType) (e f : Wasm.TypeIdx) : Wasm.Module :=
  { types := ts.map Wasm.Text.Core.funcRec, tags := [e]
    funcs := [⟨⟨0⟩, [], []⟩, ⟨⟨0⟩, [], []⟩, ⟨f, [], []⟩] }

def ExplicitRegression : Prop :=
  let a := [emptySig, tagSig, wideSig]
  let b := [emptySig, wideSig, tagSig]
  let m := explicitCore a ⟨1⟩ ⟨2⟩
  let n := explicitCore b ⟨2⟩ ⟨1⟩
  Pipeline.compileWat {} .plain explicitSource = .ok explicitWat ∧
    CoreWat.textCore explicitWat = some m ∧ Wasm.Text.Core.Encodes explicitWat m ∧
    ((Pipeline.compile {} explicitSource).toOption.bind fun bytes =>
      (Binary.Decode.decodeModule bytes).toOption.map fun d =>
        Bridge.toCoreModule d.output.payload) = some (.ok (n, {})) ∧
    Tables a b ∧ reorder a b m = n ∧ reorder b a n = m

end Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder.Examples
