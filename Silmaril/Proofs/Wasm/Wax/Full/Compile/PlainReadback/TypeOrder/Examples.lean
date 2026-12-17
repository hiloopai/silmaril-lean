module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.Defs
import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Thms
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms
import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Thms
import Silmaril.Wasm.Wax.Full.Compile.Wat.Image.Thms
import Silmaril.Wasm.Verify.Kernel.Defs
import all Init.Data.String.Defs
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice.Pattern
import all Init.Data.String.Pattern.String
import all Init.Data.Repr
import all Init.Data.Range.Basic
import all Init.Data.List.Sort.Basic

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples

open Silmaril Silmaril.Wasm.Text Silmaril.Wasm.Text.Core Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Wax.Full PlainReadback PlainReadback.TypeOrder PlainReadback.TypeOrder.Examples

theorem simple_resolves (e f : Option String) :
    (Resolve.module_ {} (simpleTarget e f)).toOption.map (·.payload) =
      some (payload (simpleFields e f)) := by kernel_rfl

theorem nested_resolves (e f x : Option String) :
    (Resolve.module_ {} (nestedTarget e f x)).toOption.map (·.payload) =
      some (payload (nestedFields e f)) := by cases x <;> kernel_rfl

private def tag := L [K "tag", .atom (.id "e"), L [K "param", K "i32"]]

private def xs := [tag, L [K "func", .atom (.id "f")]]

private def ys := [tag, L [K "func", .atom (.id "f"), L [K "param", .atom (.id "x"), K "i32"],
  L [K "result", K "i32", K "i32"], K "block", L [K "result", K "i32", K "i32"],
  K "unreachable", K "end"]]

private def fs := simpleFields (some "e") (some "f")
private def gs := nestedFields (some "e") (some "f")

private theorem simple_fields : Fields (doc xs) xs (outputs fs) (outputs fs) := by
  have walk : Pass (context (outputs fs)) xs (outputs fs) :=
    .cons (by kernel_rfl) (.cons (by kernel_rfl) .nil)
  exact ⟨rfl, walk, walk, rfl, by decide +kernel, rfl, by decide +kernel⟩

private theorem nested_fields : Fields (doc ys) ys (outputs gs) (outputs gs) := by
  have walk : Pass (context (outputs gs)) ys (outputs gs) :=
    .cons (by kernel_rfl) (.cons (by kernel_rfl) .nil)
  exact ⟨rfl, walk, walk, rfl, by decide +kernel, rfl, by decide +kernel⟩

private theorem simple_domain : Domain fs := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro t ht
    simp [fs, simpleFields, Field.uses] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro fn hf
    simp [functions, fs, simpleFields] at hf
    subst fn; rfl

private theorem nested_domain : Domain gs := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro t ht
    simp [gs, nestedFields, Field.uses] at ht
    rcases ht with rfl | rfl | rfl <;> rfl
  · intro fn hf
    simp [functions, gs, nestedFields] at hf
    subst fn
    simp only [List.map_cons, List.map_nil, Rename.instr, Rename.block]
    kernel_rfl

private def simpleWat := "(tag $e (param i32))\n(func $f)\n"

private def nestedWat := r#"(tag $e (param i32))
(func $f (param $x i32) (result i32 i32)
  block (result i32 i32)
    unreachable
  end
)
"#

theorem simple_readback : Regression simple (simpleFields (some "e") (some "f")) := by
  refine ⟨by kernel_rfl, by kernel_rfl, by decide +kernel, ?_⟩

  refine TypeOrder.compileWat (opts := {}) (src := simple) (fs := fs)
    (p := (frontEnd {} simple).toOption.getD [])
    (t := simpleTarget (some "e") (some "f"))
    (s := simpleWat) (x := doc xs) (xs := xs) (first := outputs fs)
    ?_ ?_ ?_ (simple_resolves (some "e") (some "f")) ?_ ?_ simple_fields simple_domain
  all_goals kernel_rfl

theorem nested_readback : Regression nested (nestedFields (some "e") (some "f")) := by
  refine ⟨by kernel_rfl, by kernel_rfl, by decide +kernel, ?_⟩

  refine TypeOrder.compileWat (opts := {}) (src := nested) (fs := gs)
    (p := (frontEnd {} nested).toOption.getD [])
    (t := nestedTarget (some "e") (some "f") (some "x"))
    (s := nestedWat) (x := doc ys) (xs := ys) (first := outputs gs)
    ?_ ?_ ?_ (nested_resolves (some "e") (some "f") (some "x"))
    ?_ ?_ nested_fields nested_domain
  all_goals kernel_rfl

/-! The explicit declaration exercises name checking and lowering before the two
readers run. Keep the parsed spans, resolver metadata and both Core modules exact. -/

private def parsed : Module Loc :=
  [⟨.type_ [⟨(⟨"t", ⟨5, 6⟩⟩, ⟨.func ⟨[], []⟩, none, true, none, none⟩), ⟨0, 14⟩⟩], ⟨0, 14⟩⟩,
   ⟨.tag ⟨"e", ⟨19, 20⟩⟩ none (some ⟨[⟨(none, .i32), ⟨21, 24⟩⟩], []⟩) [], ⟨15, 26⟩⟩,
   ⟨.func ⟨"g", ⟨30, 31⟩⟩ (some ⟨"t", ⟨33, 34⟩⟩) none (none, []) [], ⟨27, 37⟩⟩,
   ⟨.func ⟨"h", ⟨41, 42⟩⟩ none (some ⟨[], []⟩) (none, []) [], ⟨38, 47⟩⟩,
   ⟨.func ⟨"f", ⟨51, 52⟩⟩ none (some ⟨[⟨(some ⟨"x", ⟨53, 54⟩⟩, .i64), ⟨53, 59⟩⟩], []⟩)
      (none, []) [], ⟨48, 63⟩⟩]

private def lowered : Target.Text.Module :=
  { fields := [
    .types #[(some "t", { typ := .func ⟨#[], #[]⟩, supertype := none, final := true })],
    .tag (some "e") (none, some ⟨#[(none, .i32)], #[]⟩) [],
    .func (some "g") (some (.id "t"), none) [] [] [] none,
    .func (some "h") (none, some ⟨#[], #[]⟩) [] [] [] none,
    .func (some "f") (none, some ⟨#[(some "x", .i64)], #[]⟩) [] [] [] none] }

private theorem front : frontEnd {} explicitSource = .ok parsed := by kernel_rfl

-- The name check uses a hash set. Discharge empty-set membership by its law.
private theorem lower : Lower.lowerModule parsed (Pipeline.moduleOptions {}) = .ok lowered := by
  have names : Lower.Check.checkTypeNames parsed = .ok () := by
    simp [Lower.Check.checkTypeNames, parsed, Lower.Check.reservedTypeNames]
    kernel_rfl
  have checked : Lower.Check.checkModule parsed = .ok () := by
    unfold Lower.Check.checkModule
    rw [names]
    kernel_rfl
  have expand : Lower.expandSplices parsed = .ok parsed := by kernel_rfl
  unfold Lower.lowerModule Lower.lowerModuleProv Lower.lowerModuleAll
  have ok {α β : Type} (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
  simp only [expand, ok, checked]
  change _ = Except.ok lowered
  kernel_rfl

private def output : Target.Output :=
  { payload := { types := [entry emptySig, entry wideSig, entry tagSig]
                 functions := [0, 0, 1], tags := [2], code := [⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩] }
    metadata := { names := { functions := [(0, "g"), (1, "h"), (2, "f")], types := [(0, "t")],
                             locals := [(2, [(0, "x")])], tags := [(0, "e")] } } }

open Binary.Decode in
private theorem fits : Fits.module output.payload := by
  constructor <;> simp [output, entry, emptySig, wideSig, tagSig, Fits.recType, Fits.subType,
    Fits.compType, Fits.funcType, Fits.valType, Fits.instrs, Bridge.toTargetFunc, Bridge.toTargetVal,
    Wasm.ValType.i32, Wasm.ValType.i64]

open Pipeline in
private theorem compiled :
    Pipeline.compileWat {} .plain explicitSource = .ok explicitWat ∧
    compile {} explicitSource = (Binary.outputBytes output).mapError Pipeline.Error.encode := by
  have hr : Resolve.module_ (resolveOptions {}) lowered = .ok output := by kernel_rfl
  have hc : openConds parsed = [] := by kernel_rfl
  constructor
  · unfold Pipeline.compileWat toWat
    simp only [front, hc, lower, Except.mapError, bind, Except.bind, List.isEmpty_nil, ↓reduceIte]
    kernel_rfl
  · unfold compile toOutput
    simp only [front, hc, lower, hr, Except.mapError, bind, Except.bind, List.isEmpty_nil, ↓reduceIte]
    kernel_rfl

open Binary.Decode in
private theorem decoded :
    ((Pipeline.compile {} explicitSource).toOption.bind fun bytes =>
      (decodeModule bytes).toOption.map fun d => Bridge.toCoreModule d.output.payload) =
      some (.ok (explicitCore [emptySig, wideSig, tagSig] ⟨2⟩ ⟨1⟩, {})) := by
  have hs : (Binary.outputBytes output).toOption.isSome = true := by
    have sort : ([(0, "g"), (1, "h"), (2, "f")] : List (Nat × String)).mergeSort
        (fun a b => a.1 ≤ b.1) = [(0, "g"), (1, "h"), (2, "f")] :=
      List.mergeSort_of_pairwise (by decide)
    simp only [Binary.outputBytes, Binary.output, Binary.nameSection, Binary.nameSubsection,
      Binary.sortedNames, output, sort]
    change _ = true
    kernel_rfl
  obtain ⟨b, hb⟩ : ∃ b, Binary.outputBytes output = .ok b := by
    cases h : Binary.outputBytes output <;> simp_all [Except.toOption]
  obtain ⟨d, hd, hp, _⟩ := decodeModule_outputBytes_meta output fits rfl (by simp [output])
    (by decide) hb
  rw [compiled.2, hb]
  change (decodeModule b).toOption.map _ = _
  rw [hd]
  change some (Bridge.toCoreModule d.output.payload) = _
  rw [hp]
  kernel_rfl

private def fieldsWithType :=
  [L [K "type", .atom (.id "t"), L [K "func"]], tag,
   L [K "func", .atom (.id "g"), L [K "type", .atom (.id "t")]],
   L [K "func", .atom (.id "h")],
   L [K "func", .atom (.id "f"), L [K "param", .atom (.id "x"), K "i64"]]]

private def outsWithType : List FieldOut :=
  [([.type (funcRec emptySig)],
     { types := [some "t"], fields := [[]], typedefs := [some (funcRec emptySig, 0)] }, []),
   ([.tag ⟨1⟩], { tags := [some "e"] }, [tagSig]),
   ([.func ⟨⟨0⟩, [], []⟩], { funcs := [some "g"] }, []),
   ([.func ⟨⟨0⟩, [], []⟩], { funcs := [some "h"] }, [emptySig]),
   ([.func ⟨⟨2⟩, [], []⟩], { funcs := [some "f"] }, [wideSig])]

private theorem explicit_fields :
    Fields (doc fieldsWithType) fieldsWithType outsWithType outsWithType := by
  have walk : Pass (context outsWithType) fieldsWithType outsWithType :=
    .cons (by kernel_rfl) (.cons (by kernel_rfl) (.cons (by kernel_rfl)
      (.cons (by kernel_rfl) (.cons (by kernel_rfl) .nil))))
  exact ⟨rfl, walk, walk, rfl, by decide +kernel, rfl, by decide +kernel⟩

theorem explicit_readback : ExplicitRegression := by
  have ht : Tables [emptySig, tagSig, wideSig] [emptySig, wideSig, tagSig] := by
    refine (Explicit.correspondence (pre := [emptySig])
      (xs := [tagSig, emptySig, wideSig]) (ys := [emptySig, wideSig, tagSig])
      (by simp) ?_ ?_ (by decide +kernel)).1
    · intro f; simp; tauto
    · intro f hf
      simp at hf
      rcases hf with rfl | rfl | rfl | rfl <;> rfl
  have hx : Wat.coreReading explicitWat = some (doc fieldsWithType) := by kernel_rfl
  have hs := supported (m := explicitCore [emptySig, tagSig, wideSig] ⟨1⟩ ⟨2⟩)
    ⟨_, _, _, explicit_fields, by kernel_rfl⟩
  have forward : reorder [emptySig, tagSig, wideSig] [emptySig, wideSig, tagSig]
      (explicitCore [emptySig, tagSig, wideSig] ⟨1⟩ ⟨2⟩) =
        explicitCore [emptySig, wideSig, tagSig] ⟨2⟩ ⟨1⟩ := by kernel_rfl
  refine ⟨compiled.1, Option.bind_eq_some_iff.mpr ⟨_, hx, hs⟩,
    ⟨_, Wat.coreReading_sound hx, Wasm.Binaryen.Toolkit.Wat.parseSupported?_sound hs⟩,
    decoded, ht, forward, ?_⟩
  rw [← forward]
  exact roundTrip ht rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples
