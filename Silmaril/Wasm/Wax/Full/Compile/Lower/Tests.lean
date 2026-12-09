module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs

/-! # Tests of the type and attribute lowering

The expectations are the reference compiler's WAT (`wax` v0.3.0, `-f wat`) for this
source:

```
#![module = "mm"]
#![feature = "custom-descriptors"]
type pt = { x: i32, y: mut i64 };
#[export = "f1"]
#[export]
#[export = "g", if(flag)]
#[priority = 0x1_0]
#[run_once]
#[start]
fn f() {}
```

```
(module $mm
  (@feature "custom-descriptors")
  (type $pt (struct (field $x i32) (field $y (mut i64))))
  (func $f (export "f1") (export "f")
    (@metadata.code.compilation_priority (priority 16) (run_once)))
  (start $f)
  (@if $flag (@then (export "g" (func $f)))))
```
-/

namespace Silmaril.Wasm.Wax.Full.Lower.Tests

meta section

open Target

def l : Loc := ⟨0, 0⟩
def id (s : String) : Ident := ⟨s, l⟩
def str (s : String) : Instr Loc := .mk (.string none s.toUTF8.toList) l {}
def int (s : String) : Instr Loc := .mk (.int s) l {}
def attr (n : String) (v : Option (Instr Loc) := none) (g : Option Full.Cond := none) : Attribute :=
  { name := n, value := v, guard := g.map (⟨·, l⟩), span := l }

def fAttrs : List Attribute :=
  [attr "export" (str "f1"), attr "export", attr "export" (str "g") (some (.var ⟨"flag", l⟩)),
   attr "priority" (int "0x1_0"), attr "run_once", attr "start"]

#guard (exports "f" fAttrs).toOption == some ["f1", "f"]
#guard compilationPriority fAttrs == some { compilation := 16, optimization := some 127 }
#guard (startFields "f" fAttrs).length == 1
#guard match startFields "f" fAttrs with | [.start (.id "f")] => true | _ => false
#guard match guardedExportFields .func "f" fAttrs with
  | .ok [.moduleIf (.var "flag") [.export "g" .func (.id "f")] none] => true
  | _ => false
#guard (moduleName [attr "module" (str "mm")]).toOption == some (some "mm")
#guard match featureAnnotations [⟨.moduleAnnotation [attr "feature" (str "custom-descriptors")], l⟩] with
  | .ok [.featureAnnotation "custom-descriptors"] => true
  | _ => false

-- Without `#[priority]` there is no compilation-priority entry.
#guard compilationPriority [attr "run_once"] == none
-- A non-string export name and a non-UTF-8 name are errors.
#guard (exports "f" [attr "export" (int "3")]).toOption.isNone
#guard (exports "f" [attr "export" (some (.mk (.string none [0xFF]) l {}))]).toOption.isNone

def ptType : Full.SubType :=
  { typ := .struct [⟨(id "x", ⟨false, .value .i32⟩), l⟩, ⟨(id "y", ⟨true, .value .i64⟩), l⟩]
    supertype := none, final := true, descriptor := none, describes := none }

def ptLowered : Target.SubType TIdx String :=
  { typ := .struct #[(some "x", ⟨false, .value .i32⟩), (some "y", ⟨true, .value .i64⟩)]
    supertype := none, final := true }

#guard (subType _root_.id ptType).toOption == some ptLowered

-- A splice left by the typer is not lowered.
#guard (subType _root_.id { ptType with typ := .struct [spliceField l] }).toOption.isNone

-- Block types: none, a value type, an inline type use.
#guard (blockType _root_.id ⟨[], []⟩).isNone
#guard match blockType _root_.id ⟨[], [.i32]⟩ with | some (.valType .i32) => true | _ => false
#guard match blockType _root_.id ⟨[⟨(none, .i32), l⟩], [.i32]⟩ with
  | some (.typeUse (none, some _)) => true | _ => false

#guard intOfString? "0b101" == some 5 && intOfString? "1_000" == some 1000 &&
  intOfString? "0x" == none && intOfString? "12a" == none

end

end Silmaril.Wasm.Wax.Full.Lower.Tests
