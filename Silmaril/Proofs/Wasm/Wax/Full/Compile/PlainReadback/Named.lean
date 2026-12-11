module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Examples.Defs
import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms
import all Init.Data.String.Defs
import all Init.Data.Repr

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.Named

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wax.Full PlainReadback PlainReadback.Examples

private def printed := r#"(module $demo
  (global $g i32
    i32.const 40
  )
  (func $run (export "run") (result i32)
    global.get $g
    i32.const 2
    i32.add
  )
)
"#

private def fs : List Text.SExp :=
  [L [K "global", .atom (.id "g"), K "i32", K "i32.const", K "40"],
   L [K "func", .atom (.id "run"), L [K "export", .atom (.str [114, 117, 110])],
     L [K "result", K "i32"], K "global.get", .atom (.id "g"), K "i32.const", K "2", K "i32.add"]]

private def tree := doc [L (K "module" :: .atom (.id "demo") :: fs)]

private def os : List FieldOut :=
  [([.global ⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 40]⟩], { globals := [some "g"] }, []),
   (.func ⟨⟨0⟩, [], [.globalGet ⟨0⟩, .intConst .i32 2, .intBinOp .i32 .add]⟩ ::
     selfExports ["run"], { funcs := [some "run"] }, [⟨[], [.num (.int .i32)]⟩])]

private theorem fields : Fields tree fs os os := by
  have h : Pass (context os) fs os := .cons rfl (.cons rfl .nil)
  exact ⟨rfl, h, h, rfl, by decide +kernel, rfl, by decide⟩

set_option maxRecDepth 2048 in
private theorem render : Wat.renderModule .plain demo = .ok printed := by
  with_unfolding_all rfl

private def tokens : List Tok :=
  [.lp, .atom (.sym "module"), .atom (.id "demo"),
   .lp, .atom (.sym "global"), .atom (.id "g"), .atom (.sym "i32"),
   .atom (.sym "i32.const"), .atom (.sym "40"), .rp,
   .lp, .atom (.sym "func"), .atom (.id "run"),
   .lp, .atom (.sym "export"), .atom (.str [114, 117, 110]), .rp,
   .lp, .atom (.sym "result"), .atom (.sym "i32"), .rp,
   .atom (.sym "global.get"), .atom (.id "g"), .atom (.sym "i32.const"),
   .atom (.sym "2"), .atom (.sym "i32.add"), .rp, .rp]

private theorem word {c : Char} {cs : Chars} {ts : List Tok} (hc : IsIdChar c)
    (hq : ¬ (c = '$' ∧ cs.head? = some '"')) (hf : followAtomB .core3 false (idRun cs).2 = true)
    (h : Spelling (idRun cs).2 ts) :
    Spelling (c :: cs) (.atom (classify (c :: (idRun cs).1)) :: ts) :=
  .word hc hq rfl hf h

set_option maxHeartbeats 1000000 in
private theorem spelling : Spelling printed.toList tokens := by
  repeat first
    | exact .nil
    | apply Spelling.space <;> [decide; skip]
    | apply Spelling.left <;> [decide; decide; skip]
    | apply Spelling.right
    | apply word <;> [decide; decide; decide; skip]
    | refine Spelling.str (body := "run".toList) (rest := _) rfl (by decide) (by decide) ?_

theorem demo_matches :
    ∃ o, Resolve.module_ {} demo = .ok o ∧ Matches demo o.payload ∧
      Bridge.toCoreModule o.payload = .ok (demoCore, {}) := by
  have hr : ((Resolve.module_ {} demo).toOption.map (fun o => Bridge.toCoreModule o.payload)) =
      some (.ok (demoCore, {})) := by with_unfolding_all rfl
  cases ho : Resolve.module_ {} demo with
  | error => rw [ho] at hr; contradiction
  | ok o =>
    rw [ho] at hr
    have hm : Bridge.toCoreModule o.payload = .ok (demoCore, {}) := Option.some.inj hr
    have ht : Trees tokens [L (K "module" :: .atom (.id "demo") :: fs)] :=
      treesExec?_sound (by rfl)
    exact ⟨o, rfl, matches_of_spelling render spelling ht fields
      (Bridge.toTargetModule_toCoreModule hm), hm⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.Named
