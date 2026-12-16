module

import Silmaril.SSA.LLVMText.Examples
meta import Silmaril.SSA.LLVMText.Examples
meta import Lean.Util.CollectAxioms

/-! Client regressions for literal admission and guarded execution of
Neel Krishnaswami's typed SSA. Negative cases exercise only the reader. -/

namespace Silmaril.SSA.LLVMText.Checks

open Examples

example : clangO0.ir.WellFormed := clangO0.wellFormed
example : lex clangO2.source = clangO2.ir.tokens := clangO2.spelling
example : clangO0.ir.Translates clangO0.ir.translate := clangO0.ir.translate_correct
example : clangO0.ir.run pair readable bytes 32#64 = some (42#32, bytes) := rfl

-- Mixed names and slots, reversed phi order, different byte offset and alignment.
private def mixed := llvm% r#"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"
define i32 @get.other(ptr %p) {
entry:
  %0 = icmp ne ptr %p, null
  br i1 %0, label %read, label %done
read:
  %field = getelementptr inbounds i8, ptr %p, i64 8
  %1 = load i32, ptr %field, align 8
  br label %done
done:
  %v = phi i32 [0, %entry], [%1, %read]
  ret i32 %v
}
"#

example : mixed.ir.locals = ["p", "entry", "0", "read", "field", "1", "done", "v"] := rfl
example : mixed.ir.gep.offset = 8 ∧ mixed.ir.readFirst = false := ⟨rfl, rfl⟩

-- Grant covers the address but the alignment or object extent is insufficient.
example : mixed.ir.run ⟨24, 16⟩ readable bytes 28#64 = none := rfl
example : clangO2.ir.run ⟨32, 7⟩ readable bytes 32#64 = none := rfl
example : clangO2.ir.eval ⟨32, 8⟩ readable bytes 0xffffffffffffffff#64 = none := rfl

/-- error: LLVM getter: expected 'target', got 'define' -/
#guard_msgs in
#check llvm% "define i32 @missing_layout(ptr %p) { }"

-- An implicit argument still consumes slot 0, and the implicit entry consumes 1.
#guard (parse (clangO2.source.replace "readonly %0)" "readonly)")).isOk

-- Check the diagnostic as well as rejection. A no-op edit cannot pass.
private def rejects (source before after message : String) : Bool :=
  match parse (source.replace before after) with
  | .error e => e.contains message
  | .ok _ => false

#guard rejects clangO0.source "store ptr %0" "store ptr %3" "expected '%0'"
#guard rejects clangO0.source "align 8" "align 4" "expected '8'"
#guard rejects clangO0.source "i32 0, i32 1" "i32 0, i32 2" "expected '1'"
#guard rejects clangO0.source "type { i32" "type { i64" "expected 'i32'"
#guard rejects clangO2.source "e-m:e" "E-m:e" "e-m:e"
#guard rejects clangO2.source "readonly" "nonnull" "nonnull"
#guard rejects clangO2.source "i32 @getter" "noundef i32 @getter" "noundef"
#guard rejects clangO2.source "argmem: read" "none" "argmem:"
#guard rejects clangO2.source "attributes #0" "attributes #1" "expected '#0'"
#guard rejects clangO2.source "inbounds i8" "i8" "expected 'inbounds'"
#guard rejects clangO2.source "inbounds i8" "inbounds nuw i8" "nuw"
#guard rejects clangO2.source "i64 4" "i64 -4" "nonnegative"
#guard rejects clangO2.source "i64 4" "i64 9223372036854775808" "signed i64"
#guard rejects clangO2.source "load i32" "load volatile i32" "volatile"
#guard rejects clangO2.source "load i32" "load atomic i32" "atomic"
#guard rejects clangO2.source "align 4" "align 4, !tbaa !1" "expected 'br'"
#guard rejects clangO2.source "align 4" "align 1" "alignment"
#guard rejects clangO2.source "label %6, label %3" "label %3, label %6" "expected '6:'"
#guard rejects clangO2.source "[ %5, %3 ]" "[ %5, %1 ]" "expected '%3'"
#guard rejects clangO2.source "[ 0, %1 ]" "[ poison, %1 ]" "poison"
#guard rejects clangO2.source "ret i32 %7" "ret i32 undef" "undef"
#guard rejects clangO2.source "%7" "%8" "unnamed slot %7"
#guard rejects mixed.source "%field" "%entry" "duplicate"
#guard rejects mixed.source "ret i32 %v" "call void @f() ret i32 %v" "call"
#guard rejects mixed.source "}" "} declare void @extra()" "trailing token"

-- Audit the literal certificates as well as the uniform and concrete results.
run_elab do
  for decl in #[``parse, ``Checked.valid, ``Getter.eval_eq, ``Getter.translate_tree,
      ``Getter.translate_correct, ``Getter.run_eq, ``clangO0, ``clangO2, ``mixed,
      ``clang_agree, ``null_no_grant, ``reads_second, ``denied] do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Silmaril.SSA.LLVMText.Checks
