module

public import Silmaril.SSA.LLVMText.Thms

/-! Clang 19.1.7 output for the C getter in `docs/ssa/llvm-text.md`.
Both clients run Neel Krishnaswami's typed SSA with the LLVM guards. -/

@[expose] public section

namespace Silmaril.SSA.LLVMText.Examples

def clangO0 := llvm% r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.Pair = type { i32, i32 }

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @getter(ptr noundef %0) #0 {
  %2 = alloca ptr, align 8
  store ptr %0, ptr %2, align 8
  %3 = load ptr, ptr %2, align 8
  %4 = icmp ne ptr %3, null
  br i1 %4, label %5, label %9

5:                                                ; preds = %1
  %6 = load ptr, ptr %2, align 8
  %7 = getelementptr inbounds %struct.Pair, ptr %6, i32 0, i32 1
  %8 = load i32, ptr %7, align 4
  br label %10

9:                                                ; preds = %1
  br label %10

10:                                               ; preds = %9, %5
  %11 = phi i32 [ %8, %5 ], [ 0, %9 ]
  ret i32 %11
}

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
"#

def clangO2 := llvm% r#"target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local i32 @getter(ptr noundef readonly %0) local_unnamed_addr #0 {
  %2 = icmp eq ptr %0, null
  br i1 %2, label %6, label %3

3:                                                ; preds = %1
  %4 = getelementptr inbounds i8, ptr %0, i64 4
  %5 = load i32, ptr %4, align 4
  br label %6

6:                                                ; preds = %1, %3
  %7 = phi i32 [ %5, %3 ], [ 0, %1 ]
  ret i32 %7
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
"#

open SimpleProfiles

/-- For these two literals the projection has the same observation on *all*
inputs of the model, including failed guards and denied permissions. -/
theorem clang_agree (obj : Span) (grants : Grants) (heap : Heap) (p : BitVec 64) :
    clangO0.ir.eval obj grants heap p = clangO2.ir.eval obj grants heap p := by
  rw [Getter.eval_eq, Getter.eval_eq]
  rfl

def pair : Span := ⟨32, 8⟩
def readable : Grants := ⟨[pair], []⟩
def bytes : Heap := store (fun _ => 0) .i32 36 42#32

theorem null_no_grant (heap : Heap) :
    clangO0.ir.run pair ⟨[], []⟩ heap 0#64 = some (0#32, heap) := by
  rw [Getter.run_eq, Getter.eval_eq]
  rfl

theorem reads_second :
    clangO2.ir.run pair readable bytes 32#64 = some (42#32, bytes) := rfl

theorem denied :
    clangO2.ir.run pair ⟨[], []⟩ bytes 32#64 = none := rfl

end Silmaril.SSA.LLVMText.Examples
