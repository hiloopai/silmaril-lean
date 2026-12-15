module

public import Init.Data.BitVec

/-! # LLVM IR forms emitted by Clang 19 for small SQLite functions

Each constructor fixes the opcode sequence, SSA uses, and return type.
Attribute and metadata numbers are local to the pinned module.
-/

@[expose] public section

namespace Silmaril.SSA.SQLite.LLVMLifting

inductive Linkage where
  | exported | unnamed | internal
  deriving DecidableEq

inductive Alignment where
  | four | eight
  deriving DecidableEq

def Alignment.bytes : Alignment → Nat
  | .four => 4
  | .eight => 8

structure Field where
  offset : Nat
  align : Alignment
  tbaa : Nat
  deriving DecidableEq

inductive Output where
  | second | fourth
  deriving DecidableEq

inductive Mutex where
  | lock | unlock
  deriving DecidableEq

def Mutex.symbol : Mutex → String
  | .lock => "pthread_mutex_lock"
  | .unlock => "pthread_mutex_unlock"

/-- Whole functions. In particular the null test, two predecessors of the
phi, and the position and type of the outparam are part of the syntax. -/
inductive Body where
  | constant (linkage : Linkage) (value : BitVec 32)
  | roundup
  | read (isInternal : Bool) (field : Field)
  | readOrZero (field : Field)
  | clear (output : Output)
  | copySize
  | discard (callee : Mutex)
  deriving DecidableEq

def decimal (n : Nat) : String := String.ofList (Nat.toDigits 10 n)

def Field.instructions (f : Field) (ptr value : String) : String :=
  "  " ++ ptr ++ " = getelementptr inbounds i8, ptr %0, i64 " ++ decimal f.offset ++ "\n" ++
  "  " ++ value ++ " = load i32, ptr " ++ ptr ++ ", align " ++ decimal f.align.bytes ++
    ", !tbaa !" ++ decimal f.tbaa ++ "\n"

/-- Exact canonical spelling, including numbered labels, comments and final LF.
Only the named fixtures below are used as candidates for the pinned module. -/
def Body.render (body : Body) (name : String) : String :=
  match body with
  | .constant linkage value =>
    "define " ++ (if linkage = .internal then "internal " else "") ++
    "noundef i32 @" ++ name ++ "() " ++ (if linkage = .unnamed then "local_unnamed_addr " else "") ++
    "#3 {\n  ret i32 " ++ decimal value.toNat ++ "\n}\n"
  | .roundup =>
    "define internal range(i32 0, -7) i32 @" ++ name ++ "(i32 noundef %0) #3 {\n" ++
    "  %2 = add nsw i32 %0, 7\n  %3 = and i32 %2, -8\n  ret i32 %3\n}\n"
  | .read isInternal f =>
    "define " ++ (if isInternal then "internal " else "") ++ "i32 @" ++ name ++
    "(ptr nocapture noundef readonly %0) #6 {\n" ++ f.instructions "%2" "%3" ++
    "  ret i32 %3\n}\n"
  | .readOrZero f =>
    "define i32 @" ++ name ++ "(ptr noundef readonly %0) #6 {\n" ++
    "  %2 = icmp eq ptr %0, null\n  br i1 %2, label %6, label %3\n\n" ++
    "3:                                                ; preds = %1\n" ++
    f.instructions "%4" "%5" ++ "  br label %6\n\n" ++
    "6:                                                ; preds = %1, %3\n" ++
    "  %7 = phi i32 [ %5, %3 ], [ 0, %1 ]\n  ret i32 %7\n}\n"
  | .clear output =>
    let extra := if output = .fourth then "ptr nocapture readnone %1, i32 %2, " else ""
    let dst := if output = .fourth then "%3" else "%1"
    "define internal noundef i32 @" ++ name ++ "(ptr nocapture readnone %0, " ++ extra ++
    "ptr nocapture noundef writeonly " ++ dst ++ ") #23 {\n  store i32 0, ptr " ++ dst ++
    ", align 4, !tbaa !16\n  ret i32 0\n}\n"
  | .copySize =>
    "define internal noundef i32 @" ++ name ++ "(ptr nocapture noundef readonly %0, " ++
    "ptr nocapture noundef writeonly %1) #22 {\n" ++
    "  %3 = getelementptr inbounds i8, ptr %0, i64 24\n" ++
    "  %4 = load i64, ptr %3, align 8, !tbaa !1147\n" ++
    "  store i64 %4, ptr %1, align 8, !tbaa !14\n  ret i32 0\n}\n"
  | .discard callee =>
    "define internal void @" ++ name ++ "(ptr noundef %0) #0 {\n  %2 = tail call i32 @" ++
    callee.symbol ++ "(ptr noundef %0) #61\n  ret void\n}\n"

/-- The extractor supplies the literal emitted text. Lean checks the entire
function against the proposed form independently of the extractor. -/
structure Fixture where
  name : String
  body : Body
  emitted : String
  checked : body.render name = emitted

def Fixture.accepts (f : Fixture) (text : String) : Bool :=
  decide (f.emitted = text)

end Silmaril.SSA.SQLite.LLVMLifting
