module

public import Silmaril.SSA.SimpleProfiles.Syntax

/-! # SQLite 3.54.1 as terms of Neel Krishnaswami's typed λ_iter

These four bodies are hand-lifted. The public theorems connect their
interpretations to the normal forms in `SimpleProfiles.Defs`.
-/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles

open SQLite.CallsABI

def versionBody : Body scalar .pure ⟨[], some .i32⟩ where
  term := literal .i32 3054001#32
  finite := by simp [acyclic, literal]

/-- The case payload binds a unit. The original pointer is one slot deeper. -/
def lengthBody : Body memory .imp ⟨[.ptr], some .i32⟩ where
  term := .case (.pop (S := memory.ssa) PureOp.isNull (.var .z))
    (literal .i32 0#32)
    (loadAt .i32 (.s .z) 24)
  finite := by simp [acyclic, literal, loadAt]

/-- The load binds an immutable snapshot before the output store. -/
def fileSizeBody : Body memory .imp ⟨[.ptr, .ptr], some .i32⟩ where
  term := .let_ (loadAt .i64 .z 24)
    (.let_ (storeAt (.s (.s .z)) 0 .z)
      (literal .i32 0#32))
  finite := by simp [acyclic, literal, loadAt, storeAt]

/-- The foreign call binds an int. The SQLite wrapper returns void. -/
def enterBody : Body (wrappers [pthreadMutexLock]) .imp ⟨[.ptr], none⟩ where
  term := .let_ (.eop lockSite (.pair (.var .z) .unit)) .unit
  finite := by simp [acyclic]

end Silmaril.SSA.SimpleProfiles
