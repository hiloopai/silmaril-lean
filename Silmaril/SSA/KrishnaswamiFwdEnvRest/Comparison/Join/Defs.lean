module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Defs

/-! An independent variant of Neel Krishnaswami’s private-token objection at
aadc952f. The node is a join on a stopped thread. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.Vf0941925.SC.Pool.AfterNode

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open OldMake (S M sem Jr Rs own d P C D)

noncomputable section

attribute [local instance] OldMake.unitWorld OldMake.unitSep OldMake.partSep OldMake.tokSep

abbrev handle : P := hdl Unit 1 ()

abbrev lab : SSA.Pool.Lbl ℕ Unit Unit := .join 1 emp

abbrev label : MvLbl ℕ Unit Unit Unit := .node lab

/-- The sole underlying transition is a marked join consuming the handle at 1. -/
abbrev E : SSA.Pool.Env ℕ Unit Unit Unit where
  Q := P
  part := id
  move q B N l acc q' := q = handle ∧ B = ∅ ∧ N = ∅ ∧ l = label ∧ acc = true ∧ q' = emp

local instance envAction : MulAction (FinPerm ℕ) E.Q := inferInstanceAs (MulAction (FinPerm ℕ) P)

/-- The predicate governs marks on thread steps. The observer supplies its own mark. -/
abbrev F : E.Q → Prop := fun p => p = (emp : P)

/-- The sole entry records a stopped thread that left the empty part. -/
abbrev tbl : Tbl ℕ Unit Unit := ⟨FMap.empty, FMap.single 1 ((), .stopped emp)⟩

abbrev zero : C := cfg0 S Unit

/-- The round has this table on the real side and an empty table on the lazy side. -/
abbrev real : C := zero.withTbl tbl

abbrev rest : C := OldMake.one 0 ⊥

/-- The rest has the private entry in its own table on the lazy side. -/
abbrev inside : C := rest.withTbl tbl

abbrev lib (p : P) : LibSt ℕ S Unit Unit Unit E.Q := ⟨zero, p, p, ∅, ∅⟩

abbrev obs := SSA.SC.Pool.Env.liberal M sem E F

abbrev lazyEnv := Env.lazyOf M sem E D Rs F

abbrev realEnv := Env.goOn M sem E F d

abbrev q (p : P) : realEnv.Q := (rest, p, lib p)

/-- The lazy product contains the private handle that the part shown strips out. -/
abbrev x : LzSt ℕ S Unit Unit Unit obs.Q :=
  ⟨inside, handle, lib handle, ∅, {1}, [], D, emp⟩

abbrev left : Finset ℕ × C × lazyEnv.Q := (D, zero, Sum.inl x)

end
end SSA.Vf0941925.SC.Pool.AfterNode
