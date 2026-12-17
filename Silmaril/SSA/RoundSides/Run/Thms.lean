module

public import Silmaril.SSA.RoundSides.Run.Defs
import Silmaril.Proofs.SSA.RoundSides.Run

/-! Invariant transport along paths in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {s t : State S E} {e : Event A W F X} {es : List (Event A W F X × State S E)}

omit [MulAction (FinPerm A) E.Q] [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Recording one actor preserves exactly the underlying transition relation. -/
theorem tr_iff : (sys M sem E).tr s t ↔ ∃ e, Tick M sem E s e t :=
  Proofs.tr_iff

omit [MulAction (FinPerm A) E.Q] [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Every finite native run can be recorded. Every recorded run is native. -/
theorem reach_iff : (sys M sem E).Reach s t ↔ ∃ es, Path M sem E s es t :=
  Proofs.reach_iff

omit [MulAction (FinPerm A) E.Q] [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Concatenate native paths without discarding actors or allocations. -/
theorem Path.append {v : State S E} {fs}
    (h : Path M sem E s es t) (k : Path M sem E t fs v) : Path M sem E s (es ++ fs) v := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a (ih k)

omit [Infinite A] [NomSepAlg A W] [Nominal A F] [MulAction (FinPerm A) E.Q]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- A later segment can continue tracking with the exact sides learned so far. -/
theorem track_append (fs : List (Event A W F X × State S E)) :
    track m (es ++ fs) = track (track m es) fs := by
  induction es generalizing m with
  | nil => rfl
  | cons a _ ih => exact ih

/-- Start either induction at any known cut with a selection of reserved ids. -/
theorem initial (known : Known E D σ q) {ids : Finset A} (sub : ids ⊆ D) :
    Maintained sem E D sym (Sides.start ids) (D, σ, q) :=
  Proofs.initial known sub

/-- Follow one specified actor and record only its new entries and children. -/
theorem advance_ok (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Maintained sem E D₀ sym m s) (tick : Tick M sem E s e t) (guard : Guard sem sym m s.2.1 e t.2.1) :
    Extends m (advance m e t.2.1) ∧ Maintained sem E D₀ sym (advance m e t.2.1) t :=
  Proofs.advance_ok hW named fixed h tick guard

/-- Extend both exclusions, or the guarded one-way exclusion, along the given run. -/
theorem along (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Maintained sem E D₀ sym m s) (path : Path M sem E s es t) (guard : Admissible sem sym m s es) :
    Extends m (track m es) ∧ Maintained sem E D₀ sym (track m es) t :=
  Proofs.along hW named fixed h path guard

end SSA.Pool.RoundSides
