module

public import Silmaril.SSA.LoopConversion.Reset.Defs

/-!
# Overwriting an owned cell of unknown numeric value

Case (c) of Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ghost.md`,
lines 315–331 at `40205948d21147ae5b2b42aff969102051e0c930`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.Designated.SC.Std.PrivateStore
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

/-- The cell holds any number. There is no tag or bound on that number. -/
def numeric : LTyR (thr A).parts [] loc :=
  .arr _ ⟨fun γ => {q | ∃ i, q.1.1.val γ.2 = some (.num i)}, fun π γ q ⟨i, h⟩ => by
    change q.1.1.val γ.2 = _ at h
    exact ⟨i, by change (π • q.1.1).val (π γ.2) = _; simp [h]⟩⟩ Fx.none

abbrev backup : sigD16.LTy := .arr (.prod (.base .loc) (.base .val))

/-- The extra parameter remembers the number erased by the store. -/
def saved (j : ℕ) : LTyR (thr A).parts [] backup :=
  .arr _ ⟨fun γ => {q | q.1.1.val γ.2.1 = some (.num j) ∧ ∃ i, γ.2.2 = .num i},
    fun π γ q ⟨h, i, e⟩ => by
      change (π • q.1.1).val (π γ.2.1) = _ ∧ ∃ i, π • γ.2.2 = Val.num i
      exact ⟨by simp [h], i, by rw [e]; rfl⟩⟩ Fx.none

/-- Read, overwrite and jump with the address and the old value. -/
def stash (j : ℕ) : Label (A := A) backup loc :=
  .lam (.op SEOpD16.read (.var .z) (.op SEOpD16.write (.pair (.var (.s .z)) (numTD16 j))
    (.app .stoup (.pair (.var (.s (.s .z))) (.var (.s .z))))))

/-- Write back the saved value and return the address. -/
def restore : Label (A := A) loc backup :=
  .lam (.letpair (.var .z) (.op SEOpD16.write (.pair (.var (.s .z)) (.var .z))
    (.app .stoup (.var (.s (.s .z))))))

/-- Keep only the address. -/
def dropValue : Label (A := A) loc backup :=
  .lam (.letpair (.var .z) (.app .stoup (.var (.s .z))))

end
end SSA.Designated.SC.Std.PrivateStore
