module

public import Silmaril.SSA.LoopConversion.Standard.Defs
public import Silmaril.SSA.LoopConversion.Factor.Thms

/-! Two representations of an owned cell on Neel Krishnaswami’s standard heap. -/

@[expose] public section
namespace SSA.Designated.SC.Std.PrivateStore

open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Write a number and retain the location as the next loop parameter. -/
def put (n : ℕ) : Label (A := A) loc loc :=
  .lam (.op SEOpD16.write (.pair (.var .z) (numTD16 n)) (.app .stoup (.var (.s .z))))

/-- The part contains this cell. Other cells, tokens and obligations are unrestricted. -/
def holds (n : ℕ) : LTyR (thr A).parts [] loc :=
  .arr _ ⟨fun γ => {q | q.1.1.val γ.2 = some (.num n)}, fun π γ q h => by
    change q.1.1.val γ.2 = _ at h
    change (π • q.1.1).val (π γ.2) = _
    simp [h]⟩ Fx.none

/-- The label parameter addresses an owned cell. -/
def HasCell (M : LTyR (thr A).parts [] loc) : Prop :=
  ∀ γ x q, q ∈ M.at γ x → x ∈ q.1.1.dom

end
end SSA.Designated.SC.Std.PrivateStore
