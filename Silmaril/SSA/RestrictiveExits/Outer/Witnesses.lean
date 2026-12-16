module

public import Silmaril.SSA.RestrictiveExits.Outer.Defs

/-! # Small threaded equations on the pinned heap -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Outer

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

namespace Witness

/-- An ordinary jump, in any value context. -/
def jump : CTm T Γ (.arr .unit) .reg := .app .stoup .unit

/-- No exit promises or constraints. -/
def target : LTyR (T).parts Γ (.arr .unit) := .arr .unit .top .none

/-- Shared invariant for the locks and both sides of the fork. -/
def empty : FmlIn T Γ := BodyIn.emp.fml 0

/-- Fresh lock creation followed by immediate destruction. -/
def lock : CEqJ T :=
  .reg (target (Γ := [])) (.newlock empty (.destroy (.var .z) jump)) jump (empty.assn.star .emp)

/-- Full share of the input lock together with an empty obligation set. -/
def wholeInput : CAssn T [.base .lck] :=
  (((Ref.obsA T _ ⊤ ∅).star (lockA 1 one_pos (le_refl 1) (.var .z) empty)).star .emp)

/-- Acquire a whole lock and release it immediately. -/
def whole : CEqJ T :=
  .reg target (.acquire (.var .z) (.release (.var .z) jump)) jump wholeInput

/-- Fork a returning child, then join it. -/
def fork : CEqJ T :=
  .reg (target (Γ := [])) (.fork empty empty jump (.join (.var .z) jump))
    (.slet (.lam jump) jump) (empty.assn.star .emp)

/-- Fork a local, totally typed child. The parent also jumps before the join. -/
def first : CEqJ T :=
  .reg (target (Γ := [])) (.fork empty empty jump (.slet (.lam (.join (.var (.s .z)) jump)) jump))
    (.slet (.lam (.slet (.lam jump) jump)) jump) (empty.assn.star .emp)

/-- Move detachment of an empty handle past creation of a fresh lock. -/
def commute : CEqJ T :=
  .reg (target (Γ := [.base .tid])) (.detach (.var .z) (.newlock empty jump))
    (.newlock empty (.detach (.var (.s .z)) jump)) (handle (.var .z) empty)

end Witness

end Silmaril.SSA.RestrictiveExits.Outer
