module

public import Silmaril.SSA.ActionTransport.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Specs.Thms

/-!
# A generator bound for the standard heap

Neel Krishnaswami, *ssa-v2*, concurrent model §5.14 and theorems §6.6 (X1).
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.ActionTransport.Read

open Designated Designated.Ref Designated.SC Designated.SC.Std
open _root_.SSA.Std (sigD16 SEOpD16 SBase actFxD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Forget just the determinism of a read. -/
def score : SEOpD16 → Fx
  | .read => ⟨True, False, True⟩
  | f => actFxD16 f

/-- The source uses the same read grade at all arguments. -/
def actions (A : Type) [DecidableEq A] [Infinite A] : Actions (eff A) where
  act f _ := score f
  any f := score f
  subst _ _ _ := rfl
  substAny _ _ := rfl
  congr _ _ _ _ _ := Fx.le_refl _
  nb f _ := by cases f <;> trivial
  leAny _ f _ := Fx.le_refl (score f)

/-- Allow operation typing and typing at an impossible precondition. -/
abbrev rules (_ : Bool) : SSA.Ref.CRuleD16 → Prop
  | .op | .bot => True
  | _ => False

abbrev Γ : Ctx sigD16 := [Ty.base SBase.loc, Ty.base SBase.val]

/-- The exit accepts no input. -/
noncomputable def exit : LTyR (thr A).parts Γ (.arr .unit) := .arr .unit .bot Fx.one

/-- Read the location parameter, ignore the result and return unit. -/
noncomputable def term : CTm (thr A) Γ (Comp.all9BA Γ) (.arr .unit) .reg :=
  .op SEOpD16.read (.var .z) (.app .stoup .unit)

/-- The exact effect obtained by prefixing the unit effect with a read. -/
def grade : Fx := (score .read).both Fx.one

/-- A total region judgement. The empty precondition is essential to this witness. -/
noncomputable def judgement (A : Type) [DecidableEq A] [Infinite A] :
    CJudg (thr A) (actions A).source :=
  .reg .tot exit term .bot grade

end SSA.ActionTransport.Read
