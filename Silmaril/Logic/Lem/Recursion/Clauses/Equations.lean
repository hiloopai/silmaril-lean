module

public import Silmaril.Logic.Lem.Recursion.Clauses.Defs
public import Silmaril.Logic.Lem.Recursion.Targets.Closed
public import Silmaril.Logic.Lem.Recursion.Spine.Equations

/-! # Three simultaneous equations using both final global symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses
open Core Indreln.Binders

variable {F H : Fragment} {n : Nat} {a b g : Ty n}

/-- The independent definition and the two curried constructor cases. -/
def result (a b g : Ty n) : Option Spine.Arm → Ty n
  | none => g
  | some j => j.type a b

variable (e : Group F a b g) (ι : Hom F H) (L : Hom Lists.fragment H)
  (f : H.Const ⟨n, fn a b⟩) (h : H.Const ⟨n, g⟩)

/-- Close the two group parameters without unfolding either body. -/
def instantiate {k} {Γ : Ctx n k} (u : Term F ((Γ.push (fn a b)).push g) b) : Term H Γ b :=
  .app (.app (.lam (.lam (u.map ι))) (global f)) (global h)

def Group.sides (j : Option Spine.Arm) :
    let T := Term H Fin.elim0 (result a b g j)
    T × T :=
  match j with
  | none => (global h, e.peer.map ι)
  | some .nil => (.app (global f) ((Lists.nil a).map L), instantiate ι f h e.nil)
  | some .cons =>
    let xs : Term H (Spine.stepCtx a) (.list a) := .app (.app ((Lists.cons a).map L) (.var 1)) (.var 0)
    (.lam (.lam (.app (global f) xs)), .lam (.lam (instantiate ι f h e.cons)))

end Silmaril.Logic.Lem.Recursion.Clauses
