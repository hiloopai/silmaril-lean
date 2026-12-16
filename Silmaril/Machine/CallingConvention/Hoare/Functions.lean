module

public import Silmaril.Machine.CallingConvention.Hoare.Boundary
public import Silmaril.Logic.Hoare.Function.Thms

/-! # Interpreting function syntax at an integer ABI boundary -/

@[expose] public section

namespace Silmaril.Machine.CallingConvention.Hoare

open Silmaril.Logic.Hoare
open Typed

universe u
variable {F P : Program} [Fragment.Algebra P] {K : Sort _} {abi : K}
  {S E : Type u} {R W B : Type*}
  (A : Function.Algebra F P abi)
  (eval : ∀ {i o}, P.Code i o → S → Fragment.Behavior (S ⊕ E))
  (cc : CallingConvention R) (v : View S R W B) (p : Policy S R E)

/-- The fragment states of this adapter have a common machine type.
The fragment and function indices may still vary. -/
abbrev boundary : Function.Boundary A ⟨fun _ => S, E, eval⟩ where
  Args _ := Input cc S W
  Exit _ := Result cc W B ⊕ E
  entry := (representation cc v p).entry
  decode := (representation cc v p).decode

theorem boundary_repr (i : F.Input) (o : F.Output) :
    (boundary A eval cc v p).repr i o = representation cc v p := rfl

/-- The snapshot and the register reads uniquely identify the caller. -/
theorem separated : (boundary A eval cc v p).Separated :=
  fun h k => h.snapshot.trans k.snapshot.symm

/-- A composable refinement of the admitted machine contracts.
Inputs are pairs of a logical call and a proof it has an entry. -/
def refinement :=
  let D := boundary A eval cc v p
  D.onAdmitted.refinement (D.separated_onAdmitted (separated A eval cc v p))

theorem exact_refinement : Transport.Exact (refinement A eval cc v p) :=
  (boundary A eval cc v p).exact_onAdmitted (separated A eval cc v p)

/-- Normal and exceptional returns have different ABI obligations. The
original snapshot is available in both branches. -/
def checkExit (s : S) (q : Result cc W B ⊕ E → Prop) : S ⊕ E → Prop
  | .inl t => Return cc v p s t ∧ q (.inl (result cc v t))
  | .inr e => p.escape s e ∧ q (.inr e)

theorem accepts_eq (g : Input cc S W) (q : Result cc W B ⊕ E → Prop) (s : S) :
    (representation cc v p).accepts g q s = checkExit cc v p s q :=
  funext fun z => by cases z <;> first | exact propext normal_iff | exact propext escape_iff

end Silmaril.Machine.CallingConvention.Hoare
