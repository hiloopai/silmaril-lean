module

public import Silmaril.SSA.Krishnaswami.Lex.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/RulesFix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# codiag and dinat for where-blocks (ssa.md §2.7, (E3))

* `LEqv.whFix_codiag`, `Rgn.codiag`: codiag, from fix-nat and fix-diag.  Stated for a group
  of labels; [SSA] has one label.
* `LEqv.whFix_dinat`, `Rgn.dinat`: dinat, from (Dinat) of ssa.md §2.5.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

/-- `[ℓ/κ]`: the labels `N ++ (N ++ L)` mapped to `N ++ L`, identifying the two copies of
`N`. -/
def Ren.contr (N : Ctx S) {L : Ctx S} : Ren (N ++ (N ++ L)) (N ++ L) :=
  fun A x => Var.appCases N (motive := fun _ => Var (N ++ L) A) (fun y => y.appL) (fun z => z) x

theorem Ren.contr_appL {N L : Ctx S} {A : S.Ty} (y : Var N A) :
    Ren.contr N (L := L) y.appL = y.appL :=
  Var.appCases_appL _ _ y

theorem Ren.contr_appR {N L : Ctx S} {A : S.Ty} (z : Var (N ++ L) A) :
    Ren.contr N (L := L) (Var.appR N z) = z :=
  Var.appCases_appR N _ _ z

namespace Rgn

variable {Γ : Ctx S} {L N M : Ctx S}

/-- A label substitution on the labels `N`, extended by the identity on `L`. -/
def LSubst.ext (M : Ctx S) (σ : ∀ ⦃A : S.Ty⦄, Var N A → Rgn S (A :: Γ) (M ++ L)) :
    LSubst S Γ (N ++ L) (M ++ L) :=
  fun A z => Var.appCases N (motive := fun _ => Rgn S (A :: Γ) (M ++ L)) (fun x => σ x)
    (fun κ => br (Var.appR M κ) (.var .z)) z

end Rgn

end SSA
