module

public import Silmaril.SSA.IndexedConcurrent.Cases
public import Silmaril.SSA.IndexedConcurrent.Institution
import Silmaril.Proofs.SSA.IndexedConcurrent.Equations

/-!
# Switch η and equality at a refinement

Two identical trees need not be safe. These iff theorems isolate exactly
the remaining premise for the judgment, under the source hypotheses for
reflexivity. They make no converse claim that the relation implies tree equality.
-/

@[expose] public section

namespace SSA.Indexed

open Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

variable {Γ : Ctx S} {l k : S.LTy}

theorem RControl.cases_eta {n : Nat} (f : Form d n) (A : Fin n → S.Ty)
    (v : Expr d S .pure Γ (sum.fold A)) (r : RControl d I (sum.fold A :: Γ) l .reg) :
    (RControl.cases f A v (fun i => r.subst (Subst.wk.cons (Iter.inj A i (.var .z))))).den =
      (r.subst ((Subst.id Γ).cons v.expand)).den :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RControl.cases_eta f A v r

theorem RJudgment.eqReg_iff_of_den (E : EffAlg I)
    (L : LTyR I Γ l) (x y : RControl d I Γ l .reg) (P : Assn I Γ) (h : x.den = y.den) :
    (RJudgment.eqReg (𝓔 := E) L x y P).Holds ↔ ValidReg .part L x.expand P Fx.none :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RJudgment.eqReg_iff_of_den E L x y P h

theorem RJudgment.eqLab_iff_of_den (E : EffAlg I)
    (L : LTyR I Γ l) (x y : RControl d I Γ l (.lab k)) (K : LTyR I Γ k) (h : x.den = y.den) :
    (RJudgment.eqLab (𝓔 := E) L x y K).Holds ↔ ValidLab .part L x.expand (K.set Fx.none) :=
  Silmaril.Proofs.SSA.IndexedConcurrent.RJudgment.eqLab_iff_of_den E L x y K h

theorem CControl.cases_eta {n : Nat} (f : Form d n) (A : Fin n → S.Ty)
    (v : Expr d S .pure Γ (sum.fold A)) (r : CControl d T (sum.fold A :: Γ) l .reg) :
    (CControl.cases f A v (fun i => r.subst (Subst.wk.cons (Iter.inj A i (.var .z))))).den =
      (r.subst ((Subst.id Γ).cons v.expand)).den :=
  Silmaril.Proofs.SSA.IndexedConcurrent.CControl.cases_eta f A v r

theorem CJudgment.eqReg_iff_of_den (E : CEffAlg T)
    (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W) (eqs : Bool → EqSem T) (Es : EffSem I) (flag : Bool)
    (L : LTyR T.parts Γ l) (x y : CControl d T Γ l .reg) (P : CAssn T Γ) (h : x.den = y.den) :
    (CJudgment.eqReg (𝓔 := E) flag L x y P).Sem eqs Es ↔ CValidReg L x.expand P := by
  rw [CJudgment.sem_iff]
  change CEqReg (eqs flag) L x.expand y.expand P ↔ _
  exact ⟨CEqReg.left, fun hx => CEqReg.of_eq he hw hx (fun γ _ => congrFun h γ)⟩

theorem CJudgment.eqLab_iff_of_den (E : CEffAlg T)
    (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W) (eqs : Bool → EqSem T) (Es : EffSem I) (flag : Bool)
    (L : LTyR T.parts Γ l) (x y : CControl d T Γ l (.lab k)) (K : LTyR T.parts Γ k) (h : x.den = y.den) :
    (CJudgment.eqLab (𝓔 := E) flag L x y K).Sem eqs Es ↔ CValidLab L x.expand K := by
  rw [CJudgment.sem_iff]
  change CEqLab (eqs flag) L x.expand y.expand K ↔ _
  exact ⟨CEqLab.left, fun hx => CEqLab.of_eq he hw hx (congrFun h)⟩

end SSA.Indexed
