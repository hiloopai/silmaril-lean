module

public import Silmaril.SSA.IndexedKrishnaswami.ExitArm
import Silmaril.Proofs.SSA.IndexedKrishnaswami.RegionElimination

/-! # Coproduct η for Neel Krishnaswami's lexical and ordinary SSA -/

public section

namespace SSA.Indexed

variable {S : Sig} {Γ J : Ctx S} {ε : Eff} {n : Nat} {d : Dialect}

/-- A region may branch on an effectful expression. Reconstructing its
continuation yields a strict let, including at arity zero. -/
theorem Lex.cases_eta (A : Fin n → S.Ty) (v : Tm S ε Γ (sum.fold A))
    (k : Rgn S (sum.fold A :: Γ) J) :
    Rgn.Eqv (Lex.cases A v (fun i => k.subst (Subst.wk.cons (Iter.inj A i (.var .z))))) (.let_ v k) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.tree_eta A v k

/-- A flat switch has an ordinary value scrutinee. In the lexical
interpretation, the reconstructed exit substitutes that value. -/
theorem Exit.cases_eta (f : Form d n) (A : Fin n → S.Ty) (v : Atom d S Γ (sum.fold A))
    (k : Exit d S (sum.fold A :: Γ) J) :
    Rgn.Eqv (Exit.cases f A v (Exit.arm f A k)).expand.rgn (k.expand.rgn.subst₁ v.expand.tm) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.flat_eta f A v k

end SSA.Indexed
