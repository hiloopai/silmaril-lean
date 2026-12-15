module

public import Silmaril.SSA.IndexedKrishnaswami.RegionRetract
public import Silmaril.SSA.IndexedKrishnaswami.RegionSubst
public import Silmaril.SSA.Krishnaswami.Lex.Rules.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Reg.Thms
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Regions
import Silmaril.Proofs.SSA.IndexedKrishnaswami.RegionSubst

/-! # Native lexical equations and the interpretation of flat switches -/

public section

namespace SSA.Indexed

open Silmaril.Proofs.SSA.IndexedKrishnaswami

variable {S : Sig} {d : Dialect} {Γ Ξ L : Ctx S} {ε : Eff} {n : Nat}

@[simp] theorem Region.expand_subst (σ : Subst Γ Ξ) (t : Region d S Γ L) :
    (t.subst σ).expand = t.expand.subst σ :=
  expand_subst_region σ t

namespace Lex

/-- The selected branch sees the result of the strict payload computation. -/
theorem cases_inj (A : Fin n → S.Ty) (i : Fin n) (v : Tm S ε Γ (A i))
    (k : ∀ j, Rgn S (A j :: Γ) L) :
    Rgn.Eqv (cases A (Iter.inj A i v) k) (.let_ v (k i)) :=
  treeSwitch.switch_tag A k i v

theorem cases_subst (σ : Subst Γ Ξ) (A : Fin n → S.Ty) (v : Tm S ε Γ (sum.fold A))
    (k : ∀ i, Rgn S (A i :: Γ) L) :
    (cases A v k).subst σ = cases A (v.subst σ) (fun i => (k i).subst σ.lift) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.cases_subst σ A v k

end Lex

namespace Ord

open SSA.Ord (Val Tmr)

theorem tuple_tm (A : Fin n → S.Ty) (x : ∀ i, Val S Γ (A i)) :
    (tuple A x).tm = Iter.tuple A (fun i => (x i).tm) :=
  pack_map (P := Val S Γ) (Q := Tm S .pure Γ) Val.tm rfl (fun _ _ => rfl) A x

theorem inj_tm (A : Fin n → S.Ty) (i : Fin n) (x : Val S Γ (A i)) :
    (inj A i x).tm = Iter.inj A i x.tm :=
  tag_map (P := Val S Γ) (Q := Tm S .pure Γ) Val.tm (fun _ => rfl) (fun _ => rfl) A i x

/-- Correct through the flat-to-lexical translation, including arities zero and one. -/
theorem cases_rgn (A : Fin n → S.Ty) (v : Val S Γ (sum.fold A))
    (k : ∀ i, Tmr S (A i :: Γ) L) :
    Rgn.Eqv (cases A v k).rgn (Lex.cases A v.tm (fun i => (k i).rgn)) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.cases_rgn A v k

theorem cases_inj (A : Fin n → S.Ty) (i : Fin n) (v : Val S Γ (A i))
    (k : ∀ j, Tmr S (A j :: Γ) L) :
    Rgn.Eqv (cases A (inj A i v) k).rgn ((k i).rgn.subst₁ v.tm) := by
  refine (cases_rgn A _ k).trans ?_
  rw [inj_tm]
  exact (Lex.cases_inj A i v.tm _).trans (Rgn.let_beta v.tm _)

/-- Exact union of declared arm occurrences, including duplicate payload types.
This is syntactic occurrence and makes no reachability assumption. -/
theorem cases_occ {B : S.Ty} (ℓ : Var L B) (A : Fin n → S.Ty) (v : Val S Γ (sum.fold A))
    (k : ∀ i, Tmr S (A i :: Γ) L) : (cases A v k).Occ ℓ ↔ ∃ i, (k i).Occ ℓ :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.cases_occ ℓ A v k

end Ord
end SSA.Indexed
