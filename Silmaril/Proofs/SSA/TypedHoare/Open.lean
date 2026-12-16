module

public import Silmaril.SSA.TypedHoare.Open.Defs

public section

namespace Silmaril.SSA.TypedHoare.Open.Proofs

open _root_.SSA SSA.Nom SSA.Ref SSA.SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} {T : ThrModel I} {Γ : Ctx S} {a : S.Ty}

theorem total_jump (P : CAssn T Γ) (Q : CAssn T (a :: Γ)) (φ : Fx) (v : Tm S .pure Γ a) :
    CValidRegT (.arr a Q φ) (.app .stoup v) P ↔ P.Entails (Q.subst v) := by
  constructor
  · intro ht γ p hp
    obtain ⟨m, O, ha⟩ := exists_allows p.2
    have h := ht γ p hp (supp γ ∪ supp p.1) Finset.subset_union_left Finset.subset_union_right m O ha
    have e := (Machine.SafeDTot.unfold h).ret (I.val v γ) rfl
    have hq : (p.1, p.2.set O) ∈ Q.sat (γ, I.val v γ) := e.1
    rw [ha.set_self, ← T.val_eq v γ] at hq
    exact hq
  · intro h
    exact CValidRegT.conseq (CValidRegT.app (CValidLabT.stoup _) v) h

theorem no_post_independent_must (T : ThrModel I) :
    ¬ ∃ M : Prop, ∀ K : LTyR T.parts [] (.arr .unit),
      CValidRegT K (.app .stoup .unit) (obsA T [] ⊤ ∅) ↔
        CValidReg K (.app .stoup .unit) (obsA T [] ⊤ ∅) ∧ M := by
  rintro ⟨M, same⟩
  let P := obsA T [] ⊤ ∅
  let Q (O : Finset ℕ) := obsA T [.unit] ⊤ O
  let K (O : Finset ℕ) : LTyR T.parts [] (.arr .unit) := .arr .unit (Q O) .one
  have ok := (total_jump P (Q ∅) .one .unit).mpr (fun _ _ h => h)
  have must := ((same (K ∅)).mp ok).2
  have lib : CValidReg (K {0}) (.app .stoup .unit) P := by
    intro γ p hp D hD _
    refine Machine.safeD_ret (supports_ret_of ((supp_val (I := I) .unit γ).trans hD)) ?_
    exact ⟨{0}, hp.1, congrArg (fun o => o.set {0}) hp.2⟩
  have tot := (same (K {0})).mpr ⟨lib, must⟩
  have bad := (total_jump P (Q {0}) .one .unit).mp tot PUnit.unit
    (show (emp, Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit from ⟨rfl, rfl⟩)
  exact Finset.nonempty_iff_ne_empty.mp (Finset.singleton_nonempty 0) (Obs.obs.inj bad.2).2.symm

end Silmaril.SSA.TypedHoare.Open.Proofs
