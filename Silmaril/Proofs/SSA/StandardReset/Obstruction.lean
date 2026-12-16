module

public import Silmaril.Proofs.SSA.StandardReset.Invariant

/-! A necessary observable condition for the M9 premise and local removal. -/

@[expose] public noncomputable section
namespace SSA.StandardReset.Proofs
open Ref Nom SepAlg Machine ResetSimulation Silmaril.SSA.FixIgnores
variable {Γ : Ctx sig} {T : sig.Ty} {l : sig.LTy} {P Q : Assn I (T :: Γ)}
  {u : RTm I Γ l (.lab (.arr T))} {L : LTyR I Γ l}
  {γ : I.env Γ} {x : I.ty T} {w : W}

theorem respects {j} (d : Der sg E j) : Test j := to_test d (invariant d)

theorem must_mark (d : Der sg E (.eqLab L u (hv Q u) (inv P Q)))
    (h : Spread (Q.sat (γ,x))) (hw : World.at w false ∈ pre ((inv P Q).at γ x))
    {D y v} (he : aux.Exits (u.den γ x) (.at w false) D y v) : ∃ r, v = .at r true := by
  have eq := respects d γ x _ hw _ _ (join_emp _)
  have exits := ((out_eq_iff'.mp eq).2 (safe _ _)).1
  obtain ⟨_,_,_,e,hx⟩ := (exits _).mp ⟨_,_,_,he,rfl⟩
  change aux.Exits ((RTm.havoc Q (.app u.wk (.var .z))).den (γ,x)) _ _ _ _ at e
  rw [RTm.den_havoc] at e
  obtain ⟨r,rfl⟩ := marked _ _ _ ((marks Q (γ,x)).mpr h) e
  obtain ⟨q,k,_⟩ := projectRes hx
  exact ⟨q,k⟩

theorem not_removal (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (sp : Spread (Q.sat (γ,x))) (hw : w ∈ (inv P Q).at γ x) :
    ¬ Der sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) := by
  intro d
  have sim := ResetSimulation.simulator (Sg := sg) (P := P) (BaseStructure.heapSubst ℕ) hq
  have test := respects sim γ x
  rw [LTyR.at_set, LTyR.fx_set_apply] at test
  have hp : World.at w false ∈ pre ((inv P Q).at γ x) := ⟨w,emp,w,false,hw,join_emp _,rfl⟩
  obtain ⟨nd,nb⟩ := test.1.1.2 _ hp _ _ (join_emp _)
  obtain ⟨D,y,v,he⟩ := exists_exit aux_noInvent ((remove Q .stoup).funSupports_den γ |>.apply x)
    (safe _ _) nb nd
  obtain ⟨r,rfl⟩ := test.2 ⟨trivial,trivial⟩ w false hp D y v he
  obtain ⟨_,bad⟩ := must_mark d.symmLab sp hp he
  cases bad

end SSA.StandardReset.Proofs
