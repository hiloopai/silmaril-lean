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

/-- Even a partial label with an effect predicate can absorb a marked
reset only by admitting divergence and no finite return. -/
theorem absorption_forces_divergence {m : Mode} {N : LTyR I Γ l} {φ : Fx} {π : Pred}
    (typed : Der sg E (.lab m N u ((inv P Q).set φ))) (effect : φ.has π)
    (d : Der sg E (.eqLab L u (hv Q u) (inv P Q)))
    (sp : Spread (Q.sat (γ,x))) {a g : W} (ha : a ∈ (inv P Q).at γ x) (hj : Join a g w) :
    I.M.Diverges (u.den γ x) w ∧ ∀ o, ¬ I.M.ExitsTo (u.den γ x) w o := by
  have h := invariant typed γ x π
  rw [LTyR.fx_set_apply,LTyR.at_set] at h
  obtain ⟨progress,kept⟩ := h effect a ha g w hj false
  have hp : World.at w false ∈ pre ((inv P Q).at γ x) := ⟨a,g,w,false,ha,hj,rfl⟩
  have noExit {D y v} (he : aux.Exits (u.den γ x) (.at w false) D y v) : False := by
    obtain ⟨r,rfl⟩ := kept D y v he
    obtain ⟨_,bad⟩ := must_mark d sp hp he
    cases bad
  rcases progress with div | ⟨_,_,_,_,he,_⟩
  · refine ⟨divergence_projects div,?_⟩
    rintro _ ⟨_,_,_,h,_⟩
    obtain ⟨_,he⟩ := exits_lift h false
    exact noExit he
  · exact (noExit he).elim

theorem no_total_absorption {N : LTyR I Γ l} {φ : Fx} {π : Pred}
    (typed : Der sg E (.lab .tot N u ((inv P Q).set φ))) (effect : φ.has π)
    (sp : Spread (Q.sat (γ,x))) (hw : w ∈ (inv P Q).at γ x) :
    ¬ Der sg E (.eqLab L u (hv Q u) (inv P Q)) := by
  intro d
  have div := (absorption_forces_divergence typed effect d sp hw (join_emp w)).1
  have t := nominal_sound typed γ x
  rw [LTyR.at_set] at t
  exact (t.1.2 w hw emp w (join_emp _)).1 div

theorem not_removal (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (sp : Spread (Q.sat (γ,x))) (hw : w ∈ (inv P Q).at γ x) :
    ¬ Der sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) := by
  intro d
  have sim := ResetSimulation.simulator (Sg := sg) (P := P) (BaseStructure.heapSubst ℕ) hq
  exact no_total_absorption sim (π := .det) ⟨trivial,trivial⟩ sp hw d.symmLab

end SSA.StandardReset.Proofs
