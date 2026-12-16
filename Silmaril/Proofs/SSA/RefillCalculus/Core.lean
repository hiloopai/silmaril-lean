module

public import Silmaril.SSA.RefillCalculus.Defs

/-! Soundness and preservation of derivations for the refill rules.
New proofs for Neel Krishnaswami's λ_lab, theory §§5.3, 8.4. -/

public section

namespace SSA.RefillCalculus.Proofs

open Nom SepAlg Ref Machine FreshRefill

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l}
  {P Q R F : Assn I Γ} {r s : RTm I Γ l .reg}

theorem take_den (P : Assn I Γ) (r : RTm I Γ l .reg) (γ : I.env Γ) :
    (take P r).den γ = (I.exhale .unit (P.wk.fam γ)).bind (fun _ => r.den γ) := by
  simp only [take, RTm.den]
  congr 1
  funext y
  rw [RTm.den_wk]

theorem put_den (Q : Assn I Γ) (r : RTm I Γ l .reg) (γ : I.env Γ) :
    (put Q r).den γ = (I.inhale .unit (Q.wk.fam γ)).bind (fun _ => r.den γ) := by
  simp only [put, RTm.den]
  congr 1
  funext y
  rw [RTm.den_wk]

theorem put_wk (Q : Assn I Γ) (r : RTm I Γ l .reg) :
    (put Q r).wk (A := .unit) = put Q.wk r.wk := by
  unfold put
  rw [BaseStructure.wk_eq_subst, RTm.subst, BaseStructure.subst_wk, Assn.substS_wk,
    Assn.substS_ofRen, ← Assn.wk_eq_ren, ← BaseStructure.wk_eq_subst]

theorem take_wk (Q : Assn I Γ) (r : RTm I Γ l .reg) :
    (take Q r).wk (A := .unit) = take Q.wk r.wk := by
  unfold take
  rw [BaseStructure.wk_eq_subst, RTm.subst, BaseStructure.subst_wk, Assn.substS_wk,
    Assn.substS_ofRen, ← Assn.wk_eq_ren, ← BaseStructure.wk_eq_subst]

theorem havoc_eq (P : Assn I Γ) (r : RTm I Γ l .reg) :
    RTm.havoc P r = take P (put P r) := by
  rw [take, put_wk]
  rfl

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)

include he hi h1 h2 in
/-- On the actual whole input the new part only needs to fit once.
Removal may ask for a larger precise class of parts. -/
theorem cancel_at (hr : Silmaril.SSA.FixIgnores.Precise R) (sub : Q.Entails R) (γ : I.env Γ) (w : W)
    (room : ∃ p ∈ Q.sat γ, ∃ t, Join w p t) (r : RTm I Γ l .reg) :
    I.M.out ((put Q (take R r)).den γ) w = I.M.out (r.den γ) w := by
  have hq : Silmaril.SSA.FixIgnores.Precise Q := fun γ _ _ _ _ _ _ _ j k h h' => hr γ j k (sub γ h) (sub γ h')
  have a : AgreeReg (take R r).wk (take Q r).wk (Q.wk.star (Assn.top.wk (A := .unit))) := by
    rw [take_wk, take_wk]
    exact AgreeReg.exhaleWeaken he hi h1 (Γ := .unit :: Γ) (P := Q.wk.wk) (P' := R.wk.wk)
      .unit (fun δ _ h => sub δ.1.1 h) (fun δ => hr δ.1) _
  have b := AgreeReg.inhale he hi h1 (F := .top) a
  change AgreeReg (put Q (take R r)) (put Q (take Q r)) .top at b
  rw [b γ w (Set.mem_univ w) _ _ (join_emp w), put_den, take_den]
  exact ResourceLaws.cancel_at he hi h1 h2 γ hq room (r.supports_den γ)

include he hi h1 in
private theorem generate_congr {n : ℕ} {r s : RTm I (context I n Γ) l .reg}
    (γ : I.env Γ) (w : W) {δ : I.env (context I n Γ)} {B : Finset N}
    (c : Choices I n γ (supp γ ∪ supp w) δ B)
    (h : I.M.out (r.den δ) w = I.M.out (s.den δ) w) :
    I.M.out ((generate n r).den γ) w = I.M.out ((generate n s).den γ) w := by
  obtain ⟨fr, _, dr, er⟩ := behavior he hi h1 c r w (Finset.Subset.refl _)
  obtain ⟨fs, _, ds, es⟩ := behavior he hi h1 c s w (Finset.Subset.refl _)
  obtain ⟨f, ok⟩ := out_eq_iff.mp h
  refine out_eq_iff.mpr ⟨fr.trans (f.trans fs.symm), fun safe => ?_⟩
  obtain ⟨ex, div⟩ := ok (mt fr.mpr safe)
  exact ⟨fun o => by simp only [er, es, ex], dr.trans (div.trans ds.symm)⟩

include he hi h1 h2 in
/-- Agreement on all fixed frames, including the possibility of fault and divergence. -/
theorem agrees (h : Schema F r s) : AgreeReg r s F := by
  intro γ u hu g w j
  cases h with
  | vacated P Q R r pre hp hr sub space =>
    obtain ⟨p, q, hp', _, k⟩ := pre γ hu
    obtain ⟨b, _, l⟩ := join_assoc k j
    rw [take_den, put_den, take_den, take_den]
    exact ResourceLaws.discard_refill he hi h1 h2 γ hp hr sub space (r.supports_den γ) p hp' b w l
  | generated n Q R r hr sub space =>
    obtain ⟨δ, B, c⟩ := exists_choices n γ (supp γ ∪ supp w)
    obtain ⟨_, p, hp, t, ht⟩ := space γ w δ B c
    exact generate_congr he hi h1 γ w c (cancel_at he hi h1 h2 hr sub δ w ⟨p, hp, t, ht⟩ r)

include he hi h1 h2 in
theorem valid (h : Schema F r s) (d : TypReg L s F) : EqReg L r s F := by
  have e := agrees he hi h1 h2 h
  exact eqReg_iff.mpr ⟨fun γ => (d γ).of_agree (e γ).symm, d, e⟩

include he hi h1 h2 in
/-- Any admissible original model remains a model of the extended rules. -/
theorem sound (hv : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ha : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r s : RTm I Γ l .reg) (F : Assn I Γ),
      Sg.ax L r s F → EqReg L r s F) {j : Judg I E} (h : Der (extend Sg) E j) : j.Valid := by
  refine Der.sound (Sg := extend Sg) he hi h1 h2 hv ?_ h
  rintro Γ l L r s F (a | ⟨e, d⟩)
  · exact ha L r s F a
  · exact valid he hi h1 h2 e d

/-- Every old proof still works, including equation-based typing rules. -/
theorem lift {j : Judg I E} (h : Der Sg E j) : Der (extend Sg) E j := by
  induction h <;> (rule_by_tag SSA.Ref.Der <;> first | assumption | exact Or.inl ‹_›)

/-- Use the new rule without changing the ordinary substitution and framing rule. -/
theorem derive (h : Schema F r s) (d : TypReg L s F) :
    Der (extend Sg) E (.eqReg L r s F) := by
  have a : (extend Sg).ax L r s F := .inr ⟨h, d⟩
  have e := Der.ax (𝓔 := E) (Subst.id Γ) Assn.emp a
  simpa only [RuleCorrespondence.subst_identity, Assn.substS_id, LTyR.substS_id,
    LTyR.star_emp, SSA.Std.star_emp] using e

end SSA.RefillCalculus.Proofs
