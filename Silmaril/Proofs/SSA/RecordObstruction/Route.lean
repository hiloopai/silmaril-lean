module

public import Silmaril.SSA.RecordObstruction.Defs

/-! Observe a functional tag and dispatch. Only the auxiliary unit and sum
binders are traversed by the proof of the branch typings. -/

@[expose] public noncomputable section
namespace SSA.RecordObstruction.Proofs
open Ref Nom SepAlg BaseStructure BaseRuleRepair

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {A : S.Ty} {P Q : Assn I Γ} {r s : RTm I Γ l .reg}

abbrev Bit : S.Ty := .sum .unit .unit
abbrev yes : Tm S .pure Γ Bit := .inl .unit
abbrev no : Tm S .pure Γ Bit := .inr .unit

theorem bit_free (b : I.ty Bit) : supp (𝔸 := 𝔸) b = ∅ := by
  cases b with
  | inl x => exact (Res.supp_inl x).trans (Std.supp_punit x)
  | inr x => exact (Res.supp_inr x).trans (Std.supp_punit x)

theorem drop {X : S.CTy} (t : RTm I Γ l X) (e : Tm S .pure Γ A) : t.wk.subst₁ e = t := by
  rw [RTm.subst₁, wk_eq_subst, subst_subst]
  have h : (Subst.ofRen Ren.wk).comp ((Subst.id Γ).cons e) = Subst.id Γ := by
    funext B x
    simp [Subst.comp, Subst.ofRen, Ren.wk, Tm.subst, Subst.cons]
  rw [h]
  exact RuleCorrespondence.subst_identity t

abbrev tags (P Q : Assn I Γ) : Assn I (Bit :: Γ) :=
  (P.wk.and (Assn.eqTop yes)).or (Q.wk.and (Assn.eqTop no))

theorem tag_left : (tags P Q).subst yes = P := by
  apply Assn.ext
  intro γ
  ext w
  change (w ∈ P.sat γ ∧ I.val yes γ = I.val yes γ ∨
          w ∈ Q.sat γ ∧ I.val yes γ = I.val no γ) ↔ _
  simp [yes, no, Model.val]

theorem tag_right : (tags P Q).subst no = Q := by
  apply Assn.ext
  intro γ
  ext w
  change (w ∈ P.sat γ ∧ I.val no γ = I.val yes γ ∨
          w ∈ Q.sat γ ∧ I.val no γ = I.val no γ) ↔ _
  simp [yes, no, Model.val]

def split (r s : RTm I Γ l .reg) : RTm I (Bit :: Γ) l .reg :=
  .case (.var .z) r.wk.wk s.wk.wk

def route (P Q : Assn I Γ) (r s : RTm I Γ l .reg) : RTm I Γ l .reg :=
  .observe Bit (tags P Q) (split r s)

theorem split_sub (e : Tm S .pure Γ Bit) :
    (split r s).subst₁ e = .case e r.wk s.wk := by
  unfold split RTm.subst₁
  rw [RTm.subst, subst_wk, subst_wk]
  simp only [Tm.subst, Subst.cons, Tm.up_pure]
  change RTm.case e (r.wk.subst₁ e).wk (s.wk.subst₁ e).wk = _
  rw [drop, drop]

variable (g : EffectSubst E) {ε : E.E Γ}
  (hr : Der Sg E (.reg .part L r P ε)) (hs : Der Sg E (.reg .part L s Q ε))

include g hr hs
private theorem cases_type (v : Tm S .pure Γ Bit) {R : Assn I Γ}
    (h : ∀ γ w, w ∈ R.sat γ → w ∈ (tags P Q).sat (γ, I.val v γ)) :
    Der Sg E (.reg .part L (.case v r.wk s.wk) R (E.join ε ε)) := by
  refine .case (𝓔 := E) (ε := ε) (ε' := ε)
    (.conseq (weaken_nameFree g hr .unit Std.supp_punit) ?_)
    (.conseq (weaken_nameFree g hs .unit Std.supp_punit) ?_)
  · rintro ⟨γ, x⟩ w ⟨hp, he⟩
    rcases h γ w hp with a | b
    · exact a.1
    · have hn := he.symm.trans b.2
      simp [no, Model.val] at hn
  · rintro ⟨γ, x⟩ w ⟨hp, he⟩
    rcases h γ w hp with a | b
    · have hn := he.symm.trans a.2
      simp [yes, Model.val] at hn
    · exact b.1

variable (hf : ∀ γ, ((tags P Q).fam γ).Functional)
include hf

theorem side (e : Tm S .pure Γ Bit) :
    Der Sg E (.reg .part L (route P Q r s) ((tags P Q).subst e) (E.seq E.observe (E.join ε ε))) ∧
    Der Sg E (.eqReg L (route P Q r s) (.case e r.wk s.wk) ((tags P Q).subst e)) := by
  let R := (tags P Q).subst e
  have eq : E.wk (A := Bit) (E.join ε ε) = E.join (E.wk ε) (E.wk ε) := by
    rw [← g.of_wk, g.join, g.of_wk]
  have t : Der Sg E (.reg .part L (route P Q r s) R (E.seq E.observe (E.join ε ε))) := by
    refine .conseq (.observe (𝓔 := E) (ε := E.join ε ε) (F := .emp) e hf ?_)
      (fun _ w hw => ⟨w, emp, hw, rfl, join_emp _⟩)
    rw [eq]
    apply cases_type g (weaken_nameFree g hr Bit bit_free) (weaken_nameFree g hs Bit bit_free)
    rintro ⟨γ, b⟩ w ⟨⟨u, _, hp, rfl, j⟩, he⟩
    rw [join_func j (join_emp _), Model.val_var]
    change b = I.val e γ at he
    subst b
    simpa only [tags, Assn.wk, Assn.map, Assn.eqTop, yes, no, Assn.subst, Assn.pure, Assn.or, Assn.and, Model.var, Model.val] using hp
  have v := cases_type g hr hs (R := R) e (fun _ _ h => h)
  rw [← split_sub] at v
  refine ⟨t, ?_⟩
  rw [← split_sub]
  exact .observeLaw e (split r s) hf (fun _ w h => ⟨w, emp, h, trivial, join_emp w⟩) t v

theorem routes :
    Der Sg E (.reg .part L (route P Q r s) (P.or Q) (E.seq E.observe (E.join ε ε))) ∧
    Der Sg E (.eqReg L (route P Q r s) r P) ∧ Der Sg E (.eqReg L (route P Q r s) s Q) := by
  obtain ⟨a, c⟩ := side g hr hs hf yes
  obtain ⟨b, d⟩ := side g hr hs hf no
  rw [tag_left] at a c
  rw [tag_right] at b d
  refine ⟨.or a b, c.transReg ?_, d.transReg ?_⟩
  · have h := cases_type g hr hs (R := P) yes (fun _ _ p => .inl ⟨p, rfl⟩)
    have e := Der.sumBetaL h ((drop r (.unit : Tm S .pure Γ .unit)).symm ▸ hr)
    rwa [drop] at e
  · have h := cases_type g hr hs (R := Q) no (fun _ _ q => .inr ⟨q, rfl⟩)
    have e := Der.sumBetaR h ((drop s (.unit : Tm S .pure Γ .unit)).symm ▸ hs)
    rwa [drop] at e

end SSA.RecordObstruction.Proofs
