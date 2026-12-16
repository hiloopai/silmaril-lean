module

public import Silmaril.SSA.ContextsComparison.UpTo.Thms
import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
import Silmaril.SSA.Krishnaswami.Conc.MetaCommExhale.Thms
import Silmaril.SSA.ConcurrentSyntax.Thms

/-!
# Moving havoc into a case

New derivation of Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§4.11. See `NOTICES/KrishnaswamiSSA`. The injection test is pure, so it
stays in the frame through the reset. Sum η exposes two β redexes.
-/

public section

namespace SSA.LawsAudit.Branch.Proofs

open Ref Nom ContextsComparison
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B C : S.Ty} {b : Bool}
  {Q : Assn I Γ} {F : CAssn T Γ} {ε δ : E.E Γ} {v : Tm S .pure Γ (.sum A B)}
  {r : CTm T (A :: Γ) l .reg} {s : CTm T (B :: Γ) l .reg}

local notation "D" => CDer Sg E Ax

private theorem insert_arm (cl : CLaw.SubstClosed E Ax) {U : CAssn T (A :: Γ)}
    (h : D (.reg .part L.wk r U (E.wk ε))) :
    D (.reg .part (L.wk (A := C)).wk (r.ren Ren.wk.lift)
      (U.ren Ren.wk.lift) (E.wk (E.wk ε))) := by
  let σ := Subst.ofRen (Ren.wk : Ren Γ (C :: Γ))
  have t := h.subst cl σ.lift
  change D (.reg .part (L.wk.substS σ.lift) (r.subst σ.lift)
    (U.substS σ.lift) (E.subst σ.lift (E.wk ε))) at t
  rw [LTyR.substS_wk, E.subst_wk] at t
  unfold σ at t
  rw [LTyR.substS_ofRen, ← LTyR.wk_eq_ren, Subst.lift_ofRen, CTm.subst_ofRen, Assn.substS_ofRen] at t
  rwa [E.wk_eq ε]

private theorem specialize_case (cl : CLaw.SubstClosed E Ax) {P : CAssn T Γ}
    (hr : D (.reg .part L.wk r (P.wk.and (Assn.inlTop v)) (E.wk ε)))
    (hs : D (.reg .part L.wk s (P.wk.and (Assn.inrTop v)) (E.wk δ)))
    (u : Tm S .pure (C :: Γ) (.sum A B)) (H : CAssn T (C :: Γ))
    (eq : ∀ γ z, z ∈ H.sat γ → T.parts.val v γ.1 = T.parts.val u γ) :
    D (.reg .part L.wk (.case u (r.ren Ren.wk.lift) (s.ren Ren.wk.lift))
      (P.wk.and H) (E.wk (E.join ε δ))) := by
  rw [E.wk_eq, E.subst_join, ← E.wk_eq, ← E.wk_eq]
  refine CDer.case .part (.conseq .part (insert_arm cl hr) ?_) (.conseq .part (insert_arm cl hs) ?_)
  all_goals
    rintro ⟨γ, x⟩ z ⟨⟨hp, hh⟩, hx⟩
    simp only [Assn.ren, Assn.map]
    rw [Model.renEnv_lift, Model.renEnv_wk]
    exact ⟨hp, (eq γ z hh).trans hx⟩

private theorem drop (r : CTm T (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [CTm.subst₁, ← CTm.subst_ofRen, CTm.subst_subst]
  have e : (Subst.ofRen (Ren.wk (A := A)).lift).comp
      ((Subst.id (A :: Γ)).cons (.var .z)) = Subst.id (A :: Γ) := by
    funext _ x
    cases x <;>
      simp only [Subst.ofRen, Subst.comp, Subst.id, Ren.lift, Ren.wk, Tm.subst, Subst.cons, Tm.up_pure]
  rw [e, ConcurrentSyntax.subst_id]

private theorem reset_under (H : CAssn T (C :: Γ)) (pure : H.IsPure) :
    ((liftA T Q).star F).wk.and H = (liftA T Q.wk).star (F.wk.and H) := by
  rw [Std.wk_star, Std.liftA_wk, Std.star_comm, Assn.and_pure_star_eq pure, Std.star_comm]

private theorem reset_arm (cl : CLaw.SubstClosed E Ax)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    {H : CAssn T (C :: Γ)} (pure : H.IsPure) {x y : CTm T (C :: Γ) l .reg}
    (typed : D (.reg .part L.wk x (((liftA T Q).star F).wk.and H) (E.wk ε)))
    (eq : D (.eqReg b L.wk x y (((liftA T Q).star F).wk.and H))) :
    D (.reg .part L.wk (CTm.havoc Q.wk x) (((liftA T Q).star F).wk.and H)
      (E.wk (E.seq E.exhale (E.seq E.inhale ε)))) ∧
    D (.eqReg b L.wk (CTm.havoc Q.wk x) (CTm.havoc Q.wk y) (((liftA T Q).star F).wk.and H)) := by
  rw [reset_under H pure] at typed eq ⊢
  rw [← E.wk_seq_exhale, ← E.wk_seq_inhale]
  have det : ∀ γ, (((Q.wk (A := C)).wk (A := .unit)).fam γ).Determinate := fun γ => hd γ.1
  exact ⟨UpTo.typing cl det typed, UpTo.congruence cl det eq⟩

private noncomputable abbrev template (Q : Assn I Γ) (r : CTm T (A :: Γ) l .reg)
    (s : CTm T (B :: Γ) l .reg) : CTm T (.sum A B :: Γ) l .reg :=
  CTm.havoc Q.wk (.case (.var .z) (r.ren Ren.wk.lift) (s.ren Ren.wk.lift))

private theorem insert_cons {Δ : Ctx S} {X Y : S.Ty} (t : CTm T (X :: Γ) l .reg)
    (σ : Subst Γ Δ) (u : Tm S .pure Δ Y) :
    (t.ren Ren.wk.lift).subst (σ.cons u).lift = t.subst σ.lift := by
  rw [← CTm.subst_ofRen, CTm.subst_subst, ← Subst.lift_ofRen, ← Subst.lift_comp,
    Subst.wk_comp_cons]

private theorem contract :
    (template Q r s).subst₁ v = CTm.havoc Q (.case v r s) := by
  simp only [template, CTm.subst₁, CTm.subst_havoc, Assn.substS_wk_cons, Assn.substS_id,
    CTm.subst, Tm.subst, Subst.cons, Tm.up_pure, insert_cons, Subst.lift_id, ConcurrentSyntax.subst_id]

private theorem expand (u : Tm S .pure (C :: Γ) (.sum A B)) :
    (template Q r s).substTop u =
      CTm.havoc Q.wk (.case u (r.ren Ren.wk.lift) (s.ren Ren.wk.lift)) := by
  simp only [template, CTm.substTop, CTm.subst_havoc, Assn.substS_wk_cons, CTm.subst, Tm.subst,
    Subst.cons, Tm.up_pure, insert_cons]
  rw [show (Subst.wk : Subst Γ (C :: Γ)) = Subst.ofRen Ren.wk from rfl]
  rw [Assn.substS_ofRen, ← Assn.wk_eq_ren, Subst.lift_ofRen, Subst.lift_ofRen,
    CTm.subst_ofRen, CTm.subst_ofRen]

/-- Distribute a reset through a case at either equation flag. The ordinary
branch typings suffice, including the injection facts in their preconditions. -/
theorem havoc_case (cl : CLaw.SubstClosed E Ax)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (hr : D (.reg .part L.wk r (((liftA T Q).star F).wk.and (Assn.inlTop v)) (E.wk ε)))
    (hs : D (.reg .part L.wk s (((liftA T Q).star F).wk.and (Assn.inrTop v)) (E.wk δ))) :
    D (.eqReg b L (CTm.havoc Q (.case v r s))
      (.case v (CTm.havoc Q.wk r) (CTm.havoc Q.wk s)) ((liftA T Q).star F)) := by
  have left := specialize_case cl hr hs (.inl (.var .z)) (Assn.inlTop v) (by
    intro γ _ h
    rw [Model.val, Model.val, Model.var]
    exact h)
  have right := specialize_case cl hr hs (.inr (.var .z)) (Assn.inrTop v) (by
    intro γ _ h
    rw [Model.val, Model.val, Model.var]
    exact h)
  have lb := CDer.sumBetaL (b := b) left ((drop r).symm ▸ hr)
  have rb := CDer.sumBetaR (b := b) right ((drop s).symm ▸ hs)
  rw [drop] at lb rb
  obtain ⟨tl, el⟩ := reset_arm cl hd (Assn.isPure_inlTop v) left lb
  obtain ⟨tr, er⟩ := reset_arm cl hd (Assn.isPure_inrTop v) right rb
  have t := CDer.case .part tl tr
  have u := UpTo.typing cl hd (CDer.case .part hr hs)
  have e := CDer.sumEta (b := b) (v := v) (r := template Q r s)
    (by rw [expand, expand]; exact t) (by rw [contract]; exact u)
  rw [contract, expand, expand] at e
  exact e.symmReg.transReg (.congCase el er)

end SSA.LawsAudit.Branch.Proofs
