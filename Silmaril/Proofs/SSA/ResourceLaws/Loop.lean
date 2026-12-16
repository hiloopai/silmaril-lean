module

public import Silmaril.SSA.ResourceLaws.Derivation.Thms

/-! Neel Krishnaswami's λ_lab with assertions, theory §5.5.
New proofs in Ref.Der. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}

private theorem id_subst {B : S.CTy} (r : RTm I Γ l B) : r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Assn.substS_id, Tm.subst_id]

private theorem eta_body (r : RTm I (A :: Γ) l .reg) :
    (r.ren (Ren.wk (A := A)).lift).subst₁ (.var .z) = r := by
  rw [RTm.subst₁, ← subst_ofRen, subst_subst, ← Subst.lift_ofRen, Subst.lift_comp_cons, Subst.comp_id]
  have h : (Subst.ofRen (Ren.wk (Γ := Γ) (A := A))).cons (.var .z) = Subst.id (A :: Γ) := by
    funext B x
    cases x <;> rfl
  rw [h, id_subst]

private theorem jump (ht : Der Sg 𝓔 (.lab m (L.wk (A := A)) u.wk (inv P Q).wk)) :
    Der Sg 𝓔 (.reg m (L.wk (A := A)) (.app u.wk (.var .z)) (P.star Q) 𝓔.inhale) :=
  (Der.app ht (.var .z) (ε := 𝓔.inhale) ⟨𝓔.not_inhale _, 𝓔.not_inhale _, 𝓔.not_inhale _⟩).conseq
    (by intro ⟨γ, x⟩ w h; simpa only [Assn.subst, Assn.map, Model.val, Model.var] using h)

variable (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := 𝔸) x = ∅)

include g hq hA in
/-- M9(a) for name-free arguments. Arbitrary names may occur in the environment. -/
theorem hv_of_typed (hu : Der Sg 𝓔 (.lab m L u (inv P Q))) :
    Der Sg 𝓔 (.lab m L (hv Q u) (inv P Q)) := by
  exact hv_typed g hq (weaken_nameFree g hu A hA)

include g hq hA in
/-- Syntactic idempotence at labels, including the application of the inner abstraction. -/
theorem hv_idempotent (hu : Der Sg 𝓔 (.lab .part L u (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (hv Q (hv Q u)) (hv Q u) (inv P Q)) := by
  have h := jump (weaken_nameFree g hu A hA)
  have h' := jump (weaken_nameFree g (hv_of_typed g hq hA hu) A hA)
  let r := RTm.havoc Q (.app u.wk (.var .z))
  have b : Der Sg 𝓔 (.eqReg (L.wk (A := A)) (.app (hv Q u).wk (.var .z)) r (P.star Q)) := by
    have t := havoc_typed g hq h
    change Der Sg 𝓔 (.reg .part _ r _ _) at t
    rw [← eta_body r] at t
    have eq := Der.arrBeta (r := r.ren Ren.wk.lift) h' t
    rw [eta_body] at eq
    exact eq
  exact Der.congLam ((havoc_cong g hq b).transReg (havoc_idem g hq h))

/-- The change of state on a cut is the syntactic entry map. -/
theorem entry_cut (Q : Assn I (A :: Γ)) (u : RTm I Γ l (.lab (.arr A))) :
    (entry Q).ssubst u = hv Q u := by
  rfl

theorem hv_cut {j : S.LTy} (Q : Assn I (A :: Γ)) (u : RTm I Γ l (.lab (.arr A)))
    (s : RTm I Γ j (.lab l)) : (hv Q u).ssubst s = hv Q (u.ssubst s) := by
  simp only [hv, RTm.havoc, RTm.ssubst, ← ssubst_wk]

include g hq hA in
private theorem ignore_of_image {v : RTm I Γ l (.lab (.arr A))}
    (hu : Der Sg 𝓔 (.lab .part L u (inv P Q))) (hv' : Der Sg 𝓔 (.lab .part L v (inv P Q)))
    (eq : Der Sg 𝓔 (.eqLab L u (hv Q v) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L u (hv Q u) (inv P Q)) := by
  have h := hv_of_typed g hq hA hv'
  have k := hv_cong g hq hu h (hv_of_typed g hq hA hu) (hv_of_typed g hq hA h) eq
  exact eq.transLab ((hv_idempotent g hq hA hv').symmLab.transLab k.symmLab)

variable {K : LTyR I Γ k} {s : RTm I Γ l (.lab k)}
  {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}

include g hq hA in
/-- One unfolding suffices when the body itself starts by refilling Q.
Neither determinism nor a nonblocking effect is required. -/
theorem fix_prefix (hs : Der Sg 𝓔 (.lab .part L s K))
    (ht : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (cut : Der Sg 𝓔 (.lab .part L (t.ssubst (.pair s (.fix s (hv Q t)))) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (.fix s (hv Q t)) (hv Q (.fix s (hv Q t))) (inv P Q)) := by
  have loop := Der.fix hs (hv_of_typed g hq hA ht)
  have unfold' := hv_of_typed g hq hA cut
  rw [← hv_cut] at unfold'
  have eq := Der.fixBeta loop unfold'
  rw [hv_cut] at eq
  exact ignore_of_image g hq hA loop cut eq

include g hq hA in
/-- M9(b) in the base proof system when its one-round effect test can be derived.
The reset typing is total, while both loop terms can be partial. -/
theorem fix_sim {φ ψ η : Fx} {m' : Mode}
    (hs : Der Sg 𝓔 (.lab .part L s K))
    (ht : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hd : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hc : Der Sg 𝓔 (.lab m ((LTyR.prod K (inv P Q)).set Fx.one) t ((inv P Q).set φ)))
    (hb : Der Sg 𝓔 (.lab m' ((LTyR.prod K (inv P Q)).set Fx.one) (onBack Q t) ((inv P Q).set ψ)))
    (hh : Der Sg 𝓔 (.lab .tot ((inv P Q).set Fx.one) (entry Q) ((inv P Q).set η)))
    (side : η.det ∨ (φ.det ∧ ψ.nb))
    (square : Der Sg 𝓔 (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  have a := Der.fix hs ht
  have b := Der.fix hs hd
  have h := hv_of_typed g hq hA b
  exact ignore_of_image g hq hA a b (Der.fixSim (h := entry Q) side hc hb hh a h square)

private theorem cut_assoc {j n : S.LTy} {B : S.CTy} (r : RTm I Γ l B)
    (v : RTm I Γ j (.lab l)) (w : RTm I Γ n (.lab j)) :
    (r.ssubst v).ssubst w = r.ssubst (v.ssubst w) := by
  induction r generalizing j n <;> simp_all [RTm.ssubst, ssubst_wk]

include g hq hA in
/-- M9 by uniqueness for a decreasing variant on the original body only.
The two cut typings use the loop with reset back edges as the recursive continuation. -/
theorem fix_decreasing {O : S.Ty} (V : LTyR I (O :: Γ) (.arr A))
    (ρ : I.ty O → I.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y))
    (wf : WellFounded ρ) (cover : V.ex = inv P Q)
    (dec : Der Sg 𝓔 (.lab .part (.prod K.wk (V.lower ρ hρ)) t.wk V))
    (hs : Der Sg 𝓔 (.lab .part L s K))
    (ht : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hd : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (cut : Der Sg 𝓔 (.lab .part L (t.ssubst (.pair s (.fix s (onBack Q t)))) (inv P Q)))
    (cut' : Der Sg 𝓔 (.lab .part L ((onBack Q t).ssubst (.pair s (.fix s (onBack Q t)))) (inv P Q)))
    (square : Der Sg 𝓔 (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  let u := RTm.fix s (onBack Q t)
  have hu := Der.fix hs hd
  have pair := Der.pair hs hu
  have unfold' := Der.fixBeta hu cut'
  have rhs := hv_of_typed g hq hA cut'
  rw [← hv_cut] at rhs
  have e := Der.congSletLab pair.reflLab square
  have a := Der.stoupBetaLab (Der.sletLab pair hd) cut'
  have b := Der.stoupBetaLab (Der.sletLab pair (hv_of_typed g hq hA hd)) rhs
  have image := unfold'.transLab (a.symmLab.transLab (e.transLab b))
  rw [hv_cut] at image
  have ignores := ignore_of_image g hq hA hu cut' image
  -- At this solution the reset back edge is equal to the original continuation.
  have fst := Der.andBeta1 pair.fst hs
  have snd := Der.andBeta2 pair.snd hu
  have hvSnd := hv_of_typed g hq hA pair.snd
  have eqSnd := hv_cong g hq pair.snd hu hvSnd (hv_of_typed g hq hA hu) snd
  have eqPair := Der.congPair fst (eqSnd.transLab ignores.symmLab)
  have replaceBack := Der.congSletLab eqPair ht.reflLab
  have assoc : (onBack Q t).ssubst (.pair s u) =
      t.ssubst (.pair (.fst (.pair s u)) (hv Q (.snd (.pair s u)))) := by
    simp only [onBack, cut_assoc, RTm.ssubst, hv_cut]
  rw [assoc] at cut' unfold'
  have left := Der.stoupBetaLab (Der.sletLab (Der.pair pair.fst hvSnd) ht) cut'
  have right := Der.stoupBetaLab (Der.sletLab pair ht) cut
  have solution := unfold'.transLab (left.symmLab.transLab (replaceBack.transLab right))
  have loop := Der.fix hs ht
  have eq := Der.fixUnique ρ hρ wf dec (cover ▸ loop) (cover ▸ solution)
  rw [cover] at eq
  exact ignore_of_image g hq hA loop hu (eq.symmLab.transLab ignores)

end SSA.ResourceLaws.Proofs
