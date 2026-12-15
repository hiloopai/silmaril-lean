module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStar.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A frame beside an assertion and beside a label type (notes/concurrent/theorems.md 6.1, (S5))

What `∗ F` does to the formers of assertions and of label types.  On paper these are (E3), that
`∗` distributes over `∨`, `∃` and `⊥`, and (E7), that a pure hypothesis commutes with `∗`.  In Lean
an assertion is its meaning, so they are facts of sets.  The laws of `∗` alone are in
`Std/Assn.lean`.

* `Assn.IsPure`: the assertion does not depend on the state.  `x = v`, `v = (x, y)`, `v = ιl x`,
  `v = ιr y` and `x # Γ` are pure.
* `Assn.pure_wk_eq`, `Assn.pure_wk₂_eq`, `Assn.pure_assoc_wk_eq`, `Assn.pure_assoc_wk'_eq`: (E7), in the
  shapes of the premises of the rules.  Without `_eq`: one half, as an entailment.
* `Assn.or_star_eq`, `Assn.bot_star_eq`, `Assn.ex_star_wk`: (E3).
* `LTyR.star_assoc`, `LTyR.wk_star`, `LTyR.lower_star_wk`, `LTyR.ex_star`, `LTyR.meet_star`,
  `LTyR.seq_star`, `LTyR.star_emp`; `SubD.star`, `SubD.meet_star`, `SubD.ex_star`, `SubD.ex_wk_lower`,
  `SubD.star_emp`, `SubD.emp_star`: the same for label types.
* `LTyR.star_set_eq`: label types with the same assertions have the same assertions beside a frame.
  `Assn.nonempty_of_star`.
* `CDer.toMode_reg`, `CDer.toMode_lab`: a judgement of a mode holds in a mode below it.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

namespace Assn

/-- The assertion does not depend on the state. -/
def IsPure (Φ : Assn I Γ) : Prop := ∀ γ w w', w ∈ Φ.sat γ → w' ∈ Φ.sat γ

theorem isPure_eqTop {A : S.Ty} (v : Tm S .pure Γ A) : (Assn.eqTop v : Assn I (A :: Γ)).IsPure :=
  fun _ _ _ h => h

theorem isPure_pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) :
    (Assn.pairTop v : Assn I (B :: A :: Γ)).IsPure := fun _ _ _ h => h

theorem isPure_inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) :
    (Assn.inlTop v : Assn I (A :: Γ)).IsPure := fun _ _ _ h => h

theorem isPure_inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) :
    (Assn.inrTop v : Assn I (B :: Γ)).IsPure := fun _ _ _ h => h

theorem isPure_fresh {A : S.Ty} : (Assn.fresh : Assn I (A :: Γ)).IsPure := fun _ _ _ h => h

/-- (E7): a pure hypothesis beside a frame. -/
theorem and_pure_star_eq {X Y Φ : Assn I Γ} (hΦ : Φ.IsPure) :
    (X.star Y).and Φ = (X.and Φ).star Y :=
  Assn.ext fun γ => Set.ext fun w =>
    ⟨fun ⟨⟨p, q, hp, hq, hj⟩, hw⟩ => ⟨p, q, ⟨hp, hΦ γ w p hw⟩, hq, hj⟩,
      fun ⟨p, q, ⟨hp, hw⟩, hq, hj⟩ => ⟨⟨p, q, hp, hq, hj⟩, hΦ γ p w hw⟩⟩

/-- (E7), under one binder. -/
theorem pure_wk_eq {A : S.Ty} {P F : Assn I Γ} {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star F).wk.and Φ = (P.wk.and Φ).star F.wk :=
  and_pure_star_eq (X := P.wk) (Y := F.wk) hΦ

/-- (E7), under two binders. -/
theorem pure_wk₂_eq {A B : S.Ty} {P F : Assn I Γ} {Φ : Assn I (B :: A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star F).wk.wk.and Φ = (P.wk.wk.and Φ).star F.wk.wk :=
  and_pure_star_eq (X := P.wk.wk) (Y := F.wk.wk) hΦ

/-- A frame of a premise under a binder, of two parts. -/
theorem star_assoc_wk_eq {A : S.Ty} {P : Assn I (A :: Γ)} {F G : Assn I Γ} :
    P.star (F.star G).wk = (P.star F.wk).star G.wk :=
  (Std.star_assoc P F.wk G.wk).symm

/-- (E7), for a premise with a frame of two parts and a pure hypothesis. -/
theorem pure_assoc_wk_eq {A : S.Ty} {P : Assn I (A :: Γ)} {F G : Assn I Γ}
    {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star (F.star G).wk).and Φ = ((P.star F.wk).and Φ).star G.wk := by
  rw [star_assoc_wk_eq]
  exact and_pure_star_eq hΦ

/-- (E7), for a weakened premise with a frame of two parts and a pure hypothesis. -/
theorem pure_assoc_wk'_eq {A : S.Ty} {P F G : Assn I Γ} {Φ : Assn I (A :: Γ)} (hΦ : Φ.IsPure) :
    (P.star (F.star G)).wk.and Φ = ((P.star F).wk.and Φ).star G.wk :=
  pure_assoc_wk_eq (P := P.wk) (F := F) (G := G) hΦ

end Assn

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}

/-- The mode `μ'` is below `μ`: a judgement of the mode `μ` holds in the mode `μ'`. -/
def _root_.SSA.Mode.Below (μ' μ : Mode) : Prop := μ' = .tot → μ = .tot

end Ref

end SSA
