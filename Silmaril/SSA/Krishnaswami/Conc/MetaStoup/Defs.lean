module

public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaStoup.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S4) Substitution for the stoup (notes/concurrent/theorems.md 6.1, proofs-syntax.md)

```
Γ | k : L ⊢ᵐ' t : M      Γ | k' : M ⊢ᵐ r : P ! ε      μ' below μ
────────────────────────────────────────────────────────────────    the derivation of r uses
Γ | k : L ⊢ᵐ' r[t/k'] : P ! ε                                        neither then nor ro-inv
```

and the same for a label term in the place of `r`.

* `CJudg.StoupOK`: what the induction proves of a judgement, which is more: the label term put
  for the stoup has the type of the stoup *beside a frame*, `M ∗ F`, and the result has `P ∗ F`.
* `CDerOn.stoupOK`: the induction, on the derivation of `r`.
* `CDerOn.ssubst_reg`, `CDerOn.ssubst_lab`: **(S4)**.  `CDerOn.ssubst_frame_reg`,
  `CDerOn.ssubst_frame_lab`: with the frame.

**What is restricted, and why.**

1. *`ro-inv`.*  Its conclusion has the stoup `((M ∧ F') ∗ F) · δ`, and a label term of that type
   has no reason to have the type `M`, which the premise would need.  This is the restriction of
   the notes.
2. *`then`.*  Its conclusion has the stoup `M · δ`, and a label term of the type `M · δ` does not
   have the type `M`.  On paper `then` is first removed, by (S13).  `Conc/MetaThen.lean` has (S13),
   and (S4) for a derivation that uses `then`.
3. *`frame` is not restricted*, and (S5) is not used: the statement proved by induction carries
   a frame, so each case is the case of the rule in the proof of (S5).  Where a rule has a
   second premise in a stoup of its own (`fix`, `fix↓`, `stoup-let`), that premise is framed by the
   rule `frame`.
4. *The modes.*  With one mode `μ` for `t` and `r` the induction does not go through `forget-↓`,
   whose premise is in the total mode.  So `t` is in a mode `μ'` below that of `r`, and the result
   is in `μ'`.  Where `r` uses a rule of the total mode and `μ'` is the partial mode, the result
   uses the rule of the partial mode: `fix` for `fix↓`, `inhale` for `inhale↓`, `fork` and `join` of the
   partial mode.

The result is a derivation with all the rules: it uses `frame`, `sub`, `conseq`, `forget-↓` and `∃`,
and (S2) for `t` under a binder.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- (S2) for a label term whose type is beside a frame. -/
theorem CDer.wk_lab_star {μ : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k} {F : CAssn T Γ}
    (hlaw : CLaw.SubstClosed 𝓔 Ax) (h : CDer Sg 𝓔 Ax (.lab μ L t (M.star F))) (A : S.Ty) :
    CDer Sg 𝓔 Ax (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) := by
  have h' := h.wk_lab hlaw A
  rwa [LTyR.wk_star] at h'

/-- What (S4) says of a typing judgement with the stoup `M`: a label term of the type `M ∗ F`, in a
mode below, can be put for the stoup, and the result has the type beside `F`.  The induction asks
nothing of an equation: at `eq-effect` the equation between the two results is derived from the
equation of the premise, by stoup-β and the congruence of the stoup binding. -/
def CJudg.StoupOK (Sg : Specs I) (Ax : CAx T) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) (l := l) μ M r P ε => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDer Sg 𝓔 Ax (.lab μ' L t (M.star F)) → CDer Sg 𝓔 Ax (.reg μ' L (r.ssubst t) (P.star F) ε)
  | .lab (Γ := Γ) (l := l) μ M s K => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR T.parts Γ l₀)
      (t : CTm T Γ l₀ (.lab l)) (F : CAssn T Γ), Mode.Below μ' μ →
      CDer Sg 𝓔 Ax (.lab μ' L t (M.star F)) → CDer Sg 𝓔 Ax (.lab μ' L (s.ssubst t) (K.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA
