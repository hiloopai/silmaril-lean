module

public import Silmaril.SSA.ContextsComparison.Derived.Thms

/-! # A well-founded repair of concurrent fix-ignores -/

public section

namespace SSA.ContextsComparison.Feedback.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {E : EqSem T} {Γ : Ctx S} {l k i : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {A : S.Ty} {J : LTyR T.parts (A :: Γ) i}

/-- If inserting a transformer at recursive calls makes the body absorb
the same transformer on entry, so does the loop with a decreasing
variant. Neither idempotence of the transformer nor a variant for the
modified body is required. -/
theorem ignores_variant (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {s : CTm T Γ l (.lab k)} {f : CTm T Γ (.prod k i) (.lab i)} {z : CTm T Γ i (.lab i)}
    (ρ : T.parts.ty A → T.parts.ty A → Prop)
    (eqv : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)) (wf : WellFounded ρ)
    (hs : CValidLab L s K) (hf : CValidLab (.prod K.wk (J.lower ρ eqv)) f.wk J)
    (hz : CValidLab J.ex z J.ex)
    (absorbs : let g := f.ssubst (.pair (.fst .stoup) (z.ssubst (.snd .stoup)))
      CEqLab E (.prod K J.ex) g (z.ssubst g) J.ex) :
    CEqLab E L (.fix s f) (z.ssubst (.fix s f)) J.ex := by
  let g := f.ssubst (.pair (.fst .stoup) (z.ssubst (.snd .stoup)))
  let u := CTm.fix s g
  change CEqLab E (.prod K J.ex) g (z.ssubst g) J.ex at absorbs
  have v := Derived.variant hE hW ρ eqv wf hs hf absorbs.left absorbs
  have hu := CValidLab.fix hE hW hs absorbs.left
  have e := CEqLab.slet (CEqLab.refl hE hW (hs.pair hu)) absorbs
  have left (γ : I.env Γ) : (CTm.slet (.pair s u) g).den γ = u.den γ := by
    funext x
    change Tree.bind (g.den γ x) ((CTm.pair s u).den γ) = _
    rw [← CTm.den_ssubst_lab, ← CTm.den_fix_beta]
  have right (γ : I.env Γ) : (CTm.slet (.pair s u) (z.ssubst g)).den γ = (z.ssubst u).den γ := by
    funext x
    change Tree.bind ((z.ssubst g).den γ x) ((CTm.pair s u).den γ) = _
    rw [CTm.den_ssubst_lab, Tree.bind_assoc, CTm.den_ssubst_lab]
    exact congrArg (Tree.bind (z.den γ x)) (left γ)
  have fixed : CEqLab E L u (z.ssubst u) J.ex :=
    (CEqLab.of_eq hE hW e.left left).symm.trans (e.trans (CEqLab.of_eq hE hW e.right right))
  have exchange := CEqLab.slet (fixed.trans v.symm) (CEqLab.refl hE hW hz)
  have sub (t : CTm T Γ l (.lab i)) (γ : I.env Γ) :
      (CTm.slet t z).den γ = (z.ssubst t).den γ := funext fun x => (CTm.den_ssubst_lab z t γ x).symm
  exact v.trans ((CEqLab.of_eq hE hW exchange.left (sub u)).symm.trans
    (exchange.trans (CEqLab.of_eq hE hW exchange.right (sub _))))

end SSA.ContextsComparison.Feedback.Proofs
