module

public import Silmaril.SSA.ContextsComparison.Derived.Thms
public import Silmaril.SSA.ContextsComparison.Calculus.Defs
import Silmaril.SSA.ContextsComparison.Calculus.Thms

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

private theorem valid_hv (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {B : S.Ty} (Q : Assn I (B :: Γ)) (P : CAssn T (B :: Γ)) (φ : Fx)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    let M := LTyR.arr B ((liftA T Q).star P) φ
    CValidLab M (Calculus.hv Q .stoup) M := by
  let M := LTyR.arr B ((liftA T Q).star P) φ
  apply CValidLab.lam
  apply CValidReg.exhale hE hW .unit hd
  refine CValidReg.conseq (P := P.wk) ?_ (fun _ _ hx => hx.1)
  apply CValidReg.inhale hE hW
  apply CValidReg.conseq (CValidReg.app (CValidLab.stoup (M.wk.wk.wk)) (.var (.s (.s .z))))
  rintro ⟨⟨⟨γ, x⟩, a⟩, b⟩ w hw
  change w ∈ ((liftA T Q).star P).sat (γ, x) at hw
  simpa only [M, LTyR.wk, LTyR.map, Assn.subst, Assn.map, Model.val, Model.var] using hw

/-- The literal fix-ignores schema with a variant on the original loop.
Determination of the split gives validity of the entry transformer. -/
theorem havoc_variant (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {B : S.Ty} {M : LTyR T.parts (A :: Γ) (.arr B)}
    {s : CTm T Γ l (.lab k)} {f : CTm T Γ (.prod k (.arr B)) (.lab (.arr B))}
    {Q : Assn I (B :: Γ)} {P : CAssn T (B :: Γ)} {φ : Fx}
    (inv : M.ex = .arr B ((liftA T Q).star P) φ) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (ρ : T.parts.ty A → T.parts.ty A → Prop)
    (eqv : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)) (wf : WellFounded ρ)
    (hs : CValidLab L s K) (hf : CValidLab (.prod K.wk (M.lower ρ eqv)) f.wk M)
    (absorbs : let g := f.ssubst (.pair (.fst .stoup) (Calculus.hv Q (.snd .stoup)))
      CEqLab E (.prod K M.ex) g (Calculus.hv Q g) M.ex) :
    CEqLab E L (.fix s f) (Calculus.hv Q (.fix s f)) M.ex := by
  have hz : CValidLab M.ex (Calculus.hv Q .stoup) M.ex :=
    inv.symm ▸ valid_hv hE hW Q P φ hd
  have e := ignores_variant (E := E) hE hW ρ eqv wf hs hf hz
  simp only [Calculus.hv_ssubst, CTm.ssubst] at e
  exact e absorbs

end SSA.ContextsComparison.Feedback.Proofs
