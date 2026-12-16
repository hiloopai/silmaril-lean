module

public import Silmaril.SSA.RestrictiveExits.Uniform.Defs
public import Silmaril.Proofs.SSA.RestrictiveExits.Uniform.Domain
public import Silmaril.Proofs.SSA.RestrictiveExits.Typing

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Uniform.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg
open ConcurrentSyntax (BasicEq)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {E : CEffAlg T} {Ax : CAx T} {b : Bool}

open RestrictiveExits.Proofs (lab lab_self lab_sub lab_at slet_in)

variable {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}

theorem restrictLab {s t : Lbl S Γ l k} {N : LTyR T.parts Γ k}
    (h : Admits Sg B L (s.emb T) N)
    (a : CDer Sg E Ax (.eqLab b L (s.emb T) (t.emb T) (lab Sg B L s))) :
    CDer Sg E Ax (.eqLab b L (s.emb T) (t.emb T) N) :=
  .effLab (.eqSubLab a (lab_sub h)) rfl (LTyR.set_set _ _ _)

-- Bind the adapter instead of substituting it into a refined derivation.
-- This works even when the axiom family is not closed under substitution.
theorem adapt (z : Lbl S Γ l k) {x y : Lbl S Γ k m} {N : LTyR T.parts Γ m}
    (d : Admits Sg B L ((x.ssubst z).emb T) N)
    (e : Admits Sg B L ((y.ssubst z).emb T) N)
    (a : CDer Sg E Ax (.eqLab b (lab Sg B L z) (x.emb T) (y.emb T) N)) :
    CDer Sg E Ax (.eqLab b L ((x.ssubst z).emb T) ((y.ssubst z).emb T) N) := by
  have dz := lift (𝓔 := E) (Ax := Ax) (b := b) (.refl (by decide) z) (lab_self Sg B L z)
  exact .transLab (lift (.symm (by decide) (.slet_beta (by decide) z x)) d)
    (.transLab (.congSletLab dz a) (.symmLab (lift (.symm (by decide) (.slet_beta (by decide) z y)) e)))

private theorem substBasic {s s' : Lbl S Γ l k} {t t' : Lbl S Γ k m}
    (a : BasicEq s s') (c : BasicEq t t') : BasicEq (t.ssubst s) (t'.ssubst s') :=
  .trans (by decide) (.symm (by decide) (basic (.slet_beta s t)))
    (.trans (by decide) (.slet_congr (by decide) a c) (basic (.slet_beta s' t')))

-- Apply the commuting square to the outer continuation paired with the
-- second loop. Unfolding and product β give the fixed point equation.
theorem solves (s : Lbl S Γ l k) (h : Lbl S Γ n m)
    (t : Lbl S Γ (.prod k m) m) (u : Lbl S Γ (.prod k n) n)
    (a : LEqv (t.ssubst (route k h)) (h.ssubst u))
    (square : ∀ {K : LTyR T.parts Γ (.prod k n)} {N : LTyR T.parts Γ m},
      Admits Sg B K ((t.ssubst (route k h)).emb T) N →
      CDer Sg E Ax (.eqLab b K ((t.ssubst (route k h)).emb T) ((h.ssubst u).emb T) N))
    {N : LTyR T.parts Γ m} (d : Admits Sg B L ((h.ssubst (.fix s u)).emb T) N) :
    CDer Sg E Ax (.eqLab b L ((h.ssubst (.fix s u)).emb T)
      ((t.ssubst (.pair s (h.ssubst (.fix s u)))).emb T) N) := by
  let x := LTm.fix s u
  let z := LTm.pair s x
  have right : BasicEq (h.ssubst x) ((h.ssubst u).ssubst z) := by
    rw [LTm.ssubst_ssubst]
    exact substBasic (basic (.fix_beta s u)) (.refl (by decide) h)
  have left : BasicEq ((t.ssubst (route k h)).ssubst z) (t.ssubst (.pair s (h.ssubst x))) := by
    simp only [LTm.ssubst_ssubst, route, LTm.ssubst]
    exact substBasic (.pair_congr (by decide) (basic (.fst_pair s x))
      (substBasic (basic (.snd_pair s x)) (.refl (by decide) h))) (.refl (by decide) t)
  have dr := (admits_iff right).mp d
  have ds := transfer (.symm (.slet_beta z (h.ssubst u))) dr
  have dl := transfer (.slet_congr (.refl z) a.symm) ds
  have dl' := transfer (.slet_beta z _) dl
  exact .transLab (lift right d) (.transLab (.symmLab (adapt z dl' dr (square (slet_in dl)))) (lift left dl'))

theorem loop (hyp : LoopS8 Sg E Ax b) (s : Lbl S Γ l k) (h : Lbl S Γ n m)
    (t : Lbl S Γ (.prod k m) m) (u : Lbl S Γ (.prod k n) n) (hp : h.Pure)
    (a : LEqv (t.ssubst (route k h)) (h.ssubst u))
    (square : ∀ {K : LTyR T.parts Γ (.prod k n)} {N : LTyR T.parts Γ m},
      Admits Sg B K ((t.ssubst (route k h)).emb T) N →
      CDer Sg E Ax (.eqLab b K ((t.ssubst (route k h)).emb T) ((h.ssubst u).emb T) N))
    {N : LTyR T.parts Γ m}
    (d : Admits Sg B L ((LTm.fix s t).emb T) N) :
    CDer Sg E Ax (.eqLab b L ((LTm.fix s t).emb T) ((h.ssubst (.fix s u)).emb T) N) := by
  let x := LTm.fix .stoup t
  let y := h.ssubst (.fix .stoup u)
  have dy : y.ssubst s = h.ssubst (.fix s u) := by simp only [y, LTm.ssubst_ssubst, LTm.ssubst]
  have dx : Admits Sg B L ((x.ssubst s).emb T) N := d
  have e := transfer (.fix_unif s h t u hp a) d
  rw [← dy] at e ⊢
  let K := lab Sg B L s
  have dh := transfer (.fix_unif .stoup h t u hp a) (lab_self Sg B K x)
  have solution := solves .stoup h t u a square dh
  refine adapt s dx e (restrictLab ?_ (hyp h t u K _ B hp a (lab_at Sg B K x) solution))
  exact slet_in (transfer (.symm (.slet_beta s x)) dx)

-- Factor an action through a one-argument label. This avoids weakening an
-- arbitrary derivation (which would require substitution-closed region laws).
private def call (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) : Reg S Γ (.arr (S.etrg f)) :=
  .op f v (.app .stoup (.var .z))

private theorem factor (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (r : Reg S (S.etrg f :: Γ) l) :
    BasicEq (.slet (.lam r) (call f v)) (.op f v r) := by
  refine .trans (by decide) (.slet_beta (by decide) _ _) (.op_congr (by decide) _ (.refl _) ?_)
  change BasicEq (.app (.lam r.wk₁) (.var .z)) r
  have h := basic (.arr_beta r.wk₁ (.var .z))
  simpa only [LTm.wk₁_subst₁_var] using h

theorem prefixOp {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} {r s : Reg S (S.etrg f :: Γ) l}
    {P : CAssn T Γ} (a : LEqv r s) (d : Admits Sg B L ((LTm.op f v r).emb T) P)
    (eq : CDer Sg E Ax (.eqLab b L ((LTm.lam r).emb T) ((LTm.lam s).emb T) (lab Sg B L (.lam r)))) :
    CDer Sg E Ax (.eqReg b L ((LTm.op f v r).emb T) ((LTm.op f v s).emb T) P) := by
  have e := transfer (.op_congr f (.refl v) a) d
  have j := slet_in ((admits_iff (factor f v r)).mpr d)
  exact .transReg (lift (.symm (by decide) (factor f v r)) d)
    (.transReg (.congSletReg eq (lift (.refl (by decide) _) j))
      (.symmReg (lift (.symm (by decide) (factor f v s)) e)))

end Silmaril.SSA.RestrictiveExits.Uniform.Arguments
