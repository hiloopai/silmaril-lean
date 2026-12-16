module

public import Silmaril.SSA.Conservativity.Sequential

@[expose] public section

namespace SSA.Conservativity.Sequential

open Ref Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

/-- The specification code in Krishnaswami’s sequential `Der.replace`,
specialized to a continuation independent of the returned witness. -/
def specification {A : S.Ty} (P : Assn I Γ) (Q : Assn I (A :: .base I.loc :: Γ))
    (r : RTm I Γ l .reg) : RTm I Γ l .reg :=
  .exhale .unit P.wk (.new (.inhale A (Q.ren Ren.wk.lift.lift)
    ((r.wk.ren Ren.wk.lift).ren Ren.wk.lift)))

/-- Local ghost elimination in the sequential calculus. Replacement alone
implements a specification. To delete it we additionally need a discardable
implementation and a well-typed stoup binding for that implementation. -/
inductive Delete (Sg : Specs I) (E : EffAlg I) (L : LTyR I Γ l) :
    RTm I Γ l .reg → RTm I Γ l .reg → Assn I Γ → Prop
  | observe {A : S.Ty} {Q : Assn I (A :: Γ)} {P} (e : Tm S .pure Γ A)
      {r : RTm I (A :: Γ) l .reg} {u : Reg S Γ l} :
      (∀ γ, (Q.fam γ).Functional) → P.Entails ((Q.subst e).star .top) →
      erase r = some u.wk → Delete Sg E L (.observe A Q r) (r.subst₁ e) P
  | new {P} (r : RTm I Γ l .reg) : Delete Sg E L (.new r.wk) r P
  | cancel {A : S.Ty} {Q : Assn I (A :: Γ)} {P} (r : RTm I Γ l .reg) :
      Q.Avail → (∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) →
      Delete Sg E L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) r P
  | freshCancel {A : S.Ty} {Q : Assn I (A :: .base I.loc :: Γ)} {P} (r : RTm I Γ l .reg) :
      Q.AvailNu → (∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) →
      Delete Sg E L (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) r P
  | havoc {P F : Assn I Γ} (r : RTm I Γ l .reg) :
      (∀ γ, (P.sat γ).Subsingleton) → Delete Sg E L (RTm.havoc P r) r (P.star F)
  | replace {A : S.Ty} {P F : Assn I Γ} {Q : Assn I (A :: .base I.loc :: Γ)}
      (c : RTm I Γ (.arr A) .reg) (r : RTm I Γ l .reg) {ε δ : E.E Γ} :
      Der Sg E (.reg .tot (.arr A (Assn.ex ((Q.ren Ren.swap).and Assn.fresh₂)) Fx.one) c P ε) →
      E.pred .nb ε → E.pred .ro ε → (∀ γ, (P.sat γ).Subsingleton) →
      NoChoice Q → Function.Surjective I.ofName →
      Der Sg E (.reg .part L (.slet (.lam r.wk) c) (P.star F) δ) →
      Delete Sg E L (specification P Q r) r (P.star F)

/-- The result refinement in the sequential calculus. -/
abbrev Result (I : Model 𝔸 S W) (Γ : Ctx S) : S.CTy → Type
  | .reg => Assn I Γ
  | .lab k => LTyR I Γ k

/-- The heterogeneous comparison of a sequential term with real code. -/
def comparison (E : EffAlg I) (L : LTyR I Γ l) :
    {p : S.CTy} → RTm I Γ l p → LTm S Γ l p → Result I Γ p → Judg I E
  | .reg, r, u, P => .eqReg L r (embed I u) P
  | .lab _, r, u, M => .eqLab L r (embed I u) M

/-- Evidence for recursive ghost elimination. Real subterms can be reused
with a partial typing. The real constructors propagate refinements through
value binders, stoup bindings and recursive calls. -/
inductive Eliminates (Sg : Specs I) (E : EffAlg I) :
    {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} →
    LTyR I Γ l → RTm I Γ l p → LTm S Γ l p → Result I Γ p → Prop
  | realReg {Γ l L P ε} {r : Reg S Γ l} :
      Der Sg E (.reg .part L (embed I r) P ε) → Eliminates Sg E L (embed I r) r P
  | realLab {Γ l k L M} {t : Lbl S Γ l k} :
      Der Sg E (.lab .part L (embed I t) M) → Eliminates Sg E L (embed I t) t M
  | step {Γ l L P ε ε'} {r s : RTm I Γ l .reg} {u : Reg S Γ l} :
      Delete Sg E L r s P → Der Sg E (.reg .part L r P ε) →
      Der Sg E (.reg .part L s P ε') → Eliminates Sg E L s u P → Eliminates Sg E L r u P
  | fst {Γ l k m L M N} {t : RTm I Γ l (.lab (.prod k m))} {u} :
      Eliminates Sg E L t u (.prod M N) → Eliminates Sg E L t.fst u.fst M
  | snd {Γ l k m L M N} {t : RTm I Γ l (.lab (.prod k m))} {u} :
      Eliminates Sg E L t u (.prod M N) → Eliminates Sg E L t.snd u.snd N
  | pair {Γ l k m L M N} {t : RTm I Γ l (.lab k)} {s : RTm I Γ l (.lab m)} {u v} :
      Eliminates Sg E L t u M → Eliminates Sg E L s v N →
      Eliminates Sg E L (.pair t s) (.pair u v) (.prod M N)
  | lam {Γ l A L P} {r : RTm I (A :: Γ) l .reg} {u} (φ : Fx) :
      Eliminates Sg E L.wk r u P → Eliminates Sg E L (.lam r) (.lam u) (.arr A P φ)
  | fix {Γ l k m L K M} {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k m) (.lab m)} {u v} :
      Eliminates Sg E L s u K → Eliminates Sg E (.prod K M) t v M →
      Eliminates Sg E L (.fix s t) (.fix u v) M
  | app {Γ l A L P φ} {s : RTm I Γ l (.lab (.arr A))} {u} (v : Tm S .pure Γ A) :
      Eliminates Sg E L s u (.arr A P φ) → Eliminates Sg E L (.app s v) (.app u v) (P.subst v)
  | let_ {Γ l A L P} (v : Tm S .pure Γ A) {r : RTm I (A :: Γ) l .reg} {u} :
      Eliminates Sg E L.wk r u (P.wk.and (Assn.eqTop v)) → Eliminates Sg E L (.let_ v r) (.let_ v u) P
  | letpair {Γ l A B L P} (v : Tm S .pure Γ (.prod A B)) {r : RTm I (B :: A :: Γ) l .reg} {u} :
      Eliminates Sg E L.wk.wk r u (P.wk.wk.and (Assn.pairTop v)) →
      Eliminates Sg E L (.letpair v r) (.letpair v u) P
  | case {Γ l A B L P} (v : Tm S .pure Γ (.sum A B))
      {r : RTm I (A :: Γ) l .reg} {s : RTm I (B :: Γ) l .reg} {u w} :
      Eliminates Sg E L.wk r u (P.wk.and (Assn.inlTop v)) →
      Eliminates Sg E L.wk s w (P.wk.and (Assn.inrTop v)) →
      Eliminates Sg E L (.case v r s) (.case v u w) P
  | op {Γ l L f} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
      (F : Assn I Γ) {r : RTm I (S.etrg f :: Γ) l .reg} {u} :
      Eliminates Sg E L.wk r u (((Sg.sp f).postAt v e).star F.wk) →
      Eliminates Sg E L (.op f v r) (.op f v u) (((Sg.sp f).preAt v e).star F)
  | slet {Γ l k p L K M} {s : RTm I Γ l (.lab k)} {t : RTm I Γ k p} {u v} :
      Eliminates Sg E L s u K → Eliminates Sg E K t v M →
      Eliminates Sg E L (.slet s t) (.slet u v) M
  | conseq {Γ l L} {r : RTm I Γ l .reg} {u} {P Q : Assn I Γ} :
      Eliminates Sg E L r u P → Q.Entails P → Eliminates Sg E L r u Q

end SSA.Conservativity.Sequential
