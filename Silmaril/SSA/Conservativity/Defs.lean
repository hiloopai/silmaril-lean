module

public import Silmaril.SSA.ConcurrentSyntax.Thms

/-!
# Refined equality and λ_lab

New results on Neel Krishnaswami's *ssa-v2*, (S8), (S9), (S12).
The two calculi and the rule-set generator are Krishnaswami's.
See `NOTICES/KrishnaswamiSSA` and the Conservativity guide.
-/

@[expose] public section

namespace SSA.Conservativity

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

/-- The shared rule names for Krishnaswami's unrefined equality. -/
abbrev LRule := ConcurrentSyntax.LabRule

deriving instance DecidableEq for ConcurrentSyntax.LabRule

/-- Equality derived using just the named rules. -/
abbrev LEqvOn (R : LRule → Prop) {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (u v : LTm S Γ L P) : Prop := ConcurrentSyntax.LabOn R u v

-- Preserve qualified constructor names for clients of the original header.
namespace LRule
export ConcurrentSyntax.LabRule
  (refl symm trans fst_congr snd_congr pair_congr lam_congr fix_congr app_congr
   let_congr letpair_congr case_congr abort_congr op_congr slet_congr
   arr_beta arr_eta fst_pair snd_pair pair_eta top_eta letpair_beta letpair_eta
   case_beta_l case_beta_r case_eta zero_eta let_beta slet_beta fix_beta fix_nat fix_diag fix_unif)
end LRule

namespace LEqvOn
export ConcurrentSyntax.LabOn
  (refl symm trans fst_congr snd_congr pair_congr lam_congr fix_congr app_congr
   let_congr letpair_congr case_congr abort_congr op_congr slet_congr
   arr_beta arr_eta fst_pair snd_pair pair_eta top_eta letpair_beta letpair_eta
   case_beta_l case_beta_r case_eta zero_eta let_beta slet_beta fix_beta fix_nat fix_diag fix_unif)
end LEqvOn

/-- All of λ_lab except conditional fixed-point uniformity. -/
abbrev Conway {Γ : Ctx S} {l : S.LTy} {p : S.CTy} (u v : LTm S Γ l p) : Prop :=
  ConcurrentSyntax.BasicEq u v

/-- Each action argument admits a ghost instantiation whose precondition holds on the
empty state in every environment. The postcondition is unrestricted. -/
def FreePre (Sg : Specs I) : Prop :=
  ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    ∃ e : Tm S .pure Γ (Sg.sp f).G, ∀ γ, emp ∈ ((Sg.sp f).preAt v e).sat γ

/-- Every exit is admitted, with no promised effect predicates. -/
noncomputable def plain (T : ThrModel I) (Γ : Ctx S) : (l : S.LTy) → LTyR T.parts Γ l
  | .top => .top
  | .arr A => .arr A .top Fx.none
  | .prod l k => .prod (plain T Γ l) (plain T Γ k)

/-- The unrefined comparison at trivial assertions, in either sort. -/
noncomputable def plainEq (T : ThrModel I) : {p : S.CTy} → LTm S Γ l p → LTm S Γ l p → CEqJ T
  | .reg, u, v => .reg (plain T Γ l) (u.emb T) (v.emb T) .top
  | .lab k, u, v => .lab (plain T Γ l) (u.emb T) (v.emb T) (plain T Γ k)

/-- The additional information attached to a computation type. -/
abbrev Refinement (T : ThrModel I) (Γ : Ctx S) : S.CTy → Type
  | .reg => CAssn T Γ
  | .lab k => LTyR T.parts Γ k

/-- The leaf typing obligation. Regions need not have the same effect. -/
def Typed (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (L : LTyR T.parts Γ l) :
    {p : S.CTy} → LTm S Γ l p → Refinement T Γ p → Prop
  | .reg, r, P => ∃ ε, CDer Sg 𝓔 Ax (.reg .part L (r.emb T) P ε)
  | .lab _, t, M => CDer Sg 𝓔 Ax (.lab .part L (t.emb T) M)

/-- The target equation of an annotated unrefined calculation. -/
noncomputable def equation (L : LTyR T.parts Γ l) :
    {p : S.CTy} → LTm S Γ l p → LTm S Γ l p → Refinement T Γ p → CEqJ T
  | .reg, r, s, P => .reg L (r.emb T) (s.emb T) P
  | .lab _, t, u, M => .lab L (t.emb T) (u.emb T) M

/-- A λ_lab calculation with the refinements needed along its path. Axioms and
value changes have typed endpoints. Composite steps supply the binder refinements
and share a type at transitivity. No refined equation is an input. -/
inductive Annotated (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} →
    LTyR T.parts Γ l → LTm S Γ l p → LTm S Γ l p → Refinement T Γ p → Prop
  | refl {Γ l p L} {u : LTm S Γ l p} {M} :
      Typed Sg 𝓔 Ax L u M → Annotated Sg 𝓔 Ax L u u M
  | symm {Γ l p L} {u v : LTm S Γ l p} {M} :
      Annotated Sg 𝓔 Ax L u v M → Annotated Sg 𝓔 Ax L v u M
  | trans {Γ l p L} {u v w : LTm S Γ l p} {M} :
      Annotated Sg 𝓔 Ax L u v M → Annotated Sg 𝓔 Ax L v w M → Annotated Sg 𝓔 Ax L u w M
  | ax {Γ l p L} {u v : LTm S Γ l p} {M} :
      LAx u v → Typed Sg 𝓔 Ax L u M → Typed Sg 𝓔 Ax L v M → Annotated Sg 𝓔 Ax L u v M
  | value {Γ l A L} (r : Reg S (A :: Γ) l) {v w : Tm S .pure Γ A} {P} :
      VEqv v w → Typed Sg 𝓔 Ax L (r.subst₁ v) P → Typed Sg 𝓔 Ax L (r.subst₁ w) P →
      Annotated Sg 𝓔 Ax L (r.subst₁ v) (r.subst₁ w) P
  | fst {Γ l k m L M N} {t u : Lbl S Γ l (.prod k m)} :
      Annotated Sg 𝓔 Ax L t u (.prod M N) → Annotated Sg 𝓔 Ax L t.fst u.fst M
  | snd {Γ l k m L M N} {t u : Lbl S Γ l (.prod k m)} :
      Annotated Sg 𝓔 Ax L t u (.prod M N) → Annotated Sg 𝓔 Ax L t.snd u.snd N
  | pair {Γ l k m L M N} {s t : Lbl S Γ l k} {u v : Lbl S Γ l m} :
      Annotated Sg 𝓔 Ax L s t M → Annotated Sg 𝓔 Ax L u v N →
      Annotated Sg 𝓔 Ax L (.pair s u) (.pair t v) (.prod M N)
  | lam {Γ l A L P} {r s : Reg S (A :: Γ) l} (φ : Fx) :
      Annotated Sg 𝓔 Ax L.wk r s P → Annotated Sg 𝓔 Ax L (.lam r) (.lam s) (.arr A P φ)
  | fix {Γ l k m L K M} {s t : Lbl S Γ l k} {u v : Lbl S Γ (.prod k m) m} :
      Annotated Sg 𝓔 Ax L s t K → Annotated Sg 𝓔 Ax (.prod K M) u v M →
      Annotated Sg 𝓔 Ax L (.fix s u) (.fix t v) M
  | app {Γ l A L P φ} {s t : Lbl S Γ l (.arr A)} (v : Tm S .pure Γ A) :
      Annotated Sg 𝓔 Ax L s t (.arr A P φ) →
      Annotated Sg 𝓔 Ax L (.app s v) (.app t v) (P.subst v)
  | let_ {Γ l A L P} (v : Tm S .pure Γ A) {r s : Reg S (A :: Γ) l} :
      Annotated Sg 𝓔 Ax L.wk r s (P.wk.and (Assn.eqTop v)) →
      Annotated Sg 𝓔 Ax L (.let_ v r) (.let_ v s) P
  | letpair {Γ l A B L P} (v : Tm S .pure Γ (.prod A B)) {r s : Reg S (B :: A :: Γ) l} :
      Annotated Sg 𝓔 Ax L.wk.wk r s (P.wk.wk.and (Assn.pairTop v)) →
      Annotated Sg 𝓔 Ax L (.letpair v r) (.letpair v s) P
  | case {Γ l A B L P} (v : Tm S .pure Γ (.sum A B))
      {r s : Reg S (A :: Γ) l} {u w : Reg S (B :: Γ) l} :
      Annotated Sg 𝓔 Ax L.wk r s (P.wk.and (Assn.inlTop v)) →
      Annotated Sg 𝓔 Ax L.wk u w (P.wk.and (Assn.inrTop v)) →
      Annotated Sg 𝓔 Ax L (.case v r u) (.case v s w) P
  | op {Γ l L f} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G)
      (F : CAssn T Γ) {r s : Reg S (S.etrg f :: Γ) l} :
      Annotated Sg 𝓔 Ax L.wk r s ((liftA T ((Sg.sp f).postAt v e)).star F.wk) →
      Annotated Sg 𝓔 Ax L (.op f v r) (.op f v s) ((liftA T ((Sg.sp f).preAt v e)).star F)
  | slet {Γ l k p L K M} {s t : Lbl S Γ l k} {u v : LTm S Γ k p} :
      Annotated Sg 𝓔 Ax L s t K → Annotated Sg 𝓔 Ax K u v M →
      Annotated Sg 𝓔 Ax L (.slet s u) (.slet t v) M
  | conseq {Γ l L} {r s : Reg S Γ l} {P Q : CAssn T Γ} :
      Annotated Sg 𝓔 Ax L r s P → Q.Entails P → Annotated Sg 𝓔 Ax L r s Q
  | narrow {Γ l p L K M} {u v : LTm S Γ l p} :
      Annotated Sg 𝓔 Ax L u v M → SubD K L → Annotated Sg 𝓔 Ax K u v M
  | sub {Γ l k L M N} {s t : Lbl S Γ l k} :
      Annotated Sg 𝓔 Ax L s t M → SubD M N → Annotated Sg 𝓔 Ax L s t N

/-- Trivial result refinement. -/
noncomputable def result (T : ThrModel I) (Γ : Ctx S) : (p : S.CTy) → Refinement T Γ p
  | .reg => .top
  | .lab k => plain T Γ k

/-- A rule fragment that reflects to λ_lab. Typing rules are unrestricted.
The excluded equation rules can use model facts, impossible preconditions,
existential hypotheses, termination arguments or additional laws. -/
abbrev Structural : CRule → Prop := ConcurrentSyntax.structural

end SSA.Conservativity
