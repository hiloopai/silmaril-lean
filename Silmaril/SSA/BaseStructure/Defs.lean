module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
public import Silmaril.SSA.HeapTypicality.Blocks.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaBetaLab.Thms

/-!
# Structural rules for the base judgment

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/- Krishnaswami's rule generator, applied to the base derivation itself. -/
derive_rule_set Ref.Der as Rule, On
deriving instance DecidableEq for Rule

derive_rule_step Ref.Der as Rule, Step

/-- The fragment of (F2) and (F5) needed to move a suffix to the leaves. -/
structure ThenLaws (𝓔 : EffAlg I) : Prop where
  wk_seq {Γ : Ctx S} {A : S.Ty} (a b : 𝓔.E Γ) :
    𝓔.seq (𝓔.wk (A := A) a) (𝓔.wk b) = 𝓔.wk (𝓔.seq a b)
  fx_wk_eq {Γ : Ctx S} {A : S.Ty} (a : 𝓔.E Γ) : 𝓔.fx (𝓔.wk (A := A) a) = 𝓔.fx a
  fx_seq_eq {Γ : Ctx S} (a b : 𝓔.E Γ) : 𝓔.fx (𝓔.seq a b) = (𝓔.fx a).both (𝓔.fx b)
  seq_assoc {Γ : Ctx S} (P : Assn I Γ) (a b d : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq a (𝓔.seq b d)) (𝓔.seq (𝓔.seq a b) d)
  join_seq_le {Γ : Ctx S} (P : Assn I Γ) (a b d : 𝓔.E Γ) :
    𝓔.le P (𝓔.join (𝓔.seq a d) (𝓔.seq b d)) (𝓔.seq (𝓔.join a b) d)
  one_le_seq {Γ : Ctx S} (P : Assn I Γ) (d : 𝓔.E Γ) : 𝓔.le P 𝓔.one (𝓔.seq 𝓔.one d)
  seq_mono_left {Γ : Ctx S} {P : Assn I Γ} {a b : 𝓔.E Γ} (h : 𝓔.le P a b) (d : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq a d) (𝓔.seq b d)
  seq_mono_right {Γ : Ctx S} {P : Assn I Γ} {a b : 𝓔.E Γ} (h : 𝓔.le P a b) (d : 𝓔.E Γ) :
    𝓔.le P (𝓔.seq d a) (𝓔.seq d b)

/-- The base label rule takes arbitrary meanings. Represent them when that rule is enabled. -/
def Represents (𝓔 : EffAlg I) : Prop :=
  ∀ (Γ : Ctx S) (φ : Fx), ∃ d : 𝓔.E Γ, 𝓔.fx d = φ

/-- The rules of `R` other than the two rules `then`, with `sub-effect`; and, where `R` has a rule
`eq-effect`, with the two rules `eff` of equations. -/
def Rule.NoThen (R : Rule → Prop) (c : Rule) : Prop :=
  (R c ∧ c ≠ .thenReg ∧ c ≠ .thenLab) ∨ c = .subEffectReg ∨
    ((R .eqEffectReg ∨ R .eqEffectLab) ∧ (c = .effEq ∨ c = .effEqLab))

/-- What (S13) says of a judgement: it is derivable with the rules `R`, and, for a typing, so is
the judgement with `δ` after its effects.  An equation has no effect of its own, and does not
depend on those of its label types (the rule `eff`). -/
def ThenOK (Sg : Specs I) (R : Rule → Prop) : Judg I 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => On Sg 𝓔 R (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, On Sg 𝓔 R (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => On Sg 𝓔 R (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, On Sg 𝓔 R (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg L r r' P => On Sg 𝓔 R (.eqReg L r r' P)
  | .eqLab L t t' M => On Sg 𝓔 R (.eqLab L t t' M)

/-- (F6) for extending a precondition by a separating frame. -/
def FrameLaw (𝓔 : EffAlg I) : Prop :=
  ∀ {Γ : Ctx S} {P : Assn I Γ} {a b : 𝓔.E Γ} (F : Assn I Γ),
    𝓔.le P a b → 𝓔.le (P.star F) a b

/-- The rules of `R` other than the rules `frame`, of typing and of equality. -/
def Rule.NoFrame (R : Rule → Prop) (c : Rule) : Prop :=
  R c ∧ c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .frameEq ∧ c ≠ .frameEqLab

/-- What (S5) says of a judgement: it is derivable beside every frame, with the rules `R`. -/
def FrameOK (Sg : Specs I) (R : Rule → Prop) : Judg I 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ F : Assn I Γ, On Sg 𝓔 R (.reg μ (L.star F) r (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ F : Assn I Γ, On Sg 𝓔 R (.lab μ (L.star F) t (M.star F))
  | .eqReg (Γ := Γ) L r r' P => ∀ F : Assn I Γ,
      On Sg 𝓔 R (.eqReg (L.star F) r r' (P.star F))
  | .eqLab (Γ := Γ) L t t' M => ∀ F : Assn I Γ,
      On Sg 𝓔 R (.eqLab (L.star F) t t' (M.star F))

/-- An action of value substitutions on effects compatible with the base rules.
`le_subst` reindexes the precondition as well as both effects. -/
structure EffectSubst (𝓔 : EffAlg I) where
  map : {Γ Δ : Ctx S} → Subst Γ Δ → 𝓔.E Γ → 𝓔.E Δ
  map_id {Γ : Ctx S} (a : 𝓔.E Γ) : map (Subst.id Γ) a = a
  map_comp {Γ Δ Θ : Ctx S} (σ : Subst Γ Δ) (τ : Subst Δ Θ) (a : 𝓔.E Γ) :
    map τ (map σ a) = map (σ.comp τ) a
  of_wk {Γ : Ctx S} {A : S.Ty} (a : 𝓔.E Γ) :
    map (Subst.ofRen (Ren.wk (A := A))) a = 𝓔.wk a
  wk {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (a : 𝓔.E Γ) :
    map (σ.lift (A := A)) (𝓔.wk a) = 𝓔.wk (map σ a)
  fx {Γ Δ : Ctx S} (σ : Subst Γ Δ) (a : 𝓔.E Γ) : 𝓔.fx (map σ a) = 𝓔.fx a
  le_subst {Γ Δ : Ctx S} (σ : Subst Γ Δ) {P : Assn I Γ} {a b : 𝓔.E Γ} :
    𝓔.le P a b → 𝓔.le (P.substS σ) (map σ a) (map σ b)
  act {Γ Δ : Ctx S} (σ : Subst Γ Δ) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) :
    map σ (𝓔.act f v) = 𝓔.act f (v.subst σ)
  seq {Γ Δ : Ctx S} (σ : Subst Γ Δ) (a b : 𝓔.E Γ) :
    map σ (𝓔.seq a b) = 𝓔.seq (map σ a) (map σ b)
  join {Γ Δ : Ctx S} (σ : Subst Γ Δ) (a b : 𝓔.E Γ) :
    map σ (𝓔.join a b) = 𝓔.join (map σ a) (map σ b)
  one {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.one = 𝓔.one
  inhale {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.inhale = 𝓔.inhale
  exhale {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.exhale = 𝓔.exhale
  observe {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.observe = 𝓔.observe
  new {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.new = 𝓔.new
  par {Γ Δ : Ctx S} (σ : Subst Γ Δ) : map σ 𝓔.par = 𝓔.par

/-- The exit of the total premise of `replace` promises a name fresh for the
entire environment. Require equal supports when that equation is available. -/
def Admissible (I : Model 𝔸 S W) (R : Rule → Prop) {Γ Δ : Ctx S} (σ : Subst Γ Δ) : Prop :=
  R .replace → ∀ δ : I.env Δ, supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ

/-- Value context of any of the four base judgments. -/
def ctx : Judg I 𝓔 → Ctx S
  | .reg (Γ := Γ) .. | .lab (Γ := Γ) .. | .eqReg (Γ := Γ) .. | .eqLab (Γ := Γ) .. => Γ

/-- `J[σ]`: the substitution in the stoup type, the terms, the type and the effect. -/
noncomputable def subst (g : EffectSubst 𝓔) : (j : Judg I 𝓔) → {Δ : Ctx S} → Subst (ctx j) Δ →
    Judg I 𝓔
  | .reg μ L r P ε, _, σ => .reg μ (L.substS σ) (r.subst σ) (P.substS σ) (g.map σ ε)
  | .lab μ L t M, _, σ => .lab μ (L.substS σ) (t.subst σ) (M.substS σ)
  | .eqReg L r r' P, _, σ => .eqReg (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ)
  | .eqLab L t t' M, _, σ => .eqLab (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ)

/-- What (S3) says of a judgement: every admissible instance of it by a substitution is derivable, with the
rules `R`. -/
def SubstOK (g : EffectSubst 𝓔) (Sg : Specs I) (R : Rule → Prop) : Judg I 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (Δ : Ctx S) (σ : Subst Γ Δ), Admissible I R σ →
      On Sg 𝓔 R (.reg μ (L.substS σ) (r.subst σ) (P.substS σ) (g.map σ ε))
  | .lab (Γ := Γ) μ L t M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ), Admissible I R σ →
      On Sg 𝓔 R (.lab μ (L.substS σ) (t.subst σ) (M.substS σ))
  | .eqReg (Γ := Γ) L r r' P => ∀ (Δ : Ctx S) (σ : Subst Γ Δ), Admissible I R σ →
      On Sg 𝓔 R (.eqReg (L.substS σ) (r.subst σ) (r'.subst σ) (P.substS σ))
  | .eqLab (Γ := Γ) L t t' M => ∀ (Δ : Ctx S) (σ : Subst Γ Δ), Admissible I R σ →
      On Sg 𝓔 R (.eqLab (L.substS σ) (t.subst σ) (t'.subst σ) (M.substS σ))

/-- The heap table is indexed by contexts but its predicates are constant under substitution. -/
noncomputable def heapSubst (N : Type) [DecidableEq N] [Infinite N] :
    EffectSubst (HeapTypicality.effects N) where
  map _ a := a
  map_id _ := rfl
  map_comp _ _ _ := rfl
  of_wk _ := rfl
  wk _ _ := rfl
  fx _ _ := rfl
  le_subst _ := fun h => h
  act _ _ _ := rfl
  seq _ _ _ := rfl
  join _ _ _ := rfl
  one _ := rfl
  inhale _ := rfl
  exhale _ := rfl
  observe _ := rfl
  new _ := rfl
  par _ := rfl

/-- Typing without `roInv` on the stoup being substituted (§1.6).
A new stoup in `fix`, `slet` or a thread of `par` starts an unrestricted
base derivation. Equations in effect changes are also unrestricted.
`suffix` controls the two sequencing rules on the active stoup.
The typing schemas specialize Krishnaswami's `Ref.Der`. -/
inductive Scoped (Sg : Specs I) (𝓔 : EffAlg I) (suffix : Prop) : Judg I 𝓔 → Prop
  | stoup {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} : Scoped Sg 𝓔 suffix (.lab m L .stoup L)
  | fst {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M₁ : LTyR I Γ k}
      {M₂ : LTyR I Γ k'} {t : RTm I Γ l (.lab (.prod k k'))} :
      Scoped Sg 𝓔 suffix (.lab m L t (.prod M₁ M₂)) → Scoped Sg 𝓔 suffix (.lab m L (.fst t) M₁)
  | snd {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M₁ : LTyR I Γ k}
      {M₂ : LTyR I Γ k'} {t : RTm I Γ l (.lab (.prod k k'))} :
      Scoped Sg 𝓔 suffix (.lab m L t (.prod M₁ M₂)) → Scoped Sg 𝓔 suffix (.lab m L (.snd t) M₂)
  | pair {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M₁ : LTyR I Γ k}
      {M₂ : LTyR I Γ k'} {t : RTm I Γ l (.lab k)} {s : RTm I Γ l (.lab k')} :
      Scoped Sg 𝓔 suffix (.lab m L t M₁) → Scoped Sg 𝓔 suffix (.lab m L s M₂) →
      Scoped Sg 𝓔 suffix (.lab m L (.pair t s) (.prod M₁ M₂))
  | top {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} : Scoped Sg 𝓔 suffix (.lab m L .top .top)
  | lam {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E (A :: Γ)} :
      Scoped Sg 𝓔 suffix (.reg m L.wk r P ε) → Scoped Sg 𝓔 suffix (.lab m L (.lam r) (.arr A P (𝓔.fx ε)))
  | fix {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {K : LTyR I Γ k} {M : LTyR I Γ k'}
      {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')} :
      Scoped Sg 𝓔 suffix (.lab .part L s K) → Der Sg 𝓔 (.lab .part (.prod K M) t M) →
      Scoped Sg 𝓔 suffix (.lab .part L (.fix s t) M)
  | sletLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {M : LTyR I Γ k}
      {K : LTyR I Γ k'} {t : RTm I Γ l (.lab k)} {s : RTm I Γ k (.lab k')} :
      Scoped Sg 𝓔 suffix (.lab m L t M) → Der Sg 𝓔 (.lab m M s K) →
      Scoped Sg 𝓔 suffix (.lab m L (.slet t s) K)
  | subLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M M' : LTyR I Γ k}
      {t : RTm I Γ l (.lab k)} :
      Scoped Sg 𝓔 suffix (.lab m L t M) → SubD M M' → Scoped Sg 𝓔 suffix (.lab m L t M')
  | narrowLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {L' : LTyR I Γ l} {k : S.LTy}
      {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)} :
      Scoped Sg 𝓔 suffix (.lab m L t M) → SubD L' L → Scoped Sg 𝓔 suffix (.lab m L' t M)
  | meet {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M M' : LTyR I Γ k}
      {t : RTm I Γ l (.lab k)} :
      Scoped Sg 𝓔 suffix (.lab m L t M) → Scoped Sg 𝓔 suffix (.lab m L t M') →
      Scoped Sg 𝓔 suffix (.lab m L t (M.meet M'))
  | exLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {k : S.LTy}
      {M : LTyR I (A :: Γ) k} {t : RTm I Γ l (.lab k)} :
      Scoped Sg 𝓔 suffix (.lab m L.wk t.wk M) → Scoped Sg 𝓔 suffix (.lab m L t M.ex)
  | frameLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k}
      {t : RTm I Γ l (.lab k)} :
      Scoped Sg 𝓔 suffix (.lab m L t M) → (F : Assn I Γ) →
      Scoped Sg 𝓔 suffix (.lab m (L.star F) t (M.star F))
  | eqEffectLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M₀ M : LTyR I Γ k}
      {t t' : RTm I Γ l (.lab k)} :
      Scoped Sg 𝓔 suffix (.lab m L t M₀) → M₀.set Fx.none = M.set Fx.none → Der Sg 𝓔 (.eqLab L t t' M) →
      Scoped Sg 𝓔 suffix (.lab .part L t' M) → Scoped Sg 𝓔 suffix (.lab m L t M)
  | thenLab {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k}
      {t : RTm I Γ l (.lab k)} :
      suffix → Scoped Sg 𝓔 suffix (.lab m L t M) → (φ : Fx) →
      Scoped Sg 𝓔 suffix (.lab m (L.seq φ) t (M.seq φ))
  | forgetLab {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k}
      {t : RTm I Γ l (.lab k)} :
      Scoped Sg 𝓔 suffix (.lab .tot L t M) → Scoped Sg 𝓔 suffix (.lab .part L t M)
  | fixTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k k' : S.LTy} {O : S.Ty} {K : LTyR I Γ k}
      {M : LTyR I (O :: Γ) k'} {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k k') (.lab k')}
      (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
      WellFounded ρ → Scoped Sg 𝓔 suffix (.lab .tot L s K) →
      Der Sg 𝓔 (.lab .tot (.prod K.wk (M.lower ρ hρ)) t.wk M) →
      Scoped Sg 𝓔 suffix (.lab .tot L (.fix s t) M.ex)
  | app {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {φ : Fx}
      {t : RTm I Γ l (.lab (.arr A))} {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.lab m L t (.arr A P φ)) → (v : Tm S .pure Γ A) → φ.le (𝓔.fx ε) →
      Scoped Sg 𝓔 suffix (.reg m L (.app t v) (P.subst v) ε)
  | let_ {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I Γ}
      {v : Tm S .pure Γ A} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) →
      Scoped Sg 𝓔 suffix (.reg m L (.let_ v r) P ε)
  | letpair {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I Γ}
      {v : Tm S .pure Γ (.prod A B)} {r : RTm I (B :: A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) →
      Scoped Sg 𝓔 suffix (.reg m L (.letpair v r) P ε)
  | op {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l}
      {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : Assn I Γ}
      {r : RTm I (S.etrg f :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L.wk r (((Sg.sp f).postAt v e).star F.wk) (𝓔.wk ε)) →
      Scoped Sg 𝓔 suffix (.reg m L (.op f v r) (((Sg.sp f).preAt v e).star F) (𝓔.seq (𝓔.act f v) ε))
  | opFresh {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l}
      {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ (Sg.sp f).G) {F : Assn I Γ}
      {r : RTm I (S.etrg f :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Sg.fresh f → Scoped Sg 𝓔 suffix (.reg m L.wk r ((((Sg.sp f).postAt v e).star F.wk).and
      Assn.fresh) (𝓔.wk ε)) →
      Scoped Sg 𝓔 suffix (.reg m L (.op f v r) (((Sg.sp f).preAt v e).star F) (𝓔.seq (𝓔.act f v) ε))
  | case {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I Γ}
      {v : Tm S .pure Γ (.sum A B)} {r₁ : RTm I (A :: Γ) l .reg} {r₂ : RTm I (B :: Γ) l .reg}
      {ε ε' : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε)) →
      Scoped Sg 𝓔 suffix (.reg m L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε')) →
      Scoped Sg 𝓔 suffix (.reg m L (.case v r₁ r₂) P (𝓔.join ε ε'))
  | abort {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l}
      {P : Assn I Γ} (v : Tm S .pure Γ .zero) : Scoped Sg 𝓔 suffix (.reg m L (.abort v) P 𝓔.one)
  | sletReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {k : S.LTy} {M : LTyR I Γ k}
      {P : Assn I Γ} {t : RTm I Γ l (.lab k)} {r : RTm I Γ k .reg} {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.lab m L t M) → Der Sg 𝓔 (.reg m M r P ε) →
      Scoped Sg 𝓔 suffix (.reg m L (.slet t r) P ε)
  | conseq {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {r : RTm I Γ l .reg}
      {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L r P ε) → P'.Entails P → Scoped Sg 𝓔 suffix (.reg m L r P' ε)
  | narrowReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {L' : LTyR I Γ l} {P : Assn I Γ}
      {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L r P ε) → SubD L' L → Scoped Sg 𝓔 suffix (.reg m L' r P ε)
  | or {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P P' : Assn I Γ} {r : RTm I Γ l .reg}
      {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L r P ε) → Scoped Sg 𝓔 suffix (.reg m L r P' ε) →
      Scoped Sg 𝓔 suffix (.reg m L r (P.or P') ε)
  | exReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {r : RTm I Γ l .reg} {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L.wk r.wk P (𝓔.wk ε)) → Scoped Sg 𝓔 suffix (.reg m L r P.ex ε)
  | bot {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l}
      {r : RTm I Γ l .reg} : Scoped Sg 𝓔 suffix (.reg m L r .bot 𝓔.one)
  | frameReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg}
      {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L r P ε) → (F : Assn I Γ) →
      Scoped Sg 𝓔 suffix (.reg m (L.star F) r (P.star F) ε)
  | inhale {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
      {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg .part L.wk r (P.star F.wk) (𝓔.wk ε)) →
      Scoped Sg 𝓔 suffix (.reg .part L (.inhale A P r) F (𝓔.seq 𝓔.inhale ε))
  | exhale {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Determinate) →
      Scoped Sg 𝓔 suffix (.reg m L.wk r (F.wk.and (Assn.eqTop e)) (𝓔.wk ε)) →
      Scoped Sg 𝓔 suffix (.reg m L (.exhale A P r) ((P.subst e).star F) (𝓔.seq 𝓔.exhale ε))
  | observe {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Functional) →
      Scoped Sg 𝓔 suffix (.reg m L.wk r (((P.subst e).star F).wk.and (Assn.eqTop e)) (𝓔.wk ε)) →
      Scoped Sg 𝓔 suffix (.reg m L (.observe A P r) ((P.subst e).star F) (𝓔.seq 𝓔.observe ε))
  | new {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ}
      {r : RTm I (.base I.loc :: Γ) l .reg} {ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L.wk r (P.wk.and Assn.fresh) (𝓔.wk ε)) →
      Scoped Sg 𝓔 suffix (.reg m L (.new r) P (𝓔.seq 𝓔.new ε))
  | par {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)}
      {Q₂ : Assn I (B :: Γ)} {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg}
      {r₂ : RTm I Γ (.arr B) .reg} {r : RTm I (B :: A :: Γ) l .reg} {ε₁ ε₂ ε : 𝓔.E Γ} :
      Der Sg 𝓔 (.reg .part (.arr A Q₁ Fx.one) r₁ P₁ ε₁) →
      Der Sg 𝓔 (.reg .part (.arr B Q₂ Fx.one) r₂ P₂ ε₂) →
      r₁.Thr → r₂.Thr →
      Scoped Sg 𝓔 suffix (.reg .part L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)
        (𝓔.wk (𝓔.wk ε))) →
      Scoped Sg 𝓔 suffix (.reg .part L (.par r₁ r₂ r) ((P₁.star P₂).star F)
        (𝓔.seq 𝓔.par (𝓔.seq (𝓔.seq ε₁ ε₂) ε)))
  | subEffectReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ}
      {r : RTm I Γ l .reg} {ε ε' : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L r P ε) → 𝓔.le P ε ε' → Scoped Sg 𝓔 suffix (.reg m L r P ε')
  | eqEffectReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ}
      {r r' : RTm I Γ l .reg} {ε₀ ε : 𝓔.E Γ} :
      Scoped Sg 𝓔 suffix (.reg m L r P ε₀) → Der Sg 𝓔 (.eqReg L r r' P) →
      Scoped Sg 𝓔 suffix (.reg .part L r' P ε) → Scoped Sg 𝓔 suffix (.reg m L r P ε)
  | thenReg {m : Mode} {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg}
      {ε : 𝓔.E Γ} :
      suffix → Scoped Sg 𝓔 suffix (.reg m L r P ε) → (δ : 𝓔.E Γ) →
      Scoped Sg 𝓔 suffix (.reg m (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | forgetReg {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg}
      {ε : 𝓔.E Γ} : Scoped Sg 𝓔 suffix (.reg .tot L r P ε) → Scoped Sg 𝓔 suffix (.reg .part L r P ε)
  | inhaleTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg} {ε : 𝓔.E Γ} :
      P.Avail → Scoped Sg 𝓔 suffix (.reg .tot L.wk r (P.star F.wk) (𝓔.wk ε)) →
      Scoped Sg 𝓔 suffix (.reg .tot L (.inhale A P r) F (𝓔.seq 𝓔.inhale ε))
  | refillTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A B : S.Ty} {P : Assn I (A :: Γ)}
      {Q : Assn I (B :: A :: Γ)} {F : Assn I Γ} {r : RTm I (B :: A :: Γ) l .reg}
      {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (P.fam γ).Determinate) → Assn.Room P Q →
      Scoped Sg 𝓔 suffix (.reg .tot L.wk.wk r ((Q.star F.wk.wk).and (Assn.eqTop e).wk) (𝓔.wk (𝓔.wk ε))) →
      Scoped Sg 𝓔 suffix (.reg .tot L (.exhale A P (.inhale B Q r)) ((P.subst e).star F)
        (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.inhale ε)))
  | newInhaleTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {A : S.Ty}
      {P : Assn I (A :: .base I.loc :: Γ)} {F : Assn I Γ} {r : RTm I (A :: .base I.loc :: Γ) l .reg}
      {ε : 𝓔.E Γ} :
      Assn.AvailNu P →
      Scoped Sg 𝓔 suffix (.reg .tot L.wk.wk r ((P.star F.wk.wk).and (Assn.fresh (Γ := Γ) (A := .base
      I.loc)).wk)
        (𝓔.wk (𝓔.wk ε))) →
      Scoped Sg 𝓔 suffix (.reg .tot L (.new (.inhale A P r)) F (𝓔.seq 𝓔.new (𝓔.seq 𝓔.inhale ε)))

/-- Equations are left unrestricted when testing a derivation for local use of `roInv`. -/
def AtStoup (Sg : Specs I) (suffix : Prop) : Judg I 𝓔 → Prop
  | .reg m L r P ε => Scoped Sg 𝓔 suffix (.reg m L r P ε)
  | .lab m L t M => Scoped Sg 𝓔 suffix (.lab m L t M)
  | .eqReg L r r' P => Der Sg 𝓔 (.eqReg L r r' P)
  | .eqLab L t t' M => Der Sg 𝓔 (.eqLab L t t' M)

/-- Both the original and the suffixed typing, with sequencing eliminated on the active stoup. -/
def ScopedThen (Sg : Specs I) : Judg I 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => Scoped Sg 𝓔 False (.reg μ L r P ε) ∧
      ∀ δ : 𝓔.E Γ, Scoped Sg 𝓔 False (.reg μ (L.seq (𝓔.fx δ)) r P (𝓔.seq ε δ))
  | .lab (Γ := Γ) μ L t M => Scoped Sg 𝓔 False (.lab μ L t M) ∧
      ∀ δ : 𝓔.E Γ, Scoped Sg 𝓔 False (.lab μ (L.seq (𝓔.fx δ)) t (M.seq (𝓔.fx δ)))
  | .eqReg .. | .eqLab .. => False

/-- The equations available in a typing that can be weakened across arbitrary binders. -/
def NoReplace (c : Rule) : Prop := c ≠ .replace

/-- What (S4) says of a typing judgement with the stoup `M`: a label term of the type `M ∗ F`, in a
mode below, can be put for the stoup, and the result has the type beside `F`.  The induction asks
nothing of an equation: at `eq-effect` the equation between the two results is derived from the
equation of the premise, by stoup-β and the congruence of the stoup binding. -/
def StoupOK (Sg : Specs I) : Judg I 𝓔 → Prop
  | .reg (Γ := Γ) (l := l) μ M r P ε => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR I Γ l₀)
      (t : RTm I Γ l₀ (.lab l)) (F : Assn I Γ), Mode.Below μ' μ →
      On Sg 𝓔 NoReplace (.lab μ' L t (M.star F)) → Der Sg 𝓔 (.reg μ' L (r.ssubst t) (P.star F) ε)
  | .lab (Γ := Γ) (l := l) μ M s K => ∀ (μ' : Mode) (l₀ : S.LTy) (L : LTyR I Γ l₀)
      (t : RTm I Γ l₀ (.lab l)) (F : Assn I Γ), Mode.Below μ' μ →
      On Sg 𝓔 NoReplace (.lab μ' L t (M.star F)) → Der Sg 𝓔 (.lab μ' L (s.ssubst t) (K.star F))
  | .eqReg .. => False
  | .eqLab .. => False

/-- The base judgement weakened by one variable. -/
noncomputable def wk (A : S.Ty) : Judg I 𝓔 → Judg I 𝓔
  | .reg μ L r P ε => .reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)
  | .lab μ L t M => .lab μ (L.wk (A := A)) t.wk M.wk
  | .eqReg L r r' P => .eqReg (L.wk (A := A)) r.wk r'.wk P.wk
  | .eqLab L t t' M => .eqLab (L.wk (A := A)) t.wk t'.wk M.wk

/-- Typing judgments have no equality premise except at an effect change. -/
def IsTyping : Judg I 𝓔 → Prop
  | .reg .. | .lab .. => True
  | .eqReg .. | .eqLab .. => False

/-- Order laws for the structural block after a syntax rule. -/
structure OrderLaws (𝓔 : EffAlg I) : Prop where
  le_refl {Γ : Ctx S} (P : Assn I Γ) (ε : 𝓔.E Γ) : 𝓔.le P ε ε
  le_trans {Γ : Ctx S} {P : Assn I Γ} {a b c : 𝓔.E Γ} :
    𝓔.le P a b → 𝓔.le P b c → 𝓔.le P a c
  le_conseq {Γ : Ctx S} {P Q : Assn I Γ} {a b : 𝓔.E Γ} :
    𝓔.le P a b → Q.Entails P → 𝓔.le Q a b
  one_le {Γ : Ctx S} (P : Assn I Γ) (ε : 𝓔.E Γ) : 𝓔.le P 𝓔.one ε

/-- The full rule set of the base generation theorem (§1.7). -/
def Regular (c : Rule) : Prop := c ≠ .roInv ∧ c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab

/-- The structural rules: the rules that are not the rule of a former. -/
def Rule.isStr : Rule → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .frameLab | .exLab | .conseq | .narrowReg | .or
  | .bot | .frameReg | .exReg | .forgetReg | .subEffectReg | .thenReg | .thenLab | .roInv
  | .eqEffectReg | .eqEffectLab => true
  | _ => false

/-- The structural rules of the block of (S6): all but `frame`, `then` and `ro-inv`. -/
def Rule.isGen : Rule → Bool
  | .forgetLab | .subLab | .narrowLab | .meet | .exLab | .conseq | .narrowReg | .or | .bot | .exReg
  | .forgetReg | .subEffectReg => true
  | _ => false

/-- **Generation, for a region.**  `Γ | k : L ⊢ᵐ r : P ! ε` is the conclusion of the block of
structural rules after instances of the rule of the former of `r`, a rule of `R` with its premises
in `X`. -/
inductive GenReg (Sg : Specs I) (R : Rule → Prop) (X : Judg I 𝓔 → Prop) :
    {Γ : Ctx S} → {l : S.LTy} → Mode → LTyR I Γ l → RTm I Γ l .reg → Assn I Γ → 𝓔.E Γ → Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup, `conseq` and
  `sub-effect`. -/
  | rule {Γ : Ctx S} {l : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR I Γ l} {r : RTm I Γ l .reg}
      {P P₀ : Assn I Γ} {ε ε₀ : 𝓔.E Γ} (c : Rule) :
      R c → c.isStr = false → Step Sg 𝓔 X c (.reg μ₀ L₀ r P₀ ε₀) → Mode.Below μ μ₀ → SubD L L₀ →
      P.Entails P₀ → 𝓔.le P ε₀ ε → GenReg Sg R X μ L r P ε
  /-- `∨`, then `conseq`. -/
  | or {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
      {P P₁ P₂ : Assn I Γ} {ε : 𝓔.E Γ} :
      GenReg Sg R X μ L r P₁ ε → GenReg Sg R X μ L r P₂ ε → P.Entails (P₁.or P₂) →
      GenReg Sg R X μ L r P ε
  /-- `∃`, then `conseq`. -/
  | ex {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {A : S.Ty}
      {P : Assn I Γ} {P₀ : Assn I (A :: Γ)} {ε : 𝓔.E Γ} :
      GenReg Sg R X μ L.wk r.wk P₀ (𝓔.wk ε) → P.Entails P₀.ex → GenReg Sg R X μ L r P ε
  /-- `⊥`, then `sub-effect` and `conseq`. -/
  | bot {Γ : Ctx S} {l : S.LTy} {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
      {P : Assn I Γ} {ε : 𝓔.E Γ} : P.Entails .bot → GenReg Sg R X μ L r P ε

/-- **Generation, for a label term.**  `Γ | k : L ⊢ᵐ t : M` is the conclusion of the block of
structural rules after instances of the rule of the former of `t`. -/
inductive GenLab (Sg : Specs I) (R : Rule → Prop) (X : Judg I 𝓔 → Prop) :
    {Γ : Ctx S} → {l k : S.LTy} → Mode → LTyR I Γ l → RTm I Γ l (.lab k) → LTyR I Γ k →
    Prop
  /-- The rule of the former, then forget-↓, the narrowing of the stoup and `sub`. -/
  | rule {Γ : Ctx S} {l k : S.LTy} {μ μ₀ : Mode} {L L₀ : LTyR I Γ l}
      {t : RTm I Γ l (.lab k)} {M M₀ : LTyR I Γ k} (c : Rule) :
      R c → c.isStr = false → Step Sg 𝓔 X c (.lab μ₀ L₀ t M₀) → Mode.Below μ μ₀ → SubD L L₀ →
      SubD M₀ M → GenLab Sg R X μ L t M
  /-- `meet`, then `sub`. -/
  | meet {Γ : Ctx S} {l k : S.LTy} {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)}
      {M M₁ M₂ : LTyR I Γ k} :
      GenLab Sg R X μ L t M₁ → GenLab Sg R X μ L t M₂ → SubD (M₁.meet M₂) M → GenLab Sg R X μ L t M
  /-- `∃`, then `sub`. -/
  | ex {Γ : Ctx S} {l k : S.LTy} {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)}
      {A : S.Ty} {M : LTyR I Γ k} {M₀ : LTyR I (A :: Γ) k} :
      GenLab Sg R X μ L.wk t.wk M₀ → SubD M₀.ex M → GenLab Sg R X μ L t M

/-- Generation, for a judgement.  An equation is the conclusion of a rule of `R` with its
premises in `X`: the rules of equality are not rearranged. -/
def Gen (Sg : Specs I) (R : Rule → Prop) (X : Judg I 𝓔 → Prop) :
    Judg I 𝓔 → Prop
  | .reg μ L r P ε => GenReg Sg R X μ L r P ε
  | .lab μ L t M => GenLab Sg R X μ L t M
  | .eqReg L r r' P => ∃ c, R c ∧ Step Sg 𝓔 X c (.eqReg L r r' P)
  | .eqLab L t t' M => ∃ c, R c ∧ Step Sg 𝓔 X c (.eqLab L t t' M)

/-- Algebraic assumptions used by generation and the β proofs. -/
structure Structural (𝓔 : EffAlg I) where
  values : EffectSubst 𝓔
  order : OrderLaws 𝓔
  frame : FrameLaw 𝓔
  sequencing : ThenLaws 𝓔
  represents : Represents 𝓔
  left {Γ : Ctx S} (P : Assn I Γ) (a b : 𝓔.E Γ) : 𝓔.le P a (𝓔.join a b)
  right {Γ : Ctx S} (P : Assn I Γ) (a b : 𝓔.E Γ) : 𝓔.le P b (𝓔.join a b)

/-- Root contractions preserving the region effect itself. -/
inductive RegBeta {l : S.LTy} : RTm I Γ l .reg → RTm I Γ l .reg → Prop
  | let_ {A : S.Ty} (v : Tm S .pure Γ A) (r : RTm I (A :: Γ) l .reg) :
      RegBeta (.let_ v r) (r.subst₁ v)
  | prod {A B : S.Ty} (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
      (r : RTm I (B :: A :: Γ) l .reg) : RegBeta (.letpair (.pair v w) r) (r.subst₂ v w)
  | inl {A B : S.Ty} (v : Tm S .pure Γ A)
      (r : RTm I (A :: Γ) l .reg) (s : RTm I (B :: Γ) l .reg) :
      RegBeta (.case (.inl v) r s) (r.subst₁ v)
  | inr {A B : S.Ty} (v : Tm S .pure Γ B)
      (r : RTm I (A :: Γ) l .reg) (s : RTm I (B :: Γ) l .reg) :
      RegBeta (.case (.inr v) r s) (s.subst₁ v)
  | slet {k : S.LTy} (t : RTm I Γ l (.lab k)) (r : RTm I Γ k .reg) :
      RegBeta (.slet t r) (r.ssubst t)

/-- Label root contractions. Loop unfolding is included in both modes. -/
inductive LabBeta {l k : S.LTy} : RTm I Γ l (.lab k) → RTm I Γ l (.lab k) → Prop
  | fst {k' : S.LTy} (t : RTm I Γ l (.lab k)) (s : RTm I Γ l (.lab k')) :
      LabBeta (.fst (.pair t s)) t
  | snd {k' : S.LTy} (t : RTm I Γ l (.lab k')) (s : RTm I Γ l (.lab k)) :
      LabBeta (.snd (.pair t s)) s
  | slet {k' : S.LTy} (t : RTm I Γ l (.lab k')) (s : RTm I Γ k' (.lab k)) :
      LabBeta (.slet t s) (s.ssubst t)
  | fix {k' : S.LTy} (s : RTm I Γ l (.lab k')) (t : RTm I Γ (.prod k' k) (.lab k)) :
      LabBeta (.fix s t) (t.ssubst (.pair s (.fix s t)))

/-- Bounds for eliminating existential variables and combining alternatives at ⇒-β. -/
structure ArrowBounds (𝓔 : EffAlg I) : Prop where
  join {Γ : Ctx S} (a b : 𝓔.E Γ) : 𝓔.fx (𝓔.join a b) = (𝓔.fx a).both (𝓔.fx b)
  bound {Γ : Ctx S} {A : S.Ty} (P : Assn I (A :: Γ)) (ε : 𝓔.E (A :: Γ)) :
    ∃ ε' : 𝓔.E Γ, 𝓔.le P ε (𝓔.wk ε') ∧ (𝓔.fx ε').le (𝓔.fx ε)

/-- An existentially closed action contract together with its typed continuation.
The parameters of a leaf include the specification's ghost and a separating frame. -/
inductive OpInstance (Sg : Specs I) (𝓔 : EffAlg I) (μ : Mode) (f : S.EOp) :
    {Γ : Ctx S} → {l : S.LTy} → LTyR I Γ l → Tm S .pure Γ (S.esrc f) →
    RTm I (S.etrg f :: Γ) l .reg → Assn I Γ → Prop
  | plain {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {v : Tm S .pure Γ (S.esrc f)}
      {r : RTm I (S.etrg f :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ (Sg.sp f).G)
      (F : Assn I Γ) :
      On Sg 𝓔 Regular (.reg μ L.wk r (((Sg.sp f).postAt v e).star F.wk) (𝓔.wk ε)) →
      OpInstance Sg 𝓔 μ f L v r (((Sg.sp f).preAt v e).star F)
  | fresh {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {v : Tm S .pure Γ (S.esrc f)}
      {r : RTm I (S.etrg f :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ (Sg.sp f).G)
      (F : Assn I Γ) :
      Sg.fresh f →
      On Sg 𝓔 Regular (.reg μ L.wk r ((((Sg.sp f).postAt v e).star F.wk).and Assn.fresh) (𝓔.wk ε)) →
      OpInstance Sg 𝓔 μ f L v r (((Sg.sp f).preAt v e).star F)
  | ex {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {v : Tm S .pure Γ (S.esrc f)}
      {r : RTm I (S.etrg f :: Γ) l .reg} {A : S.Ty} {Q : Assn I (A :: Γ)} :
      OpInstance Sg 𝓔 μ f L.wk v.wk (r.ren Ren.wk.lift) Q →
      OpInstance Sg 𝓔 μ f L v r Q.ex

end SSA.BaseStructure
