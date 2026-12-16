module

public import Silmaril.SSA.Krishnaswami.Ref.Equal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Judge.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The judgements, and soundness (note §2–§4; theory 6.2)

* `EffAlg I`: an effect algebra over the model (note 1.5), with the part of (F5) that soundness
  uses.
* `Specs I`: a specification for each action, which actions are fresh, and the region axioms.
* `SubD`: subtyping of label types (note 3.4); `SubD.sound` is theory 6.2 (b).
* `Judg`: the forms of judgement; `Judg.Valid`: their meaning (note 5.6, theory 6.6).
* `eqReg_congr`, `eqLab_congr`: an equation does not depend on the effects of its label types.
* `Der`: the rules.  Typing and equality are one inductive family, because `eq-effect` has an
  equation as a premise.
* `Der.sound`: theory 6.2 (a) and (d), for the rules that `Der` has.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- An effect algebra (note 1.5).  The laws are the directions of (F5) that soundness uses. -/
structure EffAlg (I : Model 𝔸 S W) where
  /-- the effects over a context -/
  E : Ctx S → Type
  one : ∀ {Γ : Ctx S}, E Γ
  seq : ∀ {Γ : Ctx S}, E Γ → E Γ → E Γ
  join : ∀ {Γ : Ctx S}, E Γ → E Γ → E Γ
  star : ∀ {Γ : Ctx S}, E Γ → E Γ
  act : ∀ {Γ : Ctx S} (f : S.EOp), Tm S .pure Γ (S.esrc f) → E Γ
  inhale : ∀ {Γ : Ctx S}, E Γ
  exhale : ∀ {Γ : Ctx S}, E Γ
  observe : ∀ {Γ : Ctx S}, E Γ
  new : ∀ {Γ : Ctx S}, E Γ
  /-- the choices of the scheduler in a `par` (lab-assertions-par.md 10.11) -/
  par : ∀ {Γ : Ctx S}, E Γ
  /-- weakening -/
  wk : ∀ {Γ : Ctx S} {A : S.Ty}, E Γ → E (A :: Γ)
  /-- `Γ ; P ⊢ ε ≤ ε'` -/
  le : ∀ {Γ : Ctx S}, Assn I Γ → E Γ → E Γ → Prop
  pred : ∀ {Γ : Ctx S}, Pred → E Γ → Prop
  pred_seq : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π (seq ε ε') → pred π ε ∧ pred π ε'
  pred_join : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π (join ε ε') → pred π ε ∧ pred π ε'
  pred_star : ∀ {Γ : Ctx S} (π : Pred) (ε : E Γ), pred π (star ε) → pred π ε
  pred_wk : ∀ {Γ : Ctx S} {A : S.Ty} (π : Pred) (ε : E Γ), pred π ε → pred π (wk (A := A) ε)
  pred_le : ∀ {Γ : Ctx S} (π : Pred) (P : Assn I Γ) (ε ε' : E Γ), le P ε ε' → pred π ε' →
    pred π ε
  ro_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), pred .ro (act f v) →
    I.ReadOnly f
  det_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), pred .det (act f v) →
    I.Deterministic f
  not_inhale : ∀ {Γ : Ctx S} (π : Pred), ¬ pred π (inhale (Γ := Γ))
  not_ro_exhale : ∀ {Γ : Ctx S}, ¬ pred .ro (exhale (Γ := Γ))
  not_ro_new : ∀ {Γ : Ctx S}, ¬ pred .ro (new (Γ := Γ))
  not_par : ∀ {Γ : Ctx S} (π : Pred), ¬ pred π (par (Γ := Γ))

/-- A specification for each action, and which actions return only new names. -/
structure Specs (I : Model 𝔸 S W) where
  sp : (f : S.EOp) → Spec I f
  fresh : S.EOp → Prop
  /-- The region axioms: `ax L r r' P` is the axiom `Γ | k : L ⊢ r = r' : P` (note 4.7). -/
  ax : {Γ : Ctx S} → {l : S.LTy} → LTyR I Γ l → RTm I Γ l .reg → RTm I Γ l .reg → Assn I Γ → Prop

variable {I : Model 𝔸 S W}

namespace EffAlg

variable (𝓔 : EffAlg I) {Γ : Ctx S}

/-- The meaning of an effect: its predicates. -/
def fx (ε : 𝓔.E Γ) : Fx := ⟨𝓔.pred .ro ε, 𝓔.pred .det ε, 𝓔.pred .nb ε⟩

theorem fx_seq (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.seq ε ε')) :=
  ⟨𝓔.pred_seq _ _ _, 𝓔.pred_seq _ _ _, 𝓔.pred_seq _ _ _⟩

theorem fx_join (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.join ε ε')) :=
  ⟨𝓔.pred_join _ _ _, 𝓔.pred_join _ _ _, 𝓔.pred_join _ _ _⟩

theorem fx_wk {A : S.Ty} (ε : 𝓔.E Γ) : (𝓔.fx (𝓔.wk (A := A) ε)).le (𝓔.fx ε) :=
  ⟨𝓔.pred_wk _ _, 𝓔.pred_wk _ _, 𝓔.pred_wk _ _⟩

theorem fx_le {P : Assn I Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') : (𝓔.fx ε).le (𝓔.fx ε') :=
  ⟨𝓔.pred_le _ _ _ _ h, 𝓔.pred_le _ _ _ _ h, 𝓔.pred_le _ _ _ _ h⟩

/-- The effect of a step followed by a continuation in an extended context. -/
theorem fx_step {A : S.Ty} {φ : Fx} (g ε : 𝓔.E Γ) (hro : 𝓔.pred .ro g → φ.ro)
    (hdet : 𝓔.pred .det g → φ.det) (hnb : 𝓔.pred .nb g → φ.nb) :
    (φ.both (𝓔.fx (𝓔.wk (A := A) ε))).le (𝓔.fx (𝓔.seq g ε)) :=
  ⟨fun h => ⟨hro (𝓔.pred_seq _ _ _ h).1, 𝓔.pred_wk _ _ (𝓔.pred_seq _ _ _ h).2⟩,
    fun h => ⟨hdet (𝓔.pred_seq _ _ _ h).1, 𝓔.pred_wk _ _ (𝓔.pred_seq _ _ _ h).2⟩,
    fun h => ⟨hnb (𝓔.pred_seq _ _ _ h).1, 𝓔.pred_wk _ _ (𝓔.pred_seq _ _ _ h).2⟩⟩

end EffAlg

/-! ### Subtyping -/

/-- `Γ ⊢ L ≤ M` (note 3.4).  The assertion of a label is contravariant and its effect is
covariant.  The effect of a label type is its meaning, so the premise on the effects is that
every predicate of `φ'` holds of `φ`. -/
inductive SubD : {Γ : Ctx S} → {l : S.LTy} → LTyR I Γ l → LTyR I Γ l → Prop
  | arr {Γ : Ctx S} {A : S.Ty} {P Q : Assn I (A :: Γ)} {φ φ' : Fx} : Q.Entails P → φ.le φ' →
      SubD (.arr A P φ) (.arr A Q φ')
  | prod {Γ : Ctx S} {l m : S.LTy} {L L' : LTyR I Γ l} {M M' : LTyR I Γ m} : SubD L L' →
      SubD M M' → SubD (.prod L M) (.prod L' M')
  | top {Γ : Ctx S} : SubD (Γ := Γ) .top .top

/-! ### The judgements -/

/-- The forms of judgement with a stoup (note §2).  The typing of a region has an effect; that
of a label term has none, the effect of each label is in `M` (note 3.5). -/
inductive Judg (I : Model 𝔸 S W) (𝓔 : EffAlg I) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (m : Mode) {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r : RTm I Γ l .reg) (P : Assn I Γ)
      (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (m : Mode) {Γ : Ctx S} {l k : S.LTy} (L : LTyR I Γ l) (t : RTm I Γ l (.lab k))
      (M : LTyR I Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab {Γ : Ctx S} {l k : S.LTy} (L : LTyR I Γ l) (t t' : RTm I Γ l (.lab k))
      (M : LTyR I Γ k)

/-- `Γ | k : L ⊨ r = r' : P` (note 5.6).  The typings are at the effect with no predicate. -/
def EqReg {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ) :
    Prop :=
  ValidReg .part L r P Fx.none ∧ ValidReg .part L r' P Fx.none ∧ AgreeReg r r' P

/-- `Γ | k : L ⊨ t = t' : M` (note 5.6).  The typings are at `M°`, `M` with the effects left out. -/
def EqLab {Γ : Ctx S} {l k : S.LTy} (L : LTyR I Γ l) (t t' : RTm I Γ l (.lab k))
    (M : LTyR I Γ k) : Prop :=
  ValidLab .part L t (M.set Fx.none) ∧ ValidLab .part L t' (M.set Fx.none) ∧ AgreeLab t t' M

/-- The meaning of a judgement (note 5.6, theory 6.6). -/
def Judg.Valid {𝓔 : EffAlg I} : Judg I 𝓔 → Prop
  | .reg m L r P ε => ValidReg m L r P (𝓔.fx ε)
  | .lab m L t M => ValidLab m L t M
  | .eqReg L r r' P => EqReg L r r' P
  | .eqLab L t t' M => EqLab L t t' M

end Ref

end SSA
