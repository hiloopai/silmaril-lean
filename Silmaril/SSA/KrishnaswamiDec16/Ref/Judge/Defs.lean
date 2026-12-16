module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Judge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Equal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Judge.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- An effect algebra (note 1.5).  The laws are the directions of (F5) that soundness uses. -/
structure EffAlgD16 (I : ModelD16 𝔸 S W) where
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
  le : ∀ {Γ : Ctx S}, AssnD16 I Γ → E Γ → E Γ → Prop
  pred : ∀ {Γ : Ctx S}, Pred → E Γ → Prop
  pred_seq : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π (seq ε ε') → pred π ε ∧ pred π ε'
  pred_join : ∀ {Γ : Ctx S} (π : Pred) (ε ε' : E Γ), pred π (join ε ε') → pred π ε ∧ pred π ε'
  pred_star : ∀ {Γ : Ctx S} (π : Pred) (ε : E Γ), pred π (star ε) → pred π ε
  pred_wk : ∀ {Γ : Ctx S} {A : S.Ty} (π : Pred) (ε : E Γ), pred π ε → pred π (wk (A := A) ε)
  pred_le : ∀ {Γ : Ctx S} (π : Pred) (P : AssnD16 I Γ) (ε ε' : E Γ), le P ε ε' → pred π ε' →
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
structure SpecsD16 (I : ModelD16 𝔸 S W) where
  sp : (f : S.EOp) → SpecD16 I f
  fresh : S.EOp → Prop
  /-- The region axioms: `ax L r r' P` is the axiom `Γ | k : L ⊢ r = r' : P` (note 4.7). -/
  ax : {Γ : Ctx S} → {l : S.LTy} → LTyRD16 I Γ l → RTmD16 I Γ l .reg → RTmD16 I Γ l .reg → AssnD16 I Γ → Prop

variable {I : ModelD16 𝔸 S W}

namespace EffAlgD16

variable (𝓔 : EffAlgD16 I) {Γ : Ctx S}

/-- The meaning of an effect: its predicates. -/
def fx (ε : 𝓔.E Γ) : Fx := ⟨𝓔.pred .ro ε, 𝓔.pred .det ε, 𝓔.pred .nb ε⟩

theorem fx_seq (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.seq ε ε')) :=
  ⟨𝓔.pred_seq _ _ _, 𝓔.pred_seq _ _ _, 𝓔.pred_seq _ _ _⟩

theorem fx_join (ε ε' : 𝓔.E Γ) : ((𝓔.fx ε).both (𝓔.fx ε')).le (𝓔.fx (𝓔.join ε ε')) :=
  ⟨𝓔.pred_join _ _ _, 𝓔.pred_join _ _ _, 𝓔.pred_join _ _ _⟩

theorem fx_wk {A : S.Ty} (ε : 𝓔.E Γ) : (𝓔.fx (𝓔.wk (A := A) ε)).le (𝓔.fx ε) :=
  ⟨𝓔.pred_wk _ _, 𝓔.pred_wk _ _, 𝓔.pred_wk _ _⟩

theorem fx_le {P : AssnD16 I Γ} {ε ε' : 𝓔.E Γ} (h : 𝓔.le P ε ε') : (𝓔.fx ε).le (𝓔.fx ε') :=
  ⟨𝓔.pred_le _ _ _ _ h, 𝓔.pred_le _ _ _ _ h, 𝓔.pred_le _ _ _ _ h⟩

/-- The effect of a step followed by a continuation in an extended context. -/
theorem fx_step {A : S.Ty} {φ : Fx} (g ε : 𝓔.E Γ) (hro : 𝓔.pred .ro g → φ.ro)
    (hdet : 𝓔.pred .det g → φ.det) (hnb : 𝓔.pred .nb g → φ.nb) :
    (φ.both (𝓔.fx (𝓔.wk (A := A) ε))).le (𝓔.fx (𝓔.seq g ε)) :=
  ⟨fun h => ⟨hro (𝓔.pred_seq _ _ _ h).1, 𝓔.pred_wk _ _ (𝓔.pred_seq _ _ _ h).2⟩,
    fun h => ⟨hdet (𝓔.pred_seq _ _ _ h).1, 𝓔.pred_wk _ _ (𝓔.pred_seq _ _ _ h).2⟩,
    fun h => ⟨hnb (𝓔.pred_seq _ _ _ h).1, 𝓔.pred_wk _ _ (𝓔.pred_seq _ _ _ h).2⟩⟩

end EffAlgD16

/-! ### Subtyping -/

/-- `Γ ⊢ L ≤ M` (note 3.4).  The assertion of a label is contravariant and its effect is
covariant.  The effect of a label type is its meaning, so the premise on the effects is that
every predicate of `φ'` holds of `φ`. -/
inductive SubDD16 : {Γ : Ctx S} → {l : S.LTy} → LTyRD16 I Γ l → LTyRD16 I Γ l → Prop
  | arr {Γ : Ctx S} {A : S.Ty} {P Q : AssnD16 I (A :: Γ)} {φ φ' : Fx} : Q.Entails P → φ.le φ' →
      SubDD16 (.arr A P φ) (.arr A Q φ')
  /-- A label that cannot be entered is above every label of its shape, whatever its effect
  (note 3.4). -/
  | bot {Γ : Ctx S} {A : S.Ty} {P Q : AssnD16 I (A :: Γ)} {φ φ' : Fx} : Q.Entails .bot →
      SubDD16 (.arr A P φ) (.arr A Q φ')
  | prod {Γ : Ctx S} {l m : S.LTy} {L L' : LTyRD16 I Γ l} {M M' : LTyRD16 I Γ m} : SubDD16 L L' →
      SubDD16 M M' → SubDD16 (.prod L M) (.prod L' M')
  | top {Γ : Ctx S} : SubDD16 (Γ := Γ) .top .top

/-! ### The judgements -/

/-- The forms of judgement with a stoup (note §2).  The typing of a region has an effect; that
of a label term has none, the effect of each label is in `M` (note 3.5). -/
inductive JudgD16 (I : ModelD16 𝔸 S W) (𝓔 : EffAlgD16 I) : Type
  /-- `Γ | k : L ⊢ᵐ r : P ! ε` -/
  | reg (m : Mode) {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 I Γ l) (r : RTmD16 I Γ l .reg) (P : AssnD16 I Γ)
      (ε : 𝓔.E Γ)
  /-- `Γ | k : L ⊢ᵐ t : M` -/
  | lab (m : Mode) {Γ : Ctx S} {l k : S.LTy} (L : LTyRD16 I Γ l) (t : RTmD16 I Γ l (.lab k))
      (M : LTyRD16 I Γ k)
  /-- `Γ | k : L ⊢ r = r' : P` -/
  | eqReg {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 I Γ l) (r r' : RTmD16 I Γ l .reg) (P : AssnD16 I Γ)
  /-- `Γ | k : L ⊢ t = t' : M` -/
  | eqLab {Γ : Ctx S} {l k : S.LTy} (L : LTyRD16 I Γ l) (t t' : RTmD16 I Γ l (.lab k))
      (M : LTyRD16 I Γ k)

/-- `Γ | k : L ⊨ r = r' : P` (note 5.6).  The typings are at the effect with no predicate. -/
def EqRegD16 {Γ : Ctx S} {l : S.LTy} (L : LTyRD16 I Γ l) (r r' : RTmD16 I Γ l .reg) (P : AssnD16 I Γ) :
    Prop :=
  ValidRegD16 .part L r P Fx.none ∧ ValidRegD16 .part L r' P Fx.none ∧ AgreeRegD16 r r' P

/-- `Γ | k : L ⊨ t = t' : M` (note 5.6).  The typings are at `M°`, `M` with the effects left out. -/
def EqLabD16 {Γ : Ctx S} {l k : S.LTy} (L : LTyRD16 I Γ l) (t t' : RTmD16 I Γ l (.lab k))
    (M : LTyRD16 I Γ k) : Prop :=
  ValidLabD16 .part L t (M.set Fx.none) ∧ ValidLabD16 .part L t' (M.set Fx.none) ∧ AgreeLabD16 t t' M

/-- The meaning of a judgement (note 5.6, theory 6.6). -/
def JudgD16.Valid {𝓔 : EffAlgD16 I} : JudgD16 I 𝓔 → Prop
  | .reg m L r P ε => ValidRegD16 m L r P (𝓔.fx ε)
  | .lab m L t M => ValidLabD16 m L t M
  | .eqReg L r r' P => EqRegD16 L r r' P
  | .eqLab L t t' M => EqLabD16 L t t' M

end Ref

end SSA
