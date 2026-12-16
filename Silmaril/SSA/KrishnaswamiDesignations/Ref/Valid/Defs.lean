module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Valid.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S}

theorem supp_cons {A : S.Ty} (γ : I.env Γ) (a : I.ty A) :
    supp (𝔸 := 𝔸) ((γ, a) : I.env (A :: Γ)) = supp γ ∪ supp a :=
  supp_prod γ a

theorem supp_val {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    supp (𝔸 := 𝔸) (I.val v γ) ⊆ supp γ :=
  supp_subset fun π hπ => by rw [← I.val_smul, smul_eq_of_fixes_supp hπ]

theorem supp_cons_val {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    supp (𝔸 := 𝔸) ((γ, I.val v γ) : I.env (A :: Γ)) = supp γ := by
  rw [supp_cons]
  exact Finset.union_eq_left.2 (supp_val v γ)

variable {I : Model 𝔸 𝒟 W}

theorem RTm.supports_den {l : S.LTy} (r : RTm I♭ Γ l .reg) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (r.den γ) := fun π hπ => by
  have h : π • r.den γ = r.den (π • γ) := RTm.den_smul π r γ
  rw [h, smul_eq_of_fixes_supp hπ]

theorem RTm.funSupports_den {l k : S.LTy} (t : RTm I♭ Γ l (.lab k)) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (t.den γ) := fun π hπ e => by
  have h : π • t.den γ e = t.den (π • γ) (π • e) := RTm.den_smul π t γ e
  rw [h, smul_eq_of_fixes_supp hπ]

/-- `Γ | k : L ⊨ᵐ r : P ! ε` (note 5.6, theory 6.6). -/
def ValidReg (m : Mode) {l : S.LTy} (L : LTyR I♭ Γ l) (r : RTm I♭ Γ l .reg) (P : Assn I♭ Γ)
    (ε : Fx) : Prop :=
  ∀ γ, I.M.HoldsL m ε (supp γ) (r.den γ) (P.sat γ) (L.post γ) L.fx

/-- `Γ | k : L ⊨ᵐ t : M` (note 5.6, theory 6.6).  The effect of each label is in `M`. -/
def ValidLab (m : Mode) {l k : S.LTy} (L : LTyR I♭ Γ l) (t : RTm I♭ Γ l (.lab k))
    (M : LTyR I♭ Γ k) : Prop :=
  ∀ γ e, I.M.HoldsL m (M.fx e) (supp γ ∪ supp e) (t.den γ e) (M.at γ e) (L.post γ) L.fx

/-- `Γ | k : L ⊨ r : P`: the typing of a region with its effect left out (note 5.6). -/
def TypReg {l : S.LTy} (L : LTyR I♭ Γ l) (r : RTm I♭ Γ l .reg) (P : Assn I♭ Γ) : Prop :=
  ∀ γ, I.M.Triple (r.den γ) (P.sat γ) (L.post γ)

/-- `Γ | k : L ⊨ t : M°`: the typing of a label term with its effects left out (note 5.6). -/
def TypLab {l k : S.LTy} (L : LTyR I♭ Γ l) (t : RTm I♭ Γ l (.lab k)) (M : LTyR I♭ Γ k) : Prop :=
  ∀ γ e, I.M.Triple (t.den γ e) (M.at γ e) (L.post γ)

/-- `Γ | k : L ⊨ r = r' : P`, the agreement clause. -/
def AgreeReg {l : S.LTy} (r r' : RTm I♭ Γ l .reg) (P : Assn I♭ Γ) : Prop :=
  ∀ γ, I.M.Agree (r.den γ) (r'.den γ) (P.sat γ)

/-- `Γ | k : L ⊨ t = t' : M`, the agreement clause. -/
def AgreeLab {l k : S.LTy} (t t' : RTm I♭ Γ l (.lab k)) (M : LTyR I♭ Γ k) : Prop :=
  ∀ γ e, I.M.Agree (t.den γ e) (t'.den γ e) (M.at γ e)

section Rules

variable {m : Mode} {ε ε' : Fx} {l k k' : S.LTy} {L : LTyR I♭ Γ l}

/-! ### The typings without effects, and the exits with the effect `1` -/

theorem ValidReg.typ {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε) :
    TypReg L r P := fun γ => (h γ).triple

theorem ValidLab.typ {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} (h : ValidLab m L t M) :
    TypLab L t M := fun γ e => (h γ e).triple

/-- A region at the effect with no predicate: its typing.  The effects of `L` are not looked
at. -/
theorem validReg_none_iff {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} :
    ValidReg .part L r P Fx.none ↔ TypReg L r P :=
  ⟨ValidReg.typ, fun h γ => Machine.holdsL_none_iff.2 (h γ)⟩

end Rules

end Ref

end SSA.Designated
