module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Valid.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

theorem supp_consD16 {A : S.Ty} (γ : I.env Γ) (a : I.ty A) :
    supp (𝔸 := 𝔸) ((γ, a) : I.env (A :: Γ)) = supp γ ∪ supp a :=
  supp_prod γ a

theorem supp_valD16 {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    supp (𝔸 := 𝔸) (I.val v γ) ⊆ supp γ :=
  supp_subset fun π hπ => by rw [← I.val_smul, smul_eq_of_fixes_supp hπ]

theorem supp_cons_valD16 {A : S.Ty} (v : Tm S .pure Γ A) (γ : I.env Γ) :
    supp (𝔸 := 𝔸) ((γ, I.val v γ) : I.env (A :: Γ)) = supp γ := by
  rw [supp_consD16]
  exact Finset.union_eq_left.2 (supp_valD16 v γ)

theorem RTmD16.supports_den {l : S.LTy} (r : RTmD16 I Γ l .reg) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (r.den γ) := fun π hπ => by
  have h : π • r.den γ = r.den (π • γ) := RTmD16.den_smul π r γ
  rw [h, smul_eq_of_fixes_supp hπ]

theorem RTmD16.funSupports_den {l k : S.LTy} (t : RTmD16 I Γ l (.lab k)) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (t.den γ) := fun π hπ e => by
  have h : π • t.den γ e = t.den (π • γ) (π • e) := RTmD16.den_smul π t γ e
  rw [h, smul_eq_of_fixes_supp hπ]

/-- `Γ | k : L ⊨ᵐ r : P ! ε` (note 5.6, theory 6.6). -/
def ValidRegD16 (m : Mode) {l : S.LTy} (L : LTyRD16 I Γ l) (r : RTmD16 I Γ l .reg) (P : AssnD16 I Γ)
    (ε : Fx) : Prop :=
  ∀ γ, I.M.HoldsL m ε (supp γ) (r.den γ) (P.sat γ) (L.post γ) L.fx

/-- `Γ | k : L ⊨ᵐ t : M` (note 5.6, theory 6.6).  The effect of each label is in `M`. -/
def ValidLabD16 (m : Mode) {l k : S.LTy} (L : LTyRD16 I Γ l) (t : RTmD16 I Γ l (.lab k))
    (M : LTyRD16 I Γ k) : Prop :=
  ∀ γ e, I.M.HoldsL m (M.fx e) (supp γ ∪ supp e) (t.den γ e) (M.at γ e) (L.post γ) L.fx

/-- `Γ | k : L ⊨ r : P`: the typing of a region with its effect left out (note 5.6). -/
def TypRegD16 {l : S.LTy} (L : LTyRD16 I Γ l) (r : RTmD16 I Γ l .reg) (P : AssnD16 I Γ) : Prop :=
  ∀ γ, I.M.Triple (r.den γ) (P.sat γ) (L.post γ)

/-- `Γ | k : L ⊨ t : M°`: the typing of a label term with its effects left out (note 5.6). -/
def TypLabD16 {l k : S.LTy} (L : LTyRD16 I Γ l) (t : RTmD16 I Γ l (.lab k)) (M : LTyRD16 I Γ k) : Prop :=
  ∀ γ e, I.M.Triple (t.den γ e) (M.at γ e) (L.post γ)

/-- `Γ | k : L ⊨ r = r' : P`, the agreement clause. -/
def AgreeRegD16 {l : S.LTy} (r r' : RTmD16 I Γ l .reg) (P : AssnD16 I Γ) : Prop :=
  ∀ γ, I.M.Agree (r.den γ) (r'.den γ) (P.sat γ)

/-- `Γ | k : L ⊨ t = t' : M`, the agreement clause. -/
def AgreeLabD16 {l k : S.LTy} (t t' : RTmD16 I Γ l (.lab k)) (M : LTyRD16 I Γ k) : Prop :=
  ∀ γ e, I.M.Agree (t.den γ e) (t'.den γ e) (M.at γ e)

section Rules

variable {m : Mode} {ε ε' : Fx} {l k k' : S.LTy} {L : LTyRD16 I Γ l}

/-! ### The typings without effects, and the exits with the effect `1` -/

theorem ValidRegD16.typ {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε) :
    TypRegD16 L r P := fun γ => (h γ).triple

theorem ValidLabD16.typ {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} (h : ValidLabD16 m L t M) :
    TypLabD16 L t M := fun γ e => (h γ e).triple

/-- A region at the effect with no predicate: its typing.  The effects of `L` are not looked
at. -/
theorem validReg_none_iffD16 {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} :
    ValidRegD16 .part L r P Fx.none ↔ TypRegD16 L r P :=
  ⟨ValidRegD16.typ, fun h γ => Machine.holdsL_none_iff.2 (h γ)⟩

end Rules

end Ref

end SSA
