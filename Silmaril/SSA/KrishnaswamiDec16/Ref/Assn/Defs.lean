module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Assn.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- An assertion over `Γ`, given by its meaning. -/
structure AssnD16 (I : ModelD16 𝔸 S W) (Γ : Ctx S) where
  /-- `⟦P⟧_γ` -/
  sat : I.env Γ → Set W
  /-- a permutation takes `⟦P⟧_γ` into `⟦P⟧_(π · γ)` -/
  smul_mem : ∀ (π : FinPerm 𝔸) (γ : I.env Γ) (w : W), w ∈ sat γ → π • w ∈ sat (π • γ)

namespace AssnD16

variable {I : ModelD16 𝔸 S W} {Γ : Ctx S}

theorem mem_smul_iff (P : AssnD16 I Γ) (π : FinPerm 𝔸) (γ : I.env Γ) (w : W) :
    π • w ∈ P.sat (π • γ) ↔ w ∈ P.sat γ := by
  refine ⟨fun h => ?_, P.smul_mem π γ w⟩
  have := P.smul_mem π⁻¹ _ _ h
  rwa [inv_smul_smul, inv_smul_smul] at this

/-- The meaning is equivariant. -/
theorem sat_smul (P : AssnD16 I Γ) (π : FinPerm 𝔸) (γ : I.env Γ) : P.sat (π • γ) = π • P.sat γ := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← P.mem_smul_iff π γ, smul_inv_smul]

/-- `Γ ; P ⊨ Q` -/
def Entails (P Q : AssnD16 I Γ) : Prop := ∀ γ, P.sat γ ⊆ Q.sat γ

def top : AssnD16 I Γ := ⟨fun _ => Set.univ, fun _ _ _ _ => trivial⟩

def bot : AssnD16 I Γ := ⟨fun _ => ∅, fun _ _ _ h => h.elim⟩

def and (P Q : AssnD16 I Γ) : AssnD16 I Γ :=
  ⟨fun γ => P.sat γ ∩ Q.sat γ, fun π γ w h => ⟨P.smul_mem π γ w h.1, Q.smul_mem π γ w h.2⟩⟩

def or (P Q : AssnD16 I Γ) : AssnD16 I Γ :=
  ⟨fun γ => P.sat γ ∪ Q.sat γ, fun π γ w h => h.imp (P.smul_mem π γ w) (Q.smul_mem π γ w)⟩

/-- `∃y : A. P` -/
def ex {A : S.Ty} (P : AssnD16 I (A :: Γ)) : AssnD16 I Γ :=
  ⟨fun γ => {w | ∃ a : I.ty A, w ∈ P.sat (γ, a)},
    fun π γ w ⟨a, h⟩ => ⟨π • a, P.smul_mem π (γ, a) w h⟩⟩

def emp : AssnD16 I Γ :=
  ⟨fun _ => {SepAlg.emp}, fun π _ w h => by
    rw [Set.mem_singleton_iff] at h ⊢
    rw [h, NomSepAlg.smul_emp (𝔸 := 𝔸)]⟩

/-- `P ∗ Q` -/
def star (P Q : AssnD16 I Γ) : AssnD16 I Γ :=
  ⟨fun γ => SepAlg.star (P.sat γ) (Q.sat γ), fun π γ _ ⟨h, f, hh, hf, hj⟩ =>
    ⟨π • h, π • f, P.smul_mem π γ h hh, Q.smul_mem π γ f hf, NomSepAlg.join_smul π hj⟩⟩

/-- A pure assertion: an equivariant property of the environment. -/
def pure (φ : I.env Γ → Prop) (hφ : ∀ (π : FinPerm 𝔸) γ, φ γ → φ (π • γ)) : AssnD16 I Γ :=
  ⟨fun γ => {_w | φ γ}, fun π γ _ h => hφ π γ h⟩

/-- `⌈P⌉`: the pure assertion that `P` has a state at this environment. -/
def ceil (P : AssnD16 I Γ) : AssnD16 I Γ :=
  pure (fun γ => (P.sat γ).Nonempty) fun π γ ⟨w, h⟩ => ⟨π • w, P.smul_mem π γ w h⟩

/-- The assertion does not depend on the state. -/
def IsPure (Φ : AssnD16 I Γ) : Prop := ∀ γ w w', w ∈ Φ.sat γ → w' ∈ Φ.sat γ

/-- `v = w` -/
def eq {A : S.Ty} (v w : Tm S .pure Γ A) : AssnD16 I Γ :=
  pure (fun γ => I.val v γ = I.val w γ) fun π γ h => by
    rw [I.val_smul, I.val_smul, h]

/-- `x # Γ`, for the newest variable `x`: no name of `x` is a name of the rest of the
environment. -/
def fresh {A : S.Ty} : AssnD16 I (A :: Γ) :=
  pure (fun γ => Disjoint (supp (𝔸 := 𝔸) γ.2) (supp γ.1)) fun π γ h => by
    show Disjoint (supp (π • γ.2)) (supp (π • γ.1))
    rw [supp_smul, supp_smul]
    exact (Finset.disjoint_map _).2 h

/-- Reindexing along an equivariant map of environments. -/
def map {Δ : Ctx S} (f : I.env Δ → I.env Γ) (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ)
    (P : AssnD16 I Γ) : AssnD16 I Δ :=
  ⟨fun δ => P.sat (f δ), fun π δ w h => by
    rw [hf]
    exact P.smul_mem π (f δ) w h⟩

/-- Weakening by one variable. -/
def wk {A : S.Ty} (P : AssnD16 I Γ) : AssnD16 I (A :: Γ) :=
  P.map (fun γ => γ.1) fun _ _ => rfl

/-- `x = v`, for the newest variable `x` and a value `v` over the rest. -/
def eqTop {A : S.Ty} (v : Tm S .pure Γ A) : AssnD16 I (A :: Γ) :=
  pure (fun γ => γ.2 = I.val v γ.1) fun π γ h => by
    show π • γ.2 = I.val v (π • γ.1)
    rw [I.val_smul, h]

/-- `v = (x, y)`, for the two newest variables. -/
def pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) : AssnD16 I (B :: A :: Γ) :=
  pure (fun γ => I.val v γ.1.1 = (γ.1.2, γ.2)) fun π γ h => by
    show I.val v (π • γ.1.1) = (π • γ.1.2, π • γ.2)
    rw [I.val_smul, h]
    rfl

/-- `v = ιl x`, for the newest variable. -/
def inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) : AssnD16 I (A :: Γ) :=
  pure (fun γ => I.val v γ.1 = Sum.inl γ.2) fun π γ h => by
    show I.val v (π • γ.1) = Sum.inl (π • γ.2)
    rw [I.val_smul, h]
    rfl

/-- `v = ιr y`, for the newest variable. -/
def inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) : AssnD16 I (B :: Γ) :=
  pure (fun γ => I.val v γ.1 = Sum.inr γ.2) fun π γ h => by
    show I.val v (π • γ.1) = Sum.inr (π • γ.2)
    rw [I.val_smul, h]
    rfl

/-- `P[v/x]` -/
def subst {A : S.Ty} (P : AssnD16 I (A :: Γ)) (v : Tm S .pure Γ A) : AssnD16 I Γ :=
  ⟨fun γ => P.sat (γ, I.val v γ), fun π γ w h => by
    have := P.smul_mem π (γ, I.val v γ) w h
    rw [I.val_smul]
    exact this⟩

/-- The family `a ↦ ⟦P⟧_(γ, a)`. -/
def fam {A : S.Ty} (P : AssnD16 I (A :: Γ)) (γ : I.env Γ) : Fam 𝔸 (I.ty A) W where
  sat a := P.sat (γ, a)
  fs := ⟨supp γ, fun π hπ a => by
    have := P.sat_smul π (γ, a)
    rw [← this]
    show P.sat (π • γ, π • a) = _
    rw [smul_eq_of_fixes_supp hπ]⟩

end AssnD16

/-- A label type over `Γ` with erasure `l`. -/
inductive LTyRD16 (I : ModelD16 𝔸 S W) (Γ : Ctx S) : S.LTy → Type
  /-- `(x : A) ⇒ P ! φ`.  The effect is given by its meaning. -/
  | arr (A : S.Ty) (P : AssnD16 I (A :: Γ)) (φ : Fx) : LTyRD16 I Γ (.arr A)
  /-- `L & M` -/
  | prod {l m : S.LTy} : LTyRD16 I Γ l → LTyRD16 I Γ m → LTyRD16 I Γ (.prod l m)
  | top : LTyRD16 I Γ .top

/-- `Lab(L)`: the exits of a label type.  It depends only on the erasure. -/
abbrev ModelD16.lab (I : ModelD16 𝔸 S W) (l : S.LTy) : Type := I.ty l.erase

namespace LTyRD16

variable {I : ModelD16 𝔸 S W} {Γ : Ctx S}

/-- `L @ ε` -/
def «at» : {l : S.LTy} → LTyRD16 I Γ l → I.env Γ → I.lab l → Set W
  | _, .arr _ P _, γ, a => P.sat (γ, a)
  | _, .prod L _, γ, .inl e => L.at γ e
  | _, .prod _ M, γ, .inr e => M.at γ e
  | _, .top, _, e => e.elim

/-- `eff(L, ε)`: the effect of `L` at an exit. -/
def fx : {l : S.LTy} → LTyRD16 I Γ l → I.lab l → Fx
  | _, .arr _ _ φ, _ => φ
  | _, .prod L _, .inl e => L.fx e
  | _, .prod _ M, .inr e => M.fx e
  | _, .top, e => e.elim

/-- `⟦L⟧_γ` -/
def post {l : S.LTy} (L : LTyRD16 I Γ l) (γ : I.env Γ) : Set (I.lab l × W) :=
  {q | q.2 ∈ L.at γ q.1}

/-- Reindexing along an equivariant map of environments. -/
def map {Δ : Ctx S} (f : I.env Δ → I.env Γ) (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ) :
    {l : S.LTy} → LTyRD16 I Γ l → LTyRD16 I Δ l
  | _, .arr A P φ => .arr A (P.map (fun δ => (f δ.1, δ.2)) fun π δ => by
      show (f (π • δ.1), π • δ.2) = (π • f δ.1, π • δ.2)
      rw [hf]) φ
  | _, .prod L M => .prod (L.map f hf) (M.map f hf)
  | _, .top => .top

/-- Weakening by one variable. -/
def wk {A : S.Ty} {l : S.LTy} (L : LTyRD16 I Γ l) : LTyRD16 I (A :: Γ) l :=
  L.map (fun γ : I.env (A :: Γ) => γ.1) fun _ _ => rfl

/-- `∃y : A. L` -/
def ex {A : S.Ty} : {l : S.LTy} → LTyRD16 I (A :: Γ) l → LTyRD16 I Γ l
  | _, .arr B P φ => .arr B (AssnD16.ex (P.map (fun γ => ((γ.1.1, γ.2), γ.1.2)) fun _ _ => rfl)) φ
  | _, .prod L M => .prod L.ex M.ex
  | _, .top => .top

/-- `L ∗ F` -/
def star : {l : S.LTy} → LTyRD16 I Γ l → AssnD16 I Γ → LTyRD16 I Γ l
  | _, .arr A P φ, F => .arr A (P.star F.wk) φ
  | _, .prod L M, F => .prod (L.star F) (M.star F)
  | _, .top, _ => .top

/-- `L ∧ F` -/
def and : {l : S.LTy} → LTyRD16 I Γ l → AssnD16 I Γ → LTyRD16 I Γ l
  | _, .arr A P φ, F => .arr A (P.and F.wk) φ
  | _, .prod L M, F => .prod (L.and F) (M.and F)
  | _, .top, _ => .top

/-- `L ⊓ M`: a label of it does what either does. -/
def meet : {l : S.LTy} → LTyRD16 I Γ l → LTyRD16 I Γ l → LTyRD16 I Γ l
  | _, .arr A P φ, .arr _ P' φ' => .arr A (P.or P') (φ.both φ')
  | _, .prod L M, .prod L' M' => .prod (L.meet L') (M.meet M')
  | _, .top, .top => .top

/-- `L · δ`: `δ` after the effect of each label. -/
def seq : {l : S.LTy} → LTyRD16 I Γ l → Fx → LTyRD16 I Γ l
  | _, .arr A P φ, δ => .arr A P (φ.both δ)
  | _, .prod L M, δ => .prod (L.seq δ) (M.seq δ)
  | _, .top, _ => .top

/-- `L^δ`: the effect of each label replaced by `δ`. -/
def set : {l : S.LTy} → LTyRD16 I Γ l → Fx → LTyRD16 I Γ l
  | _, .arr A P _, δ => .arr A P δ
  | _, .prod L M, δ => .prod (L.set δ) (M.set δ)
  | _, .top, _ => .top

/-- `Γ ⊨ L ≤ M`: for every exit, `M @ ε ⊆ L @ ε`, and every predicate of the effect of `M` at the
exit holds of that of `L`, where the assertion of `M` at the exit has a state: an exit that
cannot be entered is above every exit, whatever its effect (note 3.4). -/
def Sub {l : S.LTy} (L M : LTyRD16 I Γ l) : Prop :=
  (∀ γ e, M.at γ e ⊆ L.at γ e) ∧ ∀ γ e, (M.at γ e).Nonempty → (L.fx e).le (M.fx e)

end LTyRD16

end Ref

end SSA
