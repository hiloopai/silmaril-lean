module

public import Silmaril.SSA.Krishnaswami.Ref.Model.Thms
public import Silmaril.SSA.Krishnaswami.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Assn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Assertions and label types, by their meanings (lab-assertions.md 1.2, 1.4, 5.5)

An assertion over `Γ` is an equivariant function from the environments of `Γ` to sets of states.
There is no syntax of assertions: the connectives are operations on these functions.

* `Assn I Γ`, with `⊤`, `⊥`, `∧`, `∨`, `∃`, `emp`, `∗`, `v = w`, `x # Γ`, weakening and substitution.
* `Assn.Entails`: `Γ ; P ⊨ Q`.
* `Assn.fam`: for `P` over `Γ, y : A` and `γ`, the family `a ↦ ⟦P⟧_(γ, a)`, the argument of a ghost
  operation.  Its support is within that of `γ`.
* `LTyR I Γ l`: a label type over `Γ` whose erasure is `l`.  `LTyR.at`: `L @ ε`.  `LTyR.post`: `⟦L⟧_γ`.
  The exits `Lab(L)` are `I.ty l.erase`.
* The effect of a label is in its type, as its meaning, an `Fx`.  `LTyR.fx`: `eff(L, ε)`, the effect
  at an exit.  It does not depend on the environment or on the argument of the label.
* The operations of note 1.4: `LTyR.star`, `and`, `meet`, `ex`, `seq` (`L · δ`), `set` (`L^δ`).
* `LTyR.Sub`: `Γ ⊨ L ≤ M`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

/-- An assertion over `Γ`, given by its meaning. -/
structure Assn (I : Model 𝔸 S W) (Γ : Ctx S) where
  /-- `⟦P⟧_γ` -/
  sat : I.env Γ → Set W
  /-- a permutation takes `⟦P⟧_γ` into `⟦P⟧_(π · γ)` -/
  smul_mem : ∀ (π : FinPerm 𝔸) (γ : I.env Γ) (w : W), w ∈ sat γ → π • w ∈ sat (π • γ)

namespace Assn

variable {I : Model 𝔸 S W} {Γ : Ctx S}

theorem mem_smul_iff (P : Assn I Γ) (π : FinPerm 𝔸) (γ : I.env Γ) (w : W) :
    π • w ∈ P.sat (π • γ) ↔ w ∈ P.sat γ := by
  refine ⟨fun h => ?_, P.smul_mem π γ w⟩
  have := P.smul_mem π⁻¹ _ _ h
  rwa [inv_smul_smul, inv_smul_smul] at this

/-- The meaning is equivariant. -/
theorem sat_smul (P : Assn I Γ) (π : FinPerm 𝔸) (γ : I.env Γ) : P.sat (π • γ) = π • P.sat γ := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← P.mem_smul_iff π γ, smul_inv_smul]

/-- `Γ ; P ⊨ Q` -/
def Entails (P Q : Assn I Γ) : Prop := ∀ γ, P.sat γ ⊆ Q.sat γ

def top : Assn I Γ := ⟨fun _ => Set.univ, fun _ _ _ _ => trivial⟩

def bot : Assn I Γ := ⟨fun _ => ∅, fun _ _ _ h => h.elim⟩

def and (P Q : Assn I Γ) : Assn I Γ :=
  ⟨fun γ => P.sat γ ∩ Q.sat γ, fun π γ w h => ⟨P.smul_mem π γ w h.1, Q.smul_mem π γ w h.2⟩⟩

def or (P Q : Assn I Γ) : Assn I Γ :=
  ⟨fun γ => P.sat γ ∪ Q.sat γ, fun π γ w h => h.imp (P.smul_mem π γ w) (Q.smul_mem π γ w)⟩

/-- `∃y : A. P` -/
def ex {A : S.Ty} (P : Assn I (A :: Γ)) : Assn I Γ :=
  ⟨fun γ => {w | ∃ a : I.ty A, w ∈ P.sat (γ, a)},
    fun π γ w ⟨a, h⟩ => ⟨π • a, P.smul_mem π (γ, a) w h⟩⟩

def emp : Assn I Γ :=
  ⟨fun _ => {SepAlg.emp}, fun π _ w h => by
    rw [Set.mem_singleton_iff] at h ⊢
    rw [h, NomSepAlg.smul_emp (𝔸 := 𝔸)]⟩

/-- `P ∗ Q` -/
def star (P Q : Assn I Γ) : Assn I Γ :=
  ⟨fun γ => SepAlg.star (P.sat γ) (Q.sat γ), fun π γ _ ⟨h, f, hh, hf, hj⟩ =>
    ⟨π • h, π • f, P.smul_mem π γ h hh, Q.smul_mem π γ f hf, NomSepAlg.join_smul π hj⟩⟩

/-- A pure assertion: an equivariant property of the environment. -/
def pure (φ : I.env Γ → Prop) (hφ : ∀ (π : FinPerm 𝔸) γ, φ γ → φ (π • γ)) : Assn I Γ :=
  ⟨fun γ => {_w | φ γ}, fun π γ _ h => hφ π γ h⟩

/-- `v = w` -/
def eq {A : S.Ty} (v w : Tm S .pure Γ A) : Assn I Γ :=
  pure (fun γ => I.val v γ = I.val w γ) fun π γ h => by
    rw [I.val_smul, I.val_smul, h]

/-- `x # Γ`, for the newest variable `x`: no name of `x` is a name of the rest of the
environment. -/
def fresh {A : S.Ty} : Assn I (A :: Γ) :=
  pure (fun γ => Disjoint (supp (𝔸 := 𝔸) γ.2) (supp γ.1)) fun π γ h => by
    show Disjoint (supp (π • γ.2)) (supp (π • γ.1))
    rw [supp_smul, supp_smul]
    exact (Finset.disjoint_map _).2 h

/-- Reindexing along an equivariant map of environments. -/
def map {Δ : Ctx S} (f : I.env Δ → I.env Γ) (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ)
    (P : Assn I Γ) : Assn I Δ :=
  ⟨fun δ => P.sat (f δ), fun π δ w h => by
    rw [hf]
    exact P.smul_mem π (f δ) w h⟩

/-- Weakening by one variable. -/
def wk {A : S.Ty} (P : Assn I Γ) : Assn I (A :: Γ) :=
  P.map (fun γ => γ.1) fun _ _ => rfl

/-- `x = v`, for the newest variable `x` and a value `v` over the rest. -/
def eqTop {A : S.Ty} (v : Tm S .pure Γ A) : Assn I (A :: Γ) :=
  pure (fun γ => γ.2 = I.val v γ.1) fun π γ h => by
    show π • γ.2 = I.val v (π • γ.1)
    rw [I.val_smul, h]

/-- `v = (x, y)`, for the two newest variables. -/
def pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) : Assn I (B :: A :: Γ) :=
  pure (fun γ => I.val v γ.1.1 = (γ.1.2, γ.2)) fun π γ h => by
    show I.val v (π • γ.1.1) = (π • γ.1.2, π • γ.2)
    rw [I.val_smul, h]
    rfl

/-- `v = ιl x`, for the newest variable. -/
def inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) : Assn I (A :: Γ) :=
  pure (fun γ => I.val v γ.1 = Sum.inl γ.2) fun π γ h => by
    show I.val v (π • γ.1) = Sum.inl (π • γ.2)
    rw [I.val_smul, h]
    rfl

/-- `v = ιr y`, for the newest variable. -/
def inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) : Assn I (B :: Γ) :=
  pure (fun γ => I.val v γ.1 = Sum.inr γ.2) fun π γ h => by
    show I.val v (π • γ.1) = Sum.inr (π • γ.2)
    rw [I.val_smul, h]
    rfl

/-- `P[v/x]` -/
def subst {A : S.Ty} (P : Assn I (A :: Γ)) (v : Tm S .pure Γ A) : Assn I Γ :=
  ⟨fun γ => P.sat (γ, I.val v γ), fun π γ w h => by
    have := P.smul_mem π (γ, I.val v γ) w h
    rw [I.val_smul]
    exact this⟩

/-- The family `a ↦ ⟦P⟧_(γ, a)`. -/
def fam {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) : Fam 𝔸 (I.ty A) W where
  sat a := P.sat (γ, a)
  fs := ⟨supp γ, fun π hπ a => by
    rw [← P.sat_smul π (γ, a)]
    show P.sat (π • γ, π • a) = _
    rw [smul_eq_of_fixes_supp hπ]⟩

end Assn

/-- A label type over `Γ` with erasure `l`. -/
inductive LTyR (I : Model 𝔸 S W) (Γ : Ctx S) : S.LTy → Type
  /-- `(x : A) ⇒ P ! φ`.  The effect is given by its meaning. -/
  | arr (A : S.Ty) (P : Assn I (A :: Γ)) (φ : Fx) : LTyR I Γ (.arr A)
  /-- `L & M` -/
  | prod {l m : S.LTy} : LTyR I Γ l → LTyR I Γ m → LTyR I Γ (.prod l m)
  | top : LTyR I Γ .top

/-- `Lab(L)`: the exits of a label type.  It depends only on the erasure. -/
abbrev Model.lab (I : Model 𝔸 S W) (l : S.LTy) : Type := I.ty l.erase

namespace LTyR

variable {I : Model 𝔸 S W} {Γ : Ctx S}

/-- `L @ ε` -/
def «at» : {l : S.LTy} → LTyR I Γ l → I.env Γ → I.lab l → Set W
  | _, .arr _ P _, γ, a => P.sat (γ, a)
  | _, .prod L _, γ, .inl e => L.at γ e
  | _, .prod _ M, γ, .inr e => M.at γ e
  | _, .top, _, e => e.elim

/-- `eff(L, ε)`: the effect of `L` at an exit. -/
def fx : {l : S.LTy} → LTyR I Γ l → I.lab l → Fx
  | _, .arr _ _ φ, _ => φ
  | _, .prod L _, .inl e => L.fx e
  | _, .prod _ M, .inr e => M.fx e
  | _, .top, e => e.elim

/-- `⟦L⟧_γ` -/
def post {l : S.LTy} (L : LTyR I Γ l) (γ : I.env Γ) : Set (I.lab l × W) :=
  {q | q.2 ∈ L.at γ q.1}

/-- Reindexing along an equivariant map of environments. -/
def map {Δ : Ctx S} (f : I.env Δ → I.env Γ) (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ) :
    {l : S.LTy} → LTyR I Γ l → LTyR I Δ l
  | _, .arr A P φ => .arr A (P.map (fun δ => (f δ.1, δ.2)) fun π δ => by
      show (f (π • δ.1), π • δ.2) = (π • f δ.1, π • δ.2)
      rw [hf]) φ
  | _, .prod L M => .prod (L.map f hf) (M.map f hf)
  | _, .top => .top

/-- Weakening by one variable. -/
def wk {A : S.Ty} {l : S.LTy} (L : LTyR I Γ l) : LTyR I (A :: Γ) l :=
  L.map (fun γ : I.env (A :: Γ) => γ.1) fun _ _ => rfl

/-- `∃y : A. L` -/
def ex {A : S.Ty} : {l : S.LTy} → LTyR I (A :: Γ) l → LTyR I Γ l
  | _, .arr B P φ => .arr B (Assn.ex (P.map (fun γ => ((γ.1.1, γ.2), γ.1.2)) fun _ _ => rfl)) φ
  | _, .prod L M => .prod L.ex M.ex
  | _, .top => .top

/-- `L ∗ F` -/
def star : {l : S.LTy} → LTyR I Γ l → Assn I Γ → LTyR I Γ l
  | _, .arr A P φ, F => .arr A (P.star F.wk) φ
  | _, .prod L M, F => .prod (L.star F) (M.star F)
  | _, .top, _ => .top

/-- `L ∧ F` -/
def and : {l : S.LTy} → LTyR I Γ l → Assn I Γ → LTyR I Γ l
  | _, .arr A P φ, F => .arr A (P.and F.wk) φ
  | _, .prod L M, F => .prod (L.and F) (M.and F)
  | _, .top, _ => .top

/-- `L ⊓ M`: a label of it does what either does. -/
def meet : {l : S.LTy} → LTyR I Γ l → LTyR I Γ l → LTyR I Γ l
  | _, .arr A P φ, .arr _ P' φ' => .arr A (P.or P') (φ.both φ')
  | _, .prod L M, .prod L' M' => .prod (L.meet L') (M.meet M')
  | _, .top, .top => .top

/-- `L · δ`: `δ` after the effect of each label. -/
def seq : {l : S.LTy} → LTyR I Γ l → Fx → LTyR I Γ l
  | _, .arr A P φ, δ => .arr A P (φ.both δ)
  | _, .prod L M, δ => .prod (L.seq δ) (M.seq δ)
  | _, .top, _ => .top

/-- `L^δ`: the effect of each label replaced by `δ`. -/
def set : {l : S.LTy} → LTyR I Γ l → Fx → LTyR I Γ l
  | _, .arr A P _, δ => .arr A P δ
  | _, .prod L M, δ => .prod (L.set δ) (M.set δ)
  | _, .top, _ => .top

/-- `Γ ⊨ L ≤ M`: for every exit, `M @ ε ⊆ L @ ε`, and every predicate of the effect of `M` at the
exit holds of that of `L`. -/
def Sub {l : S.LTy} (L M : LTyR I Γ l) : Prop :=
  (∀ γ e, M.at γ e ⊆ L.at γ e) ∧ ∀ e, (L.fx e).le (M.fx e)

end LTyR

end Ref

end SSA
