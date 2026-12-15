module

public import Silmaril.SSA.Krishnaswami.Cat.KForm.Thms
public import Silmaril.SSA.Krishnaswami.Cat.HEqCongr.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Embed.Thms
public import Silmaril.SSA.Krishnaswami.EEC.SemSubst.Thms
public import Silmaril.SSA.Krishnaswami.EEC.DualSem.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Fragments.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Both fragments are Kleisli (proofs.md §8.9)

Let `M` be an Elgot model and `I` an interpretation of EEC† in it (`SSA/EEC/Sem.lean`).

* `EEC.Interp.toD`, `EEC.Interp.toL`: the interpretations of λ_iter in `K_d = M.KD` and of λ_lab
  in `K_l = M.KL` that `I` gives, with `⟦f⟧ = ⟦f⟧_d` and `⟦f⟧ = ⟦f⟧_l`.
* `EEC.Interp.interpC_E` (8.9(a)): `⟦E⟦a⟧⟧° = ⟦a⟧` in `K_d`.
* `EEC.Interp.kform_toCmp` (8.9(b)), with its two cases `kl_toCmp` and `kr_toCmp`: `⟦t⟧° = ⟦t⟧`
  and `⟦r⟧° = ⟦r⟧` in `K_l`, for label terms and regions of λ_lab embedded in EEC†.
* `EEC.Interp.E_sound`, `EEC.Interp.toCmp_sound`, `EEC.Interp.toVal_sound` (Corollary of 8.9):
  λ_iter and λ_lab are sound in every Elgot model, with no proviso on the uniformity rules.

## How the statements are typed

The right sides are the denotations of `SSA/Iter/Sem.lean` and `SSA/Lab/Sem.lean`.  They are
maps out of `⟦Γ⟧` and into objects built from `⟦A⟧`, where `⟦A⟧ = A.interp I.base` is defined by
recursion on the data type `A`.  The left sides are maps out of `⟦ofCtx Γ⟧` and into objects
built from `⟦ofTy A⟧ = vty M I.base (ofTy A)`, defined by recursion on the EEC† type.  The two
objects are equal (`EEC.vty_ofTy`, by induction on `A`), but not definitionally.  So

* the interpretations of the instructions in `toD` and `toL` are those of `I` transported along
  this equality by `cast` (`toInterp_pop_heq`, `toD_eop_heq`, `toL_eop_heq`), and
* 8.9(a) and (b) are stated as heterogeneous equalities `HEq`.  `interpC_E_eqToHom`,
  `kl_toCmp_eqToHom` and `kr_toCmp_eqToHom` are the same statements as equations in `V`, with the
  transport written with `eqToHom`.  The corollary is an ordinary equation.

## How the proofs go

Each proposition is proved in two steps.  The first is the content of the proof in proofs.md
and involves no transport: for each clause of `E` (`interpC_E_var`, …, `interpC_E_iter`) and
each term former of the label fragment of EEC† (`kl_stoup`, …, `kr_abort`) the Kleisli form of
the denotation is the corresponding clause of proofs.md §3.1, written with the operations of
`K_d` or `K_l` at the objects of the semantics of EEC†.  These use only the Kleisli-form lemmas
of `SSA/Cat/Elgot.lean` and `SSA/Cat/KForm.lean` (proofs.md §8.6); on the label side they are
those lemmas in the dual model.  The second step is an induction on the term in which every
case is congruence of `HEq` (`SSA/Cat/HEqCongr.lean`).

For a term with the empty stoup and of type `F A`, such as `E⟦a⟧`, the Kleisli form `f° = f ; φ`
of proofs.md §8.4(c) is `f` itself, because `φ_{F A}` is the identity (`Model.toK₀_free`).  So
8.9(a) is stated for `⟦E⟦a⟧⟧`; `toK₀_interpC_E` has `(−)°` written.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc
  MonoidalCategory.tensor_whiskerLeft MonoidalCategory.whiskerRight_tensor

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc

open EEC (ofTy ofCtx ofLTy ofCTy)

/-! ## The operations of `K_d` and `K_l`, unfolded -/

namespace ElgotModel

variable (M : ElgotModel V) {Δ' Δ A B C : V}

theorem KD_reidx (u : Δ' ⟶ Δ) (f : Δ ⟶ M.hom M.I (M.cop A M.I)) : M.KD.reidx u f = u ≫ f := rfl

theorem KD_pure (v : Δ ⟶ A) : M.KD.pure v = v ≫ M.inn A M.I := rfl

theorem KD_bind (f : Δ ⟶ M.hom M.I (M.cop A M.I)) (g : Δ ⊗ A ⟶ M.hom M.I (M.cop B M.I)) :
    M.KD.bind f g = M.comp f (M.cocur g) := rfl

theorem KD_case (g₁ : Δ ⊗ A ⟶ M.hom M.I (M.cop C M.I)) (g₂ : Δ ⊗ B ⟶ M.hom M.I (M.cop C M.I)) :
    M.KD.case g₁ g₂ = Distributive.case g₁ g₂ := rfl

theorem KD_abort : (M.KD.abort : M.KD.Hom (Δ ⊗ 𝟘_ V) C) = Distributive.abort := rfl

theorem KD_iter (g : Δ ⊗ A ⟶ M.hom M.I (M.cop (B ⊕ₒ A) M.I)) :
    M.KD.iter g = M.itD.iter g := rfl

end ElgotModel

namespace EEC

/-! ## The interpretations of λ_iter and λ_lab given by an interpretation of EEC† -/

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

/-- An interpretation of the signature in an indexed Elgot Freyd category `K`, as λ_iter and λ_lab
need
it, from the base types and pure instructions of an interpretation of EEC† and a choice of
interpretation of the effectful instructions in `K`. -/
def toInterp (K : IndexedElgotFreyd.{w} V)
    (eop : (f : S.EOp) → K.Hom ((S.esrc f).interp I.base) ((S.etrg f).interp I.base)) :
    SSA.Interp S K where
  base := I.base
  pop p := cast (congrArg₂ (· ⟶ ·) (vty_ofTy _ _ _) (vty_ofTy _ _ _)) (I.pop p)
  eop := eop

/-- The interpretation of λ_iter in `K_d`, with `⟦f⟧ = ⟦f⟧_d`. -/
def toD : SSA.Interp S M.KD :=
  I.toInterp M.KD fun f =>
    cast (congrArg₂ (fun X Y : V => X ⟶ M.hom M.I (M.cop Y M.I)) (vty_ofTy _ _ _) (vty_ofTy _ _ _))
      (I.eopD f)

/-- The interpretation of λ_lab in `K_l`, with `⟦f⟧ = ⟦f⟧_l`. -/
def toL : SSA.Interp S M.KL :=
  I.toInterp M.KL fun f =>
    cast (congrArg₂ (fun X Y : V => X ⟶ M.hom (M.pow Y M.R) M.R) (vty_ofTy _ _ _) (vty_ofTy _ _ _))
      (I.eopL f)

section objects

variable (K : IndexedElgotFreyd.{w} V)
  (eop : (f : S.EOp) → K.Hom ((S.esrc f).interp I.base) ((S.etrg f).interp I.base))

theorem vt_ofTy (A : S.Ty) : I.vt (ofTy A) = (I.toInterp K eop).ty A := vty_ofTy _ _ A

theorem ctx_ofCtx : (Γ : SSA.Ctx S) → I.ctx (ofCtx Γ) = (I.toInterp K eop).ctx Γ
  | [] => rfl
  | A :: Γ => HEqC.tensor_eq (ctx_ofCtx Γ) (I.vt_ofTy K eop A)

theorem vt_car (L : S.LTy) : I.vt (ofLTy L).car = (I.toInterp K eop).lty L := by
  rw [EEC.ofLTy_car]; exact vty_ofTy _ _ _

theorem toInterp_pop_heq (p : S.POp) : HEq (I.pop p) ((I.toInterp K eop).pop p) :=
  (cast_heq _ _).symm

end objects

theorem toD_eop_heq (f : S.EOp) : HEq (I.eopD f) (I.toD.eop f) := (cast_heq _ _).symm

theorem toL_eop_heq (f : S.EOp) : HEq (I.eopL f) (I.toL.eop f) := (cast_heq _ _).symm

/-! ## The direct fragment: Kleisli forms of the clauses of `E` -/

section direct

variable {Γ : Ctx S} {A B : VTy S.Base}

/-- `⟦F v⟧ = ⌈v⌉` (proofs.md §8.9(a), first fact; 8.6(f)). -/
theorem interpC_ret (v : Val S Γ A) : I.interpC (Cmp.ret v) = M.KD.pure (I.interpV v) := by
  rw [M.KD_pure]
  simp only [interpC]
  exact M.id_comp _

/-- `⟦let F x = t; u⟧ = ⟦t⟧ ; cocur(⟦u⟧)`, for any stoup and any type of `u`. -/
theorem interpC_letF' {Δ : Stoup S} {P : CTy S.Base} (t : Cmp S Γ Δ (.F A))
    (u : Cmp S (A :: Γ) none P) :
    I.interpC (Cmp.letF t u) = M.comp (I.interpC t) (M.cocur (I.interpC u)) := by
  simp only [interpC]
  rw [M.id_comp]

/-- `⟦let F x = t; u⟧ = ⟦t⟧ ▷ ⟦u⟧` (proofs.md §8.9(a), second fact; 8.6(b), (e)). -/
theorem interpC_letF (t : Cmp S Γ none (.F A)) (u : Cmp S (A :: Γ) none (.F B)) :
    I.interpC (Cmp.letF t u) = M.KD.bind (I.interpC t) (I.interpC u) :=
  I.interpC_letF' t u

end direct

/-! ## The label fragment: Kleisli forms of the term formers -/

section label

variable {Γ : Ctx S} {A B : VTy S.Base}

/-- The Kleisli form `t°` of a computation `Γ | k : L ⊢ t : N` between label types, an element
of `K_l(Γ × |N|; |L|)` (proofs.md §8.4(c), fourth line).  It is the Kleisli form `toK` of the
dual model, in which `⟦t⟧` is a map from `⟦N⟧` to `⟦L⟧` between copowers of the unit. -/
def kl (L N : LTy S.Base) (t : Cmp S Γ (some L.toC) N.toC) :
    M.KL.Hom (I.ctx Γ ⊗ I.vt N.car) (I.vt L.car) :=
  Model.toK (M := M.toModel.dual) (I.lab N) (I.lab L) (I.interpC t)

/-- The Kleisli form `r°` of a computation `Γ | k : L ⊢ r : R`, an element of `K_l(Γ; |L|)`
(proofs.md §8.4(c), third line). -/
def kr (L : LTy S.Base) (r : Cmp S Γ (some L.toC) .ans) : M.KL.Hom (I.ctx Γ) (I.vt L.car) :=
  Model.toK₀ (M := M.toModel.dual) (I.lab L) (I.interpC r)

end label

/-! ## Proposition 8.9(b) -/

section partB

/-- Where the Kleisli form of an embedded label term or region lives: `K_l(X × |N|; |L|)` for a
label term of type `N`, and `K_l(X; |L|)` for a region.  This is `SSA.Interp.LSem`
(`SSA/Lab/Sem.lean`) at the objects of the semantics of EEC†. -/
@[reducible]
def LHom (X : V) (L : S.LTy) : S.CTy → Type v
  | .lab N => M.KL.Hom (X ⊗ I.vt (ofLTy N).car) (I.vt (ofLTy L).car)
  | .reg => M.KL.Hom X (I.vt (ofLTy L).car)

/-- The Kleisli form of a computation of the label fragment (proofs.md §8.4(c)): `kl` for a
label term and `kr` for a region. -/
@[reducible]
def kform {Γ : Ctx S} (L : S.LTy) :
    (P : S.CTy) → Cmp S Γ (some (ofLTy L).toC) (ofCTy P) → I.LHom (I.ctx Γ) L P
  | .lab N, t => I.kl (ofLTy L) (ofLTy N) t
  | .reg, r => I.kr (ofLTy L) r

end partB

end Interp

end EEC

end SSA
