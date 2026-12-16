module

public import Silmaril.SSA.ModelPurity.Thms
public import Silmaril.SSA.ModelPurity.Uniformity.Defs
public import Silmaril.SSA.Krishnaswami.Model.ConsistentEEC.Thms
import Silmaril.Proofs.SSA.ModelPurity.Uniformity.Rules
import Silmaril.Proofs.SSA.ModelPurity.Uniformity.Relations
import Silmaril.Proofs.SSA.ModelPurity.Uniformity.Separation
import Silmaril.Proofs.SSA.ModelPurity.Uniformity.Thunk

/-!
# Purity up to derivable equality and the two uniformity rules

The extension by provably equal representatives is conservative, even
for an arbitrary original side condition. Arbitrary linear applications
can fail semantic purity. See Neel Krishnaswami, *SSA v2*, §8.12.
-/

public section

namespace Silmaril.SSA.ModelPurity

open _root_.SSA EEC CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable {S : Sig} {Γ : EEC.Ctx S} {A : VTy S.Base} {Δ : Stoup S} {P : CTy S.Base}
    {U W : Side S}

theorem Included.refl (U : Side S) : Included U U :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem Included.trans {U' : Side S} (a : Included U W) (b : Included W U') :
    Included U U' :=
  ⟨fun t h => b.ret t (a.ret t h), fun t h => b.lab t (a.lab t h)⟩

theorem included_closure (U : Side S) : Included U (closure U) :=
  ⟨fun t h => ⟨t, h, .refl t⟩, fun t h => ⟨t, h, .refl t⟩⟩

/-- Transport a derivation when each admitted map has a representative in the target theory. -/
theorem Included.val (h : Included U (closure W)) {a b : Val S Γ A} :
    VEq U a b → VEq W a b :=
  Proofs.liftV h

theorem Included.cmp (h : Included U (closure W)) {a b : Cmp S Γ Δ P} :
    CEq U a b → CEq W a b :=
  Proofs.liftC h

/-- Closing the side condition adds no value or computation equations. -/
@[simp] theorem veq_closure {a b : Val S Γ A} : VEq (closure U) a b ↔ VEq U a b :=
  ⟨(Included.refl _).val, ((included_closure U).trans (included_closure _)).val⟩

@[simp] theorem ceq_closure {a b : Cmp S Γ Δ P} : CEq (closure U) a b ↔ CEq U a b :=
  ⟨(Included.refl _).cmp, ((included_closure U).trans (included_closure _)).cmp⟩

theorem closure_stable (stable : U.Stable) : (closure U).Stable where
  ret_ren ρ _ := fun ⟨t, h, eq⟩ => ⟨t.ren ρ, stable.ret_ren ρ t h, eq.ren stable ρ⟩
  lab_ren ρ _ := fun ⟨t, h, eq⟩ => ⟨t.ren ρ, stable.lab_ren ρ t h, eq.ren stable ρ⟩

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {M : ElgotModel V} {I : EEC.Interp S M}

theorem semantic_ret {R R' : RTy S.Base} (t : Cmp S Γ (some R.toC) R'.toC) :
    (semantic I).ret t ↔ ∃ w, Model.toK (I.ret R) (I.ret R') (I.interpC t) = M.Kd.pure w :=
  pres_iff_pure (I.good_ret R) (I.good_ret R') _

theorem semantic_lab {L' L : LTy S.Base} (t : Cmp S Γ (some L'.toC) L.toC) :
    (semantic I).lab t ↔
      ∃ w, Model.toK (M := M.toModel.dual) (I.lab L) (I.lab L') (I.interpC t) = M.Kl.pure w :=
  pres_iff_pure (N := M.toModel.dual) (I.good_lab L) (I.good_lab L') _

/-- Largest side condition validated by the pinned semantic-purity criterion. -/
theorem validates_iff_included : I.Validates U ↔ Included U (semantic I) :=
  ⟨fun h => ⟨fun t a => (semantic_ret t).2 (h.ret t a), fun t a => (semantic_lab t).2 (h.lab t a)⟩,
   fun h => ⟨fun t a => (semantic_ret t).1 (h.ret t a), fun t a => (semantic_lab t).1 (h.lab t a)⟩⟩

theorem validates_closure (ok : I.Validates U) : I.Validates (closure U) where
  ret t := fun ⟨p, h, eq⟩ => by rw [EEC.Interp.sound_cmp ok eq]; exact ok.ret p h
  lab t := fun ⟨p, h, eq⟩ => by rw [EEC.Interp.sound_cmp ok eq]; exact ok.lab p h

theorem validates_equiv_pure (I : EEC.Interp S M) : I.Validates (closure Side.pure) :=
  validates_closure I.validates_pure

/-- Syntactic purity is strictly stronger than purity up to derivable equality. -/
theorem appliedId_reduces (Γ : EEC.Ctx S) (P : CTy S.Base) :
    (appliedId Γ P).isPure = false ∧ CEq U (appliedId Γ P) .stoup :=
  ⟨rfl, by simpa [appliedId, Cmp.ssubst] using
    CEq.lolli_beta (U := U) (Cmp.stoup : Cmp S Γ (some P) P) Cmp.stoup⟩

theorem appliedId_ret (Γ : EEC.Ctx S) (R : RTy S.Base) :
    (closure Side.pure).ret (appliedId Γ R.toC) ∧ ¬ Side.pure.ret (appliedId Γ R.toC) :=
  ⟨⟨.stoup, rfl, (appliedId_reduces Γ _).2⟩, Bool.noConfusion⟩

theorem appliedId_lab (Γ : EEC.Ctx S) (L : LTy S.Base) :
    (closure Side.pure).lab (appliedId Γ L.toC) ∧ ¬ Side.pure.lab (appliedId Γ L.toC) :=
  ⟨⟨.stoup, rfl, (appliedId_reduces Γ _).2⟩, Bool.noConfusion⟩

/-- On the generic input, this computation projects out the thunk itself. -/
theorem runThunk_toK (I : EEC.Interp S M) (B : VTy S.Base) :
    Model.toK (I.ret (.ret .unit)) (I.ret (.ret B)) (I.interpC (runThunk B)) =
      fst (I.ctx [.U (.F B)]) (𝟙_ V) ≫ snd (𝟙_ V) (I.vt (.U (.F B))) :=
  Proofs.runThunk_toK I B

/-- The unit must be a split epimorphism at the output type. Testing
global points alone would miss the generic element in an arbitrary base. -/
theorem runThunk_pure_iff (I : EEC.Interp S M) (B : VTy S.Base) :
    (∃ w, Model.toK (I.ret (.ret .unit)) (I.ret (.ret B)) (I.interpC (runThunk B)) = M.Kd.pure w) ↔
      ∃ r : I.vt (.U (.F B)) ⟶ I.vt B, r ≫ M.inn (I.vt B) M.I = 𝟙 _ :=
  Proofs.runThunk_pure_iff I B

open TypeModel

/-- The last remark of §8.12. Running the empty relation returns no value. -/
theorem runThunk_impure (I : EEC.Interp S relElgot.{0}) :
    ¬ ∃ w, Model.toK (I.ret (.ret .unit)) (I.ret (.ret .unit)) (I.interpC (runThunk (S := S) .unit)) =
      relElgot.Kd.pure w :=
  Proofs.runThunk_impure I

theorem runThunk_not_equiv_pure (I : EEC.Interp S relElgot.{0}) :
    ¬ (closure Side.pure).ret (S₁ := .ret .unit) (S₁' := .ret .unit) (runThunk (S := S) .unit) :=
  fun h => runThunk_impure I ((validates_equiv_pure I).ret _ h)

/-- The two closed injections remain distinct even with both uniformity rules. -/
theorem not_inl_ceq_inr (I : EEC.Interp S relElgot.{0}) (ok : I.Validates U) :
    ¬ CEq U (Cmp.tens (.inl .unit) .star : Cmp S [] none (.F (.sum .unit .unit)))
      (.tens (.inr .unit) .star) :=
  Proofs.separates I ok

theorem not_inl_ceq_pure_inr (S : Sig) [IsEmpty S.POp] :
    ¬ CEq Side.pure (Cmp.tens (.inl .unit) .star : Cmp S [] none (.F (.sum .unit .unit)))
      (.tens (.inr .unit) .star) :=
  not_inl_ceq_inr (relInterp S) (relInterp S).validates_pure

/-- Purity need not be necessary for the uniformity implication in a
particular model. The finite-reachability model admits every relational
change of state satisfying the square, even partial or nondeterministic ones. -/
theorem rel_uniformity {D X X' Y : Type u} (h : D × X → Set X') (g : D × X → Set (Y ⊕ X))
    (g' : D × X' → Set (Y ⊕ X'))
    (sq : Rel.bind g (Rel.case (Rel.pure fun p => Sum.inl p.2) (fun p => Sum.inr '' h (p.1.1, p.2))) =
      Rel.bind h (fun p => g' (p.1.1, p.2))) :
    Rel.iter g = Rel.bind h (fun p => Rel.iter g' (p.1.1, p.2)) :=
  Proofs.rel_uniformity h g g' sq

end Silmaril.SSA.ModelPurity
