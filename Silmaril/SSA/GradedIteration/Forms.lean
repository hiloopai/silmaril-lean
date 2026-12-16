module

public import Silmaril.SSA.GradedIteration.Filtration
public import Silmaril.SSA.Krishnaswami.Trans.Fragments.Thms

/-!
# Graded Kleisli forms for open EEC† computations

Use the model itself for returners and its dual for labels. The two
copowers in the dual are powers of the answer object in the model.
-/

@[expose] public section

namespace SSA.GradedIteration

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v g
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Type g} [SemilatticeSup G] {c : ClosureOperator G} {M : ElgotModel V}

namespace Filtration

variable (F : Filtration M.KD c) {A B C Γ Ξ : V} {X Y Z : M.Obj}
  (i : Model.Copow M.toModel M.I A X) (j : Model.Copow M.toModel M.I B Y)
  (k : Model.Copow M.toModel M.I C Z) {q r : G}

/-- Grade the hom with both interfaces fixed. In the dual, A is the
accepted payload and B is the ambient exit type. -/
def form (q : G) (t : Γ ⟶ M.hom X Y) : Prop := F.allowed q (Model.toK i j t)

/-- All bounded computations, with the inverse given by the native Kleisli form. -/
def forms (q : G) : {t : Γ ⟶ M.hom X Y // F.form i j q t} ≃ (F.fiber q).Hom (Γ ⊗ A) B where
  toFun t := ⟨Model.toK i j t.val, t.property⟩
  invFun t := ⟨Model.ofK i j t.val, by rw [form, Model.toK_ofK i j t.val]; exact t.property⟩
  left_inv t := Subtype.ext (Model.ofK_toK i j t.val)
  right_inv t := Subtype.ext (Model.toK_ofK i j t.val)

theorem form_reidx (u : Ξ ⟶ Γ) {t : Γ ⟶ M.hom X Y} (ht : F.form i j q t) :
    F.form i j q (u ≫ t) := by
  rw [form, Model.toK_reidx]
  exact F.reidx _ ht

theorem form_id (Γ : V) (q : G) : F.form i i q (toUnit Γ ≫ M.id X) := by
  rw [form, Model.toK_id]
  exact F.pure _ _

theorem form_comp {s : Γ ⟶ M.hom X Y} {t : Γ ⟶ M.hom Y Z}
    (hs : F.form i j q s) (ht : F.form j k r t) : F.form i k (q ⊔ r) (M.comp s t) := by
  rw [form, Model.toK_comp i j k]
  exact F.sequence hs (F.reidx _ ht)

theorem form_it {t : Γ ⟶ M.hom X (M.coprod Y X)} (ht : F.form i (j.sum i) q t) :
    F.form i j (c q) (Model.it M.itD i j t) := by
  rw [form, Model.toK_it]
  exact F.iterate ht

end Filtration

namespace Open

variable {S : Sig} (I : EEC.Interp S M) {Γ : EEC.Ctx S} {q r : G}
  {W X Y : EEC.RTy S.Base} {L N P : EEC.LTy S.Base}

/-- Empty stoup. The initial computation is outside the loop. -/
theorem iter (F : Filtration M.KD c) (s : EEC.Cmp S Γ none X.toC)
    (t : EEC.Cmp S Γ (some X.toC) (.oplus Y.toC X.toC))
    (hs : F.allowed q (Model.toK₀ (I.ret X) (I.interpC s)))
    (ht : F.form (I.ret X) ((I.ret Y).sum (I.ret X)) r (I.interpC t)) :
    F.allowed (q ⊔ c r) (Model.toK₀ (I.ret Y) (I.interpC (.iter s t))) := by
  rw [EEC.Interp.interpC, EEC.Interp.it, Model.toK₀_comp_it]
  exact F.sequence hs (F.iterate ht)

/-- Returner stoup, including nested sums and the empty returner. -/
theorem iter_from (F : Filtration M.KD c) (s : EEC.Cmp S Γ (some W.toC) X.toC)
    (t : EEC.Cmp S Γ (some X.toC) (.oplus Y.toC X.toC))
    (hs : F.form (I.ret W) (I.ret X) q (I.interpC s))
    (ht : F.form (I.ret X) ((I.ret Y).sum (I.ret X)) r (I.interpC t)) :
    F.form (I.ret W) (I.ret Y) (q ⊔ c r) (I.interpC (.iter s t)) :=
  F.form_comp (I.ret W) (I.ret X) (I.ret Y) hs (F.form_it (I.ret X) (I.ret Y) ht)

/-- Label stoup. The external handler is run *after* feedback. -/
theorem fix (F : Filtration M.KL c) (s : EEC.Cmp S Γ (some L.toC) P.toC)
    (t : EEC.Cmp S Γ (some (.with_ P.toC N.toC)) N.toC)
    (hs : F.allowed q (I.kl L P s)) (ht : F.allowed r (I.kl (.with_ P N) N t)) :
    F.allowed (c r ⊔ q) (I.kl L N (.fix s t)) := by
  rw [I.kl_fix]
  exact F.sequence (F.iterate ht) (F.reidx _ hs)

/-- For an arbitrary stoup, supply a map out of the unit that fills it.
The bound on the prefix is for the initializer under this input. -/
theorem iter_at (F : Filtration M.KD c) {Δ : EEC.Stoup S}
    (h : I.ctx Γ ⟶ M.hom M.I (I.stp Δ)) (s : EEC.Cmp S Γ Δ X.toC)
    (t : EEC.Cmp S Γ (some X.toC) (.oplus Y.toC X.toC))
    (hs : F.allowed q (Model.toK₀ (I.ret X) (M.comp h (I.interpC s))))
    (ht : F.form (I.ret X) ((I.ret Y).sum (I.ret X)) r (I.interpC t)) :
    F.allowed (q ⊔ c r) (Model.toK₀ (I.ret Y) (M.comp h (I.interpC (.iter s t)))) := by
  rw [EEC.Interp.interpC, ← M.assoc, EEC.Interp.it, Model.toK₀_comp_it]
  exact F.sequence hs (F.iterate ht)

/-- Dually, expose an ambient label L for an arbitrary stoup. -/
theorem fix_at (F : Filtration M.dual.KD c) {Δ : EEC.Stoup S}
    (h : I.ctx Γ ⟶ M.hom (I.ct L.toC) (I.stp Δ)) (s : EEC.Cmp S Γ Δ P.toC)
    (t : EEC.Cmp S Γ (some (.with_ P.toC N.toC)) N.toC)
    (hs : F.form (I.lab P) (I.lab L) q (M.comp h (I.interpC s)))
    (ht : F.allowed r (I.kl (.with_ P N) N t)) :
    F.form (I.lab N) (I.lab L) (c r ⊔ q) (M.comp h (I.interpC (.fix s t))) := by
  rw [EEC.Interp.interpC, ← M.assoc]
  exact F.form_comp (I.lab N) (I.lab P) (I.lab L) (F.form_it (I.lab N) (I.lab P) ht) hs

end Open
end SSA.GradedIteration
