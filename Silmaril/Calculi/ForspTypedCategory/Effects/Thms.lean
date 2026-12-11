module

public import Silmaril.Calculi.ForspTypedCategory.Effects.Defs
import Silmaril.Proofs.Calculi.ForspTypedCategory.Interpretation

/-! # Interpreting typed Forsp in complete Elgot monads -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory ForspTyped Forsp.Reference Elgot

universe u
variable {A B : Interface} {body : Value}
variable (m : Type → Type u) [Monad m] [LawfulMonad m]

theorem kleisli_eq : semantics ⋙ returns m = forgetCode ⋙ kleisli m := rfl

noncomputable def toKleisli : realizations ⋙ returns m ⟶ forgetCode ⋙ kleisli m :=
  Functor.whiskerRight toMeaning (returns m)

theorem effects_apply [Iterate m] [LawfulElgotMonad m] (h : Handler m)
    (f : A ⟶ B) (st : State) :
    (effects h).map f (.ok st) = ForspElgot.code rules h f.erase st :=
  congrArg (fun b => ForspElgot.code rules h b st) (eraseProgram_body f)

theorem trees_apply (f : A ⟶ B) (st : State) :
    trees.map f (.ok st) = ForspITree.code rules f.erase st :=
  (effects_apply Requests ForspElgot.request f st).trans (congrFun (ForspElgot.code_request rules f.erase) st)

/-- Tree equality implies agreement of full finite observations under
every primitive relation, even from unrelated stores. -/
theorem partial_eq_of_trees_eq {f g : A ⟶ B} (he : trees.map f = trees.map g)
    (spec : Forsp.PrimSpec String Int64 Prim World) :
    Partial.denote rules spec f.erase = Partial.denote rules spec g.erase := by
  rw [← ForspITree.code_observations, ← ForspITree.code_observations]
  funext st r
  rw [← trees_apply f st, ← trees_apply g st, he]

variable [Iterate m] [LawfulElgotMonad m]

/-- The square commutes for arbitrary handlers, on the entire outcome
space, without any logical-relation or termination hypothesis. -/
theorem fold_trees (h : Handler m) : trees ⋙ (ForspElgot.foldHom h).kleisli = effects h :=
  congrArg (fun F => erasure ⋙ F) (ForspElgot.Interpretation.fold_semantics rules h)

theorem effects_eq_of_trees_eq {f g : A ⟶ B} (he : trees.map f = trees.map g) (h : Handler m) :
    (effects h).map f = (effects h).map g := by
  rw [← fold_trees m h]
  exact congrArg (ForspElgot.foldHom h).kleisli.map he

/-- With the reference handler, the interpretation in any complete
Elgot monad is a pure success at the exact related output store. -/
theorem reference_code (f : A ⟶ B) (hb : Relabel f.erase body) (z : Realization A) :
    ForspElgot.code rules (referenceHandler m) body z.store =
      pure (.ok (transport f hb z).store) :=
  Proofs.interpret_reference f hb z

/-- Injective return also reflects successful and exceptional outcomes. -/
theorem reference_code_iff (inj : Function.Injective (pure : Outcome → m Outcome))
    (f : A ⟶ B) (hb : Relabel f.erase body) (z : Realization A) (r : Outcome) :
    ForspElgot.code rules (referenceHandler m) body z.store = pure r ↔
      ForspITree.Returns (Forsp.graph handler) (ForspITree.code rules body z.store) r := by
  rw [reference_code m f hb z, inj.eq_iff, tree_returns_iff f hb z r]
  exact eq_comm

/-- This gives the untyped value computation as well, including its
residual stack and the underflow convention for an empty result. -/
theorem reference_value (f : A ⟶ B) (hb : Relabel f.erase body) (z : Realization A) :
    (ForspElgot.denoteValue rules (referenceHandler m) body).run.run z.store =
      pure (ForspElgot.valueResult (.ok (transport f hb z).store)) := by
  simp only [ForspElgot.denoteValue, ExceptT.run_mk, StateT.run, reference_code m f hb z,
    pure_bind, Function.comp_apply]

/-- A nonempty output gives a concrete representative of the semantic
head and retains a related tail. This includes closure-valued results. -/
theorem reference_value_cons {a : Ty} {s : Shape} (f : A ⟶ B.withStack (.cons a s))
    (hb : Relabel f.erase body) (z : Realization A) :
    ∃ v vs, a.Rel (semantics.map f z.point).2.1 v ∧ s.Rel (semantics.map f z.point).2.2 vs ∧
      (ForspElgot.denoteValue rules (referenceHandler m) body).run.run z.store =
        pure (.ok v, { (transport f hb z).store with stack := vs }) := by
  obtain ⟨v, vs, hs, hv, hvs⟩ := (transport f hb z).related.2
  refine ⟨v, vs, hv, hvs, ?_⟩
  rw [reference_value m f hb z, ForspElgot.valueResult, hs]; rfl

theorem effects_reference (f : A ⟶ B) (z : Realization A) :
    (effects (referenceHandler m)).map f (.ok z.store) = pure (.ok (lift f z).store) :=
  (effects_apply m (referenceHandler m) f z.store).trans (reference_code m f (.refl _) z)

/-- The second projection of the realization span in the Kleisli category. -/
noncomputable def toEffects : realizations ⋙ returns m ⟶ effects (referenceHandler m) where
  app _ z := pure (.ok z.store)
  naturality _ _ f := funext fun z => by
    let k : Outcome → m Outcome := (effects (referenceHandler m)).map f
    exact (pure_bind (m := m) (lift f z) (fun y => pure (.ok y.store : Outcome))).trans
      ((effects_reference m f z).symm.trans (pure_bind (.ok z.store : Outcome) k).symm)

end Silmaril.Calculi.ForspTypedCategory
