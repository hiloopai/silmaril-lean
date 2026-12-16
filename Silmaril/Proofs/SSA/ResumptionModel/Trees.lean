module

public import Silmaril.SSA.ResumptionModel.Trees.Defs

/-! Finality of the action trees in Neel Krishnaswami's *ssa-v2* (M1). -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open CategoryTheory CategoryTheory.Endofunctor CategoryTheory.Limits Calco2019

universe u
variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

@[simp] theorem observe_ret (x : X) : observe (SSA.Tree.ret x : SSA.Tree R X) = .inl (.inl x) :=
  SSA.Tree.elim_ret _ _ _ _

@[simp] theorem observe_bot : observe (⊥ : SSA.Tree R X) = .inr .unit :=
  SSA.Tree.elim_bot _ _ _

@[simp] theorem observe_node (a : Act) (k : R a → SSA.Tree R X) :
    observe (SSA.Tree.node a k) = .inl (.inr ⟨a, k⟩) :=
  SSA.Tree.elim_node _ _ _ _ _

private noncomputable def roll : Layer R X (SSA.Tree R X) → SSA.Tree R X
  | .inl (.inl x) => SSA.Tree.ret x
  | .inl (.inr n) => SSA.Tree.node n.1 n.2
  | .inr _ => ⊥

private theorem roll_observe (t : SSA.Tree R X) : roll (observe t) = t := by
  rcases t.cases with rfl | ⟨x, rfl⟩ | ⟨a, k, rfl⟩ <;> simp [roll]

theorem injective : Function.Injective (observe (R := R) (X := X)) :=
  Function.LeftInverse.injective roll_observe

theorem observe_step (z : Layer R X Y) (k : Y → SSA.Tree R X) :
    observe (SSA.Tree.bind (step z) (Sum.elim SSA.Tree.ret k)) =
      ((family R).toParametrizedMonad.parameter X).map (TypeCat.ofHom k) z := by
  rcases z with ((x | ⟨a, κ⟩) | ⟨⟩)
  · simp only [step, SSA.Tree.ret_bind, Sum.elim_inl, observe_ret]
    rfl
  · simp only [step, SSA.Tree.bind_node, SSA.Tree.ret_bind, Sum.elim_inr, observe_node]
    rfl
  · simp only [step, SSA.Tree.bot_bind, observe_bot]
    rfl

noncomputable def corecHom (R : Act → Type u) (X : Type u)
    (S : Coalgebra ((family R).toParametrizedMonad.parameter X)) : S ⟶ coalgebra R X where
  f := TypeCat.ofHom (unfold S.str)
  h := by
    apply ConcreteCategory.hom_ext
    intro s
    exact (observe_step (S.str s) (unfold S.str)).symm.trans
      (congrArg observe (SSA.Tree.dagger_fix (step ∘ S.str) s).symm)

noncomputable def terminal (R : Act → Type u) (X : Type u) : IsTerminal (coalgebra R X) := by
  refine IsTerminal.ofUniqueHom (corecHom R X) ?_
  intro S k
  apply Coalgebra.Hom.ext
  apply ConcreteCategory.hom_ext
  intro s
  have hfix (t : S.V) : k.f t = SSA.Tree.bind (step (S.str t)) (Sum.elim SSA.Tree.ret k.f) :=
    injective ((ConcreteCategory.congr_hom k.h t).symm.trans (observe_step (S.str t) k.f).symm)
  refine SSA.Tree.eq_dagger_of_fix (c := step ∘ S.str) hfix ?_ s
  intro t ht
  rw [SSA.Tree.dagger_fix] at ht
  rcases SSA.Tree.bind_eq_bot ht with hb | ⟨v, he, hv⟩
  · rw [hfix, show step (S.str t) = ⊥ from hb, SSA.Tree.bot_bind]
  · change step (S.str t) = SSA.Tree.ret v at he
    rcases e : S.str t with ((x | ⟨a, κ⟩) | ⟨⟩)
    · rw [e] at he
      obtain rfl := SSA.Tree.ret_inj he
      exact (SSA.Tree.bot_ne_ret x hv.symm).elim
    · rw [e] at he
      exact (SSA.Tree.ret_ne_node _ _ _ he.symm).elim
    · rw [e] at he
      exact (SSA.Tree.bot_ne_ret _ he).elim

noncomputable def trees (R : Act → Type u) : FinalResumptions (family R).toParametrizedMonad :=
  ⟨coalgebra R, terminal R⟩

theorem unit_eq (x : X) : (trees R).unit X x = SSA.Tree.ret x := by
  apply injective
  rw [observe_ret]
  exact ConcreteCategory.congr_hom ((trees R).unit_out X) x

theorem extend_eq (f : X → SSA.Tree R Y) (t : SSA.Tree R X) :
    (trees R).extend typeCoproducts (TypeCat.ofHom f) t = SSA.Tree.bind t f := by
  let k := TypeCat.ofHom (fun t => SSA.Tree.bind t f)
  have he : k = (trees R).extend typeCoproducts (TypeCat.ofHom f) := by
    apply (trees R).extend_unique typeCoproducts
    apply ConcreteCategory.hom_ext
    intro p
    change observe (SSA.Tree.bind p f) =
      ((family R).toParametrizedMonad.extend (W := SSA.Tree R Y)
        (TypeCat.ofHom (fun x => observe (f x))))
        (((family R).toParametrizedMonad.parameter X).map k (observe p))
    rcases SSA.Tree.cases p with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [SSA.Tree.bot_bind, observe_bot, observe_bot]
      rfl
    · rw [SSA.Tree.ret_bind, observe_ret]
      rfl
    · rw [SSA.Tree.bind_node, observe_node, observe_node]
      rfl
  exact ConcreteCategory.congr_hom he.symm t

theorem suspension_eq (a : Act) (k : R a → X) :
    (Exception.suspension Maybe.Types.elgot (operations R) (trees R)).app X ⟨a, k⟩ =
      SSA.Tree.node a (fun r => SSA.Tree.ret (k r)) := by
  rw [Exception.suspension_app]
  apply injective
  rw [observe_node]
  have e := ConcreteCategory.congr_hom
    (Exception.liftStep_out Maybe.Types.elgot (operations R) (trees R) X) ⟨a, k⟩
  refine e.trans ?_
  change Sum.inl (Sum.inr (⟨a, fun r => (trees R).unit X (k r)⟩ : Node R (SSA.Tree R X))) = _
  simp only [unit_eq]

end Silmaril.SSA.ResumptionModel.Proofs
