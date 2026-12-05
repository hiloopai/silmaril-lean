module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Defs
public import Silmaril.Semantics.ITree.Signature.Map.Thms

/-! # Proofs: regions commute with mapping their atoms -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Interaction

open Silmaril.Elgot.ITree

universe u v w x

variable {F : Type w → Type w} {Φ : Type x} {α : Type u} {β : Type v}

theorem mapTree_pure {A : Type u} {B : Type v} (a : A → B) (z : A) : mapTree (F := F) a (pure z) = pure (a z) :=
  Signature.Hom.tree_ret _ a z

theorem mapTree_diverge {A : Type u} {B : Type v} (a : A → B) : mapTree (F := F) a diverge = diverge :=
  Signature.Hom.tree_diverge_map _ a

theorem bind_lift {A B : Type u} {A' B' : Type v} {a : A → A'} {b : B → B'} {t : Tree F A} {t' : Tree F A'}
    {k : A → Tree F B} {k' : A' → Tree F B'} (h₁ : t' = mapTree a t) (hk : ∀ z, k' (a z) = mapTree b (k z)) :
    t' >>= k' = mapTree b (t >>= k) := by
  rw [h₁]
  exact (Signature.Hom.tree_bind_map _ a b t k k' hk).symm

theorem extend_map (f : α → β) (env : Env α) (v : Value α) :
    extend (fun i => (env i).map f) (v.map f) = fun i => (extend env v i).map f := by
  funext i
  cases i <;> rfl

variable (f : α → β) {instr : Primitive F Φ α} {instr' : Primitive F Φ β}

theorem term_map (h : ∀ op v, instr' op (v.map f) = mapTree (Value.map f) (instr op v)) :
    ∀ (t : Tm Φ) (env : Env α),
      term instr' (fun i => (env i).map f) t = mapTree (Value.map f) (term instr env t)
  | .var i, env => (mapTree_pure _ _).symm
  | .op op a, env => bind_lift (term_map h a env) (fun z => h op z)
  | .let₁ a b, env => bind_lift (term_map h a env) (fun z => by
      rw [extend_map]
      exact term_map h b _)
  | .pair a b, env => bind_lift (term_map h a env) (fun z =>
      bind_lift (term_map h b env) (fun y => by rw [mapTree_pure]; rfl))
  | .unit, env => by simp only [term]; rw [mapTree_pure]; rfl
  | .let₂ a b, env => bind_lift (term_map h a env) (fun z => by
      cases z with
      | pair x y =>
        show term instr' (extend (extend _ (x.map f)) (y.map f)) b = _
        rw [extend_map, extend_map]
        exact term_map h b _
      | _ => exact (mapTree_diverge _).symm)
  | .inl a, env => bind_lift (term_map h a env) (fun z => by rw [mapTree_pure]; rfl)
  | .inr a, env => bind_lift (term_map h a env) (fun z => by rw [mapTree_pure]; rfl)
  | .case a l r, env => bind_lift (term_map h a env) (fun z => by
      cases z with
      | inl v =>
        show term instr' (extend _ (v.map f)) l = _
        rw [extend_map]
        exact term_map h l _
      | inr v =>
        show term instr' (extend _ (v.map f)) r = _
        rw [extend_map]
        exact term_map h r _
      | _ => exact (mapTree_diverge _).symm)
  | .abort a, env => bind_lift (term_map h a env) (fun _ => (mapTree_diverge _).symm)

theorem splitTransfer_map (arity : Nat) (p : Transfer α) :
    splitTransfer arity (mapTransfer f p) =
      Sum.map (mapTransfer f) (fun q : BlockInput α arity => (q.1, q.2.map f)) (splitTransfer arity p) := by
  unfold splitTransfer mapTransfer
  split <;> rfl

theorem region_map (h : ∀ op v, instr' op (v.map f) = mapTree (Value.map f) (instr op v)) :
    ∀ (r : Region Φ) (env : Env α),
      region instr' (fun i => (env i).map f) r = mapTree (mapTransfer f) (region instr env r)
  | .br i a, env => bind_lift (term_map f h a env) (fun z => by rw [mapTree_pure]; rfl)
  | .let₁ a b, env => bind_lift (term_map f h a env) (fun z => by
      rw [extend_map]
      exact region_map h b _)
  | .let₂ a b, env => bind_lift (term_map f h a env) (fun z => by
      cases z with
      | pair x y =>
        show region instr' (extend (extend _ (x.map f)) (y.map f)) b = _
        rw [extend_map, extend_map]
        exact region_map h b _
      | _ => exact (mapTree_diverge _).symm)
  | .case a l r, env => bind_lift (term_map f h a env) (fun z => by
      cases z with
      | inl v =>
        show region instr' (extend _ (v.map f)) l = _
        rw [extend_map]
        exact region_map h l _
      | inr v =>
        show region instr' (extend _ (v.map f)) r = _
        rw [extend_map]
        exact region_map h r _
      | _ => exact (mapTree_diverge _).symm)
  | .cfg e arity blocks, env => by
    simp only [region]
    refine bind_lift (region_map h e env) (fun out => ?_)
    rw [splitTransfer_map]
    rcases splitTransfer arity out with p | q
    · exact (mapTree_pure _ _).symm
    · show Elgot.iter _ ((q.1, q.2.map f)) = mapTree (mapTransfer f) (Elgot.iter _ q)
      refine (Signature.Hom.tree_iter_map _ (fun q : BlockInput α arity => (q.1, q.2.map f)) (mapTransfer f)
        _ _ (fun p => ?_) q).symm
      show region instr' (extend _ (p.2.map f)) (blocks p.1) >>= _ = _
      rw [extend_map]
      exact bind_lift (region_map h (blocks p.1) _) (fun out => by
        rw [mapTree_pure, splitTransfer_map])

theorem Value.map_map'.{a₃} {γ : Type a₃} (g : β → γ) : ∀ v : Value α, (v.map f).map g = v.map (g ∘ f)
  | .atom _ => rfl
  | .unit => rfl
  | .pair x y => by simp only [Value.map, Value.map_map' g x, Value.map_map' g y]
  | .inl x => by simp only [Value.map, Value.map_map' g x]
  | .inr x => by simp only [Value.map, Value.map_map' g x]

theorem Value.map_id' : ∀ v : Value α, v.map id = v
  | .atom _ => rfl
  | .unit => rfl
  | .pair x y => by simp only [Value.map, Value.map_id' x, Value.map_id' y]
  | .inl x => by simp only [Value.map, Value.map_id' x]
  | .inr x => by simp only [Value.map, Value.map_id' x]

theorem mapTree_comp.{a₁, a₂, a₃} {A : Type a₁} {B : Type a₂} {C : Type a₃} (a : A → B) (b : B → C) (t : Tree F A) :
    mapTree b (mapTree a t) = mapTree (b ∘ a) t :=
  (Signature.Hom.tree_comp _ _ a b t).symm

theorem mapTree_id.{a₁} {A : Type a₁} (t : Tree F A) : mapTree id t = t :=
  Signature.Hom.tree_id t

end Silmaril.Isotope.LambdaSSA.Semantics.Interaction

namespace Silmaril.Isotope.LambdaSSA.Semantics.Interaction

open Silmaril.Elgot.ITree

universe u v w

variable {F : Type w → Type w} {Φ : Type v} {α : Type u}

theorem mapTransfer_down_up (p : Transfer α) :
    mapTransfer ULift.down (mapTransfer (ULift.up.{u + 1}) p) = p := by
  obtain ⟨i, v⟩ := p
  simp only [mapTransfer, Value.map_map']
  exact congrArg (Prod.mk i) (Value.map_id' v)

theorem mapTree_down_up (t : Tree F (Transfer α)) :
    mapTree (mapTransfer ULift.down) (mapTree (mapTransfer (ULift.up.{u + 1})) t) = t := by
  rw [mapTree_comp]
  have : (mapTransfer ULift.down ∘ mapTransfer (ULift.up.{u + 1})) = (id : Transfer α → Transfer α) :=
    funext mapTransfer_down_up
  rw [this, mapTree_id]

theorem region_lift (instr : Primitive F Φ α) (env : Env α) (r : Region Φ) :
    region (liftPrim ULift.up.{u + 1} ULift.down instr) (fun i => (env i).map ULift.up) r =
      mapTree (mapTransfer ULift.up) (region instr env r) :=
  region_map ULift.up (fun op v => by
    simp only [liftPrim, Value.map_map']
    rw [show (ULift.down ∘ ULift.up.{u + 1} : α → α) = id from rfl, Value.map_id']) r env


theorem mapTree_up_injective {t t' : Tree F (Transfer α)}
    (h : mapTree (mapTransfer (ULift.up.{u + 1})) t = mapTree (mapTransfer (ULift.up.{u + 1})) t') : t = t' := by
  rw [← mapTree_down_up t, ← mapTree_down_up t', h]

end Silmaril.Isotope.LambdaSSA.Semantics.Interaction
