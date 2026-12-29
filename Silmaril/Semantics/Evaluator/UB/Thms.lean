module

public import Silmaril.Semantics.Evaluator.UB.Defs
public import Silmaril.Semantics.Evaluator.Thms
import Silmaril.Proofs.Semantics.Evaluator.UB.Flatten

/-!
# UB-Kleisli laws and evaluator-map naturality

## UB-Kleisli monad laws

The triple `(ubPure, ubBind, ubFlatten)` satisfies the monad laws in the
Kleisli presentation:

* `ubBind_ubPure_left`: `ubBind (ubPure a) k = k a` (left unit).
* `ubBind_ubPure_right`: `ubBind x ubPure = x` (right unit, requires `LawfulMonad`).
* `ubBind_assoc`: `ubBind (ubBind x f) g = ubBind x (fun a => ubBind (f a) g)` (associativity).

## Flatten laws

* `ubFlatten_ubEmbed`: `ubFlatten ∘ ubEmbed = id` (left unit of join).
* `ubFlatten_map_ubEmbed`: `ubFlatten ∘ (UB.ok <$> ·) = id` (right unit of join).
* `ubFlatten_ubFlatten`: `ubFlatten ∘ ubFlatten = ubFlatten ∘ (UB.flatten <$> ·)` (assoc of join).

## Evaluator-map laws

* `mapStmt_id`, `mapCtx_id`, `mapTy_id`: identity maps.
* `mapStmt_comp`, `mapCtx_comp`, `mapTy_comp`: composition.
* `embedUB_mapTy`: `embedUB ∘ mapTy f = mapTy (UB.map f) ∘ embedUB` (naturality).
* `flattenUB_mapTy`: naturality of flatten.
* `embedUB_flattenUB`: `flattenUB ∘ embedUB.embedUB = id` (unit of join at eval level).

## Transport compatibility

* `transport_mapStmt`, `transport_mapCtx`, `transport_mapTy`: transport commutes
  with evaluator maps (the commuting square condition).
-/

public section
namespace Silmaril.Semantics.Evaluator

universe u v

variable {m : Type u → Type v}
variable {Stmt : Type u} {Stmt' : Type u} {Stmt'' : Type u}
variable {Ctx : Type u} {Ctx' : Type u} {Ctx'' : Type u}
variable {Ty : Type u} {Ty' : Type u} {Ty'' : Type u}

-- ============================================================
-- § 1. UB-Kleisli monad laws
-- ============================================================

variable {α : Type u} {β : Type u} {γ : Type u}

/-- Left unit: `ubBind (ubPure a) k = k a`. -/
theorem ubBind_ubPure_left [Monad m] [LawfulMonad m] (a : α) (k : α → m (Silmaril.UB β)) :
    ubBind (ubPure a) k = k a := by
  simp [ubBind, ubPure, pure_bind]

/-- Right unit: `ubBind x ubPure = x` (the continuation wraps in ok and lifts). -/
theorem ubBind_ubPure_right [Monad m] [LawfulMonad m] (x : m (Silmaril.UB α)) :
    ubBind x ubPure = x := by
  unfold ubBind ubPure
  trans (x >>= pure)
  · congr 1; funext a; cases a <;> rfl
  · exact bind_pure x

/-- Associativity of UB-Kleisli composition. -/
theorem ubBind_assoc [Monad m] [LawfulMonad m]
    (x : m (Silmaril.UB α)) (f : α → m (Silmaril.UB β)) (g : β → m (Silmaril.UB γ)) :
    ubBind (ubBind x f) g = ubBind x (fun a => ubBind (f a) g) := by
  simp [ubBind, bind_assoc]
  congr 1
  funext a
  cases a with
  | ok a => rfl
  | ub => simp [pure_bind]

-- ============================================================
-- § 2. Flatten laws (at the monadic level)
-- ============================================================

/-- Left unit of join: `ubFlatten (ubEmbed x) = x`. -/
theorem ubFlatten_ubEmbed [Functor m] [LawfulFunctor m] (x : m (Silmaril.UB α)) :
    ubFlatten (ubEmbed x) = x := by
  simp [ubFlatten, ubEmbed, Functor.map_map]

/-- Right unit of join: `ubFlatten (UB.ok <$> · <$> x) = x`.
Concretely, `UB.flatten <$> (UB.map UB.ok <$> x) = x`. -/
theorem ubFlatten_map_ok [Functor m] [LawfulFunctor m] (x : m (Silmaril.UB α)) :
    (Silmaril.UB.flatten <$> (Silmaril.UB.map Silmaril.UB.ok <$> x)) = x := by
  simp [Functor.map_map, Silmaril.UB.flatten_map_ok]

/-- Associativity of join: flattening the outer layer first or the inner layer
first gives the same result. -/
theorem ubFlatten_ubFlatten [Functor m] [LawfulFunctor m]
    (x : m (Silmaril.UB (Silmaril.UB (Silmaril.UB α)))) :
    ubFlatten (ubFlatten x) = ubFlatten ((Silmaril.UB.flatten <$> ·) x) := by
  simp [ubFlatten, Functor.map_map, Silmaril.UB.flatten_flatten]

-- ============================================================
-- § 3. Naturality of embed and flatten
-- ============================================================

/-- `ubEmbed` is natural: mapping `f` before or after embedding commutes. -/
theorem ubEmbed_map [Functor m] [LawfulFunctor m] (f : α → β) (x : m α) :
    ubEmbed (f <$> x) = Silmaril.UB.map f <$> ubEmbed x := by
  simp [ubEmbed, Functor.map_map]

/-- `ubFlatten` is natural: `UB.map f` commutes with flatten. -/
theorem ubFlatten_map [Functor m] [LawfulFunctor m] (f : α → β)
    (x : m (Silmaril.UB (Silmaril.UB α))) :
    Silmaril.UB.map f <$> ubFlatten x = ubFlatten (Silmaril.UB.map (Silmaril.UB.map f) <$> x) := by
  simp [ubFlatten, Functor.map_map, Silmaril.UB.flatten_map]

-- ============================================================
-- § 4. Evaluator map identity and composition
-- ============================================================

/-- mapStmt by id is the identity. -/
@[simp] theorem Eval.mapStmt_id (eval : Eval m Stmt Ctx Ty) :
    eval.mapStmt _root_.id = eval := rfl

/-- mapCtx by id is the identity. -/
@[simp] theorem Eval.mapCtx_id (eval : Eval m Stmt Ctx Ty) :
    eval.mapCtx _root_.id = eval := rfl

/-- mapTy by id is the identity (requires LawfulFunctor). -/
@[simp] theorem Eval.mapTy_id [Functor m] [LawfulFunctor m] (eval : Eval m Stmt Ctx Ty) :
    eval.mapTy _root_.id = eval := by
  simp [Eval.mapTy, id_map]

/-- mapStmt composes contravariantly. -/
theorem Eval.mapStmt_comp (f : Stmt'' → Stmt') (g : Stmt' → Stmt) (eval : Eval m Stmt Ctx Ty) :
    (eval.mapStmt g).mapStmt f = eval.mapStmt (g ∘ f) := rfl

/-- mapCtx composes contravariantly. -/
theorem Eval.mapCtx_comp (f : Ctx'' → Ctx') (g : Ctx' → Ctx) (eval : Eval m Stmt Ctx Ty) :
    (eval.mapCtx g).mapCtx f = eval.mapCtx (g ∘ f) := rfl

/-- mapTy composes covariantly. -/
theorem Eval.mapTy_comp [Functor m] [LawfulFunctor m]
    (f : Ty → Ty') (g : Ty' → Ty'') (eval : Eval m Stmt Ctx Ty) :
    (eval.mapTy f).mapTy g = eval.mapTy (g ∘ f) := by
  simp only [Eval.mapTy, Functor.map_map]
  rfl

-- ============================================================
-- § 5. embedUB / flattenUB naturality at evaluator level
-- ============================================================

/-- Embedding then mapping `UB.map f` equals mapping `f` then embedding. -/
theorem Eval.embedUB_mapTy [Functor m] [LawfulFunctor m]
    (f : Ty → Ty') (eval : Eval m Stmt Ctx Ty) :
    (eval.mapTy f).embedUB = (eval.embedUB).mapTy (Silmaril.UB.map f) := by
  simp [Eval.embedUB, Eval.mapTy, Functor.map_map]

/-- Flatten after double embed is the identity (unit of the UB join). -/
theorem Eval.flattenUB_embedUB_embedUB [Functor m] [LawfulFunctor m]
    (eval : Eval m Stmt Ctx Ty) :
    eval.embedUB.embedUB.flattenUB = eval.embedUB := by
  simp [Eval.flattenUB, Eval.embedUB, Eval.mapTy, Functor.map_map]

-- ============================================================
-- § 6. Transport commutes with evaluator maps
-- ============================================================

variable {n : Type u → Type v}

/-- Transport commutes with mapStmt. -/
theorem Eval.transport_mapStmt (φ : MonadMorphism m n) (f : Stmt' → Stmt)
    (eval : Eval m Stmt Ctx Ty) :
    (eval.mapStmt f).transport φ = (eval.transport φ).mapStmt f := rfl

/-- Transport commutes with mapCtx. -/
theorem Eval.transport_mapCtx (φ : MonadMorphism m n) (f : Ctx' → Ctx)
    (eval : Eval m Stmt Ctx Ty) :
    (eval.mapCtx f).transport φ = (eval.transport φ).mapCtx f := rfl

/-- Transport commutes with mapTy: `φ (f <$> eval.run s c) = f <$> φ (eval.run s c)`
when `φ` is a monad morphism (by map = pure ∘ bind). -/
theorem Eval.transport_mapTy_run [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : MonadMorphism m n) [hφ : IsMonadMorphism m n φ]
    (f : Ty → Ty') (eval : Eval m Stmt Ctx Ty)
    (stmt : Stmt) (ctx : Ctx) :
    ((eval.mapTy f).transport φ).run stmt ctx =
      ((eval.transport φ).mapTy f).run stmt ctx :=
  Silmaril.Proofs.Semantics.Evaluator.UB.Flatten.transport_mapTy_run φ f eval stmt ctx

/-- Transport commutes with embedUB (pointwise). -/
theorem Eval.transport_embedUB_run [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : MonadMorphism m n) [hφ : IsMonadMorphism m n φ]
    (eval : Eval m Stmt Ctx Ty) (stmt : Stmt) (ctx : Ctx) :
    (eval.embedUB.transport φ).run stmt ctx =
      ((eval.transport φ).embedUB).run stmt ctx :=
  Eval.transport_mapTy_run φ Silmaril.UB.ok eval stmt ctx

end Silmaril.Semantics.Evaluator
