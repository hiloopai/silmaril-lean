module

public import Silmaril.Semantics.SQLite.SQL.Symbol.Defs

/-! # Functor laws for `Callable`

Each `map` satisfies the functor laws (identity and composition). `mapBuiltin`
and `mapUser` commute: mapping built-ins then user-defined gives the same
result as mapping user-defined then built-ins. -/

@[expose] public section

namespace Silmaril.SQLite.SQL.Callable

variable {B B₁ B₂ B₃ U U₁ U₂ U₃ : Type}

-- ============================================================
-- § 1. Combined map laws
-- ============================================================

theorem map_id : ∀ (c : Callable B U), c.map id id = c
  | .builtin _ => rfl
  | .user _ => rfl

theorem map_comp (fb : B₁ → B₂) (gb : B₂ → B₃) (fu : U₁ → U₂) (gu : U₂ → U₃) :
    ∀ (c : Callable B₁ U₁), (c.map fb fu).map gb gu = c.map (gb ∘ fb) (gu ∘ fu)
  | .builtin _ => rfl
  | .user _ => rfl

-- ============================================================
-- § 2. Component map laws
-- ============================================================

theorem mapBuiltin_id : ∀ (c : Callable B U), c.mapBuiltin id = c
  | .builtin _ => rfl
  | .user _ => rfl

theorem mapUser_id : ∀ (c : Callable B U), c.mapUser id = c
  | .builtin _ => rfl
  | .user _ => rfl

theorem mapBuiltin_comp (f : B₁ → B₂) (g : B₂ → B₃) :
    ∀ (c : Callable B₁ U), (c.mapBuiltin f).mapBuiltin g = c.mapBuiltin (g ∘ f)
  | .builtin _ => rfl
  | .user _ => rfl

theorem mapUser_comp (f : U₁ → U₂) (g : U₂ → U₃) :
    ∀ (c : Callable B U₁), (c.mapUser f).mapUser g = c.mapUser (g ∘ f)
  | .builtin _ => rfl
  | .user _ => rfl

-- ============================================================
-- § 3. Commutativity and decomposition
-- ============================================================

/-- `mapBuiltin` and `mapUser` commute. -/
theorem mapBuiltin_mapUser_comm (fb : B₁ → B₂) (fu : U₁ → U₂) :
    ∀ (c : Callable B₁ U₁), (c.mapBuiltin fb).mapUser fu = (c.mapUser fu).mapBuiltin fb
  | .builtin _ => rfl
  | .user _ => rfl

/-- `map` is equivalent to composing `mapBuiltin` and `mapUser`. -/
theorem map_eq_mapBuiltin_mapUser (fb : B₁ → B₂) (fu : U₁ → U₂) :
    ∀ (c : Callable B₁ U₁), c.map fb fu = (c.mapBuiltin fb).mapUser fu
  | .builtin _ => rfl
  | .user _ => rfl

-- ============================================================
-- § 4. Round-trips
-- ============================================================

theorem toBuiltin?_builtin (b : B) :
    (Callable.builtin (User := U) b).toBuiltin? = some b := rfl

theorem toBuiltin?_user (u : U) :
    (Callable.user (Builtin := B) u).toBuiltin? = none := rfl

theorem toUser?_user (u : U) :
    (Callable.user (Builtin := B) u).toUser? = some u := rfl

theorem toUser?_builtin (b : B) :
    (Callable.builtin (User := U) b).toUser? = none := rfl

end Silmaril.SQLite.SQL.Callable
