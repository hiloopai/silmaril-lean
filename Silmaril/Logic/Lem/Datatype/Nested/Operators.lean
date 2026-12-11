module

public import Silmaril.Logic.Lem.Datatype.Nested.Model
public import Silmaril.Logic.Lem.Datatype.Operators.Defs

/-! # Constructors and elimination at every nesting depth -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Family
open Core
variable (S : Family)

abbrev Tag := Fin S.layout.count
abbrev args (c : S.Tag) (j : Fin (S.layout.arity c)) := S.ty (S.layout.depth c j)
abbrev scheme (c : S.Tag) : Scheme := ⟨1, Ty.arrows (S.args c) (S.ty 1)⟩
abbrev Value (D : TypeModel) (δ : TyEnv 1) (n : Nat) := @Val 1 D δ (S.ty n)
abbrev Fields (D : TypeModel) (δ : TyEnv 1) := Slots S.layout (S.Value D δ)

/-- The existing method vocabulary at the original rank-one schemes. -/
inductive Symbol : Scheme → Type
  | op (c : S.Tag) {t} (m : Method (S.ty 1) (S.args c) t) : Symbol ⟨1, t⟩

def fragment : Fragment := ⟨S.Symbol⟩

namespace Realizes
variable {S} {D : TypeModel} (h : S.Realizes D) (δ : TyEnv 1)

def view (n : Nat) : S.Value D δ (n+1) ≃ Σ c, S.Fields D δ n c :=
  ((h.levels δ (n+1) (.param 0)).trans (node S.layout _ n)).trans
    (Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ => (h.levels δ _ (.param 0)).symm)

def make (n : Nat) (c : S.Tag) (xs : S.Fields D δ n c) : S.Value D δ (n+1) :=
  (h.view δ n).symm ⟨c, xs⟩

theorem view_make (n : Nat) (c : S.Tag) (xs : S.Fields D δ n c) :
    h.view δ n (h.make δ n c xs) = ⟨c, xs⟩ := (h.view δ n).apply_symm_apply _

theorem exhaustive (n : Nat) (x : S.Value D δ (n+1)) : ∃ c xs, x = h.make δ n c xs :=
  ⟨_, _, ((h.view δ n).symm_apply_apply x).symm⟩

theorem make_iff (n : Nat) (c k : S.Tag) (xs : S.Fields D δ n c) (ys : S.Fields D δ n k) :
    h.make δ n c xs = h.make δ n k ys ↔ c = k ∧ HEq xs ys := by
  rw [← (h.view δ n).injective.eq_iff, view_make, view_make, Sigma.mk.inj_iff]

/-- The top-level field types are precisely the curried Core scheme. -/
def ctor (c : S.Tag) : @Val _ D δ (S.scheme c).body :=
  Curried.curry δ _ _ (h.make δ 0 c)

theorem ctor_eq (c : S.Tag) (xs : S.Fields D δ 0 c) :
    Curried.uncurry δ (S.args c) (S.ty 1) (h.ctor δ c) xs = h.make δ 0 c xs :=
  Curried.uncurry_curry δ _ _ _ xs

def test (c : S.Tag) (x : S.Value D δ 1) := decide ((h.view δ 0 x).1 = c)

def select (c : S.Tag) (x : S.Value D δ 1) : S.Fields D δ 0 c :=
  let p := h.view δ 0 x
  if e : p.1 = c then e ▸ p.2 else fun j => ((S.args c j).denote δ).point

theorem test_make (c k : S.Tag) (xs : S.Fields D δ 0 c) :
    h.test δ k (h.make δ 0 c xs) = decide (c = k) := by rw [test, view_make]

theorem select_make (c : S.Tag) (xs : S.Fields D δ 0 c) :
    h.select δ c (h.make δ 0 c xs) = xs := by unfold select; rw [view_make]; simp

def model : Model S.fragment
  | _, .op c m, η => m.eval η (h.make η 0 c) (h.test η c) (h.select η c)

theorem model_ctor (c : S.Tag) : h.model _ (.op c .ctor) δ = h.ctor δ c := rfl

/-- The branching algebra can use the level of every child. -/
abbrev Branches (S : Family) (R : Nat → Type) :=
  ∀ n c, Slots S.layout R n c → R (n+1)

def recTree {R : Nat → Type} (base : (δ 0).carrier → R 0) (step : Branches S R) :
    {n : Nat} → Tree S.layout (δ 0).carrier n → R n
  | _, .value x => base x
  | _, .node c xs => step _ c (fun j => recTree base step (xs j))

def fold {R : Nat → Type} (base : (δ 0).carrier → R 0) (step : Branches S R)
    (n : Nat) (x : S.Value D δ n) : R n :=
  recTree δ base step (h.levels δ n (.param 0) x)

theorem fold_make {R : Nat → Type} (base : (δ 0).carrier → R 0) (step : Branches S R)
    (n : Nat) (c : S.Tag) (xs : S.Fields D δ n c) :
    h.fold δ base step (n+1) (h.make δ n c xs) = step n c (fun j => h.fold δ base step _ (xs j)) :=
  congrArg (recTree δ base step) ((h.levels δ (n+1) (.param 0)).apply_symm_apply
    (.node c (fun j => h.levels δ _ (.param 0) (xs j))))

end Realizes
end Silmaril.Logic.Lem.Datatype.Nested.Family
