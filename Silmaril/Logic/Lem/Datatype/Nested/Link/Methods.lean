module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Thms
public import Silmaril.Logic.Lem.Datatype.Operators.Transport

/-! # The common nominal methods at iterated unary types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Family
open Core
variable {S : Family} {D : TypeModel}

def Symbol.code : {s : Scheme} → S.Symbol s → S.Tag × Group.Action
  | _, .op c o => (c, Group.methodAction o)

theorem Symbol.code_inj {s} {x y : S.Symbol s} (h : x.code = y.code) : x = y := by
  cases x; cases y
  obtain ⟨rfl, e⟩ := Prod.mk.inj h
  cases eq_of_heq (Group.methodAction_inj e); rfl

def symbolEq (S : Family) : S.fragment.SymbolEq := .ofDecidable fun _ x y =>
  decidable_of_iff (Symbol.code x = Symbol.code y) ⟨Symbol.code_inj, congrArg Symbol.code⟩

abbrev Op (S : Family) (c : S.Tag) := Method (S.ty 1) (S.args c)

namespace Realizes
variable (h : S.Realizes D) (δ : TyEnv 1) (c : S.Tag)

theorem fromOut {a} (o : S.Op c a) :
    h.model _ (.op c o) δ = Method.fromOut δ (S.ty 1) S.args (h.view δ 0) c o := rfl

theorem match_iff (x : S.Value D δ 1) (xs : S.Fields D δ 0 c) :
    x = h.make δ 0 c xs ↔ h.test δ c x = true ∧ h.select δ c x = xs := by
  obtain ⟨k, ys, rfl⟩ := h.exhaustive δ 0 x
  rw [make_iff, test_make, decide_eq_true_eq]
  by_cases e : k = c <;> (try subst k) <;> simp_all [select_make]

variable {h} {F : Fragment} {M : Model F} (f : Pattern.Includes M h.model)
  {n d : Nat} {Γ : Ctx n d} (σ : Fin 1 → Ty n)

def useOp {a} (m : S.Op c a) : Term F Γ (a.subst σ) :=
  .global ⟨_, f.hom _ (.op c m), σ⟩

end Realizes
end Silmaril.Logic.Lem.Datatype.Nested.Family
