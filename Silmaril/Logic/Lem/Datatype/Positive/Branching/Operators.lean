module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Model
public import Silmaril.Logic.Lem.Datatype.Operators.Identity.Defs

/-! # Curried constructors and pattern methods on the W-type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels
open Core
variable {H : Header} {G : Group H} {C : Description} (L : Labels G C)

abbrev Op (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i) :=
  Method (H.self ν i) (L.args ν i c)

inductive Sym : Scheme → Type
  | op (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i) {a} (m : L.Op ν i c a) : Sym ⟨H.params, a⟩

def fragment : Fragment := ⟨L.Sym⟩

variable {L}

def Sym.code : {s : Scheme} → L.Sym s → List Nat × Nat × Nat × Group.Action
  | _, .op ν i c m => (List.ofFn ν, i.val, c.val, Group.methodAction m)

theorem Sym.code_inj {s t} (x : L.Sym s) (y : L.Sym t) (e : s = t) (h : x.code = y.code) : HEq x y := by
  cases x; cases y; simp only [Sym.code, Prod.mk.injEq] at h
  cases List.ofFn_injective h.1; cases Fin.ext h.2.1; cases Fin.ext h.2.2.1
  cases eq_of_heq (Scheme.mk.inj e).2; cases eq_of_heq (Group.methodAction_inj h.2.2.2); rfl

instance {s} : DecidableEq (L.Sym s) := fun x y =>
  decidable_of_iff (x.code = y.code) ⟨fun h => eq_of_heq (x.code_inj y rfl h), congrArg Sym.code⟩

namespace Realizes
variable [Carriers C] [View C] {D : TypeModel} (h : L.Realizes D)

def model : Model L.fragment
  | _, .op ν i c m, δ => m.eval δ (h.make ν δ i c) (h.test ν δ i c) (h.select ν δ i c)

variable (ν : Sizes H.lengths) (i : H.Index) (c : G.Tag i) (δ : TyEnv H.params)

theorem ctor_eq (xs : Curried.Args δ (L.args ν i c)) :
    Curried.uncurry δ _ _ (h.model _ (.op ν i c .ctor) δ) xs = h.make ν δ i c xs :=
  Curried.uncurry_curry δ _ _ _ xs

theorem literal (hz : (G.layout i c).arity = 0) (x : Val δ (H.self ν i)) :
    h.test ν δ i c x = true ↔ x = h.model _ (.op ν i c (.literal hz)) δ := by
  change _ ↔ x = h.make ν δ i c _
  rw [h.match_iff]
  exact ⟨fun ht => ⟨ht, funext fun j => (j.cast hz).elim0⟩, And.left⟩

theorem payload (hn : (G.layout i c).arity ≠ 0) (x : Val δ (H.self ν i)) (y : Val δ (Payload.type (L.args ν i c))) :
    x = h.model _ (.op ν i c .make) δ y ↔
      h.model _ (.op ν i c .test) δ x = true ∧ h.model _ (.op ν i c .select) δ x = y :=
  (h.match_iff ν δ i c _ x).trans (and_congr Iff.rfl (Payload.eq_decode _ _ hn _ _))

end Realizes
end Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels
