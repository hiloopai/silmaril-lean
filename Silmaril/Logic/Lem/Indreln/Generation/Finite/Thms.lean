module

public import Silmaril.Logic.Lem.Indreln.Generation.Finite.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Search.Thms
public import Silmaril.Logic.Lem.Indreln.Compile.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Finite

/-! # Exact execution on finite sets of rule instances, including cycles -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Finite

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel} {δ : TyEnv n}
  {B : Block F σ}

def bools (t : Ty n) (h : t = .bool) : List (@Val n T δ t) := h.symm ▸ [false, true]

theorem mem_bools (t : Ty n) (h : t = .bool) (x : @Val n T δ t) : x ∈ bools t h := by
  subst t
  exact (show ∀ b : Bool, b ∈ [false, true] from by decide) x

def boolEnvs {k : Nat} (ts : Ctx n k) (hb : ∀ j, ts j = .bool) : List (@Env n k T δ ts) :=
  combinations fun j => bools _ (hb j)

theorem mem_boolEnvs {k : Nat} (ts : Ctx n k) (hb : ∀ j, ts j = .bool) (ρ : @Env n k T δ ts) :
    ρ ∈ boolEnvs ts hb :=
  (mem_combinations _ ρ).mpr fun _ => mem_bools _ _ _

def assignments (h : Small B) (δ : TyEnv n) : Assignments T δ B where
  rows k := boolEnvs _ (h k).2
  full _ ρ := mem_boolEnvs _ _ ρ

variable (M : Model F) (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)

include hc in
theorem table_iff (a : Assignments T δ B) (eqs : EqualArgs T σ δ) (i : Fin m) (xs : Args T σ δ i) :
    (⟨i, xs⟩ : Fact T σ δ) ∈ table M a eqs ↔ xs ∈ B.denotes M δ i :=
  Proofs.table_iff M a hc eqs i xs

include hc in
theorem model_eq (assign : ∀ ν, Assignments T ν B) (eqs : ∀ ν, EqualArgs T σ ν) :
    model M assign eqs = (Compile.definitions B).model (Compile.model M) :=
  Proofs.model_eq M hc assign eqs

end Silmaril.Logic.Lem.Indreln.Generation.Finite
