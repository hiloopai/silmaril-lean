module

public import Silmaril.Logic.Lem.Library.Basic.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Equality
public import Silmaril.Logic.Lem.ToIsabelle.Basic.PairBy

public section

/-! # Native terms for the resolved Basic_classes operations -/

namespace Silmaril.Logic.Lem.ToIsabelle.Basic

open Core
open HOLLight (Carrier Eval Value)
open Library.Basic (Op)

universe u

variable {v : Elaboration.Frame} {n : Nat}

/-- Resolve the witness of realization at the exact canonical symbol. -/
theorem atSymbol {o : Op} {c : v.frag.Const o.scheme} (h : o.Realized v)
    (found : v.lookup o.key = some ⟨o.scheme, c⟩) (δ : TyEnv o.scheme.arity) :
    o.Law δ (v.runtime o.scheme c δ) := by
  obtain ⟨c', k, law⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (k.symm.trans found))).2
  exact law δ

variable (c : v.frag.Const Op.structural.scheme) (σ : Fin 1 → Ty n)
  (h : Op.structural.Realized v) (found : v.lookup Op.structural.key = some ⟨Op.structural.scheme, c⟩)

include h found in
/-- Transport the entire function, including higher-order uses. The
assignment and its representation are chosen separately at every use. -/
theorem installed_eval {l : Lem.ToHOL.Layout n} {δ : TyEnv n} {N : HOLLight.Model.{u} l.sig}
    {Γ : List HOLLight.Ty} (e : Lem.ToHOL.AtomEquiv v.types l δ N)
    (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ) (η : HOLLight.BoundEnv N ρ Γ)
    (covers : Lem.ToHOL.Covers l.types (Library.Basic.cmpTy (σ 0))) :
    letI := v.types
    let r : Ref v.frag n := ⟨Op.structural.scheme, c, σ⟩
    Eval N ρ ν η (.const (.eq (Lem.ToHOL.ty l.types (σ 0))))
      (Lem.ToHOL.ty l.types r.type) (e.encode ρ _ covers (r.eval v.runtime δ)) :=
  (eqConst_iff e ρ ν η covers _).mpr (atSymbol h found (fun j => @Ty.denote _ v.types δ (σ j)))

include h found in
/-- Drop the slot for the outer comparison. Both compilers quantify
over all type assignments and locals in the designated interpretation. -/
theorem installed_compare {d : Nat} {γ : Ctx n d} (x y : Term v.frag γ (σ 0)) :
    let cmp : Term v.frag γ (Library.Basic.cmpTy (σ 0)) := .global ⟨Op.structural.scheme, c, σ⟩
    (translate ((cmp.app x).app y).close).holds (expand ⟨v.types, v.runtime⟩) ↔
      family.holds ⟨v.types, v.runtime⟩ (comparison x y) :=
  compare_iff v.runtime _ _ _ (fun δ _ => atSymbol h found (fun j => @Ty.denote _ v.types δ (σ j)))

open Isabelle.HOL.Native.Product (predTy)

variable {T : TypeModel} (δ : TyEnv 2) {sig : HOLLight.Signature} {Γ : List HOLLight.Ty}
  {N : HOLLight.Model.{u} sig} {ρ : HOLLight.TypeValuation.{u}}
  {ν : HOLLight.FreeEnv N ρ} {η : HOLLight.BoundEnv N ρ Γ} {C D : HOLLight.Ty}
  (hc : C.WellFormed sig.tyOps) (hd : D.WellFormed sig.tyOps)
  (i : (δ 0).carrier ↪ (Value N ρ C).val) (j : (δ 1).carrier ↪ (Value N ρ D).val)
  {s t x y : HOLLight.Tm} {f : Value N ρ (cmpTy C)} {g : Value N ρ (cmpTy D)}
  {a : (δ 0).carrier → (δ 0).carrier → Bool} {b : (δ 1).carrier → (δ 1).carrier → Bool}
  {p q : (δ 0).carrier × (δ 1).carrier}

/-- The explicit componentwise algorithm agrees with the Core body.
The prover policy deliberately leaves the name `pairEqualBy` unavailable.
Neither of the supplied comparators has to recognize equality. -/
theorem pairBy_eval
    (hf : ∀ x y, f (i x) (i y) = .up (a x y)) (hg : ∀ x y, g (j x) (j y) = .up (b x y))
    (hs : Eval N ρ ν η s (cmpTy C) f) (ht : Eval N ρ ν η t (cmpTy D) g)
    (hx : Eval N ρ ν η x (predTy C D) (pairEmbedding i j p))
    (hy : Eval N ρ ν η y (predTy C D) (pairEmbedding i j q)) :
    Eval N ρ ν η (.app (.app (.app (.app (pairByQuote.{u} (Γ := Γ) hc hd).term s) t) x) y)
      .bool (.up (Library.Basic.pairBy.value (@Data.model T) δ a b p q)) := by
  have ev := (((((pairByQuote hc hd).eval N ρ ν η).app hs).app ht).app hx).app hy
  have e := Carrier.bool_ext.{u} ((Bool.and_eq_true ..).to_iff.trans (Library.Basic.pairBy_law (D := T) δ a b p q).symm)
  exact (congrArg (Eval N ρ ν η _ .bool) ((pairBy_value _ _ i j hf hg p q).trans e)).mp ev

end Silmaril.Logic.Lem.ToIsabelle.Basic
