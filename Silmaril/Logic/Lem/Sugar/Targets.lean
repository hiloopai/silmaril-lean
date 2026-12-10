module

public import Silmaril.Logic.Lem.Sugar.Thms
public import Silmaril.Logic.Lem.ToHOL.Terms.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Terms

/-! # Relational values in the existing HOL and Isabelle/HOL term interpretations -/

public section
namespace Silmaril.Logic.Lem.Sugar.Expr
open Core Pattern

variable {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {n : Nat} {l : Locals n} {a : Ty n}
  (L : Library M) (δ : TyEnv n) (e : Expr M l a) (ρ : HOLLight.TypeValuation.{0})

open Silmaril.Logic.Lem.ToHOL in
theorem represents_eval_iff {s : Layout n} {b : Binding F s} {Δ : List HOLLight.Ty}
    {u : HOLLight.Tm} (h : Represents b Δ.length (e.lower L) u) (hc : Fits s.types l.ctx Δ)
    (ν : HOLLight.FreeEnv (b.model M δ) ρ) (η : HOLLight.BoundEnv (b.model M δ) ρ Δ)
    (z : HOLLight.Value (b.model M δ) ρ (ty s.types a)) :
    HOLLight.Eval (b.model M δ) ρ ν η u (ty s.types a) z ↔
      ∃ v, e.Denotes δ (pull b M δ ρ hc ν η) v ∧ z = encode T δ ρ (h.covers hc.covers) v := by
  simp only [h.eval_iff M δ ρ hc, ← lower_iff L δ e, exists_eq_left']

open ToIsabelle in
theorem isabelle_eval_iff {f : Frame F n} {k : Nat} (h : f.Fits k (e.lower L))
    (ν : HOLLight.FreeEnv (f.model M δ) ρ) {η : HOLLight.BoundEnv (f.model M δ) ρ (ctx f.types l.ctx)}
    {xs : Env δ l.ctx} (he : f.Related M δ ρ η xs) (v : Val δ a) :
    HOLLight.Eval (f.model M δ) ρ ν η h.checked.term (ty f.types a) (encode T δ ρ h.result v) ↔
      e.Denotes δ xs v :=
  (h.eval_iff ν he v).trans (eq_comm.trans (lower_iff L δ e xs v))

end Silmaril.Logic.Lem.Sugar.Expr
