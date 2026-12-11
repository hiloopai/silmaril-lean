module

public import Silmaril.Logic.Lem.Recursion.Source.Match.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Match

/-! # Equations and coverage for matched list inputs -/

public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core Directives

variable {ps : List String} {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Binding}
  {h : Header w s bs ps} {src : Binding} {a b : Ty ps.length}

namespace Cases

variable (c : Cases h src a b) {I : TypeModel} (M : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv ps.length)

theorem run_value (st : (M.reduct Hom.left).reduct w.data = Data.model)
    (li : (M.reduct Hom.left).reduct w.lists = Lists.model) (xs : List (Val δ a)) :
    (c.rules.select δ xs).body.run (M.reduct Hom.left) (h.sig.table (M.reduct Hom.right) δ)
      (c.rules.select δ xs).env = c.value M δ xs :=
  Proofs.run_value c M δ st li xs

open Silmaril.Logic.Lem.Pattern (Pat Includes Observations)

variable [Observations] (st : (M.reduct Hom.left).reduct w.data = Data.model)

theorem covers : Lem.Pattern.Covers (c.matrix M st) :=
  Proofs.covers c M st

/-- The winning arm is at its literal source index in either order. -/
theorem first_index (xs : List (Val δ a)) :
    Lem.Pattern.First (l := [(c.param, .list a)]) (a := .list a) δ ((emptyEnv δ).push (a := .list a) xs)
      xs (c.matrix M st) (c.index δ xs) (c.value M δ xs) :=
  Proofs.first_index c M δ st xs

theorem first (xs : List (Val δ a)) :
    ∃ i, Lem.Pattern.First (l := [(c.param, .list a)]) (a := .list a) δ ((emptyEnv δ).push (a := .list a) xs)
      xs (c.matrix M st) i (c.value M δ xs) :=
  ⟨_, c.first_index M δ st xs⟩

end Cases

theorem Cases.equation {I : TypeModel} {g : Group w.frag h.sig}
    {M : Model (w.frag.sum h.sig.fragment)} {i : Fin h.names.length}
    (c : Cases h src a (h.sig.cod i)) {e : .list a = h.sig.dom i}
    (st : (M.reduct Hom.left).reduct w.data = Data.model)
    (li : (M.reduct Hom.left).reduct w.lists = Lists.model) (hv : g.Valid M)
    (hc : g.rules i = e ▸ c.rules) (δ : TyEnv ps.length) (xs : List (Val δ a)) :
    M _ (.inr (.fn i)) δ (Cases.input e δ xs) = c.value M δ xs :=
  Proofs.cases_equation c st li hv hc δ xs

end Silmaril.Logic.Lem.Recursion.Source
