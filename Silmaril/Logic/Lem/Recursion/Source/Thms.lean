module

public import Silmaril.Logic.Lem.Recursion.Source.Check
public import Silmaril.Logic.Lem.Recursion.Source.Match.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Source

/-! # Meaning and preservation at a recursive declaration -/

public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core

variable {I : TypeModel} {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Binding} {ps : List String}

theorem Header.fresh (h : Header w s bs ps) (k c) (hc : h.lookup k = some c) : w.lookup k = none :=
  Proofs.fresh h k c hc

theorem Header.unique_key (h : Header w s bs ps) (k l c)
    (hc : h.lookup k = some c) (hd : h.lookup l = some c) : k = l :=
  Proofs.unique_key h k l c hc hd

/-- Recover the source equation from any validating expansion, including
the one returned by the whole-file soundness theorem. -/
theorem Row.equation {h : Header w s bs ps} {g : Group w.frag h.sig}
    {M : Model (w.frag.sum h.sig.fragment)} {i : Fin h.names.length} {src : Binding}
    {p : Pattern (h.sig.dom i)} (r : Row h src p (h.sig.cod i))
    (std : (M.reduct Hom.left).reduct w.data = Data.model) (valid : g.Valid M)
    (hc : r.clause ∈ (g.rules i).clauses) (δ : TyEnv ps.length) (ρ : Env δ p.ctx) :
    M _ (.inr (.fn i)) δ (p.term.eval builtinModel δ ρ) = r.rhs.term.eval M δ ρ :=
  Proofs.equation r std valid hc δ ρ

namespace Accepted

variable (q : Accepted w s bs ps)

theorem lookup (i : Fin q.header.names.length) :
    q.world.lookup (s.key (q.header.names.get i)) = some (q.header.entry i) :=
  Proofs.lookup q i

theorem reduct : Model.reduct Hom.left (@Elaboration.World.model q.world I) = w.model := rfl

/-- Every original clause is accounted for, with a derivation in the
installed world and an equation at every pattern environment. -/
theorem defines {src : Binding} (h : src ∈ bs) : q.Defines src :=
  Proofs.defines q h

/-- Strictly structural groups have exactly their original meaning. -/
theorem expand_structural (M : Model w.frag) (h : q.group.structural = true) :
    q.expand M = q.group.checkedExtend h M :=
  (q.expand_eq M).trans (q.group.checkedExtend_eq h M).symm

/-- Use this with the HOL4 or Isabelle/HOL transfer theorems. -/
theorem valid : q.group.Valid (@Elaboration.World.model q.world I) :=
  q.expand_valid w.model

theorem runtime_valid : @Group.Valid w.types _ _ _ _ q.group q.world.runtime :=
  @Accepted.expand_valid _ _ _ _ w.types q w.runtime

theorem unique (M : Model (w.frag.sum q.header.sig.fragment))
    (old : M.reduct Hom.left = w.model) (hv : q.group.Valid M) : M = q.world.model :=
  (q.group.extend_unique M _ _ old hv).trans (q.expand_eq w.model).symm

end Accepted
end Silmaril.Logic.Lem.Recursion.Source
