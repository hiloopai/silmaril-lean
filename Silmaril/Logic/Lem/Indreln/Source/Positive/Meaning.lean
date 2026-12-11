module

public import Silmaril.Logic.Lem.Indreln.Source.Positive.Defs

/-! # Source closure with an arbitrary candidate and earlier interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Positive
open Core Reconstruction.Expression
open Elaboration (World Namespace)

variable {w : World} {ns : Namespace} {ps : List String} {ms : List Surface.Relation}
  {rs : List Surface.Rule} {σ : Signature ps.length ms.length}
  {ann : Surface.TypeNode → Ty ps.length → Prop} {X : Forms ps} {code : Handler X (Site.Code w.frag)}
  {r : Surface.Rule} (u : RuleTree w ns ps ms σ ann X r) (g : Group w ns ps ms rs σ ann X code)
  {T : TypeModel} (M : Model w.frag) (δ : TyEnv ps.length) (μ : Handler X (Site.Value δ))

/-- Bind the actual candidate, not a previous interpretation of a
similarly named global. The rule variables range independently. -/
noncomputable def RuleTree.env (Y : Relations T σ δ) (ρ : Env δ u.locals) : Env δ (ctx σ u.locals) :=
  toSource (width ms r) (Binders.extend (characteristic Y) ρ)

def RuleTree.enabled (Y : Relations T σ δ) (ρ : Env δ u.locals) : Prop :=
  u.premise.denote M δ μ (u.env δ Y ρ) = true

noncomputable def RuleTree.result (Y : Relations T σ δ) (ρ : Env δ u.locals) : Fact T σ δ :=
  ⟨u.member, fun j => (u.args j).denote M δ μ (u.env δ Y ρ)⟩

/-- One implication per written rule and local assignment. This does
not use emission, Horn decomposition or a bound on derivations. -/
def Group.Closed (Y : Relations T σ δ) : Prop :=
  ∀ k ρ, (g.rule k).enabled M δ μ Y ρ → ((g.rule k).result M δ μ Y ρ).holds Y

/-- Laws about earlier operations and their typed operands only.
The relation being defined is absent from the earlier signature. -/
def Group.Agrees (ok : Condition X w.frag) : Prop :=
  M.reduct w.data = Data.model ∧ M.reduct w.lists = Lists.model ∧
    Realizes M δ code ok μ ∧ g.Meets ok

end Silmaril.Logic.Lem.Indreln.Source.Positive
