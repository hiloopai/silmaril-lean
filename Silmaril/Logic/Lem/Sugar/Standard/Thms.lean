module

public import Silmaril.Logic.Lem.Sugar.Standard.Defs
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Logic.Lem.Elaboration.Shape.Thms
import Silmaril.Proofs.Logic.Lem.Sugar.Standard.Grouping

/-! # The original source rules with additional unnamed symbols -/

public section
namespace Silmaril.Logic.Lem.Sugar.Standard
open Core Elaboration

/-- Adjoining unnamed primitives leaves the expression and premise rules unchanged. -/
theorem governed_extendBasis {r : Rules} {a : Adapter.Profile} (b : (D : TypeModel) → Basis D)
    (h : Adapter.Governed a r) : Adapter.Governed a (extendBasis b r) := h

/-- In particular, `Adapter.origin_of_governed` and `Meaning.transport`
apply to incomplete cases, including in later files. -/
theorem governed {t} (p : Lem.Standard.Prepared t) (b : (D : TypeModel) → Basis D) :
    Adapter.Governed p.sugar (rules p b) := governed_extendBasis b p.governsSugar

section
variable {t : Surface.Target} (p : Lem.Standard.Prepared t) (b : (D : TypeModel) → Basis D)
  (miss : (b p.types).frag.Const arbitraryScheme) {r : Rules}
  (i : Component (rules p b) r p.types) (host : Hooks (some r) p.types)

/-- The file linker retains the host's planning, inference and keyed
installation functions, including those from other library adapters. -/
theorem completeDo_declarations :
    (completeDo p b miss i host).plan = host.plan ∧
    (completeDo p b miss i host).propose = host.propose ∧
    (completeDo p b miss i host).runInstallKeys = host.runInstallKeys := ⟨rfl, rfl, rfl⟩

/-- Every other expression uses the host's dispatch with the same
callback, so nested do blocks can still use the completion. -/
theorem completeDo_other {w : World} {hr hd ns ps go ls Γ δ} {src : Surface.Expr} {hint group}
    (other : isDo src = false) :
    (completeDo p b miss i host).runGroup w hr hd ns ps go ls Γ δ src hint group =
      host.runGroup w hr hd ns ps go ls Γ δ src hint group := by
  simp only [Hooks.runGroup, KeyExpressionHook.withoutGroup, Hooks.runExpression,
    completeDo, other, Bool.false_eq_true, ↓reduceIte]

end

/-- For any expression hook, a checked do block has the exact requested
source grouping and its lowering is the result type. -/
theorem doAgreement {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {δ : Shape.Locals Γ} {hook : GroupExpressionHook w} {fuel s m bs r hint key}
    {u : Synth w ns ps ls Γ (.doBlock m bs r)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨s,.doBlock m bs r⟩ hint (some key) = .ok u) :
    TupleShape.Valid key ∧ TupleShape.lower key = u.1 ∧ Shape.Grouping w ns ps ls Γ δ (.doBlock m bs r) key :=
  synthGroup_expected ok (fun _ => rfl)

/-- Every element of a set display agrees with the requested element
key, even if the hook supplied the term or the display is a singleton. -/
theorem setAgreement {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {δ : Shape.Locals Γ} {hook : GroupExpressionHook w} {fuel s es hint a}
    {u : Synth w ns ps ls Γ (.set es)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨s,.set es⟩ hint (some (Sets.ty a)) = .ok u) :
    TupleShape.Valid a ∧ u.1 = Sets.ty (TupleShape.lower a) ∧
      ∀ i, Shape.Grouping w ns ps ls Γ δ (es.get i).val a := Proofs.setAgreement ok

/-- Even a delegated comprehension must agree with the requested key.
For an ambiguous carrier, `Shape.Grouping.comprehension_element` recovers
the derivation at the original element and each preceding restriction. -/
theorem comprehensionAgreement {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {δ : Shape.Locals Γ} {hook : GroupExpressionHook w} {fuel s isList elem bs pred hint key}
    {u : Synth w ns ps ls Γ (.comprehension isList elem bs pred)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨s,.comprehension isList elem bs pred⟩ hint (some key) = .ok u) :
    TupleShape.Valid key ∧ TupleShape.lower key = u.1 ∧
      Shape.Grouping w ns ps ls Γ δ (.comprehension isList elem bs pred) key :=
  synthGroup_expected ok (fun _ => rfl)

end Silmaril.Logic.Lem.Sugar.Standard
