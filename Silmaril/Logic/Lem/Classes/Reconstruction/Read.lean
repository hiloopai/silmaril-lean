module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Reading constrained symbols from original syntax and a checked term -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction
open Core Lem.Reconstruction.Expression
open Elaboration (World Namespace)

variable {F : Fragment} {s : Scheme} {n d : Nat} {Γ : Ctx n d}

/-- Keep every selected factory and local leaf. A missing dictionary
is an error even if an earlier candidate would have been usable. -/
def arguments? (b : Bindings Γ) (rs : List (Entry F)) (depth : Nat)
    (u : Symbol F s) (σ : Fin s.arity → Ty n) :
    Option {ds : Arguments b u σ // ∀ i, Selected rs (ds.tree i)} := do
  let atGoal (g : Goal n) : Option {e : Evidence F g //
      Selected rs e ∧ ∀ p ∈ e.requirements, (b p).isSome} :=
    match h : resolve rs depth g with
    | .found e =>
      if ok : ∀ p ∈ e.requirements, (b p).isSome then some ⟨e, resolve_selected h, ok⟩ else none
    | _ => none
  let ps ← collect fun i => atGoal (u.signature.goals σ i)
  return ⟨⟨fun i => (ps i).val, fun i => (ps i).property.2⟩, fun i => (ps i).property.1⟩

/-- When the plain type leaves a parameter undetermined, try the
sole rigid parameter of the caller. Each required class must have a
typed slot at that parameter. This only proposes a substitution. -/
def localArgument? (b : Bindings Γ) (u : Symbol F s) (a : Ty n) :
    Option {σ : Fin s.arity → Ty n // s.body.subst σ = a} := do
  guard (s.arity == 1 && n == 1 && !u.needs.isEmpty)
  let i ← (List.finRange n).head?
  guard (u.needs.all fun p => (b ⟨p.cls, i⟩).isSome)
  let σ := fun _ : Fin s.arity => Ty.param i
  if eq : s.body.subst σ = a then some ⟨σ, eq⟩ else none

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {p : Surface.Path}

def Reference.propose (r : Reference w ctx ns ps ls Γ p) (h : r.Separate)
    (found : ctx.names w r.key = some ⟨r.scheme, r.symbol⟩)
    (eq : r.scheme.body.subst r.args = a) (t : Term w.frag Γ a) :
    Option (Read.Proposal w (X := Form w ctx ns ps) code ready ⟨ls, Γ, .ident p, a⟩ t) := by
  subst a
  exact (Read.same? w (r.dicts.code w.data) t).map fun e =>
    ⟨0, Fin.elim0, .ref r h, fun i => i.elim0, e.down, found⟩

/-- The type of the exact head term guides specialization. It cannot
choose the evidence. Recheck the whole head including factory identity. -/
def proposer (w : World) (ctx : Adapter.Context) (ns : Namespace) (depth := 128) :
    Read.Proposer w (X := Form w ctx ns ps) code ready
  | ⟨ls, Γ, .ident p, a⟩, t => do
    if free : ls.finIdxOf? p.root.val = none then
      let .ok ⟨k, hk⟩ := ns.resolve p.root.span (Elaboration.components p) | none
      let some ⟨⟨s, u⟩, found⟩ := (ctx.names w k).attach | none
      if needs : u.needs ≠ [] then
        let slots := Adapter.dictionaries ls Γ
        let some ⟨σ, eq⟩ := (Elaboration.arguments s a p.root.span).toOption <|> localArgument? slots u a | none
        if hc : Adapter.clearCall u σ then
          let some ⟨rs, installed⟩ := Adapter.load w ctx.factories | none
          let some ⟨ds, selected⟩ := arguments? slots rs depth u σ | none
          let r : Reference w ctx ns ps ls Γ p :=
            ⟨k, free, hk, s, u, Adapter.Context.exposes found, needs, σ, rs, installed, ds⟩
          r.propose ⟨hc, selected⟩ found eq t
        else none
      else none
    else none
  | _, _ => none

end Silmaril.Logic.Lem.Classes.Reconstruction
