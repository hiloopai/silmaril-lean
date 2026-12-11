module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Defs

/-! # Saved comparison methods at their complete schemes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Comparison
open Core Datatype
open scoped Core

abbrev ord {n} : Ty n := .named Directives.Linker.OrderingTokens.head Adapter.anchor (fun _ => .bool)
abbrev comp {n} (a b : Ty n) := Ty.arr a (.arr b ord)
abbrev V (w : Elaboration.World) (t : Ty 0) := @Val _ w.types Fin.elim0 t
abbrev O (w : Elaboration.World) := V w orderingType
abbrev assign (w : Elaboration.World) {n} (σ : Fin n → Ty 0) : TyEnv n :=
  fun i => @Ty.denote _ w.types Fin.elim0 (σ i)

variable {w : Elaboration.World} {d : Nat}

def cond {n} {Γ : Ctx n d} {a} (p : Term w.frag Γ .bool) (x y : Term w.frag Γ a) : Term w.frag Γ a :=
  lem_app% ((Data.cond a).map w.data) [p, x, y]

/-- Store the canonical lookup and agreement on every assignment, including phantom parameters. -/
structure Match (k : Elaboration.Key) {a : Scheme} (b : Elaboration.Body w.frag a) where
  sym : w.frag.Const a
  found : w.lookup k = some ⟨a, sym⟩
  agrees : ∀ δ, w.runtime _ sym δ = @Term.value _ w.types _ _ w.runtime b δ

def match? (k : Elaboration.Key) {a : Scheme} (b : Elaboration.Body w.frag a) : Option (Match k b) := do
  let ⟨s, z, found, term, law⟩ ← w.bodyAt k
  (if h : s = a then by
    subst s
    exact (Directives.Linker.compareBodiesWith w.symbolEq term b).map fun ok =>
      ⟨z, found, fun δ => (law δ).trans (congrFun (ok.down w.types w.runtime) δ)⟩
  else none)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Comparison
