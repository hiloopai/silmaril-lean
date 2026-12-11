module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Chain
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Chain
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

/-! # The original curry dependency survives any checked factorization of matches -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry

open Core
open scoped Shallow

noncomputable section
attribute [local irreducible] project

variable {F : Fragment} {u : Term F Fin.elim0 binary.body}

section HOL4
open HOL4.FromLem

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) {S : HOL4.Signature O}
  (dp : S.lookup (Basic.Product.comma (O := O)).key = some (Basic.Product.mkScheme B))
  (dc : S.lookup route.target = some (curryScheme B))
  (dt : S.lookup clientRoute.target = some (testScheme B))
  {N : HOL4.Model S} (std : @HOL4.FromLem.Standard _ (world false).types B N.families)
  {l : Directives.Inline.Templates F (world false).frag 0}
  {r : Directives.Inline.Templates F (symbols B (S := S)) 0}

theorem mixed_composition
    (c : Expanded (tested false) keepCurry (mixedTable [libraryRef B dc, equal B, mkPair B dp]) (testFields false) l r u)
    (same : letI := (world false).types
      ∀ x ∈ Lem.ToHOL.refs u, realizes l (world false).runtime r
        ((world false).runtime.reduct (Basic.Lowering.forget plan (world false) B S)) x) :
    Equation.check mixedSymbolEq (holImports B dp)
      [libraryStep B dp dc std, c.mixedStep (Development.adaptedModel (build false)).property std
        (clientUse B dt) (keys false).2.1.symm (xs := (testFields false).drop 4) same]
      (Lem.ToHOL.refs (holClaim B dt).term) := by
  have e := (holTest B dp dc).unique c.decoded
  simp only [Equation.check, Expanded.mixedStep, ← e]
  exact hol_ordered B dp dc dt std

-- A concrete factorization. The witness uses the routed operations.
example : (checkExpansion (tested false) keepCurry (mixedTable [libraryRef B dc, equal B, mkPair B dp])
    (testFields false) mixedSymbolEq (fun x => .global (x.map (Basic.Lowering.forget plan (world false) B S)))
    Term.global (holTest B dp dc).term).isSome := by lem_rfl

end HOL4

variable {l r : Directives.Inline.Templates F (world true).frag 0}

theorem inline_composition (K : @Model (world true).types (world true).frag)
    (c : Expanded (tested true) keepCurry (table true) (testFields true) l r u)
    (same : ∀ x ∈ Lem.ToHOL.refs u, realizes l (world true).runtime r (world true).runtime x) :
    Equation.check (world true).symbolEq [pairRef true]
      [isaLibraryStep K, c.inlineStep (Development.adaptedModel (build true)).property equality same
        ((binding _).representation K Fin.elim0) client_lookup]
      (binding (claimCert true).term).refs := by
  have e := congrArg (fun a => (binding a).refs) ((testCert true).unique c.decoded)
  simp only [Equation.check, Expanded.inlineStep]; erw [← e]
  exact isa_ordered K

example : (checkExpansion (tested true) keepCurry (table true) (testFields true) (world true).symbolEq
    Term.global Term.global (testCert true).term).isSome := by lem_rfl

end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry
