module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Isabelle
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Chain.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

/-! # Dependencies of both native curry instances, matches and its assertion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry

open scoped Shallow

noncomputable section

attribute [local irreducible] project

section HOL4

open HOL4.FromLem Basic.Lowering

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) {S : HOL4.Signature O}
  (dp : S.lookup (Basic.Product.comma (O := O)).key = some (Basic.Product.mkScheme B))
  (dc : S.lookup route.target = some (curryScheme B))
  (dt : S.lookup clientRoute.target = some (testScheme B))
  {N : HOL4.Model S} (std : @HOL4.FromLem.Standard _ (world false).types B N.families)

def libraryStep := (holCurry B dp).mixedStep (Development.adaptedModel (build false)).property std
  (libraryUse B dc) (keys false).1.symm (xs := (curryFields false).drop 4)

def distinctStep := (holDistinct B dp).mixedStep (Development.adaptedModel (build false)).property std
  (libraryUse B dc) (keys false).1.symm (xs := (curryFields false (σ := distinctArgs)).drop 4)

def clientStep := (holTest B dp dc).mixedStep (Development.adaptedModel (build false)).property std
  (clientUse B dt) (keys false).2.1.symm (xs := (testFields false).drop 4)

def holSteps := [libraryStep B dp dc std, clientStep B dp dc dt std]
def holImports := [equal B, mkPair B dp]

theorem hol_ordered : Equation.check mixedSymbolEq (holImports B dp) (holSteps B dp dc dt std)
    (Lem.ToHOL.refs (holClaim B dt).term) := by lem_rfl

theorem hol_all_ordered : Equation.check mixedSymbolEq (mkPair B dp distinctArgs :: holImports B dp)
    (distinctStep B dp dc std :: holSteps B dp dc dt std) (Lem.ToHOL.refs (holClaim B dt).term) := by lem_rfl

theorem hol_wrong_instance : Equation.check mixedSymbolEq (mkPair B dp distinctArgs :: holImports B dp)
    [distinctStep B dp dc std, clientStep B dp dc dt std] (Lem.ToHOL.refs (holClaim B dt).term) = false := by lem_rfl

theorem hol_forward_rejected : Equation.check mixedSymbolEq (holImports B dp) (holSteps B dp dc dt std).reverse
    (Lem.ToHOL.refs (holClaim B dt).term) = false := by lem_rfl

end HOL4

section Isabelle

variable (K : @Core.Model (world true).types (world true).frag)

-- These rows use the same noncomputable world as equality. Mark them
-- explicitly to avoid unfolding the link during code generation.
noncomputable def isaLibraryStep := (curryCert true).inlineStep (Development.adaptedModel (build true)).property equality
  ((binding _).representation K Fin.elim0) library_lookup

noncomputable def isaDistinctStep := (distinctCert true).inlineStep (Development.adaptedModel (build true)).property equality
  ((binding _).representation K Fin.elim0) (by lem_rfl)

noncomputable def isaClientStep := (testCert true).inlineStep (Development.adaptedModel (build true)).property equality
  ((binding _).representation K Fin.elim0) client_lookup

noncomputable def isaSteps := [isaLibraryStep K, isaClientStep K]

theorem isa_ordered : Equation.check (world true).symbolEq [pairRef true] (isaSteps K)
    (binding (claimCert true).term).refs := by lem_rfl

theorem isa_all_ordered : Equation.check (world true).symbolEq [pairRef true distinctArgs, pairRef true]
    (isaDistinctStep K :: isaSteps K) (binding (claimCert true).term).refs := by lem_rfl

theorem isa_wrong_instance : Equation.check (world true).symbolEq [pairRef true distinctArgs, pairRef true]
    [isaDistinctStep K, isaClientStep K] (binding (claimCert true).term).refs = false := by lem_rfl

theorem isa_forward_rejected : Equation.check (world true).symbolEq [pairRef true] (isaSteps K).reverse
    (binding (claimCert true).term).refs = false := by lem_rfl

theorem distinct_pair_model : agrees operations (pairRef true distinctArgs) := by lem_rfl
theorem distinct_library_model : agrees operations (curryRef true distinctArgs) := by lem_rfl

end Isabelle
end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry
