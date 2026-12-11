module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Source
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.HOL4
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

/-! # Resolved HOL4 signatures and the uses in the three decoded terms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry

open HOL4.FromLem
open Basic.Lowering
open scoped Shallow

def route : Mapping.Route := ⟨curryKey, ⟨"lem_function", "curry"⟩, .generated⟩
def clientRoute : Mapping.Route := ⟨testKey, ⟨"client", "matches"⟩, .generated⟩
def plan : Mapping.Plan := ⟨[route, clientRoute], by decide⟩

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O)

def curryScheme := HOL4.FromLem.scheme B scheme (by change ∀ i : Fin 3, i ∈ [0,1,2,0,1,2]; decide)
def testScheme := HOL4.FromLem.scheme B binary (fun i => i.elim0)

variable {S : HOL4.Signature O}
  (dp : S.lookup (Basic.Product.comma (O := O)).key = some (Basic.Product.mkScheme B))
  (dc : S.lookup route.target = some (curryScheme B))
  (dt : S.lookup clientRoute.target = some (testScheme B))

noncomputable section

attribute [local irreducible] project

abbrev symbols := fragment plan (world false) B S

def libraryUse : Mapping.Visible plan (world false) B S scheme :=
  ⟨(curry false).symbol, route, .head _, (congrArg _ (keys false).1.symm).trans (curry false).found,
    (curryScheme B).covers, dc⟩

def clientUse : Mapping.Visible plan (world false) B S binary :=
  ⟨(test false).symbol, clientRoute, .tail _ (.head _), (congrArg _ (keys false).2.1.symm).trans (test false).found,
    (testScheme B).covers, dt⟩

def mkPair (σ := args) : Core.Ref (symbols B (S := S)) 0 := ⟨_, .pair dp, fun i => σ i.castSucc⟩
def equal : Core.Ref (symbols B (S := S)) 0 := ⟨_, .equality _ (found false), fun _ => bits⟩
def libraryRef : Core.Ref (symbols B (S := S)) 0 := ⟨_, .named (libraryUse B dc), args⟩
def clientRef : Core.Ref (symbols B (S := S)) 0 := ⟨_, .named (clientUse B dt), Fin.elim0⟩

def holCheck {a} (s : Subject (build false) a) (retain : Selection)
    (rs : List (Core.Ref (symbols B (S := S)) 0)) (xs : Fields) (expand := false) :=
  validateSymbols s retain (mixedTable rs) (forget plan (world false) B S) xs expand

def holCurry := (holCheck B (curried false) (retain false) [mkPair B dp] (curryFields false)).get (by lem_rfl)
def holDistinct := (holCheck B (curried false distinctArgs) (retain false)
  [mkPair B dp distinctArgs] (curryFields false (σ := distinctArgs))).get (by lem_rfl)
def holTest := (holCheck B (tested false) keepCurry [libraryRef B dc, equal B, mkPair B dp]
  (testFields false) (expand := true)).get (by lem_rfl)
def holClaim := (holCheck B (.claim (claim false)) keepTest [clientRef B dt] (claimFields false)).get (by lem_rfl)

theorem curry_uses : Lem.ToHOL.refs (holCurry B dp).term = [mkPair B dp] := by lem_rfl
theorem test_uses : Lem.ToHOL.refs (holTest B dp dc).term = [libraryRef B dc, equal B, mkPair B dp] := by lem_rfl
theorem claim_uses : Lem.ToHOL.refs (holClaim B dt).term = [clientRef B dt] := by lem_rfl

end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry
