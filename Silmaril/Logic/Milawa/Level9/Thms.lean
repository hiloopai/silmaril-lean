module

public import Silmaril.Logic.Milawa.Level9.Defs
import Silmaril.Proofs.Logic.Milawa.Level9

public section

namespace Silmaril.Milawa.Level9

universe u v w x y z

variable {Index : Type u} {World : Type v} {Theory : Type w} {Term : Type x} {Formula : Type y}

theorem findWorld_first [DecidableEq Index] (indexOf : World → Index) (index : Index)
    (worlds : List World) (world : World) :
    findWorld indexOf index worlds = some world ↔
      ∃ before after, worlds = before ++ world :: after ∧ indexOf world = index ∧
        ∀ earlier ∈ before, indexOf earlier ≠ index := by
  simp [findWorld, List.find?_eq_some_iff_append, and_left_comm]

theorem selected_world_mem [DecidableEq Index] (request : UrewriteRequest Index Theory Term)
    (indexOf : World → Index) {worlds : List World} {world : World} {theory : Theory}
    (resolved : request.resolve indexOf worlds = some (world, theory)) :
    world ∈ worlds ∧ indexOf world = request.worldIndex ∧ theory = request.theory :=
  Proofs.selected_world_mem request indexOf resolved

theorem matchesResult_iff [DecidableEq Term] [DecidableEq Formula]
    (request : UrewriteRequest Index Theory Term) (clauseFormula : List Term → Formula)
    (recomputed : List Term) (conclusion : Formula) (children : List Formula) :
    request.matchesResult clauseFormula recomputed conclusion children = true ↔
      request.original ≠ [] ∧ request.result ≠ [] ∧ recomputed = request.result ∧
      conclusion = clauseFormula request.original ∧ children = [clauseFormula request.result] := by
  simp [UrewriteRequest.matchesResult]

theorem reuseUnchanged_isSome {Proof : Formula → Type z} [DecidableEq Term]
    (request : UrewriteRequest Index Theory Term) (clauseFormula : List Term → Formula)
    (proof : Proof (clauseFormula request.result)) :
    (request.reuseUnchanged clauseFormula proof).isSome = true ↔ request.result = request.original := by
  by_cases h : request.result = request.original <;> simp [UrewriteRequest.reuseUnchanged, h]

end Silmaril.Milawa.Level9
