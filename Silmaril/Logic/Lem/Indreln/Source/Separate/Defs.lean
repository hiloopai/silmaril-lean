module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Link

/-! # Source closure and the contract between witness groups -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate

open Core Generation
open Elaboration (Frame Scope World)
variable {f : Family} {w : World} {s : Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}
  (g : Group f w s rs cs) (C : f.Codec w.types)

/-- Closure in terms of the actual rule operands. A mapped call uses
the resolved List symbols. No witness or checker occurs in this test. -/
def Group.Closed (X : Relations w.types f.sig Fin.elim0) : Prop :=
  (∀ i a, (g.site C).input i = some a → ∀ xs, a.pred xs = true → xs ∈ X i) ∧
  ∀ k ρ,
    (if h : usesLists (g.clause k).body = true then
      (g.clause k).body.holds ρ (g.library ⟨k, h⟩) X
    else (g.clause k).body.direct.holds w.runtime Fin.elim0 X ρ) →
    ((g.clause k).head.fact w.runtime Fin.elim0 ρ).holds X

variable {T : TypeModel}

/-- A certificate on the actual two canonical lookups. Later groups
can import it regardless of intervening changes to lexical visibility. -/
def Certified (C : f.Codec T) (v : Frame) (ht : v.types = T) (i : f.Id) : Prop :=
  ∃ p : Pair f i v, ∀ xs, (∃ tree, (p.input ht C).read tree = some xs) ↔
    (p.input ht C).pred xs = true

end Silmaril.Logic.Lem.Indreln.Source.Separate
