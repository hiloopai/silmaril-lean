module

public import Silmaril.Logic.Lem.ToHOL.Shared.Rows
public import Silmaril.Logic.Lem.Directives.Inline.Thms

/-! # Specializing checked rows and sharing a type context -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToHOL.Shared
open Core

variable {F : Fragment} {m n : Nat}

/-- Substitute into the entire row, including locals, binders and all
type arguments of each original declaration. -/
def Row.instantiate (σ : Fin n → Ty m) : Row F n → Row F m
  | .goal x => .goal (Directives.Inline.instantiate σ (fun _ => rfl) x)
  | .equation x y => .equation (Directives.Inline.instantiate σ (fun _ => rfl) x)
      (Directives.Inline.instantiate σ (fun _ => rfl) y)

namespace Schema

variable (xs : List (Entry F))

/-- Zero also covers an empty schedule. Shorter rows use the initial
coordinates. No identification is made inside a parameter vector. -/
def width := (0 :: xs.map Sigma.fst).max (by simp)

theorem bound (i : {i // i ∈ xs}) : i.val.1 ≤ width xs :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 (List.mem_map_of_mem i.property))

def row (i : {i // i ∈ xs}) : Row F (width xs) :=
  i.val.2.instantiate (fun j => .param (Fin.castLE (bound xs i) j))

variable [DecidableEq (Ref F (width xs))]

abbrev layout := Batch.layout (row xs)
abbrev binding := Batch.binding (row xs)
abbrev sequent := Batch.sequent (row xs)

/-- Every row uses the same binding at every pointed assignment. -/
def assertion (i : {i // i ∈ xs}) := family.atBinding (binding xs) (sequent xs i)

variable {t reg w fs} {b : Elaboration.Build t reg w fs}
  {xs : List (Entry b.world.frag)} (inc : entries b ⊆ xs)

/-- A schedule may add checked instances or primitive equations to
the original rows. Inclusion never makes the extra rows axioms. -/
def site (i : Site b) : {i // i ∈ xs} := ⟨i.val, inc i.property⟩

def goal (q : Goal b) := site inc (goalSite b q)

end Schema
end Silmaril.Logic.Lem.ToHOL.Shared
