module

public import Silmaril.Logic.Hoare.Function.Lowering
public import Silmaril.Logic.Hoare.Transport.Defs

/-!
# Composable refinement from functions to fragments

Transport translates the postcondition independently of the precondition.
Unique caller identification lets us remove the guard on reachable entries.
For overlapping representations use the guarded lowering rules instead.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Function.Boundary

open Typed
open Fragment.Algebra (out)

variable {F P : Program} [Fragment.Algebra P] {K : Sort _} {abi : K}
  {A : Algebra F P abi} {M : Fragment.Interpretation P} (B : Boundary A M)
  {i : F.Input} {o : F.Output}

def Separated : Prop := ∀ {i} {a b : B.Args i} {x}, B.entry a x → B.entry b x → a = b

/-- A composable change of syntax and assertions. Its postcondition
checks *all* callers represented at the original entry. -/
def translation : Transport.Translation B.logic M.logic where
  input := A.src
  output o := out (A.resume o)
  code := realize A
  pre := B.lowerPre
  post q := B.lowerPost Set.univ q
  pre_mono := fun h _ ⟨g, e, hg⟩ => ⟨g, e, h hg⟩
  post_mono {i o} := fun _ _ h => (B.repr i o).lowerPost_conseq le_rfl h

theorem unguard (sep : B.Separated) {p : Set (B.Args i)} {q : B.Args i → B.Exit o → Prop}
    {x : M.Entry (A.src i)} (hx : x ∈ B.lowerPre p) :
    B.lowerPost p q x ⊆ B.lowerPost Set.univ q x :=
  let ⟨_, e, ha⟩ := hx
  fun _ h b eb _ => h b eb ((sep e eb) ▸ ha)

/-- Separated entries suffice for forward transport, even if some
logical inputs are inadmissible. -/
def refinement (sep : B.Separated) : Transport.Refinement B.logic M.logic :=
  B.translation.refine
    (fun h x hx => Fragment.Behavior.all_mono _ _ _ (B.unguard sep hx)
      (((B.partial_lower_iff _ _ _).mp h).2 x hx))
    (fun h => ((B.must_lower_iff _ _).mp h.2).2)

theorem guard_le (p : Set (B.Args i)) (q : B.Args i → B.Exit o → Prop) :
    B.lowerPost Set.univ q ≤ B.lowerPost p q :=
  fun _ _ h g e _ => h g e (Set.mem_univ g)

/-- All inputs must also have encodings for this reflection argument.
An empty concrete precondition would otherwise hide a missing input. -/
theorem exact_refinement (sep : B.Separated) (enc : ∀ i (g : B.Args i), B.convention.admitted g) :
    Transport.Exact (B.refinement sep) where
  reflectPartial h := (B.partial_lower_iff _ _ _).mpr
    ⟨fun g _ => enc _ g, h.conseq le_rfl (B.guard_le _ _)⟩
  reflectTotal h := (B.total_lower_iff _ _ _).mpr
    ⟨fun g _ => enc _ g, h.conseq le_rfl (B.guard_le _ _)⟩

/-- Restrict the input domain, keeping the same code and exit types. -/
abbrev onAdmitted : Boundary A M where
  Args i := {g : B.Args i // B.convention.admitted g}
  Exit := B.Exit
  entry g := B.entry g.val
  decode g := B.decode g.val

theorem separated_onAdmitted (h : B.Separated) : B.onAdmitted.Separated :=
  fun e e' => Subtype.ext (h e e')

theorem exact_onAdmitted (h : B.Separated) :
    Transport.Exact (B.onAdmitted.refinement (B.separated_onAdmitted h)) :=
  B.onAdmitted.exact_refinement _ (fun _ g => g.property)

end Silmaril.Logic.Hoare.Function.Boundary
