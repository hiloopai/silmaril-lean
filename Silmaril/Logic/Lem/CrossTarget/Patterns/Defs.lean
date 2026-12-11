module

public import Silmaril.Logic.Lem.CrossTarget.Alternatives.Defs
public import Silmaril.Logic.Lem.CrossTarget.Identity

/-! # Joint declarations at the scopes of simultaneous pattern bindings -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration
attribute [local instance] Elaboration.instDecidableEqSpan

/-- In particular, the parser can classify a constructor applied to
binders as a function head. Only the preceding namespace decides. -/
def patternJob? : Job → Option (Surface.Span × List String)
  | .install s d p => (Pattern.Linker.lhs? s.visible d.val).map fun _ => (d.span, p.values)
  | _ => none

abbrev PatternIndex := List (Surface.Span × List String)

def PatternIndex.namesAt (xs : PatternIndex) (l : Surface.Span) :=
  (xs.find? fun p => decide (p.1 = l)).map Prod.snd

/-- Ambiguous products must have the same inferred grouping on
both sides, attached to the scheme actually installed. -/
def BinderTypes (h i : World) (k : Key) : Prop :=
  profile h k = profile i k ∧ (profile h k).isSome ∧
    ((profile h k).any Profile.ambiguous →
      (h.inferred.lookup k).map (fun b => Profile.value b.scheme) = profile h k ∧
      h.inferred.lookup k = i.inferred.lookup k)

instance (h i k) : Decidable (BinderTypes h i k) := by unfold BinderTypes; infer_instance

/-- Both links must identify this very source occurrence as a pattern
and publish exactly the same names, even when that list is empty.
The separate ownership check compares each publication with its scoped lhs. -/
def jointSites (fs : List Surface.File) (hs is : PatternIndex) (h i : World) (path : Key) (d : Surface.Decl) : List Site :=
  match d.val with
  | .value (.plain ts _) =>
    let bad := [Site.mk path d.span .unsupported ts]
    match hs.namesAt d.span, is.namesAt d.span with
    | none, none => sites path d
    | some xs, some ys =>
      if xs = ys ∧ (atSpan fs d.span).length = 1 ∧ ∀ x ∈ xs, BinderTypes h i (path ++ [x]) then
        xs.map fun x => ⟨path ++ [x], d.span, .ordinary, ts⟩
      else bad
    | _, _ => bad
  | _ => sites path d

namespace Spine
variable {ss : Sources} {t : Surface.Target}

def patterns (d : Spine t ss) : PatternIndex :=
  d.development.files.jobs.filterMap patternJob?

def jointInventory (h : Spine .hol ss) (i : Spine .isabelle ss) :=
  let hs := h.patterns
  let is := i.patterns
  (declarations h.source.inputs).flatMap fun (k, d) => jointSites h.source.inputs hs is h.development.world i.development.world k d

/-- The original source site has no pattern installation on either side.
Here the ordinary function/name interpretation of `bindingRhs` applies. -/
def Named (h : Spine .hol ss) (i : Spine .isabelle ss) (k : Key) (node : Surface.DeclNode) :=
  ∃ l, (k, ⟨l, node⟩) ∈ declarations h.source.inputs ∧
    h.patterns.namesAt l = none ∧ i.patterns.namesAt l = none

/-- A single, actual simultaneous installation of the original
declaration. Its checked policy, keys and values survive in the final world. -/
def Destructured (d : Spine t ss) (path : Key) (src : Surface.Decl) (xs : List String) :=
  ∃ s pat rhs, s.path = path ∧ Pattern.Linker.lhs? s.visible src.val = some (pat, rhs) ∧
    Pattern.Linker.names s.visible pat = xs ∧
    Job.install s src {values := xs} ∈ d.development.files.jobs ∧
    Installed d.development.world s src {values := xs}

end Spine
end Silmaril.Logic.Lem.CrossTarget
