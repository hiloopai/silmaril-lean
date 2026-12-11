module

public import Silmaril.Logic.Lem.CrossTarget.Signature

/-! # Comparing a type-only Lem declaration with its other selection -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

variable {t u : Surface.Target} {r r' : Registry} {w v : World} {xs ys : List Surface.File}

/-- Type information at a canonical key. Only `profile` authorizes runtime uses. -/
def declared (d : Build t r w xs) (k : Key) : Option Profile :=
  profile d.world k <|> ((publicNames d.exports).unavailable k).map Profile.value

/-- Inspect the full registry, including names hidden by a later open.
Availability need not coincide. Every type-only entry, even a re-export,
must match the scheme of the other implementation or type-only entry. -/
structure Availability (h : Build t r w xs) (i : Build u r' v ys) : Prop where
  left : h.separated
  right : i.separated
  schemes : ∀ p ∈ h.exports.unavailable ++ i.exports.unavailable,
    declared h p.1 = some (.value p.2.scheme) ∧ declared i p.1 = some (.value p.2.scheme)

/-- Locate the original val on failure. An initial registry supplied
separately from these file chains may have no source job here. -/
def unavailableSpan (k : Key) (js : List Job) : Surface.Span :=
  (js.findSome? fun
    | .install s d p => do
      let x ← p.unavailable.map Prod.fst <|> p.qualifiedUnavailable.map Prod.fst
      if s.key x == k then some d.span else none
    | _ => none).getD default

def checkAvailability (h : Build t r w xs) (i : Build u r' v ys) :
    Check (PLift (Availability h i)) := do
  if l : h.separated then
    if r : i.separated then
      let checked ← checkAll (fun p : Key × Signature =>
        if ok : declared h p.1 = some (.value p.2.scheme) ∧ declared i p.1 = some (.value p.2.scheme)
          then .ok ⟨ok⟩
          else
            let sp := unavailableSpan p.1 (h.files.jobs ++ i.files.jobs)
            if (declared h p.1).isNone then
              reject sp s!"missing signature on {targetName t} for {repr p.1}"
            else if (declared i p.1).isNone then
              reject sp s!"missing signature on {targetName u} for {repr p.1}"
            else reject sp s!"incompatible declared signatures for {repr p.1}")
        (h.exports.unavailable ++ i.exports.unavailable)
      return ⟨⟨l, r, checked.down⟩⟩
    else reject default s!"type-only signature has an implementation on {targetName u}"
  else reject default s!"type-only signature has an implementation on {targetName t}"

end Silmaril.Logic.Lem.CrossTarget
