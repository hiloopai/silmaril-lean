module
public import Silmaril.Formats.Lemon.Table.Defs

namespace Silmaril.Formats.Lemon.Table

public theorem effectiveLookup_direct
    {direct : Lookahead → Option Action} {fallback : List (String × String)}
    {wildcard : Option String} {default action : Action} {input : Lookahead}
    (hit : direct input = some action) :
    effectiveLookup direct fallback wildcard default input = action := by
  simp [effectiveLookup, hit]

public theorem effectiveLookup_fallback
    {direct : Lookahead → Option Action} {fallback : List (String × String)}
    {wildcard : Option String} {default action : Action} {name target : String}
    (miss : direct (.token name) = none) (mapped : fallback.lookup name = some target)
    (hit : direct (.token target) = some action) :
    effectiveLookup direct fallback wildcard default (.token name) = action := by
  simp [effectiveLookup, miss, mapped, hit]

public theorem effectiveLookup_wildcard
    {direct : Lookahead → Option Action} {fallback : List (String × String)}
    {default action : Action} {name wildcard : String}
    (miss : direct (.token name) = none)
    (fallbackMiss : (fallback.lookup name).bind (direct ∘ Lookahead.token) = none)
    (hit : direct (.token wildcard) = some action) :
    effectiveLookup direct fallback (some wildcard) default (.token name) = action := by
  simp [effectiveLookup, miss, fallbackMiss, hit]

public theorem effectiveLookup_eof_default
    {direct : Lookahead → Option Action} {fallback : List (String × String)}
    {wildcard : Option String} {default : Action} (miss : direct .eof = none) :
    effectiveLookup direct fallback wildcard default .eof = default := by
  simp [effectiveLookup, miss]

public theorem effectiveLookup_default
    {direct : Lookahead → Option Action} {fallback : List (String × String)}
    {wildcard : Option String} {default : Action} {name : String}
    (miss : direct (.token name) = none)
    (fallbackMiss : (fallback.lookup name).bind (direct ∘ Lookahead.token) = none)
    (wildcardMiss : wildcard.bind (direct ∘ Lookahead.token) = none) :
    effectiveLookup direct fallback wildcard default (.token name) = default := by
  simp [effectiveLookup, miss, fallbackMiss, wildcardMiss]

end Silmaril.Formats.Lemon.Table
