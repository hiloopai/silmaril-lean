module

public import Silmaril.Data.Layout.Relations.Thms
public import Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Defs

/-! Sort relations for CrossVocabulary profiles and typed bags. -/

@[expose] public section

namespace Silmaril.Data.Layout.Relations

def structuralTypes (names : Names) : SetRel Ty Ty :=
  {pair | Structural names pair.1 pair.2}

/-- Combine declaration correspondence and object layout at the bag's type boundary.
Clients supply the declaration and body fibers and any value or call contract. -/
def abiTypes (names : Names) (p q : AbiProfile) : SetRel Ty Ty :=
  {pair | Structural names pair.1 pair.2 ∧ LayoutRelated p q pair.1 pair.2}

theorem mem_abiTypes_of_checkProfiles {names : Names} {pairs : List (AbiProfile × AbiProfile)}
    {a b : Ty} {p q : AbiProfile} (h : checkProfiles names pairs a b = true)
    (hp : (p, q) ∈ pairs) : (a, b) ∈ abiTypes names p q :=
  let result := checkProfiles_sound h
  ⟨result.2.1, result.2.2 _ hp⟩

end Silmaril.Data.Layout.Relations
