module

public import Silmaril.Machine.BPF.Core.Resolve
public import Silmaril.Machine.BPF.Core.Patch

/-! # CO-RE relocation of a named, decoded BPF section

Apply .BTF.ext records in order. A cache belongs to one graph pair and profile.
The section interface starts with an empty cache. The single-record interface
can also thread a shared cache across sections. See `docs/projects/bpf/Core.md`.
-/

@[expose] public section
namespace Silmaril.Machine.BPF.Core
open BTF

abbrev Cache := List (TypeId × List TypeId)

structure State where
  code : List Slot
  cache : Cache := []
  deriving DecidableEq, Repr

def remember (cache : Cache) (r : CoreRelo) (ids : List TypeId) : Cache :=
  if r.kind == .typeIdLocal then cache
  else (r.typeId, ids) :: cache.filter (fun p => p.1 != r.typeId)

def relocate (src dst : Graph) (p : Profile) (st : State) (r : CoreRelo) : Result State :=
  match resolve src dst p r (st.cache.lookup r.typeId) with
  | .error e => .error e
  | .ok res => (patchAt res.decision st.code r.insnOff).map fun code =>
    ⟨code, remember st.cache r res.candidates⟩

/-- Ignore records for other sections and function/line metadata. Preserve wire order. -/
def sectionRecords (src : Graph) (ext : Ext) (sectionName : Symbol) :
    Result (List CoreRelo) := do
  if sectionName.isEmpty then throw .badString
  let groups ← ext.relos.filterM fun group => do
    let n ← nameAt src group.secNameOff
    if n.isEmpty then throw .badString
    return n == sectionName
  return groups.flatMap (·.records)

def relocateSection (src dst : Graph) (p : Profile) (ext : Ext)
    (sectionName : Symbol) (code : List Slot) : Result State := do
  let records ← sectionRecords src ext sectionName
  records.foldlM (relocate src dst p) { code }

end Silmaril.Machine.BPF.Core
