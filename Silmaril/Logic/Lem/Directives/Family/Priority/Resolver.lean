module

public import Silmaril.Logic.Lem.Directives.Family.Priority.Branches
public import Silmaril.Logic.Lem.Directives.Family.Patterns.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality

/-! # Interpret only the located heads in the selected constructor column -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family.Priority.Winner
open Core Pattern

variable {ns names ty t z pats} {col : Column ns names ty pats}
  {hist : List (CrossTarget.Scheduled.Site z)} (a : Winner col t hist)

/-- The canonical key and width come from the original use, before
any subsequent change to source names. -/
def member (req : Request) (h : req ∈ col.requests) :
    {i : Fin a.checked.paths.length // ((a.checked.members i).key, a.checked.layout.count i) = req.signature} :=
  let ks := signatures t a.checked
  have inKeys : req.signature ∈ ks := a.members (List.mem_map.mpr ⟨_, h, rfl⟩)
  have bound := List.idxOf_lt_length_of_mem inKeys
  ⟨⟨ks.idxOf req.signature, by simpa only [ks, signatures, List.length_ofFn] using bound⟩,
    (List.getElem_ofFn bound).symm.trans (List.getElem_idxOf bound)⟩

/-- The final model looks up the originally checked symbol at the
use's own canonical key, even after later declarations. -/
theorem lookup_member (r : Request) (h : r ∈ col.requests) :
    let o := (a.checked.members (a.member r h).val).toOperation
    z.lookup r.key = some ⟨o.ref.scheme, a.site.through.hom _ o.ref.sym⟩ := by
  intro o
  have same : o.key = r.key := congrArg Prod.fst (a.member r h).property
  exact same ▸ o.lookup_after a.site.through

variable {n} (σ : Fin a.checked.params.length → Ty n) {path} (has : a.checked.casePath = some path)
  {D : TypeModel} {O : @Observations D} {M : Model z.frag} (base : Pattern.Resolver M n)
  (test : ∀ δ, a.checked.Realizes σ (M.reduct a.site.through.hom) δ .bool)
  (fields : ∀ i δ, a.checked.Realizes σ (M.reduct a.site.through.hom) δ (a.checked.payloadType σ i))
  (miss : ∀ i, Op z.frag (a.layout σ).carrier (a.checked.payloadType σ i))

def head (req : Request) (h : req ∈ col.requests) : Head M n :=
  let i := (a.member req h).val
  let ctor := a.checked.constructor σ has a.site.through.hom i base.data test (fields i) (miss i)
  ⟨req.arity, fun t => if e : (a.layout σ).carrier = t then some (e ▸ ctor) else none⟩

/-- Equality includes the spans. A nested occurrence or a new scope
can interpret the same spelling differently. -/
def resolver : Pattern.Resolver M n :=
  { base with head? := fun id =>
      match eq : col.requests.find? (fun r => decide (r.path = id)) with
      | none => base.head? id
      | some r => some (a.head σ has base test fields miss r (List.mem_of_find?_eq_some eq)) }

theorem specialize (r : Request) (h : r ∈ col.requests) :
    let i := (a.member r h).val
    (a.head σ has base test fields miss r h).instantiate (a.layout σ).carrier =
      some (a.checked.constructor σ has a.site.through.hom i base.data test (fields i) (miss i)) := by
  simp only [head, ↓reduceDIte]

theorem head_arity (r : Request) (h : r ∈ col.requests) :
    let i := (a.member r h).val
    (a.checked.constructor σ has a.site.through.hom i base.data test (fields i) (miss i)).arity = r.arity :=
  (a.checked.constructor_arity σ has a.site.through.hom _ base.data test _ _).trans
    (congrArg Prod.snd (a.member r h).property)

theorem selected_head {p : Surface.Path} {r : Request}
    (loc : col.requests.find? (fun x => decide (x.path = p)) = some r) :
    (a.resolver σ has base test fields miss).head? p =
      some (a.head σ has base test fields miss r (List.mem_of_find?_eq_some loc)) := by
  simp only [resolver]
  split
  next h => simp [loc] at h
  next _ h => cases Option.some.inj (h.symm.trans loc); rfl

theorem untouched (p : Surface.Path) (other : ∀ r ∈ col.requests, r.path ≠ p) :
    (a.resolver σ has base test fields miss).head? p = base.head? p := by
  simp only [resolver]
  have e : col.requests.find? (fun r => decide (r.path = p)) = none := by simpa using other
  split <;> simp_all

end Silmaril.Logic.Lem.Directives.Family.Priority.Winner
