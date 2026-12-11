module

public import Silmaril.Logic.Lem.Elaboration.Layout.Defs

/-! # Ordinary signatures with another target's definition or printer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive

/-- Leave later local implementations and printers to their usual
policies. A fresh ASCII spelling might also name a later implementation.
Children have their own local names. -/
def competing (t : Surface.Target) (names : List String) (d : Surface.Decl) : Bool :=
  match d.val with
  | .value (.transform _ b) => (bindingRhs b).any fun (x, _) => names.contains x.val
  | .value v => Directives.valueSelected t v &&
      (inactiveBindings d.val).any (fun xs => xs.any names.contains)
  | .directive (.termRep dst .function ⟨x, []⟩ ..) => dst == t && names.contains x.val
  | .directive (.asciiRep .all .function ⟨x, []⟩ y) => names.contains x.val && !names.contains y
  | _ => false

/-- The next sibling either defines the primary on another target or
assigns that target a bare foreign name. Neither case provides a
typing judgment for the inactive RHS or a runtime equation. -/
inductive Origin (t : Surface.Target) (x : String) (ascii : Option String) : List Surface.Decl → Prop
  | body {l ts b n rhs rest} (other : Surface.Target) :
      selected t ts = false → selected other ts = true →
      bindingRhs b = some (n, rhs) → n.val = x →
      (∀ d ∈ rest, ¬ competing t (x :: ascii.toList) d) →
      Origin t x ascii (⟨l, .value (.plain ts b)⟩ :: rest)
  | foreign {l dst n m token rest} :
      selected t (.only [dst]) = false → n.val = x → Directives.simpleAscii token →
      (∀ d ∈ rest, ¬ competing t (x :: ascii.toList) d) →
      (∀ d ∈ rest, ¬ competing dst (x :: ascii.toList) d) →
      Origin t x ascii (⟨l, .directive (.termRep dst .function ⟨n, []⟩ []
        (.replacement ⟨m, .backend token⟩))⟩ :: rest)

/-- No plain definition at either spelling in the remaining block is selected. -/
theorem Origin.plain_inactive {t x ascii ds l ts b n rhs} (h : Origin t x ascii ds)
    (mem : ⟨l, .value (.plain ts b)⟩ ∈ ds) (head : bindingRhs b = some (n, rhs))
    (name : n.val ∈ x :: ascii.toList) : selected t ts = false := by
  cases h <;> rcases List.mem_cons.mp mem with eq | rest
  all_goals first | cases eq <;> assumption | skip
  all_goals simpa [competing, Directives.valueSelected, inactiveBindings, head, name] using
    (‹∀ d ∈ _, ¬ competing t (x :: ascii.toList) d› _ rest)

def origin? (t : Surface.Target) (x : String) (ascii : Option String) :
    (ds : List Surface.Decl) → Option (PLift (Origin t x ascii ds))
  | ⟨_, .value (.plain ts b)⟩ :: rest =>
    if off : selected t ts = false then
      match h : bindingRhs b, other : Directives.targets.find? (fun u => selected u ts) with
      | some (n, _), some u =>
        if ok : n.val = x ∧ rest.any (competing t (x :: ascii.toList)) = false then
          have on := List.find?_some other
          some ⟨.body u off on h ok.1 (List.any_eq_false.mp ok.2)⟩
        else none
      | _, _ => none
    else none
  | ⟨_, .directive (.termRep dst .function ⟨n, []⟩ [] (.replacement ⟨_, .backend token⟩))⟩ :: rest =>
    if site : selected t (.only [dst]) = false ∧ n.val = x ∧ Directives.simpleAscii token then
      let names := x :: ascii.toList
      if clear : rest.any (competing t names) = false ∧ rest.any (competing dst names) = false then
        some ⟨.foreign site.1 site.2.1 site.2.2 (List.any_eq_false.mp clear.1) (List.any_eq_false.mp clear.2)⟩
      else none
    else none
  | _ => none

/-- A plain unavailable signature either awaits the existing empty
directive or has an adjacent other-target source site. -/
def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := Effect t s d.val p ∧
    ((p.unavailable.isSome || p.qualifiedUnavailable.isSome) → p.awaitUndefined ∨
      ∃ x ascii sig, p.unavailable = some (x, ascii, sig) ∧ Origin t x ascii s.remaining.tail) ∧ v = w

def explicit (t : Surface.Target) (D : Core.TypeModel) :
    Component (Unavailable.rules t) (rules t) D where
  rules := ⟨rfl, by intros; assumption,
    fun _ _ _ _ _ h => ⟨h.1, fun ok => .inl (h.2.1 ok), h.2.2⟩, by intros; assumption⟩
  declarationStep := by intros; assumption
  notes := .id
  primitives := ⟨Core.Hom.id _, rfl⟩

/-- Empty directives keep priority and their confirmation obligation.
Installation checks the actual cursor again and changes neither runtime
lookup channel. -/
def adapter (t : Surface.Target) (D : Core.TypeModel) : Adapter (rules t) D := fun r i =>
  (Unavailable.adapter t D r ((explicit t D).trans i)).orElse {
    plan _ s d := do
      let .spec x ascii _ := d.val | none
      let _ ← origin? t x.val ascii s.remaining.tail
      return (← propose t s false d.val).map Subtype.val
    install w hr _ s d p _ := do
      match hp : p.unavailable with
      | none => none
      | some (x, ascii, sig) => do
        let some h := origin? t x ascii s.remaining.tail | none
        have need : required p d.val := by simp [required, hp]
        return (validate t s d p).map fun ok =>
          ⟨w, .id w, _, hr, i.rules.2.2.1 _ _ _ _ _
            ⟨ok.down need, fun _ => .inr ⟨x, ascii, sig, hp, h.down⟩, rfl⟩⟩ }

end Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive
