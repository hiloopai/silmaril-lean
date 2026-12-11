module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Inactive

/-! # Original mutual clauses in the lexical class inventory -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
open Core Indreln.Binders Reconstruction.Expression
open Elaboration (World Scope)
open Classes.Adapter (Inventory)

variable (w : World) (s : Scope) (info : Inventory) (ps xs : List String)
    (S : Signature ps.length xs.length) (p : Prefix ps.length) (a : Orders S p)

/-- Compare symbol identities when reconstructing the syntax. No
value from the checking world's placeholder model is used. -/
def view : World :=
  { Classes.Link.view w (info.context.names w) with
    symbolEq := fun _ x y => (Classes.Reconstruction.Declarations.sourceEq? w.symbolEq x y).map
      fun h => ⟨eq_of_heq h.down⟩ }

/-- Both the frozen class reservation and the pending lowered type
must match. The permutation preserves the spelling of rigid variables. -/
def Signed (i : Fin xs.length) : Prop :=
  let x := xs.get i
  let names := List.ofFn fun j => ps.get ((a.align i).params j)
  info.specs.lookup (s.key x) = some (names, a.spec i) ∧
    (s.pending.lookup x).map (fun z => (z.params, z.scheme)) = some (names, (a.spec i).lower) ∧
    (a.spec i).Valid ∧ TupleShape.clear (ctx S i) ∧
    (info.context.methods.lookup (s.key x)).isNone ∧ (info.context.replacements.lookup (s.key x)).isNone

instance (i : Fin xs.length) : Decidable (Signed s info ps xs S p a i) := by
  unfold Signed; infer_instance

/-- Propose the two permutations from the signed parameter *names*.
Unused parameters need not be guessed from occurrences in an arrow.
`read?` rechecks the exact signatures in both inventories. -/
def orders? : Option (Orders S p) := do
  let member := fun i => show Option (Σ q : Prefix ps.length, Σ b : Ty ps.length,
      CrossTarget.Order.Alignment (q.scheme b) (p.scheme (ctx S i))) from do
    let (names, sig) ← info.specs.lookup (s.key (xs.get i))
    if eq : sig.plain.arity = ps.length then
      let needs : List (Classes.Requirement ps.length) := eq ▸ sig.needs
      let first :: rest := needs | none
      let q : Prefix ps.length := ⟨first, rest⟩
      let b := eq ▸ sig.plain.body
      let f ← Classes.collect fun j : Fin ps.length => names[j.val]?.bind ps.finIdxOf?
      let align ← CrossTarget.Order.check (q.scheme b) (p.scheme (ctx S i)) f
      return ⟨q, b, align⟩
    else none
  let z ← Classes.collect member
  return ⟨fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2⟩

abbrev slotsIn := p.bindings.rename (inner (ctx S) p.domains)

structure Clause (rs : List (Classes.Entry w.frag)) (i : Fin xs.length) (src : Source.Binding) where
  row : Mutual.Row (view w info) s ps xs S i src
  clear : Classes.Adapter.clearUses (row.tree.emit noForms)
  code : Term w.frag (under (ctx S) p.domains) (ctx S i)
  inserts : Classes.Translates w.data rs (outer (ctx S) p.domains) (slotsIn ps xs S p)
    (row.tree.emit noForms) code

def clause? (rs : List (Classes.Entry w.frag)) (i : Fin xs.length) (src : Source.Binding) (fuel : Nat) :
    Option (Clause w s info ps xs S p rs i src) := do
  let v := view w info
  let r ← Mutual.read? v s ps xs S i src (Elaboration.synth v s.visible ps fuel)
  let t := r.tree.emit noForms
  if hc : Classes.Adapter.clearUses t then
    let b : Classes.Backend w.frag := ⟨w.data, rs, fuel⟩
    let some ⟨u, hu⟩ := (b.translate (outer (ctx S) p.domains) (slotsIn ps xs S p) t).attach | none
    return ⟨r, hc, u, b.translate_sound hu⟩
  else none

structure Origin where
  nonempty : xs ≠ []
  params : ps.Nodup
  valid : (p.scheme .bool).Valid
  signed : ∀ i, Signed s info ps xs S p a i
  slot : ∀ i, Source.index s xs (s.key (xs.get i)) = some i
  fresh : ∀ i, w.lookup (s.key (xs.get i)) = none ∧ w.familyAt (s.key (xs.get i)) = none
  entries : List (Classes.Entry w.frag)
  factories : Classes.Adapter.Installed w info.context.factories entries
  binding : Fin xs.length → Source.Binding
  clause : ∀ i, Clause w s info ps xs S p entries i (binding i)

/-- Check all original rows in order. Success does not certify termination. -/
def read? (bs : Fin xs.length → Source.Binding) (fuel := 128) :
    Option {o : Origin w s info ps xs S p a // o.binding = bs} := do
  if h : xs ≠ [] ∧ ps.Nodup ∧ (p.scheme .bool).Valid ∧ (∀ i, Signed s info ps xs S p a i) ∧
      (∀ i, Source.index s xs (s.key (xs.get i)) = some i) ∧
      (∀ i, (w.lookup (s.key (xs.get i))).isNone ∧ (w.familyAt (s.key (xs.get i))).isNone) then
    let some ⟨rs, hr⟩ := Classes.Adapter.load w info.context.factories | none
    let cs := fun i => clause? w s info ps xs S p rs i (bs i) fuel
    let fresh := fun i => And.intro (Option.isNone_iff_eq_none.mp (h.2.2.2.2.2 i).1)
      (Option.isNone_iff_eq_none.mp (h.2.2.2.2.2 i).2)
    if ok : ∀ i, (cs i).isSome then
      let o : Origin w s info ps xs S p a := {
        nonempty := h.1, params := h.2.1, valid := h.2.2.1, signed := h.2.2.2.1, slot := h.2.2.2.2.1
        fresh, entries := rs, factories := hr, binding := bs, clause := fun i => (cs i).get (ok i) }
      return ⟨o, rfl⟩
    else none
  else none

namespace Origin
variable {w s info ps xs S p a} (o : Origin w s info ps xs S p a)

def original (i) : Term (Classes.source w.frag) (ctx S) (ctx S i) :=
  (o.clause i).row.tree.emit noForms

theorem lowers (i) :
    Elaboration.Lowers (view w info) s.visible ps xs (ctx S) (o.clause i).row.rhs.val
      (ctx S i) (o.original i).erase :=
  (o.clause i).row.tree.ordinary_lowers

def written (i) : Binding.Focus (o.clause i).row.tree (o.binding i).body.val :=
  Binding.focus Binding.ordinary_exposes _ (o.clause i).row.original (o.clause i).row.tree

theorem written_typed (i) :
    let b := (o.written i).body
    Typed (registered (info.context.names w)) s.visible ps (ordinary ps) b.locals b.ctx
      (o.binding i).body.val b.type :=
  (o.written i).body.tree.typing

def bodies : Bodies w.frag (shared S p) := fun i => close S p i (o.clause i).code

/-- The equation uses the original typed RHS, its preceding instance
table and arbitrary dictionaries. Recursive names denote entire
functions at the same assignment and dictionary values. -/
def Equations {T : TypeModel} (M : Model w.frag) (δ : TyEnv ps.length) (f : Table (shared S p) δ Id) : Prop :=
  ∀ i (ds : Env δ p.domains), let ρ := locals S p f ds
    Classes.Denotes M o.entries δ ((p.scheme (ctx S i)).arguments ds) (o.original i) ρ (ρ i)

/-- This relation on incoming and fresh interpretations uses only
lexical equations, independently of the solver and target compiler. -/
def relation : Development.PrimitiveRelation w.frag a.publicSig.fragment := fun old v =>
  letI := old.types
  ∀ η, o.Equations old.terms η ((shared S p).table (a.toShared v) η)

end Origin
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
