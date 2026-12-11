module

public import tests.lem.examples.PPC
public import Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Thms
public import Silmaril.Logic.Lem.Recursion.Spine.Search.Adapter
meta import Lean.Util.CollectAxioms

/-! # Exact policies for the complete PPC examples and opt-in word recovery -/

@[expose] public section
namespace Silmaril.Logic.Lem.Tests.PPC
open Elaboration Library.Word Compatibility.Recovery

variable {t : Surface.Target} (paths : List String) (p : Lem.Standard.Prepared t)

def search := Recursion.Spine.Search.extend (setup paths p).prepared (component paths p) (patterns paths p)

def policies := ((Recursion.Spine.Search.rules (setup paths p).prepared.patterns t).union
  (Pattern.Partial.rules (setup paths p).prepared.patterns (setup paths p).rules)
    (component paths p).rules.1).union (Unavailable.Signatures.rules t ["MachineDefTypes"]) rfl

def full : Elaboration.Adapter (policies paths p) (setup paths p).prepared.types :=
  (search paths p).combine (types paths p) rfl

def incl : Component (setup paths p).prepared.rules (policies paths p) (setup paths p).prepared.types :=
  let i := component paths p
  let j := i.trans (Component.right (a := Recursion.Spine.Search.rules (setup paths p).prepared.patterns t) i.rules.1)
  j.trans (Component.left (b := Unavailable.Signatures.rules t ["MachineDefTypes"]) j.rules.1.symm)

private theorem different (a : Library.Collections.Op) (o : BitOp) :
    a.slot.key ≠ (Symbol.compat32 o).key := by
  intro h
  have eq : a.slot.owner = "BitwiseCompatibility" := List.cons.inj h |>.1
  cases a <;> contradiction

private theorem ordered (q : Lem.Standard.Prepared .hol) :
    Delegates q (Library.Collections.Ordered.policy q Supplements.arb) := by
  simp only [Delegates]
  rintro w s l x a op v key ((h | h) | ⟨cs, h | h⟩)
  · change Library.Collections.Declaration _ _ _ _ _ _ _ at h
    generalize (Symbol.compat32 op).publication = pub at h
    cases h with
    | op _ _ _ o _ _ origin _ _ =>
      cases origin with
      | spec _ _ site _ _ _ _ _ => exact (different o op (site.symm.trans key)).elim
  · exact Or.inl h
  · exact h.elim
  · exact Or.inr ⟨cs, h⟩

private theorem unfoldr {r} (q : Lem.Standard.Prepared t) (h : Delegates q r)
    (same : t = r.target) :
    Delegates q ((Library.Lists.Unfoldr.rules t).union r same) := by
  simp only [Delegates]
  rintro w s l x a op v key ((u | u) | ⟨cs, u | u⟩)
  · cases u.2.1
  · exact h _ _ _ _ _ _ _ key (.inl u)
  · exact u.elim
  · exact h _ _ _ _ _ _ _ key (.inr ⟨cs, u⟩)

private theorem supplements (add : List String) (q : Lem.Standard.Prepared t) :
    let cfg := Supplements.setup add Supplements.guarded t q
    Delegates cfg.prepared cfg.rules := by
  have trivial := (show Delegates q q.rules from fun _ _ _ _ _ _ _ _ h => h)
  unfold Supplements.setup
  split
  · split <;> split
    · exact unfoldr _ (ordered _) rfl
    · exact ordered _
    · exact unfoldr _ trivial rfl
    · exact trivial
  · split
    · exact unfoldr _ trivial rfl
    · exact trivial

theorem delegates : Delegates (setup paths p).prepared (policies paths p) := by
  have h := supplements (Supplements.extras t paths) p
  simp only [Delegates]
  rintro w s l x a op v key (((no | u) | u) | ⟨cs, (no | u) | no⟩)
  · exact no.elim
  · exact h _ _ _ _ _ _ _ key (.inl u)
  · obtain ⟨_, _, _, _, bad, _⟩ := u
    cases congrArg Publication.values bad
  · cases no
  · exact h _ _ _ _ _ _ _ key (.inr ⟨cs, u⟩)
  · exact no.elim

/-- These are exactly the operators used by the written Value bodies.
Keep logical right shift type-only on HOL4. -/
def operations : List BitOp :=
  [.logic .land, .logic .lor, .logic .lxor, .neg, .shift .left, .shift .arithmetic]

def selected (q : Lem.Standard.Prepared .isabelle) {fs}
    (d : DevelopmentWith (policies paths q) (setup paths q).prepared.types fs) : List String :=
  operations.filterMap fun o =>
    (certify? d o (isa d (delegates paths q))).map fun _ => (Symbol.compat32 o).name

def recovered (q : Lem.Standard.Prepared .hol) {fs}
    (d : DevelopmentWith ((Compatibility.Recovery.rules operations (setup paths q).prepared).union
      (policies paths q) (incl paths q).rules.1) (setup paths q).prepared.types fs) : List String :=
  operations.filterMap fun o =>
    (certify? d o (fun h => (supplied (setup paths q).prepared d (delegates paths q) h).2)).map
      fun _ => (Symbol.compat32 o).name

run_elab do
  for n in [``delegates, ``selected, ``recovered] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} uses unexpected axiom {a}"

end Silmaril.Logic.Lem.Tests.PPC
