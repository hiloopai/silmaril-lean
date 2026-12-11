module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Meaning
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Separate.Whole.Installation

/-! # Input laws for separately installed predicates, constructors and checkers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage
open Core Development Reconstruction
open Elaboration (World Scope Extension Entry)
open Standard.Denotation.Whole (inputLaw)

variable {w v : World} {s : Scope} {f : Family} {T : TypeModel}
  {rs : List Surface.Relation} {cs : List Surface.Rule}

section
variable {g : Group f w s rs cs} {C : f.Codec w.types} {M : @Model w.types w.frag}

/-- Agreement on the earlier imported predicates alone would be
insufficient. Here the same model supplies the earlier checkers too. -/
theorem Checks.unique {R S : Reads f w.types} (h : Checks g C M R) (k : Checks g C M S) : R = S :=
  Proofs.read_unique h k

theorem Matches.unique {Y Z : @Model w.types g.fragment} (h : Matches g C M Y) (k : Matches g C M Z) :
    Y = Z := Proofs.unique h k

end

variable {t : Surface.Target} {C : f.Codec T} {e : Extension w v} {d p}
  (a : Evidence t C e s d p)

namespace Evidence

theorem tree_at (i : Fin (Whole.operands d.val).length) :
    let x := a.installation
    let u := a.group.trees (Source.Coverage.locate a.original i)
    x.plan i = .single u.1 ∧ HEq (x.trees i ()) u.2 :=
  Proofs.tree_at a i

theorem member_slot (j : Fin a.members.length) :
    ∃ i k, Source.Coverage.locate a.original i = ⟨k, none⟩ ∧ (a.group.clause k).head.rel = a.group.current j :=
  Proofs.member_slot a j

theorem laws : Mapped.Laws (c := f.ctx a.prev s a.members) (Mapped.runtimeMeaning (f.ctx a.prev s a.members)) :=
  Proofs.laws a

theorem closed_iff (X : Relations a.prev.types f.sig Fin.elim0) :
    Closed a.group a.codec a.prev.runtime X ↔ a.group.Closed a.codec X :=
  Proofs.closed a.group a.codec a.laws X

theorem facts_eq : facts a.group a.codec a.prev.runtime = (a.group.site a.codec).denotes :=
  Proofs.facts_eq a.group a.codec a.laws

theorem least : IsLeast {X | Closed a.group a.codec a.prev.runtime X} (facts a.group a.codec a.prev.runtime) := by
  rw [a.facts_eq]
  simp_rw [a.closed_iff]
  exact a.group.least a.codec

/-- Closure at an imported index cannot enlarge the earlier predicate. -/
theorem fixed {i u} (hit : inputs a.group a.codec a.prev.runtime i = some u)
    (xs : Args a.prev.types f.sig Fin.elim0 i) :
    xs ∈ facts a.group a.codec a.prev.runtime i ↔ u.pred xs = true := by
  rw [a.facts_eq]
  exact (a.group.site a.codec).fixed hit xs

/-- Only this range result needs completeness of earlier checkers. -/
theorem checker_range (ok : ∀ i, (a.group.prior i).isSome → Certified a.codec a.prev.frame rfl i)
    {j : f.Id} (xs : Args a.prev.types f.sig Fin.elim0 j) :
    (∃ tree, a.group.run a.codec a.full tree = some xs) ↔ xs ∈ facts a.group a.codec a.prev.runtime j := by
  rw [a.group.checker_range a.codec a.full ok]
  exact forall_congr' fun X => imp_congr_left (a.closed_iff X).symm

theorem assignment : Matches a.group a.codec a.prev.runtime (a.group.model a.codec a.full) :=
  Proofs.assigned a.group a.codec a.full a.laws

theorem specified : specification a.group a.codec (runtime a.prev) (a.group.model a.codec a.full) :=
  Proofs.specified a

theorem unique_table : ∃! Y, specification a.group a.codec (runtime a.prev) Y :=
  ⟨_, a.specified, fun _ ⟨_, _, _, _, _, h⟩ => h.unique a.assignment⟩

theorem expansion (B : Development.Contract a.prev.frag) (ok : runtime a.prev ∈ B.admitted) :
    ∃! N ∈ (B.extend Hom.left (primitives (specification a.group a.codec))).admitted,
      N.reduct Hom.left = runtime a.prev :=
  primitives_unique B (specification a.group a.codec) _ ok a.unique_table

variable {z : World} (later : Extension v z)

theorem reduct :
    (runtime z).reduct (a.embed.comp later.hom) = join (runtime a.prev) (a.group.model a.codec a.full) :=
  Proofs.reduct a later

theorem canonical (x : Entry a.group.fragment) :
    z.lookup (a.group.key x) = some (x.map (Hom.right.comp (a.embed.comp later.hom))) :=
  later.lookup (a.represents.choose_spec.choose_spec.2 x)

theorem designated : realizes a (runtime v) := Proofs.designated a

end Evidence

theorem evidence_iff (active : w.rules.map Elaboration.Rules.target = some t) :
    Nonempty (Evidence t C e s d p) ↔ (policy t C).declaration w.frame s d p v.frame :=
  Proofs.aligned active

theorem pinned_iff (x : Whole.Installation (contract t C) e s d p) (batch : installs e = true) :
    inputLaw pinned (meaning t C) x ↔ law t C x := by
  rw [Standard.Denotation.Whole.pinned_input_iff x batch]
  exact ⟨And.left, fun h => ⟨h, fun a _ => a.designated⟩⟩

/-- This installer chooses the separate contract even when a containing
policy would have authorized several interpretations of the syntax. -/
theorem issued {r span ts} (inc : (policy t C).Included r) (hr : w.rules = some r) (ht : w.types = T)
    (hook : Elaboration.GroupExpressionHook w) (Q : Adapter.Full w.types) (hints : Surface.Rule → Option Surface.Ty)
    (j : Elaboration.Installation w s ⟨span, .relations ts rs cs⟩ p)
    (ok : install C inc hr ht s ⟨span, .relations ts rs cs⟩ p hook Q hints = .ok j) :
    installs j.extension = true ∧ ∃ a : Evidence t C j.extension s ⟨span, .relations ts rs cs⟩ p,
      inputLaw pinned (meaning t C) a.installation := by
  obtain ⟨h, ⟨a⟩⟩ := Proofs.issued inc hr ht hook Q hints j ok
  exact ⟨h, a, (pinned_iff _ h).mpr ⟨a, rfl⟩⟩

end Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage
