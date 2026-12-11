module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Separate.Site.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Separate.Closure
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Separate.Binding

/-! # Compose witness checking across arbitrary later declarations -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate

open Core Generation
open Elaboration (Scope World Frame Extension Namespace Key)
variable {f : Family} {T : TypeModel} {w v z : World} {s : Scope}
  {rs : List Surface.Relation} {cs : List Surface.Rule} {i : f.Id}

/-- When the name ban covers these keys, no ordinary operand
can refer to any of them, even by a qualified path. -/
theorem covered_excludes {ns : Namespace} {x xs k} (r : ns.Resolves (x :: xs) k)
    {keys : List Key} {ban n e} (cov : covered keys n ns ban) (hk : k ∈ keys)
    (ordinary : Ordinary ban e) : ¬ Refers x e :=
  fun ref => ordinary.excludes ref (Proofs.protectedRoot r cov hk)

theorem Pair.unchanged (p : Pair f i w.frame) (e : Extension w v) (ht : w.types = T) (C : f.Codec T)
    (q : Pair f i v.frame) : q.input (e.types_eq.trans ht) C = p.input ht C :=
  Proofs.unchanged p e ht C q

theorem Certified.after {C : f.Codec T} {ht : w.types = T}
    (h : Certified C w.frame ht i) (e : Extension w v) : Certified C v.frame (e.types_eq.trans ht) i := by
  obtain ⟨p, h⟩ := h
  exact ⟨p.after e, by rw [p.unchanged e ht C]; exact h⟩

namespace Group
variable (g : Group f w s rs cs) (C : f.Codec w.types) (Q : Adapter.Full w.types)

theorem at_slot (k) : (g.site C).row (g.slot k) = some (g.row k) := Proofs.at_slot g C k

theorem local_head (k) : (g.site C).input (g.ctor k).head = none := Proofs.local_head g C k

theorem closed_iff (X : Relations w.types f.sig Fin.elim0) :
    (g.site C).Closed X ↔ g.Closed C X := Proofs.closed g C X

theorem least : IsLeast {X | g.Closed C X} (g.site C).denotes :=
  let h := (g.site C).least
  ⟨(g.closed_iff C _).mp h.1, fun _ ok => h.2 ((g.closed_iff C _).mpr ok)⟩

/-- Uncurrying the nominal constructor recovers every local and every
direct child at the original indices, including earlier witnesses. -/
theorem make_eq (k : Fin cs.length) (ρ : @Env 0 _ w.types Fin.elim0 (g.ctor k).locals.types)
    (sub : ∀ j, f.shape.value w.types Fin.elim0 ((g.ctor k).child j)) :
    letI := w.types
    Curried.uncurry Fin.elim0 (g.childTypes k) (f.wit (g.ctor k).head)
      (Curried.uncurry Fin.elim0 (g.ctor k).locals.types _ (g.make C k) ρ)
      (fun j => C.value _ (sub j)) = C.value _ (.node (g.slot k) ρ sub) :=
  Proofs.make_eq g C k ρ sub

/-- Per-witness behavior is independent of any earlier range
hypothesis. Each child must return the *particular* required tuple. -/
theorem run_node (k : Fin cs.length) (ρ : @Env 0 _ w.types Fin.elim0 (g.ctor k).locals.types)
    (sub : ∀ j, f.shape.value w.types Fin.elim0 ((g.ctor k).child j))
    (xs : Args w.types f.sig Fin.elim0 (g.ctor k).head) :
    g.run C Q (.node (g.slot k) ρ sub) = some xs ↔
      (g.row k ρ).guards = true ∧ (∀ j, g.run C Q (sub j) = some ((g.row k ρ).direct j)) ∧
      (∀ a ∈ (g.row k ρ).mapped, a.holds (g.site C).denotes) ∧ (g.row k ρ).head = xs := by
  unfold run
  rw [(g.site C).read_node C.eqs _ (g.at_slot C k) (g.local_head C k) ρ sub xs]
  simp only [Site.accepts_iff]

theorem exact_inputs (earlier : ∀ i, (g.prior i).isSome → Certified C w.frame rfl i) :
    (g.site C).ExactInputs := Proofs.exact_inputs g C earlier

theorem checker_range (earlier : ∀ i, (g.prior i).isSome → Certified C w.frame rfl i)
    (xs : Args w.types f.sig Fin.elim0 i) :
    (∃ tree, g.run C Q tree = some xs) ↔ ∀ X, g.Closed C X → xs ∈ X i :=
  ((g.site C).range_iff _ _ (g.exact_inputs C earlier) ((g.site C).accepts_iff Q) xs).trans
    ⟨fun hx _ h => (g.least C).2 h _ hx, fun hx => hx _ (g.least C).1⟩

/-- Start with an empty list, then prepend each group's members.
Only the inclusion of the used indices in the preceding list must
be checked for each step. The extension can contain arbitrary jobs. -/
theorem next (ha : g.Advertised) (on : w.rules.isSome)
    (e : Extension (w.install (g.package C Q ha)) v) (known : List f.Id)
    (prev : ∀ i ∈ known, Certified C w.frame rfl i)
    (used : ∀ i, (g.prior i).isSome → i ∈ known) :
    ∀ i ∈ List.ofFn g.current ++ known, Certified C v.frame e.types_eq i :=
  Proofs.next g C Q ha on e known prev used

variable {g C Q}

theorem Represents.after (h : g.Represents C Q v.frame) (e : Extension v z) :
    g.Represents C Q z.frame := Proofs.after g C Q h e

theorem Represents.binding {v : Frame} (h : g.Represents C Q v) (ht : v.types = w.types) (j : Fin rs.length) :
    ∃ p : Pair f (g.current j) v, p.input ht C =
      ⟨fun xs => (g.site C).accepts Q ⟨g.current j, xs⟩, g.run C Q⟩ :=
  Proofs.binding g C Q h ht j

theorem Represents.constructor {v : Frame} (h : g.Represents C Q v) (ht : v.types = w.types) (k : Fin cs.length) :
    ∃ x : SymbolAt v (g.key ⟨_, .ctor k⟩) (g.ctorType k), v.runtimeAt ht _ x.val Fin.elim0 = g.make C k := by
  obtain ⟨_, _, eq, keys⟩ := h
  exact ⟨⟨_, keys ⟨_, .ctor k⟩⟩, congrFun (congrFun (congrFun eq _) (.inr (.ctor k))) Fin.elim0⟩

/-- One step of the induction on installations. Only actually used
inputs need certificates. The first group needs none. -/
theorem Represents.certified {v : Frame} (h : g.Represents C Q v) (ht : v.types = w.types)
    (earlier : ∀ i, (g.prior i).isSome → Certified C w.frame rfl i) (j : Fin rs.length) :
    Certified C v ht (g.current j) := Proofs.certified g C Q h ht earlier j

end Group
end Silmaril.Logic.Lem.Indreln.Source.Separate
