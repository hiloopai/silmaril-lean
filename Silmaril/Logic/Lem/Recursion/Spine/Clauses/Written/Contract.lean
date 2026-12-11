module

public import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Thms

/-! # The input law at the exact publication and operand plan -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
open Core Elaboration Reconstruction
open Recursion.Clauses.Written (Lexicon Assumptions)
open Lem.Standard.Denotation.Whole (inputLaw input_iff)
variable {w v : World} {s : Scope} {t : Surface.Target} {e : Extension w v} {bs : List Source.Binding}
    {loc : Surface.Span} {ts : Surface.Targets} {k : Nat}

def Reading.pub (g : Reading t e s bs) : Publication := { values := [Source.name g.binding] }

inductive Contract (t : Surface.Target) : Whole.Contract where
  | clauses {w v : World} {e : Extension w v} {s loc ts bs k}
      (g : Reading t e s bs) (ok : selected t ts) (h : Order g.origin.split bs k) :
      Contract t e s (Source.Written.decl loc ts bs) g.pub (g.entries h).plan

def Reading.installation (g : Reading t e s bs) (ok : selected t ts) (h : Order g.origin.split bs k) :
    Whole.Installation (Contract t) e s (Source.Written.decl loc ts bs) g.pub :=
  ⟨_, .clauses g ok h, (g.entries h).trees⟩

def Reading.Solves (g : Reading t e s bs) (N : Interpretation v.frag) : Prop :=
  letI := N.types
  let M := N.terms.reduct e.hom
  N.terms _ g.exported.symbol = (g.compiled.body w.data w.lists).value M ∧
    ∀ m, Assumptions g.lex s g.origin.sig.params M m →
      (∀ T, g.Equations M m T ↔ T = g.table N.terms) ∧
      g.origin.arms.Targets w.lists (M.sum (g.table N.terms))

inductive Aligned (t : Surface.Target) {w v : World} {e : Extension w v} {s : Scope} (N : Interpretation v.frag) :
    {d : Surface.Decl} → {p : Publication} → Whole.Installation (Contract t) e s d p → Prop where
  | clauses {loc : Surface.Span} {ts : Surface.Targets} {bs k}
      (g : Reading t e s bs) (ok : selected t ts) (h : Order g.origin.split bs k) :
      g.Solves N → Aligned t N (g.installation (loc := loc) ok h)

def meaning (t : Surface.Target) : Lem.Standard.Denotation.Whole.Meaning (Contract t) :=
  fun x N => Aligned t N x

theorem Reading.solves (g : Reading t e s bs) {A C N} (ok : N ∈ (Development.follow A e C).admitted) :
    g.Solves N :=
  let eq := g.exported.equation ok
  let table := g.table_eq N.terms eq
  ⟨eq, fun _ h => ⟨fun T => (g.unique h T).trans (Iff.of_eq (congrArg (T = ·) table.symm)),
    (g.targets_iff h _).mpr ((g.unique h _).mpr table)⟩⟩

theorem Reading.valid (g : Reading t e s bs) (ok : selected t ts) (h : Order g.origin.split bs k)
    (A : Development.InstallPolicy) :
    inputLaw A (meaning t) (g.installation (loc := loc) ok h) :=
  (input_iff _).mpr fun _ _ x => .clauses g ok h (g.solves x)

theorem Reading.found (g : Reading t e s bs) {pub} (ok : selected t ts) (pubEq : pub = g.pub)
    (A : Development.InstallPolicy) :
    ∃ x : Whole.Installation (Contract t) e s (Source.Written.decl loc ts bs) pub, inputLaw A (meaning t) x := by
  subst pub
  obtain ⟨k, h⟩ := g.ordered
  exact ⟨g.installation ok h, g.valid ok h A⟩

end Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
