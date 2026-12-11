module

public import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Defs
public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Contract
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Lists
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Clauses.Written.Order

/-! # Unique solutions and target comparisons for joined clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
open Core Elaboration Reconstruction
open Recursion.Clauses.Written (Lexicon Entries Assumptions Meanings designated)
open Recursion.Source.Written
variable {w v : World} {s : Scope} {t : Surface.Target} {e : Extension w v} {bs : List Source.Binding}
    {loc : Surface.Span} {ts : Surface.Targets} {k : Nat} {I : TypeModel} {M : @Model I w.frag}

namespace Reading
variable (g : Reading t e s bs)

theorem ordered : ∃ k, Order g.origin.split bs k :=
  Proofs.order g.joined g.multiple g.origin.split

theorem bodies_eq (order : Order g.origin.split bs k) :
    (g.bodies k).map Sigma.fst = Whole.operands (Source.Written.decl loc ts bs).val :=
  Proofs.bodies g order

def entries (order : Order g.origin.split bs k) :
    Entries w s (g.lex.forms s g.origin.sig.params) (Source.Written.decl loc ts bs) :=
  ⟨g.bodies k, g.bodies_eq order⟩

theorem meets (order : Order g.origin.split bs k)
    (i : Fin (Whole.operands (Source.Written.decl loc ts bs).val).length) :
    ((g.entries (loc := loc) (ts := ts) order).body i).tree.Meets (g.lex.code s g.origin.sig.params)
      (g.lex.ready s g.origin.sig.params) :=
  Entries.meets _ i (Proofs.bodies_meet g k)

abbrev dispatch := Curried.list g.origin.toPlan

abbrev parts : Curried.Parts s g.dispatch where
  forms := g.lex.forms s g.origin.sig.params
  code := g.lex.code s g.origin.sig.params
  ok := g.lex.ready s g.origin.sig.params
  licensed := g.lex.licensed s g.origin.sig.params
  part := Fin.cases g.nil (Fin.cases g.cons (fun i => i.elim0))

/-- Supply the original candidate in both arms. Pattern functions
select the first matching child at the designated interpretation. -/
def Equations (M : Model w.frag) (m : Meanings g.lex s g.origin.sig.params I)
    (T : Model (Spine.decl g.origin.sig.result)) : Prop :=
  ∀ δ, let f := T _ .fresh δ
    f = g.dispatch.step δ (fun i => (g.parts.part i).tree.denote M δ (m δ)) f

theorem equations_iff {m} (h : Assumptions g.lex s g.origin.sig.params M m)
    (T : Model (Spine.decl g.origin.sig.result)) :
    g.Equations M m T ↔ g.dispatch.Equations M T :=
  forall_congr' fun δ => Iff.of_eq (congrArg (fun y => T _ .fresh δ = g.dispatch.step δ y (T _ .fresh δ))
    (funext fun i => ((g.parts.part i).eval h.1 h.2.1 (h.2.2 δ)).symm))

theorem unique {m} (h : Assumptions g.lex s g.origin.sig.params M m)
    (T : Model (Spine.decl g.origin.sig.result)) :
    g.Equations M m T ↔ T = (Elaboration.define (s := g.origin.sig.scheme) (g.compiled.body w.data w.lists)).model M :=
  ((g.equations_iff h T).trans (Curried.list_iff g.origin M T)).trans
    ((g.origin.valid_iff _).symm.trans (g.compiled.implements _ _ _ _ h.1 h.2.1 T))

theorem targets_iff {m} (h : Assumptions g.lex s g.origin.sig.params M m)
    (T : Model (Spine.decl g.origin.sig.result)) :
    g.origin.arms.Targets w.lists (M.sum T) ↔ g.Equations M m T :=
  (g.origin.targets_iff (M.sum T) h.2.1).trans ((g.equations_iff h T).trans (Curried.list_iff g.origin M T)).symm

def table (N : Model v.frag) : Model (Spine.decl g.origin.sig.result) :=
  fun _ .fresh => N _ g.exported.symbol

theorem table_eq (N : Model v.frag)
    (hs : N _ g.exported.symbol = (g.compiled.body w.data w.lists).value M) :
    g.table N = (Elaboration.define (s := g.origin.sig.scheme) (g.compiled.body w.data w.lists)).model M := by
  funext sc c
  cases c
  exact hs

theorem runtime (T : @Model w.types (Spine.decl g.origin.sig.result)) :
    g.Equations w.runtime (g.lex.meaning s g.origin.sig.params) T ↔ T = g.table (v.runtimeAt e.types_eq) :=
  (g.unique (designated g.lex _) T).trans (Iff.of_eq (congrArg (T = ·) (g.table_eq _ g.exported.designated).symm))

end Reading
end Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
