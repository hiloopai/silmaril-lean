module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Install
public import Silmaril.Logic.Lem.Recursion.Source.Written.Contract
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

/-! # Whole readings in declaration order, including interleaved and overlapping rows -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Written
open Core Reconstruction
open Source.Written (decl position body_at)
variable {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Source.Binding} {ps xs : List String}
  {S : Signature ps.length xs.length} {e : Exports ps S} {P : Pattern.Linker.Profile}
  (o : Origin P w s bs ps xs S e) {span : Surface.Span} {ts : Surface.Targets}

def operand (j : Fin bs.length) : Expression.Binding.Body w.lookup s.visible o.forms (bs.get j).body.val :=
  let h := o.header
  let q := (o.matrix.arms (h.owner j)).sites (h.args.result (h.owner j)) (h.offset j)
  let u := o.matrix.tree (h.owner j) (h.offset j)
  have eq := congrArg (fun row : Surface.Pattern × Surface.Expr => row.2.val) (h.original j)
  let root := Eq.mp (congrArg (fun b => Expression.Tree w.lookup s.visible ps o.forms q.locals q.ctx b q.type) eq) u
  (Expression.Binding.annotated o.matrix.exposes (Expression.Binding.start (bs.get j).body)
    (bs.get j).annotation root).body

def plan : Whole.Plan (decl span ts bs) := fun j =>
  let u := operand o (position j)
  .single ⟨ps, u.locals, u.ctx, u.type, o.forms⟩

def trees : (plan (span := span) (ts := ts) o).Trees w s := fun j _ =>
  (body_at j).symm ▸ (operand o (position j)).tree

inductive Reading (t : Surface.Target) (P : Pattern.Linker.Profile) :
    {w v : Elaboration.World} → Elaboration.Extension w v → (s : Elaboration.Scope) →
    (d : Surface.Decl) → Elaboration.Publication → (p : Whole.Plan d) → p.Trees w s → Prop where
  | group {w : Elaboration.World} {s bs ps xs S e : _} (o : Origin P w s bs ps xs S e) (q : Implementation o) {span ts r : _}
      (inc : Elaboration.Component (rules t P) r w.types) (hr : w.rules = some r)
      (sel : Elaboration.selected t ts = true) :
      Reading t P (install (d := decl span ts bs) o q inc hr rfl sel).extension s
        (decl span ts bs) {values := xs} (plan o) (trees o)

def profile (t : Surface.Target) (P : Pattern.Linker.Profile) : Whole.Profile :=
  { Whole.Profile.ordinary with install := fun f s d p a => ∃ u, Reading t P f s d p a u }

def alignment (t : Surface.Target) (P : Pattern.Linker.Profile) : Whole.Alignment (profile t P) :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok,
    fun {_ _ f s d p} x => Reading t P f s d p x.plan x.trees⟩

def atDeclaration (q : Implementation o) {t r d}
    (inc : Elaboration.Component (rules t P) r w.types) (hr : w.rules = some r)
    (shape : d.val = .value (.recursive ts bs)) (sel : Elaboration.selected t ts = true) :
    {x : Whole.Installation (profile t P).install (install o q inc hr shape sel).extension s d {values := xs} //
      (alignment t P).install x} := by
  obtain ⟨span, node⟩ := d
  cases shape
  exact ⟨⟨plan o, ⟨_, .group o q inc hr sel⟩, trees o⟩, .group o q inc hr sel⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Written
