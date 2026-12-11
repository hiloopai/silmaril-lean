module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written.Defs
public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Linked
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Binary.Written.Equation

/-! # Exact operands and unique solutions of the two constructor equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written
open Core Elaboration Reconstruction
open Source.Written (decl)
open Source.Written.Curried (singleton singletonTrees)
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {w v : World} {s : Scope}
  {span : Surface.Span} {ts : Surface.Targets} {b : Source.Binding} {pub : Publication}
  {e : Extension w v} {info : Classes.Adapter.Inventory} {x : LayoutAt P t s ts b}

theorem equation_iff {I : TypeModel} (h : x.tree.group.Realizes I) (δ : TyEnv 1)
    (m : Methods w info s x.tree x.clause) (u : Heads m) (M : Model w.frag)
    (hd : M.reduct w.data = Data.model) (hl : M.reduct w.lists = Lists.model)
    (dm : Val δ m.profile.dict) (f : Val δ (oracle x m.profile)) :
    Equation h δ m u M dm f ↔
      x.tree.Equations h δ m.profile.result (m.leaf.val.eval M δ ((emptyEnv δ).push dm))
        (m.node.val.eval M δ ((emptyEnv δ).push dm)) f :=
  Proofs.equation_iff h δ m u M hd hl dm f

def embed {r} (part : Component (Binary.rules P t) r P.types)
    (on : w.rules = some r) (types : w.types = P.types) : Hom (basis P.types).frag w.frag :=
  letI := P.types
  (part.includes on types).hom

structure Reading (P : Datatype.Adapter.Prepared) (t : Surface.Target) (e : Extension w v)
    (s : Scope) (ts : Surface.Targets) (b : Source.Binding) (pub : Publication) where
  rules : Elaboration.Rules
  on : w.rules = some rules
  types : w.types = P.types
  cls : Component (Classes.Adapter.rules t) rules P.types
  part : Component (Binary.rules P t) rules P.types
  layout : LayoutAt P t s ts b
  publication : pub = layout.publication
  imported : Imports w.frame layout.tree
  ops : Methods w (Classes.Adapter.inventory (cls.readNotes on) s.visible) s layout.tree layout.clause
  heads : Heads ops
  note : ∃ old, Prior (s.key layout.clause.fn) (ops.profile.qualified layout.tree) old
    (cls.readNotes (e.rules_eq.trans on))
  fn : Source.Written.Inputs.Definition e (s.key layout.clause.fn)
    (ops.body (embed part on types) (layout.realizes P))

variable (g : Reading P t e s ts b pub)

def Reading.foldSymbol : w.frag.Const ⟨1, g.layout.tree.foldTy g.ops.profile.result⟩ :=
  (embed g.part g.on g.types) _ ⟨(g.layout.tree, g.ops.profile.result), rfl, g.layout.realizes P⟩

inductive Contract (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Whole.Contract where
  | fold {w v : World} {e : Extension w v} {s span ts b pub} (g : Reading P t e s ts b pub) :
      Contract P t e s (decl span ts [b]) pub (singleton b (context g.ops))

def Reading.installation : Whole.Installation (Contract P t) e s (decl span ts [b]) pub :=
  ⟨_, .fold g, singletonTrees (tree g.ops g.heads)⟩

/-- At varying imports the stored definition always recomputes. A
source equation additionally needs a nominal interpretation of the
fold primitive. The class and instance values themselves may vary. -/
def Reading.Solves (N : Interpretation v.frag) : Prop :=
  letI := N.types
  let M := N.terms.reduct e.hom
  N.terms _ g.fn.symbol = (g.ops.body (embed g.part g.on g.types) (g.layout.realizes P)).value M ∧
    ∀ (h : g.layout.tree.group.Realizes N.types), M.reduct w.data = Data.model → M.reduct w.lists = Lists.model →
      (∀ δ, M _ g.foldSymbol δ = g.layout.tree.run h δ g.ops.profile.result) →
      ∀ δ dm f, Equation h δ g.ops g.heads M dm f ↔ f = N.terms _ g.fn.symbol δ dm

inductive Aligned (P : Datatype.Adapter.Prepared) (t : Surface.Target) {w v : World}
    {e : Extension w v} {s : Scope} (N : Interpretation v.frag) :
    {d : Surface.Decl} → {pub : Publication} → Whole.Installation (Contract P t) e s d pub → Prop where
  | fold {span : Surface.Span} {ts : Surface.Targets} {b : Source.Binding} {pub : Publication} (g : Reading P t e s ts b pub) :
      g.Solves N → Aligned P t N (g.installation (span := span))

def meaning (P : Datatype.Adapter.Prepared) (t : Surface.Target) :
    Standard.Denotation.Whole.Meaning (Contract P t) := fun i N => Aligned P t N i

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Written
