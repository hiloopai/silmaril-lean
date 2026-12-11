module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Separate.Whole.Direct

/-! # Original operands of a separately installed witness group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate
open Core Reconstruction
open Elaboration (World Scope Extension Publication)

variable {w v : World} {s : Scope} {ts : Surface.Targets} {rs : List Surface.Relation}
  {cs : List Surface.Rule} {p : Publication} {t : Surface.Target} {f : Family} {T : TypeModel}

theorem direct_links {m : Nat} {σ : Signature 0 m} {ctx : Context w [] σ}
    {ls Γ e} (b : Mapped.Body ctx ls Γ e) (h : usesLists b ≠ true) :
    PremiseLinks ctx ls Γ e b.direct := Proofs.directLinks b h

namespace Group
variable (g : Group f w s rs cs)

/-- Direct premises need no list library, even in a group with traversals. -/
noncomputable def premise (k : Fin cs.length) :
    Expression.Tree w.lookup s.visible [] (Mapped.forms (f.ctx w s rs))
      (localNames (cs.get k)) (g.clause k).locals (cs.get k).premise.val .bool :=
  let b := (g.clause k).body
  if h : usesLists b = true then b.tree (g.library ⟨k, h⟩)
  else (Syntax.premise_iff.mp (direct_links b h)).choose.tree.mapForms Expression.Forms.left

noncomputable def trees : Source.Coverage.ClauseTrees w.frame s.visible cs
  | ⟨k, none⟩ =>
    ⟨⟨[], localNames (cs.get k), (g.clause k).locals, .bool, Mapped.forms (f.ctx w s rs)⟩, g.premise k⟩
  | ⟨k, some j⟩ =>
    let a := (g.clause k).conclusion
    let i := j.cast a.arity
    ⟨⟨[], localNames (cs.get k), (g.clause k).locals, (f.sig a.rel).types i,
      Expression.Installed w s.visible []⟩, (a.args i).tree⟩

end Group

namespace Coverage

/-- A resolution at the actual preceding and following frames, with
the codec fixed by the policy for all groups in the family. -/
structure Evidence (t : Surface.Target) (C : f.Codec T) (e : Extension w v)
    (s : Scope) (d : Surface.Decl) (p : Publication) where
  active : w.rules.map Elaboration.Rules.target = some t
  targets : Surface.Targets
  members : List Surface.Relation
  clauses : List Surface.Rule
  original : d.val = .relations targets members clauses
  selected : Elaboration.selected t targets
  published : p = Adapter.publication s members clauses
  prev : World
  same : w.frame = prev.frame
  carriers : prev.types = T
  group : Group f prev s members clauses
  advertised : group.Advertised
  full : Adapter.Full prev.types
  represents : group.Represents (carriers.symm ▸ C) full v.frame

variable {C : f.Codec T} {e : Extension w v} {d : Surface.Decl} (a : Evidence t C e s d p)

abbrev Evidence.codec := a.carriers.symm ▸ C

/-- Old terms follow the issued extension. New terms use the canonical names. -/
noncomputable def Evidence.embed : Hom (a.prev.frag.sum a.group.fragment) v.frag := fun ty =>
  Sum.elim ((Source.Coverage.transport a.same.symm).comp e.hom ty)
    (Hom.right.comp a.represents.choose_spec.choose ty)

noncomputable def Evidence.trees : Source.Coverage.ClauseTrees w.frame s.visible a.clauses :=
  a.same.symm ▸ a.group.trees

def contract (t : Surface.Target) (C : f.Codec T) : Whole.Contract :=
  fun e s d p plan => ∃ a : Evidence t C e s d p, plan = a.trees.plan a.original

noncomputable def Evidence.installation : Whole.Installation (contract t C) e s d p :=
  ⟨a.trees.plan a.original, ⟨a, rfl⟩, a.trees.trees a.original⟩

def law (t : Surface.Target) (C : f.Codec T) : Whole.Contract.Law (contract t C) :=
  fun {_ _ e s d p} x => ∃ a : Evidence t C e s d p, x = a.installation

def alignment (t : Surface.Target) (C : f.Codec T) :
    Whole.Alignment {Whole.Profile.ordinary with install := contract t C} :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, law t C⟩

end Coverage
end Silmaril.Logic.Lem.Indreln.Source.Separate
