module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Linked
public import Silmaril.Logic.Lem.Recursion.Targets.Thms

/-! # Deep equations over the completed source signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal
open Core Elaboration Indreln.Binders
variable {k : Elaboration.Key} {v : Elaboration.Frame} {a : Tree}

/-- Standard's own inclusion of the realized constructor operators. -/
def constructors {t r fs} (p : Standard.Prepared t) (std : Component p.rules r p.types)
    (b : DevelopmentWith r p.types fs) (h : a.group.Realizes b.world.types) :
    @Pattern.Includes b.world.types _ _ b.world.runtime h.model :=
  let casesPart := p.casePart (p.syntaxPart (p.expressionPart.trans std))
  let viewPart := (Component.left (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans casesPart
  let V := p.views viewPart b.world b.files.extension.rules_eq b.files.extension.types_eq
  includeThrough V.data.includes (Datatype.Adapter.inclusion h)

namespace Exports
variable (u : Exports v k a) (m : Hom a.group.fragment v.frag)

def allRef : Ref v.frag 0 := ⟨_, u.all, fun _ => a.edge⟩

def leaf : v.frag.Const ⟨0, a.result.arr a.self⟩ :=
  m _ (Datatype.Group.Sym.op (G := a.group) Fin.elim0 Tree.root Tree.tip .ctor)

def node : v.frag.Const ⟨0, a.edge.list.arr a.self⟩ :=
  m _ (Datatype.Group.Sym.op (G := a.group) Fin.elim0 Tree.root Tree.fork .ctor)

def row (a : Tree) (node : Bool) := (if node then a.edge.list else a.result).arr a.result

/-- In the node callback locals are the labeled child, the forwarded
input and the original list. The predicate calls the exported function. -/
def sides : (j : Bool) → Term v.frag Fin.elim0 (row a j) × Term v.frag Fin.elim0 (row a j)
  | false => (.lam (.app (global u.fn) (.app (global (leaf m)) (.var 0))), .lam (.var 0))
  | true =>
    (.lam (.app (global u.fn) (.app (global (node m)) (.var 0))),
     .lam (.lam (.app (.app (u.allRef.term (a := All.ty a.edge) rfl)
       (.lam (.app (.app (global u.fn) (.app ((Data.snd _ _).map v.data) (.var 0))) (.var 1)))) (.var 1))))

end Exports
end Silmaril.Logic.Lem.Recursion.Nominal.Traversal
