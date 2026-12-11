module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Linked
public import Silmaril.Logic.Lem.Recursion.Targets.Thms

/-! # Polymorphic equations with the installed function and both original methods -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary
open Core Elaboration Indreln.Binders
variable {w : World} {info : Classes.Adapter.Inventory} {s : Scope} {c : Clause} {a : Tree}

namespace Methods
variable (m : Methods w info s a c) (i : Hom a.group.fragment w.frag)

def leafSym : w.frag.Const ⟨1, Tree.param.arr a.self⟩ :=
  i _ (Datatype.Group.Sym.op (G := a.group) Fin.elim0 Tree.root Tree.tip .ctor)

def nodeSym : w.frag.Const ⟨1, a.self.arr (a.self.arr a.self)⟩ :=
  i _ (Datatype.Group.Sym.op (G := a.group) Fin.elim0 Tree.root Tree.fork .ctor)

abbrev row (fork : Bool) := m.profile.dict.arr
  (if fork then a.self.arr (a.self.arr m.profile.result) else Tree.method m.profile.result)

/-- On the right, bind the elaborated binary operator before both
children. Each call uses the same dictionary as the parent call. -/
def sides (f : w.frag.Const ⟨1, m.type⟩) :
    (j : Bool) → Term w.frag Fin.elim0 (m.row j) × Term w.frag Fin.elim0 (m.row j)
  | false =>
    (.lam (.lam (.app (.app (global f) (.var 1)) (.app (global (leafSym i)) (.var 0)))), .lam m.leaf.val)
  | true =>
    (.lam (.lam (.lam (.app (.app (global f) (.var 2)) (.app (.app (global (nodeSym i)) (.var 1)) (.var 0))))),
     .lam (.app (.lam (.lam (.lam (.app (.app (.var 2) (.app (.app (global f) (.var 3)) (.var 1)))
       (.app (.app (global f) (.var 3)) (.var 0)))))) m.node.val))

end Methods
end Silmaril.Logic.Lem.Recursion.Nominal.Binary
