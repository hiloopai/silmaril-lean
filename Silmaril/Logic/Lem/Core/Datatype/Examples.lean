module

public import Silmaril.Logic.Lem.Core.Datatype
public import Silmaril.Logic.Lem.Core.Library.Thms
public import Silmaril.Logic.Lem.Core.Notation
public import Silmaril.Logic.Lem.Core.ToHOL.Thms

/-! # Linking and folding a polymorphic binary tree -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core.Datatype.Examples

/-- The recursive constructor comes first. Only the second constructor can
supply the nonemptiness witness. -/
abbrev tree : Decl := ⟨["Demo"], "tree", 1, [⟨"Fork", [], 2⟩, ⟨"Leaf", [0], 0⟩]⟩

def checked : tree.Checked := tree.check?.get (by decide)

def base : tree.Base := checked.base

example : base.val.val = 1 := rfl

local instance types : TypeModel := tree.install base TypeModel.unit

theorem realized : tree.Realizes types := tree.realizes_install base TypeModel.unit

abbrev F := Data.fragment.sum tree.fragment

def model : Model F := Data.model.sum realized.model

abbrev args : Fin 1 → Ty 0 := fun _ => .bool

abbrev T := tree.self args

abbrev Closed (a : Ty 0) := Term F Fin.elim0 a

def fork : Closed (.arr T (.arr T T)) := (tree.ctorTerm args 0).map Hom.right

def leaf : Closed (.arr .bool T) := (tree.ctorTerm args 1).map Hom.right

def sample (x y z : Bool) : Closed T :=
  lem_app% fork [.app leaf (.bool x), lem_app% fork [.app leaf (.bool y), .app leaf (.bool z)]]

def anyLeaf : Closed (.arr T .bool) :=
  let either : Closed (.arr .bool (.arr .bool .bool)) :=
    .lam (.lam (lem_app% ((Data.cond .bool).map Hom.left) [.var 1, .bool true, .var 0]))
  lem_app% ((tree.foldTerm args .bool).map Hom.right) [either, .lam (.var 0)]

def isLeaf : Closed (.arr T .bool) :=
  lem_app% ((tree.caseTerm args .bool).map Hom.right)
    [.lam (.lam (.bool false)), .lam (.bool true)]

def observed (x y z : Bool) : Bool :=
  lem_value% model [] (.app anyLeaf (sample x y z))

theorem observed_eq (x y z : Bool) : observed x y z = (x || y || z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- The same computed value in the induced sorted HOL model. -/
theorem observed_hol (x y z : Bool) (free : @HOL.FreeEnv _ (ToHOL.families F (n := 0) Fin.elim0)) :
    @HOL.Eval _ _ (ToHOL.families F Fin.elim0) (ToHOL.primitives model Fin.elim0) 0
      (ToHOL.ctx F Fin.elim0) free (ToHOL.env F Fin.elim0 (fun i => i.elim0))
      (ToHOL.term (Term.app anyLeaf (sample x y z)).erase) .boolTy (x || y || z) := by
  apply (ToHOL.eval_iff model Fin.elim0 free (.app anyLeaf (sample x y z)) _ _).mpr
  exact (observed_eq x y z).symm

example : (Term.app isLeaf (sample true false false)).value model Fin.elim0 = false := rfl

example : (Term.app isLeaf (.app leaf (.bool false))).value model Fin.elim0 = true := rfl

example : anyLeaf.erase.infer Fin.elim0 = some ⟨_, anyLeaf⟩ := anyLeaf.infer_erase

/-- A second nominal declaration can wrap an instance of the first. -/
abbrev maybe : Decl := ⟨["Demo"], "maybe", 1, [⟨"Absent", [], 0⟩, ⟨"Present", [0], 0⟩]⟩

def maybeBase := (maybe.check?.get (by decide)).base

section

local instance bothTypes : TypeModel := maybe.install maybeBase types

theorem treeStillRealized : tree.Realizes bothTypes :=
  realized.bind_other tree maybe.head (by decide) (maybe.meaning maybeBase)

def bothModel : Model (tree.fragment.sum maybe.fragment) :=
  treeStillRealized.model.sum (maybe.realizes_install maybeBase types).model

def wrapped : Term (tree.fragment.sum maybe.fragment) Fin.elim0 (maybe.self (fun _ => T)) :=
  .app ((maybe.ctorTerm (fun _ => T) 1).map Hom.right)
    (.app ((tree.ctorTerm args 1).map Hom.left) (.bool true))

def present : Term (tree.fragment.sum maybe.fragment) Fin.elim0 (.bool : Ty 0) :=
  lem_app% ((maybe.caseTerm (fun _ => T) .bool).map Hom.right)
    [.bool false, .lam (.bool true), wrapped]

example : present.value bothModel Fin.elim0 = true := rfl

end

/-- A recursive clause with no finite leaf cannot be admitted, even with a payload. -/
def loop : Decl := ⟨["Demo"], "loop", 1, [⟨"Again", [0], 1⟩]⟩

example : loop.base? = none := rfl

theorem loop_empty (δ : TyEnv loop.params) : ¬ Nonempty (loop.Tree δ) := by
  rw [← loop.base_iff]
  decide

def clash : Decl := ⟨["Demo"], "bad", 0, [⟨"C", [], 0⟩, ⟨"C", [], 1⟩]⟩

example : clash.base?.isSome = true ∧ clash.check? = none := ⟨rfl, rfl⟩

end Silmaril.Logic.Lem.Core.Datatype.Examples
