module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed

/-! # Evaluating a signed match on its original scrutinee -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed
open Core Elaboration Reconstruction.Expression

variable {a : Family} {i : a.Id} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    (m : Member a i s bs) {I : TypeModel} {F : Fragment} {get : Lookup F} {X : Forms []}

/-- The exact scrutinee, including grouping, and a tree reading the
named final parameter. -/
structure Start (get : Lookup F) (X : Forms []) where
  e : Surface.Expr
  atSource : (bs.get m.index).body.val = .cases (some e) m.form.rows
  name : Traversal.localName e = some m.form.input.name.val
  tree : Input m (get := get) (X := X) e.val
  reads : Reads m tree

theorem start : Nonempty (Start m get X) := by
  obtain ⟨_, e, eq, name⟩ := m.form.written
  obtain ⟨z, hz⟩ := Proofs.scrutinee (get := get) (X := X) m e name
  exact ⟨⟨e, congrArg (·.body.val) eq, name, z, hz⟩⟩

variable {m} (b : Start m get X) (ts : Arms m (get := get) (X := X))

def Start.treeOf := assemble m b.e b.name b.tree ts

/-- In any interpretation of the other forms, the full source match
selects the specified constructor arm on its fields. -/
theorem Start.evaluate (M : @Model I F) (δ : TyEnv 0) (H : Handler X (Site.Value δ))
    (h : a.G.Realizes I) (f : a.Table (I := I) δ)
    (c : a.G.Tag i) (xs : Inputs (I := I) δ a i c) (vs : a.Args (I := I) δ) :
    let y := h.make Fin.elim0 δ i c xs
    (b.treeOf ts).denote (ps := []) M δ (Handler.sum (meaning m h δ) H) (env m δ f y vs) =
      (ts c).denote (ps := []) M δ H (Written.env (m.env c) δ f y xs vs) :=
  Proofs.evaluate m δ f vs b.e b.name b.tree b.reads ts M H h c xs

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Signed
