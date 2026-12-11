module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Forms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Depth
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Constructors
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

/-! # Reading derivations from original syntax and an existing Core term -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read
open Core Elaboration

variable (w : World) (ns : Namespace) {ps : List String} {X : Forms ps}
    (code : Handler X (Site.Code w.frag)) (ok : Condition X w.frag)

def decline : Reader w ns code ok := fun _ _ _ {_} _ => none

/-- The depth limit applies to each path, including any extended forms.
An extension gets the same reader at smaller depth and may change scope. -/
def read (ext : Step w ns code ok) : Nat → Reader w ns code ok
  | 0 => decline w ns code ok
  | k+1 => fun ls Γ e {_} t =>
    let go := read ext k
    basic (k+1) go ls Γ e t <|> constructors go ls Γ e t <|> ext go ls Γ e t

def ordinary? (ls : List String) (Γ : Ctx ps.length ls.length)
    (e : Surface.ExprNode) {a : Ty ps.length} (t : Term w.frag Γ a) (fuel := depth e) :
    Option {u : Tree w.lookup ns ps (ordinary ps) ls Γ e a // u.emit noForms = t} :=
  (read w ns noForms (fun _ _ => True) (fun _ => decline w ns _ _) fuel ls Γ e t).map
    fun u => ⟨u.tree, u.emits⟩

variable {w ns code ok} {ls : List String} {Γ : Ctx ps.length ls.length}
    {e : Surface.ExprNode} {a : Ty ps.length} {t : Term w.frag Γ a}

theorem Result.lowers (u : Result w ns code ok ls Γ e t) (h : Licensed w ns code ok) :
    Lowers w ns ps ls Γ e a t.erase :=
  u.emits ▸ u.tree.lowers h u.meets

theorem Result.eval (u : Result w ns code ok ls Γ e t) {D : TypeModel} :
    letI := D
    ∀ {M : Model w.frag} {δ : TyEnv ps.length} {meaning : Handler X (Site.Value δ)},
      M.reduct w.data = Data.model → M.reduct w.lists = Lists.model →
      Realizes M δ code ok meaning → t.eval M δ = u.tree.denote M δ meaning := by
  let _ := D
  intro M δ meaning data lists h
  exact (congrArg (fun x => x.eval M δ) u.emits.symm).trans (u.tree.eval_emit data lists h u.meets)

end Silmaril.Logic.Lem.Reconstruction.Expression.Read
