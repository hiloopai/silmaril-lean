module

public import Silmaril.Logic.Lem.Numeric.Class.Rules
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Reading a numeric class method by source key, size and dictionary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Meaning
open Reconstruction.Expression
open Elaboration (Namespace World Rules NoteMap)
open Core (TypeModel Model TyEnv)
variable {w : World} {ns : Namespace} {notes : List Note} {ps : List String}

/-- Only the reference is special. Applications and all their written
operands can be typed and interpreted by any enclosing profile. -/
inductive Form (w : World) (notes : List Note) (ns : Namespace) (ps : List String) :
    Site ps → {n : Nat} → (Fin n → Site ps) → Type 1 where
  | method {ls Γ p} (u : Call w notes ns p) :
      ls.finIdxOf? p.root.val = none → TupleShape.clear (u.type ps.length) →
      Form w notes ns ps ⟨ls, Γ, .ident p, u.type ps.length⟩ Fin.elim0
  | family {ls Γ p} (u : Qualified.Closed w notes ns p Γ) :
      ls.finIdxOf? p.root.val = none → Form w notes ns ps ⟨ls, Γ, .ident p, u.type⟩ Fin.elim0

def code : Handler (Form w notes ns ps) (Site.Code w.frag)
  | _, _, _, .method u _ _, _ => u.term
  | _, _, _, .family u _, _ => u.term

def value {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv ps.length) :
    Handler (Form w notes ns ps) (@Site.Value ps D δ)
  | _, _, _, .method u _ _, _, _ => u.value M δ
  | _, _, _, .family u _, _, ρ => u.value M δ ρ

private theorem rule {r} (hr : w.rules = some r) (m : NoteMap Note r.Note)
    {q n qs} (tag : Form w (history hr m) ns ps q (n := n) qs) (xs : ∀ i, (qs i).Code w.frag) :
    Expression w.frame ns ps q.locals q.ctx q.node q.type (code tag xs) := by
  cases tag with
  | method u free clear => exact .method w hr m u free clear
  | family u free => exact .family w hr m u free

theorem licensed {t r} (hr : w.rules = some r) (m : NoteMap Note r.Note)
    (inc : (rules t).Included r) (ok : Condition (Form w (history hr m) ns ps) w.frag) :
    Licensed w ns code ok := by
  intro _ _ _ tag xs _ _
  have h := inc.2.1 _ _ _ _ _ _ _ _ (rule hr m tag xs)
  simpa [Elaboration.Checked.adapt, Core.Term.map_id, Site.Lowered] using (Elaboration.Checked.adapt _ hr h).lowers

theorem realizes {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv ps.length)
    (data : M.reduct w.data = Core.Data.model) (ok : Condition (Form w notes ns ps) w.frag) :
    Realizes M δ code ok (value M δ) := by
  intro _ _ _ tag _ _; funext ρ; cases tag with
  | method u _ _ => exact u.eval M data δ ρ
  | family u _ => exact u.head.correct _ _ u.args M δ ρ

def ready : Condition (Form w notes ns ps) w.frag := fun _ _ => True

/-- The saved type supplies observations, never a dictionary. Resolve
the original path again and compare the entire projected factory term. -/
def proposer (w : World) (notes : List Note) (ns : Namespace)
    (atSite : Option (Adapter.Constrained.Site w) := none) :
    Read.Proposer w (X := Form w notes ns ps) code ready
  | ⟨ls, Γ, .ident p, a⟩, term => do
    if h : ls.finIdxOf? p.root.val = none then
      let ex := {result := some (Ty.ofCore .param a) : Source.Expected (Ty ps.length 0)}
      let tag : Form w notes ns ps ⟨ls, Γ, .ident p, a⟩ Fin.elim0 ←
        match resolve w notes ns p ex with
        | .ok u =>
          if eq : u.type ps.length = a ∧ TupleShape.clear (u.type ps.length) then
            some (eq.1 ▸ Form.method u h eq.2)
          else none
        | .error _ => do
          let .ok u := Qualified.closed w notes ns p Γ ex atSite | none
          if eq : u.type = a then some (eq ▸ Form.family u h) else none
      let some ⟨same⟩ := Read.same? w (code tag (fun i => i.elim0)) term | none
      return ⟨0, Fin.elim0, tag, fun i => i.elim0, same, trivial⟩
    else none
  | _, _ => none

end Silmaril.Logic.Lem.Numeric.Class.Meaning
