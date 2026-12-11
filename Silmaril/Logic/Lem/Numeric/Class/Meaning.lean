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

def code : Handler (Form w notes ns ps) (Site.Code w.frag)
  | _, _, _, .method u _ _, _ => u.term

def value {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv ps.length) :
    Handler (Form w notes ns ps) (@Site.Value ps D δ)
  | _, _, _, .method u _ _, _, _ => u.value M δ

theorem licensed {t r} (hr : w.rules = some r) (m : NoteMap Note r.Note)
    (inc : (rules t).Included r) (ok : Condition (Form w (history hr m) ns ps) w.frag) :
    Licensed w ns code ok := by
  rintro _ _ _ @⟨ls, Γ, p, u, free, clear⟩ _ _ _
  have h := inc.2.1 _ _ _ _ _ _ _ _ (.method (Γ := Γ) w hr m u free clear)
  simpa [Elaboration.Checked.adapt, Core.Term.map_id, Site.Lowered, code] using (Elaboration.Checked.adapt u.term hr h).lowers

theorem realizes {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv ps.length)
    (data : M.reduct w.data = Core.Data.model) (ok : Condition (Form w notes ns ps) w.frag) :
    Realizes M δ code ok (value M δ) := by
  rintro _ _ _ ⟨u, _, _⟩ _ _; funext ρ
  exact u.eval M data δ ρ

def ready : Condition (Form w notes ns ps) w.frag := fun _ _ => True

/-- The saved type supplies observations, never a dictionary. Resolve
the original path again and compare the entire projected factory term. -/
def proposer (w : World) (notes : List Note) (ns : Namespace) :
    Read.Proposer w (X := Form w notes ns ps) code ready
  | ⟨ls, Γ, .ident p, a⟩, term => do
    let .ok u := resolve w notes ns p {result := some (Ty.ofCore .param a)} | none
    if h : ls.finIdxOf? p.root.val = none ∧ TupleShape.clear (u.type ps.length) then
      if eq : u.type ps.length = a then
        let tag : Form w notes ns ps ⟨ls, Γ, .ident p, a⟩ Fin.elim0 := eq ▸ Form.method u h.1 h.2
        let some ⟨same⟩ := Read.same? w (code tag (fun i => i.elim0)) term | none
        return ⟨0, Fin.elim0, tag, fun i => i.elim0, same, trivial⟩
      else none
    else none
  | _, _ => none

end Silmaril.Logic.Lem.Numeric.Class.Meaning
