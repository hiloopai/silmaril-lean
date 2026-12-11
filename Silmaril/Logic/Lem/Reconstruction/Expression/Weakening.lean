module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Renaming
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Renaming
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Weakening

/-! # Capture-free local insertion and exact renaming of lowered terms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression
open Core Elaboration Indreln.Binders
variable {N : Nat} {ls : List String} {Γ : Ctx N ls.length} {S : String → Prop}

theorem Move.Keeps.push {r : Move ls Γ} (h : r.Keeps S) (x : String) (a : Ty N) :
    (r.push x a).Keeps (fun y => y = x ∨ S y) := Proofs.keeps_push r h x a

theorem Move.keeps_insert (x : String) (b : Ty N) :
    (Move.insert ls Γ x b).Keeps (· ≠ x) := Proofs.keeps_insert x b

/-- Inserting a referenced name captures it whether it was a local or a global. -/
theorem Move.insert_capture (x : String) (b : Ty N) :
    ¬ (Move.insert ls Γ x b).keepsName x := Proofs.insert_capture x b

variable {ps : List String} {Γ : Ctx ps.length ls.length} {F : Fragment}
    {get : Lookup F} {ns : Namespace} {X : Forms ps}

/-- Construct a plan from lexical facts alone for the ordinary nodes of any profile. -/
def Tree.plan {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    (t : Tree get ns ps X ls Γ e a) → (r : Move ls Γ) → {S : String → Prop} →
    t.UsesOnly S → r.Keeps S → t.Plan r
  | .form .., _, _, h, _ => False.elim h
  | .var .., _, _, h, k | .global .., _, _, h, k => ⟨⟨k _ h⟩⟩
  | .bool, _, _, _, _ | .nil, _, _, _, _ => PUnit.unit
  | .paren t, r, _, h, k | .block t, r, _, h, k | .typed _ t, r, _, h, k
  | .binop t, r, _, h, k | .cons t, r, _, h, k => t.plan r h k
  | .lam _ _ b, r, _, h, k => b.plan (r.push _ _) h (k.push _ _)
  | .letIn _ x b, r, _, h, k => (x.plan r h.1 k, b.plan (r.push _ _) h.2 (k.push _ _))
  | .app x y, r, _, h, k | .pair x y, r, _, h, k | .tuple x y, r, _, h, k | .list x y, r, _, h, k =>
    (x.plan r h.1 k, y.plan r h.2 k)
  | .ite c t f, r, _, h, k => (c.plan r h.1 k, t.plan r h.2.1 k, f.plan r h.2.2 k)

variable {e : Surface.ExprNode} {a : Ty ps.length}

def Tree.weaken (t : Tree get ns ps X ls Γ e a) (x : String) (b : Ty ps.length)
    (unused : t.UsesOnly (· ≠ x)) : Tree get ns ps X (x :: ls) (Γ.push b) e a :=
  let r := Move.insert ls Γ x b
  t.move r (t.plan r unused (Move.keeps_insert x b))

/-- In a subtree without adapter occurrences the direct value law needs
no primitive equations and no Core implementation. -/
theorem Tree.UsesOnly.denote_move {D : TypeModel} {t : Tree get ns ps X ls Γ e a}
    (h : t.UsesOnly S) (r : Move ls Γ) (p : t.Plan r)
    (M : Model F) (δ : TyEnv ps.length) (m : Handler X (Site.Value δ)) (ρ : Env δ r.ctx) :
    (t.move r p).denote M δ m ρ = t.denote M δ m (r.ren.pull ρ) :=
  Proofs.plain_eval M δ m t h r p ρ

theorem Tree.denote_weaken {D : TypeModel} (t : Tree get ns ps X ls Γ e a)
    (x : String) (b : Ty ps.length) (h : t.UsesOnly (· ≠ x))
    (M : Model F) (δ : TyEnv ps.length) (m : Handler X (Site.Value δ)) (ρ : Env δ Γ) (v : Val δ b) :
    (t.weaken x b h).denote M δ m (ρ.push v) = t.denote M δ m ρ :=
  h.denote_move (Move.insert ls Γ x b) _ M δ m (ρ.push v)

variable {w : World} {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}

theorem Tree.UsesOnly.compatible {t : Tree w.lookup ns ps X ls Γ e a} (h : t.UsesOnly S)
    (r : Move ls Γ) (p : t.Plan r) : t.Compatible code ok r p :=
  Proofs.compatible t h r p

/-- The syntax equation holds before any reduction. -/
theorem Tree.move_emit (t : Tree w.lookup ns ps X ls Γ e a) (r : Move ls Γ) (p : t.Plan r)
    (h : t.Compatible code ok r p) :
    (t.move r p).Meets code ok ∧ (t.move r p).emit code = rename r.ren (t.emit code) :=
  Proofs.moved t r p h

theorem Tree.weaken_emit (t : Tree w.lookup ns ps X ls Γ e a) (x : String) (b : Ty ps.length)
    (h : t.UsesOnly (· ≠ x)) (impl : Handler X (Site.Code w.frag)) :
    (t.weaken x b h).emit impl = rename (Move.insert ls Γ x b).ren (t.emit impl) :=
  (t.move_emit _ _ (h.compatible (ok := fun _ _ => True) (Move.insert ls Γ x b) _)).2

theorem Tree.move_lowers (t : Tree w.lookup ns ps X ls Γ e a) (r : Move ls Γ) (p : t.Plan r)
    (law : Licensed w ns code ok) (h : t.Compatible code ok r p) :
    Lowers w ns ps r.locals r.ctx e a (rename r.ren (t.emit code)).erase := by
  obtain ⟨met, eq⟩ := t.move_emit r p h
  rw [← eq]
  exact (t.move r p).lowers law met

/-- For extended syntax, the local renaming and realization laws
transport evaluation under an arbitrary assignment to the new locals. -/
theorem Tree.denote_move {D : TypeModel} (t : Tree w.lookup ns ps X ls Γ e a) (r : Move ls Γ)
    (p : t.Plan r) {M : Model w.frag} {δ : TyEnv ps.length} {m : Handler X (Site.Value δ)}
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
    (ext : Realizes M δ code ok m) (old : t.Meets code ok) (h : t.Compatible code ok r p)
    (ρ : Env δ r.ctx) :
    (t.move r p).denote M δ m ρ = t.denote M δ m (r.ren.pull ρ) := by
  obtain ⟨met, eq⟩ := t.move_emit r p h
  rw [← (t.move r p).eval_emit data lists ext met, eq, eval_rename, t.eval_emit data lists ext old]

end Silmaril.Logic.Lem.Reconstruction.Expression
