module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Meaning
public import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Symbolic.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified.Proofs
open Source (Signature Locals ctx)
open Source.Meaning (values Reads)
open Core (TypeModel TyEnv)
open Elaboration (World Namespace)
variable {s : Signature} {w : World} {notes : List Note} {ns : Namespace} {ds : List (Need s)}
  {ν : Assignment s.params.sizes.length} {T : TypeModel} (hd : w.types = Vector.types T)
  (ok : Satisfies s.scheme.ranges ν) {ls : Locals s} {a k : s.params.Ty} {e : Surface.ExprNode}
  {v : Expr w.frag s.scheme.ranges (ctx ls) a}

theorem reads (h : Source.LowersIn (resolution w notes ns ds) ls e v k) :
    Reads w.lookup ns (w.runtimeAt hd) ok (values (w := w.frame) (ns := ns) hd ok
      (Form.value (ns := ns) (notes := notes) (ds := ds) (ok := ok) (w.runtimeAt hd))) ls e v := by
  apply Source.Meaning.read_using (w := w.frame) (gs := resolution w notes ns ds) hd ok _ _ _ _ h
  · exact fun _ _ _ valid => valid.1.reference
  · exact fun _ _ _ _ _ valid => valid
  · intro xs p b t free valid
    cases valid with
    | mk u args =>
      let tag := Form.ref (ds := ds) (ok := ok) u (args ν ok) free
      exact ⟨.form (.inr (.inr (.inr (.inr tag)))) (fun i => i.elim0),
        fun δ ρ => (u.correct ν ok (args ν ok) _ δ ρ).symm⟩

private theorem curry_eq (δ : TyEnv s.params.types.length) (ds : List (Need s)) (ls : Locals s)
    (u : Expr w.frag s.scheme.ranges (ctx (locals ls ds)) a) (ρ : @Core.Env _ _ (Vector.types T) δ (ctx ls ν)) :
    curry ν δ ls a ds (fun xs => u.eval (w.runtimeAt hd) ν ok δ xs) ρ =
      (abstract ls a ds u).eval (w.runtimeAt hd) ν ok δ ρ := by
  let _ := Vector.types T
  induction ds generalizing ls with
  | nil => rfl
  | cons b ds ih => funext x; exact ih (b.slot :: ls) u (ρ.push x)

variable {scope : Elaboration.Scope} {x : String} {rhs : Surface.Expr}

theorem source (b : Body w notes scope x rhs) :
    ∃ t : RHS w notes scope.visible b.sig, t.source = rhs ∧ ∀ ν ok δ,
      denote hd t ν ok δ = b.term.eval (w.runtimeAt hd) ν ok δ (fun i => i.elim0) := by
  let trees := fun ν ok => (reads hd (ν := ν) ok b.checked.lowers).choose
  refine ⟨⟨rhs, b.inhabited, trees⟩, rfl, fun ν ok δ => ?_⟩
  have eq := funext ((reads hd ok b.checked.lowers).choose_spec δ)
  exact (congrArg (fun f => curry ν δ [] _ b.sig.needs f (fun i => i.elim0)) eq).trans
    (curry_eq hd ok δ b.sig.needs [] b.checked.term (fun i => i.elim0))

end Silmaril.Logic.Lem.Numeric.Class.Qualified.Proofs
