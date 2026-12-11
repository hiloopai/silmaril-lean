module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Family
public import Silmaril.Logic.Lem.Numeric.Adapter.Nominal.Symbolic.Thms
public import Silmaril.Logic.Lem.Numeric.Shallow.Forward
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Symbolic
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.References

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
open Reconstruction.Expression
open Core (TypeModel)
open Elaboration (Frame World Namespace)

variable {w : Frame} {ns : Namespace} {s : Signature} {ls : Locals s}
  {e : Surface.ExprNode} {a k : s.params.Ty} {ν : Assignment s.params.sizes.length}
  {T : TypeModel} {u : Expr w.frag s.scheme.ranges (ctx ls) a}

theorem of_call {ps xs Γ b} {t : Core.Term w.frag Γ b} (h : Adapter.Call w ns ps xs Γ e t) :
    ∃ tag : Instances (Instances.present w) ns ps ⟨xs, Γ, e, b⟩ Fin.elim0,
      Instances.code tag (fun i => i.elim0) = t := by
  cases h with
  | @instanceOf p x f ν ok τ free name found =>
    have present : Instances.present w x f.profile := ⟨f.hom, found⟩
    refine ⟨.ref ν ok τ free name present, ?_⟩
    simp only [Instances.code]
    rw [Instances.inclusion_eq found present]
    rfl

theorem read_plain (hd : w.types = Vector.types T) (ok : Satisfies s.scheme.ranges ν)
    (h : LowersIn (Adapter.resolution w ns s) ls e u k) :
    Reads w.lookup ns (w.runtimeAt hd) ok (values (ns := ns) hd ok (fun _ => noForms)) ls e u := by
  apply read (gs := Adapter.resolution w ns s) _ _ _ h
  · exact fun _ _ _ _ free valid => reference hd ok _ free valid.reference
  · exact fun _ _ _ _ _ impossible => False.elim impossible
  · exact fun _ _ _ _ _ valid => numeral hd ok _ valid

variable {rhs : Surface.Expr} {spec : Option (Namespace × Surface.Scheme)}

theorem plain (b : Adapter.Body w ns rhs spec) (hd : w.types = Vector.types T) :
    ∃ t : Plain w ns b.sig, t.source = rhs ∧
      plainValue hd t = b.sig.scheme.denote (w.runtimeAt hd) b.term := by
  let _ := Vector.types T
  rcases b.lowers with ⟨_, _, h⟩ | ⟨_, f, ref⟩
  · let trees := fun ν ok => (read_plain hd (ν := ν) ok h).choose
    refine ⟨⟨rhs, b.inhabited, trees⟩, rfl, ?_⟩
    funext ν ok δ
    exact congrArg _ ((read_plain hd ok h).choose_spec δ (fun i => i.elim0))
  · refine ⟨⟨rhs, b.inhabited, fun _ _ =>
      .form (.inr (.inr (.inr (.inl (.forward f))))) (fun i => i.elim0)⟩, rfl, ?_⟩
    rw [ref, f.denote]
    rfl

variable {v : World} {ctx' : Adapter.Constrained.Scope v} {ds : Adapter.Constrained.Needs s}
  {z : Expr v.frag s.scheme.ranges (ctx ls) a}

theorem read_qualified (hd : v.types = Vector.types T)
    (data : letI := Vector.types T; (v.runtimeAt hd).reduct v.data = Core.Data.model)
    (ok : Satisfies s.scheme.ranges ν) (h : LowersIn (Adapter.Constrained.resolution ctx' ds) ls e z k) :
    Reads v.lookup ctx'.visible (v.runtimeAt hd) ok
      (values (w := v.frame) (ns := ctx'.visible) hd ok
        (Methods.value (b := ctx') (ds := ds) (ok := ok) (v.runtimeAt hd) data)) ls e z := by
  apply read (gs := Adapter.Constrained.resolution ctx' ds) _ _ _ h
  · exact fun _ _ _ _ free valid => reference (w := v.frame) hd ok _ free valid.1.reference
  · exact fun _ _ _ _ free valid => inserted ok hd data free valid
  · exact fun _ _ _ _ _ valid => numeral (w := v.frame) hd ok _ valid

variable {i : Adapter.Constrained.Site v} {scope : Elaboration.Scope} {x : String}

theorem qualified (b : Adapter.Constrained.Body i scope x rhs) (hd : v.types = Vector.types T) :
    letI := Vector.types T
    ∃ t : Qualified b.scope b.sig, t.source = rhs ∧
      qualifiedValue hd (qualifiedData i hd) t =
        b.sig.uncurry (b.sig.lower.scheme.denote (v.runtimeAt hd) b.term) := by
  let _ := Vector.types T
  have data := qualifiedData i hd
  let trees := fun ν ok => (read_qualified hd data (ν := ν) ok b.checked.lowers).choose
  refine ⟨⟨rhs, b.inhabited, trees⟩, rfl, ?_⟩
  rw [b.uncurry_denote]
  funext ν ok δ args
  exact congrArg (cast (congrArg HOL.Pointed.carrier (b.sig.plain.scheme.body.denote_erase ν δ)))
    ((read_qualified hd data ok b.checked.lowers).choose_spec δ
      (Adapter.Constrained.supply ν δ [] (fun j => j.elim0) b.sig.needs args))

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
