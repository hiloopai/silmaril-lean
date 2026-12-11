module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Read
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Methods

/-! # Comparison at the selected Ord dictionary -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
open Core Elaboration Equations Literals Ordered

variable {w : World} (on : w.rules.isSome) {T : Inputs w}
variable {base : TypeModel} {hd : w.types = Scalar.types base} (i : Adapter.Imports base w hd)

include on in
theorem selected {key} (q : Consumer.Checked w key) (f : Selected q)
    (δ : TyEnv 1) (z : Bool) (D : @Val 1 w.types δ (ord Var)) :
    w.runtime _ f.sym δ z D = q.consumer.value δ D.1 :=
  Proofs.selected on δ q f z D

include on in
/-- The dictionary comes from this occurrence. No standard comparison can
be inferred from the class name alone. -/
theorem selected_compare {key} (v : Lex.Checked T) (q : Consumer.Checked w key) (f : Selected q)
    (δ : TyEnv 1) (z : Bool) (D : @Val 1 w.types δ (ord Var)) (s t : @Val 1 w.types δ Pred) :
    w.runtime _ f.sym δ z D s t = Lex.labels T (List.compareLex (fun x y => (Lex.labels T).symm (D.1 x y))
      (q.convert.value δ (q.less δ D.1) s) (q.convert.value δ (q.less δ D.1) t)) := by
  rw [selected on q f]; exact v.compare on δ q _ s t

include on in
/-- Specialize the export as it occurs under any substitution, keeping
both implicit arguments and the two operands. -/
theorem selected_occurrence {key n} (v : Lex.Checked T) (q : Consumer.Checked w key) (f : Selected q)
    (θ : TyEnv n) (σ : Fin 1 → Ty n) (s : Lists.Inline.Check.Symbol w ["Set_extra", "setCompare"] setCmpTy) :
    letI := w.types
    let δ := fun i => (σ i).denote θ
    HEq ((Ref.mk _ s.sym σ).eval w.runtime θ) (fun (_ : Bool) (D : Val δ (ord Var)) (x y : Val δ Pred) =>
      Lex.labels T (List.compareLex (fun x y => (Lex.labels T).symm (D.1 x y))
        (q.convert.value δ (q.less δ D.1) x) (q.convert.value δ (q.less δ D.1) y))) := by
  have e := eq_of_heq (Sigma.mk.inj (Option.some.inj (s.found.symm.trans f.found))).2
  rw [e]; apply (cast_heq _ _).trans; apply heq_of_eq; funext z D x y
  exact selected_compare on v q f _ z D x y

include on in
theorem generic_nat (g : Generic T) (lt eq : Closed w (Basic.cmpTy .nat))
    (less : value lt = Scalar.Comparison.lt.eval (α := Nat)) (equal : Recursion.Ranked.Equality w eq) :
    value (applied g lt eq) = fun x y => Lex.labels T (natCmp x y) :=
  Proofs.compare on g lt eq less equal

/-- Check the selected less-than and structural equality operands of the
stored genericCompare. In particular, defaultCompare is insufficient. -/
def comparison? (T : Inputs w) (c : Closed w (triple .nat)) :
    Option (PLift (value c = fun x y => Lex.labels T (natCmp x y))) := do
  let g ← Standard.VerifiedTargets.Emitted.Comparison.match? ["Basic_classes", "genericCompare"] (generic T)
  through? (a := triple .nat) on (P := fun f => f = fun x y => Lex.labels T (natCmp x y)) (fun u => do
    let .app (.app _ l) e := u.erase | none
    let l ← l.check Fin.elim0 (Basic.cmpTy .nat)
    let e ← e.check Fin.elim0 (Basic.cmpTy .nat)
    let ⟨same⟩ ← sameValue? u (applied g l e)
    let ⟨lt⟩ ← order? on i .lt l
    let ⟨eq⟩ ← Recursion.Ranked.equality w on 6 e
    return ⟨same.trans (generic_nat on g l e lt eq)⟩) 4 c

structure NaturalOrder (T : Inputs w) (D : Closed w (ord .nat)) : Prop where
  compare : (value D).1 = fun x y => Lex.labels T (natCmp x y)
  le : (value D).2.2.1 = natLe

def naturalOrder? (T : Inputs w) (D : Closed w (ord .nat)) : Option (PLift (NaturalOrder T D)) := do
  let ⟨cmp⟩ ← comparison? on i T (first D)
  let ⟨le⟩ ← order? on i .le (weak D)
  let _ := w.types
  have proj := Classes.Dictionary.project_eval w.runtime Fin.elim0 (Recursion.emptyEnv Fin.elim0) w.data (w.dataLaw on)
    (ts := fields .nat) D
  return ⟨⟨(proj 0).symm.trans cmp, (proj 2).symm.trans le⟩⟩

include on in
/-- Agreement of the actual set comparison with the strict test used by
the finite enumeration model, for this checked dictionary. -/
theorem selected_nat {key} (v : Lex.Checked T) (q : Consumer.Checked w key) (f : Selected q)
    {D : Closed w (ord .nat)} (ok : NaturalOrder T D) (z : Bool) (s t : @Val 1 w.types nums Pred) :
    w.runtime _ f.sym nums z (value D) s t = Lex.labels T (List.compareLex natCmp
      (q.convert.value nums (Ordered.strict natCmp) s) (q.convert.value nums (Ordered.strict natCmp) t)) := by
  erw [selected on q f, ok.compare]
  exact v.consumer on nums natCmp q s t

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
