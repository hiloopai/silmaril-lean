module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Defs
public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Printed.Matrices

/-! # The Isabelle equality tests with the two empty constructors -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Proofs
open Core Elaboration CrossTarget
variable {w : World} (e : Exports w) {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable (s : Representation.Shapes (Observations.D d)) (x : Exports (world d))

theorem none_eq (C : Linked.Ctors d s) :
    noneVal x (Observations.M d) = Linked.option d s seq none := by
  have unique {a b} {p : (world d).frag.Const a} {q : (world d).frag.Const b}
      (eq : (⟨a, p⟩ : Sigma (world d).frag.Const) = ⟨b, q⟩)
      (δ : TyEnv a.arity) (ε : TyEnv b.arity) (h : HEq δ ε) :
      HEq (Observations.M d a p δ) (Observations.M d b q ε) := by
    cases eq; cases eq_of_heq h; rfl
  have h := unique (Option.some.inj (x.none.property.symm.trans C.none.property))
    (Linked.params d seq) (Linked.params d seq) .rfl
  exact (eq_of_heq h).trans (Linked.no_eq d s C seq)

theorem none_transport {D} (c : w.types = D) :
    NoneLaw e w.runtime ↔ NoneLaw e (w.runtimeAt c) := by cases c; rfl

theorem isEmpty_iff (q : Option BitSeq) (ys : List Bool) :
    q.isNone = ys.isEmpty ↔ (q = none ↔ ys = []) := by
  cases q <;> cases ys <;> simp

theorem ctor_exists (ok : (Linked.methods? d s x).isSome) : (Linked.ctors? d s).isSome := by
  by_contra h
  have e : Linked.ctors? d s = none := by cases y : Linked.ctors? d s with
    | none => rfl
    | some z => exact False.elim (h (by simp [y]))
  unfold Linked.methods? at ok
  rw [e] at ok
  cases f : Linked.target? t with
  | none => rw [f] at ok; cases ok
  | some t => rw [f] at ok; cases ok

theorem emptyTests (ok : (Linked.methods? d s x).isSome) (z : Observations.val d (opt seq)) (xs : List Bool) :
    (z = noneVal x (Observations.M d) ↔ xs = []) ↔
      (Linked.fns d x).empty z = (Linked.fns d x).null xs := by
  let f := project x (Observations.M d)
  let o := s.iso.optionCongr.trans (Linked.option d s seq)
  let C := (Linked.ctors? d s).get (ctor_exists d s x ok)
  have eq : coordinates s f = native := ((Linked.methods? d s x).get ok).property
  have first (z : Option BitSeq) : f.empty (o z) = z.isNone :=
    congrFun (congrArg Functions.empty eq) z
  have second (ys : List Bool) : f.null ys = ys.isEmpty :=
    congrFun (congrArg Functions.null eq) ys
  change (z = _ ↔ _) ↔ f.empty z = f.null xs
  rw [none_eq d s x C]
  obtain ⟨u, eq⟩ := o.surjective z
  erw [← eq, first, second]
  change (o u = o none ↔ _) ↔ _
  erw [o.apply_eq_iff_eq]
  exact (isEmpty_iff _ _).symm

theorem empty_iff (ok : (Linked.methods? d s x).isSome) :
    NoneLaw x (world d).runtime ↔ (functions x).law .nothing := by
  let h := Observations.carriers d
  rw [none_transport _ h, ← project_iff h]
  exact forall_congr' fun xs => emptyTests d s x ok _ xs

theorem isa_matrix (a : Law) (ok : a = .nothing → (Linked.methods? d s x).isSome) :
    (matrix true a).holds (M x) ↔ (functions x).law a :=
  match a, ok with
  | .length, _ => length_iff x
  | .integer, _ => integer_iff x
  | .trim, _ => trim_iff x true
  | .nothing, h => (isa_iff x).trans (empty_iff d s x (h rfl))
  | .unbounded, _ => unbounded_iff x

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Proofs
