module

public import Silmaril.Logic.Lem.Recursion.Ranked.Equations
public import Silmaril.Logic.Lem.Recursion.Source.Targets.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Proofs
open Core Indreln.Binders
open Elaboration (Lowers)
variable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
  (o : Origin w s b) (r : o.Ranks)

theorem forms (on : w.rules.isSome) : o.Forms r := by
  let f := Elaboration.Extension.install w (o.primitives r) on
  have children := o.checked
  erw [Plan.premises, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons,
    List.forall_mem_singleton] at children
  obtain ⟨test, base, key, update⟩ := children
  obtain ⟨no, h, fn, ref, tree, call, head, id, named⟩ := o.split.shape
  let sym : Ref (o.world r).frag 0 := ⟨o.signature.scheme 0, .inr (.fn 0), Ty.param⟩
  let ls := [o.split.y.val, o.split.x.val]
  let Γ := params o.input o.acc
  have fresh : ls.finIdxOf? ref.val = none := by
    have hd := o.split.distinct
    rw [List.finIdxOf?_eq_none_iff, named]
    simpa [ls, and_comm] using (List.nodup_cons.mp hd).1
  have binding : Lowers (o.world r) s.visible [] ls Γ fn.val
      (.arr o.input (.arr o.acc o.out)) (.global sym) := by
    have sub : sym.type = .arr o.input (.arr o.acc o.out) := Ty.subst_id _
    rw [id, ← sub]
    have v : s.visible.Resolves [ref.val] (s.key (Source.name b)) := by rw [named]; exact .value o.visible
    exact Lowers.global (w := o.world r) (ps := []) (p := ⟨ref, []⟩) sym fresh v (o.lookup r)
  unfold Origin.Forms Origin.rhs
  simp only [Term.erase]
  erw [Term.erase_map Hom.left, Term.erase_map Hom.left, Term.erase_map Hom.left, Term.erase_map Hom.left,
    Term.erase_map Hom.right, Signature.function, Ref.erase_term]
  rw [tree]
  refine .ite (Lowers.map f test) (Lowers.map f base) ?_
  rw [call]
  refine .app ?_ (Lowers.map f update)
  rw [head]
  exact .app binding (Lowers.map f key)

theorem rhs {I : TypeModel} (N : Model (w.frag.sum o.signature.fragment))
    (std : N.reduct (w.data.comp Hom.left) = Data.model) (δ : TyEnv 0)
    (x : Val δ o.input) (y : Val δ o.acc) :
    o.rhs.eval N δ (((emptyEnv δ).push x).push y) =
      if o.arms.stops (N.reduct Hom.left) δ x then o.arms.answer (N.reduct Hom.left) δ x y
      else N _ (.inr (.fn 0)) δ (o.arms.key (N.reduct Hom.left) δ x) (o.arms.accum (N.reduct Hom.left) δ x y) := by
  have sh : (Directives.Inline.shift (one o.input) o.acc).pull (((emptyEnv δ).push x).push y) =
      (emptyEnv δ).push x := rfl
  simp only [Origin.rhs, Term.eval, Term.eval_map, std, Signature.eval_function]
  erw [Term.eval_map, Term.eval_map, Term.eval_map, Term.eval_map, eval_rename, eval_rename, sh]
  rfl

theorem portable (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (o.world r) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives (Development.solutions o.arms.group))))).Model) :
    v.lookup (s.key (Source.name b)) = some (o.entry.map tail.hom) ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      o.arms.Equations N ∧ Source.GroupTargets o.arms.group N := by
  let _ := A.val.types
  let D := C.extend Hom.left (Development.primitives (Development.solutions o.arms.group))
  have adm := ((Development.inclusion P tail D).reduct A).property
  change A.val.reduct (Development.inclusion P tail D).hom ∈ D.admitted at adm
  erw [Development.inclusion_hom P tail D, Development.Contract.admitted_extend] at adm
  let M := A.val.reduct tail.hom
  have ok : o.arms.group.Valid (Development.join (M.reduct Hom.left) (M.reduct Hom.right).terms).terms := adm.2.1
  rw [Development.join_reduct M] at ok
  exact ⟨tail.lookup (o.lookup r), (o.arms.valid_iff _).mp ok, Source.groupTargets_iff.mpr ok⟩
end Silmaril.Logic.Lem.Recursion.Ranked.Proofs
