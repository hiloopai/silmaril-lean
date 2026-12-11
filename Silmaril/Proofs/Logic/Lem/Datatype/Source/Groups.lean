module

public import Silmaril.Logic.Lem.Datatype.Source.Groups.Defs

public section

namespace Silmaril.Logic.Lem.Datatype.Source.Proofs
open Core
variable {path : Elaboration.Key} {E E' : Env} {ds : List Surface.TypeDef} {dss : Decls}

theorem heads (d : DeclaresAll path E ds E') : E.heads ⊆ E'.heads := by
  induction d with
  | nil => exact fun _ h => h
  | cons first _ ih =>
    intro c hc
    apply ih
    cases first <;> simp_all [Env.external, Env.bind]

theorem agrees (gs : Groups path E dss) (I : TypeModel) : Agrees E.heads (gs.install I) I := by
  induction gs generalizing I with
  | nil => exact fun _ _ => rfl
  | cons b rest ih =>
    intro c hc
    have mem := heads b.declared hc
    exact (ih (b.checked.install I) c (List.mem_append_right _ mem)).trans
      (b.checked.agrees I c mem)

theorem realizes (gs : Groups path E dss) (I : TypeModel) : gs.Realizes (gs.install I) := by
  induction gs generalizing I with
  | nil => trivial
  | cons b rest ih =>
    have same := agrees rest (b.checked.install I)
    refine ⟨(b.checked.realizes I).congr ?_ ?_, ih _⟩
    · exact fun c hc => same c (List.mem_append_right _ hc)
    · exact fun i => same _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem reduct {I : TypeModel} {F : Fragment} (gs : Groups path E dss)
    (h : gs.Realizes I) (M : @Model I F) : (gs.model h M).reduct gs.embedding = M := by
  induction gs with
  | nil => rfl
  | cons b rest ih => exact ih h.2

open TupleShape.Symbolic
private theorem product_nest {p : Profile} (x y : p.Ty) (xs : List p.Ty) :
    product x y xs = TupleShape.nest Numeric.Ty.prod x (y :: xs) := by
  induction xs generalizing x y <;> simp_all [product, TupleShape.nest]

private theorem grouped_tuple {E p} (x y : Surface.Ty) (xs : List Surface.Ty) (ks : Fin (xs.length + 2) → p.Ty)
    (all : ∀ i, Forms E p ((x :: y :: xs).get i).val (.ty (lower (ks i)))) :
    Forms E p (.tuple (x :: y :: xs)) (.ty (lower (tuple (List.ofFn ks)))) := by
  have t := Forms.tuple (x := x) (y := y) (xs := xs) (all 0) (all 1)
    (fun i => all i.succ.succ)
  simpa [List.ofFn_succ, lower_tuple, product_nest, List.map_ofFn, Function.comp_def] using t

theorem grouped_lowers {E p x k} (h : KeyOf E p x k) : Forms E p x (.ty (lower k)) := by
  induction h with
  | @clear _ t formed unique => rw [show lower t = t from (ofClear _ unique).property.2]; exact formed
  | paren _ ih => exact .paren ih
  | arrow _ _ ih ig => exact .arrow ih ig
  | @tuple xs ks width _ ih =>
    match xs with
    | [] | [_] => simp at width
    | x :: y :: xs => exact grouped_tuple x y xs ks ih
  | app args ok width ks lookup _ forms _ _ =>
    rw [(Arg.expandKey _ _ ok _ ks).property.2]
    exact .app lookup forms ok

end Silmaril.Logic.Lem.Datatype.Source.Proofs
