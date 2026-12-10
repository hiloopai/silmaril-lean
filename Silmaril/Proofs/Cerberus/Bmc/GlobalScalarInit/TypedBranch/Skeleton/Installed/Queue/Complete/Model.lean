module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Display

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Proofs
open Silmaril.Logic.Smt Relations

private theorem entries_eq {ds : Rows} {fs : Table}
    (ok : ds.mapM (fun d => definition d.2) = some fs) : fs = entries ds := by
  induction ds generalizing fs with
  | nil => simpa [entries] using ok.symm
  | cons d ds ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs,hxs,h⟩ := Option.bind_eq_some_iff.mp h
    change some (x :: xs) = some fs at h
    cases h
    simp [entries,hx,ih hxs]

set_option maxRecDepth 4096 in
theorem interpreted : interpret displayRows = some printed := by
  have ok : (interpret displayRows).isSome = true := by decide +kernel
  obtain ⟨fs,h⟩ := Option.isSome_iff_exists.mp ok
  rw [h]
  unfold interpret at h
  obtain ⟨defs,parsed,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h <;> cases h
  rw [entries_eq parsed]
  rfl

set_option maxRecDepth 4096 in
theorem inventory : inventoryOK model = true := by decide +kernel

private theorem prior {d : Nat × SE} (hd : d ∈ bodies) : d ∈ displayRows := by
  unfold displayRows
  generalize limitRows ++ constants ++ functions = extras
  induction extras with
  | nil => exact hd
  | cons r rs ih =>
    simp only [List.foldr_cons]
    generalize rs.foldr insertRow bodies = rows at *
    induction rows with
    | nil => contradiction
    | cons x xs step =>
      rw [insertRow]
      split
      · exact List.mem_cons_of_mem _ ih
      · exact List.mem_cons.mpr ((List.mem_cons.mp ih).imp_right step)

theorem append_lookup {n : String} {f : Binding} (h : printed.lookup n = some f) :
    model.lookup n = some f := by
  rw [model,List.lookup_append,h]
  rfl

theorem retained : Preserves model displayRows := by
  intro d hd
  obtain ⟨n,f,parsed,hit,eq⟩ := Queue.preserves interpreted d hd
  refine ⟨n,f,parsed,append_lookup hit,?_⟩
  intro c x y p
  rw [← eq c x y p]
  unfold invoke
  rw [append_lookup hit,hit]

theorem extends_prior : Extends extended model := by
  have free := (Bool.and_eq_true_iff.mp inventory).2
  have clean : printed.all (fun p => (numeral (.atom p.1)).isNone) = true :=
    List.all_eq_true.mpr fun p h =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp free p (List.mem_append_left _ h))).1
  have keep := extension Relations.certified.2.2.2.1 interpreted (fun _ => prior) clean
  refine ⟨fun n f h => append_lookup (keep.lookup n f h),?_⟩
  intro n num
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  have no := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp free p hp)).1
  apply bne_iff_ne.mpr
  intro eq
  rw [eq,Option.isNone_iff_eq_none.mp no] at num
  cases num

theorem old (r) (h : r ∈ combined) :
    resolve model r.2 = formula extended r.2 := by
  obtain ⟨e,parsed,_⟩ := Relations.certified.2.2.2.2.2 r h
  obtain ⟨t,ht,ok⟩ := Option.bind_eq_some_iff.mp parsed
  have eq : formula model r.2 = some e :=
    Option.bind_eq_some_iff.mpr ⟨t,weaken extends_prior [] 24 _ _ ht,ok⟩
  rw [resolve,eq,parsed]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Proofs
