module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Binding

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
open Elaboration (bindingRhs Namespace)
open Lem.Reconstruction.Whole (bodies)

private theorem methods {ns : Namespace} {ds es} (h : Source.MethodsIn ns ds es)
    {i : Nat} {b : Binding} {x e} (site : ds[i]? = some (.plain .all b))
    (rhs : bindingRhs b = some (x, e)) :
    (ds.flatMap bodies)[i]? = some b.body ∧ (x.val, e) ∈ es := by
  induction h generalizing i with
  | nil => simp at site
  | cons valid bind _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj site
      cases Option.some.inj (bind.symm.trans rhs)
      exact ⟨rfl, .head _⟩
    | succ i =>
      obtain ⟨orig, mem⟩ := ih site
      exact ⟨orig, .tail _ mem⟩

private theorem pick {es : List (String × Surface.Expr)} {x e} (h : (es.map Prod.fst).Nodup)
    (mem : (x, e) ∈ es) : es.lookup x = some e := by
  induction es with
  | nil => cases mem
  | cons p es ih =>
    rcases p with ⟨y, v⟩
    rcases List.mem_cons.mp mem with hh | hm
    · cases hh; simp
    · have hn := (List.nodup_cons.mp h)
      have ne : x ≠ y := fun eq => hn.1 (eq ▸ List.mem_map.mpr ⟨_, hm, rfl⟩)
      simp [List.lookup, beq_false_of_ne ne, ih hn.2 hm]

theorem site {ns : Namespace} {heads lookup flag q path ty ds a}
    (h : Source.InstanceUsing ns heads lookup (.instanceDef flag q path ty ds) a)
    {i : Nat} {b : Binding} {x e} (atIndex : ds[i]? = some (.plain .all b))
    (rhs : bindingRhs b = some (x, e))
    (j : a.profile.cls.Field) (key : x.val = (a.profile.cls.methods.get j).1) :
    (ds.flatMap bodies)[i]? = some b.body ∧ e = a.bodies j := by
  cases h with
  | mk _ _ _ _ _ _ hs nd eq lookup =>
    obtain ⟨original, mem⟩ := methods hs atIndex rhs
    have found := pick (eq.nodup_iff.mpr nd) mem
    rw [key] at found
    exact ⟨original, Option.some.inj (found.symm.trans (lookup j))⟩

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
