module

public import Silmaril.Calculi.ForspControlCategory.Alphabet.Defs

/-! # Compilation commutes syntactically with arbitrary opcode maps -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open ForspControl
open Silmaril.Isotope.LambdaSSA (Tm Region)

variable {α Φ Ψ : Type} (f : Φ → Ψ) {m : Nat}

private def mapObj : Object α Φ → Object α Ψ := (alphabetMap α f).map.obj

private theorem map_list (a : Code α Φ) : mapObj f (.list a) = .list (a.map (mapObj f)) :=
  Forsp.Map.obj_list _ _

private theorem map_sym (x : Name) : mapObj (α := α) f (.sym x) = .sym x := rfl
private theorem map_op (p : Prim) : mapObj (α := α) f (callOp p) = callOp p := rfl

private theorem map_bind (d : Nat) (a : Code α Φ) :
    (bindOne d a).map (mapObj f) = bindOne d (a.map (mapObj f)) := by
  simp [bindOne, scope, pop, map_list, map_op, map_sym]

private theorem map_bind₂ (d : Nat) (a : Code α Φ) :
    (bindTwo d a).map (mapObj f) = bindTwo d (a.map (mapObj f)) := by
  simp [bindTwo, scope, pop, map_list, map_op, map_sym]

private theorem map_cases (a b : Code α Φ) :
    (casesOnSum a b).map (mapObj f) = casesOnSum (a.map (mapObj f)) (b.map (mapObj f)) := by
  simp [casesOnSum, scope, choose, push, pop, map_list, map_op, map_sym]

private theorem map_dispatch (bs : Fin m → Code α Φ) :
    (dispatch m bs).map (mapObj f) = dispatch m (fun i => (bs i).map (mapObj f)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp [dispatch, map_cases, ih, recur, push, map_sym, map_op]

private theorem map_loop (bs : Fin m → Code α Φ) :
    (loop m bs).map (mapObj f) = loop m (fun i => (bs i).map (mapObj f)) := by
  simp [loop, driver, scope, recur, push, pop, map_list, map_op, map_sym, map_dispatch]

private theorem map_term (a : Tm Φ) (d : Nat) :
    (term (α := α) d a).map (mapObj f) = term d (a.mapInstr f) := by
  induction a generalizing d with
  | var i => simp only [Tm.mapInstr, term, variableCode]; split <;> rfl
  | unit => rfl
  | op _ _ ih => simp only [Tm.mapInstr, term, List.map_append, ih]; rfl
  | let₁ | pair | let₂ | inl | inr | case | abort =>
      simp [Tm.mapInstr, term, map_bind, map_bind₂, map_cases, map_op, *]

private theorem map_region (r : Region Φ) (d : Nat) :
    (region (α := α) d r).map (mapObj f) = region d (r.mapInstr f) := by
  induction r generalizing d <;>
    simp [Region.mapInstr, region, map_term, map_bind, map_bind₂, map_cases, map_loop, map_op, *]

private theorem map_entry (r : Region Φ) :
    (entry (α := α) r).map (mapObj f) = entry (r.mapInstr f) := by
  rw [entry, map_bind, map_region, entry]

theorem rename_entry (r : Region Φ) :
    ForspCategory.rename (alphabetMap α f) (compileEntry r) = compileEntry (r.mapInstr f) :=
  Subtype.ext (map_entry f r)

theorem rename_compile (a : Entries Φ m) :
    ForspCategory.rename (alphabetMap α f) (compile a) = compile (fun i => (a i).mapInstr f) := by
  apply Subtype.ext
  change (compile a).val.map (mapObj f) = _
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [compile, map_cases, map_entry, ih]

end Silmaril.Calculi.ForspControlCategory.Proofs
