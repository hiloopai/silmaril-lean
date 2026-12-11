module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Model

/-! # Finite updates and observations of installed maps -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
variable {w : World} {i : Input w} {a : Ty 0}
local notation "ε" => (Fin.elim0 : TyEnv 0)
local notation "η " i:arg => (@Recursion.emptyEnv (types (Input.base i)) 0 ε)
local notation "E " i:arg u:arg => (@Term.eval _ (types (Input.base i)) _ (Input.model i) ε _ _ _ u (η i))

def zero (s : Slot i .mapEmpty) (d : Closed w .bool) : Table i a :=
  ⟨.app (empty s.val .nat a) d, ∅, by
    change (E i (empty s.val .nat a)) (i.v d) = _
    erw [empty_eval ε (η i) .nat a s]
    exact (Map.read_empty (K := Nat)).symm⟩

def put (s : Slot i .mapInsert) (d : Closed w .bool) (k : Atom i .nat) (v : Atom i a) (m : Table i a) :
    Table i a :=
  ⟨lem_app% (insert s.val .nat a) [d, k.term, v.term, m.term], m.out.insert k.out v.out, by
    change (E i (insert s.val .nat a)) (i.v d) (i.v k.term) (i.v v.term) (i.v m.term) = _
    erw [insert_eval (dec := Nat.decEq) ε (η i) .nat a s, k.law, v.law, m.law]
    exact (Map.read_insert m.out k.out v.out).symm⟩

def erase (s : Slot i .delete) (d : Closed w .bool) (k : Atom i .nat) (m : Table i a) : Table i a :=
  ⟨lem_app% (delete s.val .nat a) [d, k.term, m.term], m.out.erase k.out, by
    change (E i (delete s.val .nat a)) (i.v d) (i.v k.term) (i.v m.term) = _
    erw [delete_eval (dec := Nat.decEq) ε (η i) .nat a s, k.law, m.law]
    exact (Map.read_erase m.out k.out).symm⟩

def eraseSwap (s : Slot i .deleteSwap) (d : Closed w .bool) (m : Table i a) (k : Atom i .nat) : Table i a :=
  ⟨lem_app% (swap s.val .nat a) [d, m.term, k.term], m.out.erase k.out, by
    change (E i (swap s.val .nat a)) (i.v d) (i.v m.term) (i.v k.term) = _
    erw [swap_eval (dec := Nat.decEq) ε (η i) .nat a s, m.law, k.law]
    exact (Map.read_erase m.out k.out).symm⟩

def mapped {V} (f : V → V) (m : Finite V) : Finite V :=
  Finmap.keysLookupEquiv.symm ⟨(m.keys, Map.image (fun _ => f) (Map.read m)), fun k => by
    simp only [Map.image, Map.read, Option.isSome_map, Finmap.lookup_isSome, Finmap.mem_keys]⟩

theorem read_mapped {V} (f : V → V) (m : Finite V) :
    Map.read (mapped f m) = Map.image (fun _ => f) (Map.read m) :=
  funext fun k => Finmap.keysLookupEquiv_symm_apply_lookup _ k

def applyMap (s : Slot i .map) (d : Closed w .bool) (f : Atom i (.arr a a)) (m : Table i a) : Table i a :=
  ⟨lem_app% (image s.val .nat a) [d, f.term, m.term], mapped f.out m.out, by
    change (E i (image s.val .nat a)) (i.v d) (i.v f.term) (i.v m.term) = _
    erw [image_eval ε (η i) .nat a s, f.law, m.law]
    exact (read_mapped f.out m.out).symm⟩

theorem faithful {V} : Function.Injective (Map.read (K := Nat) (V := V)) :=
  fun _ _ e => Finmap.ext_lookup (congrFun e)

def negate (i : Input w) : Atom i (.arr .bool .bool) :=
  letI := types i.base
  ⟨.lam (i.L.neg (.var 0)), Bool.not, by
    funext (x : Bool)
    apply Bool.eq_iff_iff.mpr
    exact (Sugar.eval_neg i.L ε ((Recursion.emptyEnv ε).push (a := .bool) x) (.var 0)).trans
      (by change (¬ x = true) ↔ (!x) = true; simp)⟩

theorem equality_at {D : TypeModel} (eq : w.types = D) {t : Closed w (Recursion.Ranked.cmp a)}
    (h : Recursion.Ranked.Equality w t) :
    ∀ x y, @Term.value _ D _ _ (w.runtimeAt eq) t Fin.elim0 x y = true ↔ x = y := by cases eq; exact h

/-- Equality of finite observations is sound in both directions. -/
def comparison {α : Type} [DecidableEq α] {e : α → i.val a} (inj : Function.Injective e)
    (x y : Read i e) (t : Closed w (Recursion.Ranked.cmp a))
    (law : ∀ u v, i.v t u v = true ↔ u = v) : Atom i .bool :=
  ⟨lem_app% t [x.term, y.term], decide (x.out = y.out), by
    apply Bool.eq_iff_iff.mpr
    change i.v t (i.v x.term) (i.v y.term) = true ↔ decide (x.out = y.out) = true
    rw [law, x.law, y.law, inj.eq_iff, decide_eq_true_iff]⟩

def compare? {α : Type} [DecidableEq α] {e : α → i.val a} (inj : Function.Injective e)
    (x y : Read i e) (op : Raw w) : Option (Atom i .bool) := do
  let t ← op.check Fin.elim0 (Recursion.Ranked.cmp a)
  let ⟨h⟩ ← Recursion.Ranked.equality w i.on 6 t
  return comparison inj x y t (equality_at i.same h)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
