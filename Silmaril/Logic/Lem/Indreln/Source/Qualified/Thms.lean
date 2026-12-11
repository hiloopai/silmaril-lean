module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Qualified.Table

/-! # Leastness and uniqueness for the written qualified rules -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified
open Core
variable {T : TypeModel} {w : Elaboration.World} {ns : Elaboration.Namespace}
  {c : Context w} {ms : List Surface.Relation} {rs : List Surface.Rule}

theorem Headers.ext (b : Headers ns (c.lookup ns) ms) {Y Z : @Model T b.fragment}
    (h : ∀ v δ ds, b.observe v δ Y ds = b.observe v δ Z ds) : Y = Z :=
  Proofs.ext b h

private theorem transport {n : Nat} {δ : TyEnv n} {a t : Ty n} (h : a = t) (x : @Val n T δ t) :
    (h ▸ (h.symm ▸ x : Val δ a) : Val δ t) = x := by cases h; rfl

private theorem cast_value {F : Fragment} {n : Nat} {a t : Ty n} (h : a = t)
    (x : Term F Fin.elim0 t) (M : @Model T F) (δ : TyEnv n) :
    h ▸ (h.symm ▸ x : Term F Fin.elim0 a).value M δ = x.value M δ := by cases h; rfl

namespace Family
variable (f : Family w c ns ms rs) (M : @Model T w.frag) (h : f.Admitted M)
  (v : f.header.Index) (δ : TyEnv f.header.params.types.length)
  (ds : f.header.Dictionaries (T := T) v δ) (i : Fin ms.length)

theorem read :
    f.header.observe v δ (f.model M h) ds i =
      characteristic (Indreln.Positive.denotesAt M δ ds (f.group v).clauses (h v δ ds)) i := by
  unfold Headers.observe
  erw [transport, Curried.uncurry_curry]
  rfl

theorem readCompiled :
    f.header.observe v δ (f.definitions.model (Compile.model M)) ds i =
      Curried.uncurry δ _ _ ((f.term v i).value (Compile.model M) δ) ds :=
  congrArg (fun x => Curried.uncurry δ _ _ x ds) (cast_value (f.header.specializes v i) _ _ _)

theorem compiled : f.definitions.model (Compile.model M) = f.model M h := by
  apply f.header.ext; intro ν η xs; funext j
  rw [readCompiled, read]; exact Indreln.Positive.Compile.valueAt _ M η xs j (h ν η xs)

variable (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
include data lists

theorem agrees : (f.group v).Agrees M δ (f.header.value v M δ) (f.header.ready v) :=
  ⟨data, lists, f.header.realizes v M δ data, f.meets v⟩

/-- Applies even if other assignments use different carriers or are
not known to be monotone. -/
theorem leastAt (mono : Monotone (Indreln.Positive.consequencesAt M δ ds (f.group v).clauses)) :
    IsLeast {X | (f.group v).ClosedAt M δ (f.header.value v M δ) ds X}
      (relations (f.header.observe v δ (f.definitions.model (Compile.model M)) ds)) := by
  have eq := funext fun j => (f.readCompiled M v δ ds j).trans (Indreln.Positive.Compile.valueAt _ M δ ds j mono)
  rw [eq, relations_characteristic]; exact (f.agrees M v δ data lists).isLeastAt ds mono

theorem specifies : f.Specifies M (f.model M h) := by
  rw [← compiled]
  exact fun ν η xs => f.leastAt M ν η xs data lists (h ν η xs)

omit data lists in
theorem unique {Y Z : @Model T f.header.fragment} (a : f.Specifies M Y) (b : f.Specifies M Z) : Y = Z := by
  apply f.header.ext; intro ν η xs
  simpa only [characteristic_relations] using congrArg characteristic ((a ν η xs).unique (b ν η xs))

theorem specifies_iff (Y : @Model T f.header.fragment) : f.Specifies M Y ↔ Y = f.model M h :=
  ⟨fun a => f.unique M a (f.specifies M h data lists), fun e => e.symm ▸ f.specifies M h data lists⟩

end Family
end Silmaril.Logic.Lem.Indreln.Source.Qualified
