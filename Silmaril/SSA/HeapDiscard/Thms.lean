module

public import Silmaril.SSA.HeapDiscard.Defs
public import Silmaril.SSA.HeapSlice.Cartesian
import Silmaril.Proofs.SSA.HeapDiscard.Unique

/-!
# Discarding a footprint in Neel Krishnaswami's local heap monad

New proofs of the remark at the end of `heap-monad.md` §4.3 and a
comparison with §4.5. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA HeapSlice CategoryTheory

variable {A H : Type} [NomSepAlg A H]

/-- Pure discard exists exactly for families concentrated on the empty heap. -/
theorem pure_discard_iff (X : Family A H) :
    Nonempty (Hom X (HeapSlice.unit A H)) ↔ ∀ x, X.fp x = SepAlg.emp :=
  ⟨fun ⟨f⟩ x => (f.map_fp x).symm,
    fun h => ⟨⟨fun _ => (), fun _ _ => rfl, fun x => (h x).symm⟩⟩⟩

variable [DecidableEq A] [Infinite A] [Store A H]

theorem eq_relinquish (a : T false (HeapSlice.unit A H)) : a = relinquish false a.heap :=
  (Proofs.unit_outcome a).resolve_right fun h => Bool.false_ne_true h.1

/-- Every total Kleisli arrow into the separating unit agrees with discard. -/
theorem eq_discard {X : Family A H} (f : Hom X (T false (HeapSlice.unit A H))) :
    f = discard false X :=
  Hom.ext fun x => (eq_relinquish (f x)).trans (congrArg (relinquish false) (f.map_fp x))

/-- The isomorphism to the terminal slice object remembers exactly the initial heap. -/
def totalUnitIso (A H : Type) [NomSepAlg A H] [DecidableEq A] [Infinite A] [Store A H] :
    T false (HeapSlice.unit A H) ≅ base A H where
  hom := footprint _
  inv := discard false _
  hom_inv_id := Hom.ext fun a => (eq_relinquish a).symm
  inv_hom_id := rfl

/-- Partiality adds exactly one further computation in each fibre. -/
theorem partial_unit_cases (a : T true (HeapSlice.unit A H)) :
    a = relinquish true a.heap ∨ a = bottom (HeapSlice.unit A H) a.heap :=
  (Proofs.unit_outcome a).imp_right fun h => Local.ext rfl h.2

theorem relinquish_ne_bottom (h : H) :
    relinquish true h ≠ bottom (HeapSlice.unit A H) h := fun e =>
  Sum.inl_ne_inr (congrArg Local.run e)

/-- The everywhere undefined alternative to a successful discard. -/
def undefinedDiscard (X : Family A H) : Hom X (T true (HeapSlice.unit A H)) where
  toFun x := bottom _ (X.fp x)
  map_fp _ := rfl
  map_smul π x := Local.ext (X.fp_smul π x) rfl

theorem partial_discard_ne (X : Family A H) (x : X) :
    discard true X ≠ undefinedDiscard X := fun e =>
  relinquish_ne_bottom (X.fp x) (congrArg (fun f => f.toFun x) e)

end Silmaril.SSA.HeapLocal
