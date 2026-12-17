module

public import Silmaril.SSA.ScriptOffers.Plan.Thms

/-! The five observations and the marked same-image test on the standard heap. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers.Proofs

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
variable {D : Finset A} {x y : X} {p : Owned A}
  (sq : Square (poolEqRuns A) Q J J' sc c d τ)

include sq in
/-- The marked clause of (O), for a single observer. The
replacement leaves every other thread and the whole table alone. -/
theorem Contacts.same_image (h : Contacts E sc J c d τ)
    (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D) (mx : (x, p) ∈ J) (my : (y, p) ∈ J)
    (eq : τ x = τ y) {σ : Cfg A (model A).sig (Heap A) (thr A).Fml Y} {t : A} {q : E.Q}
    (ht : σ.pool.val t = some (Tree.dagger c x, p)) (hk : Known E D σ q)
    (safe : Sound (model A).Mt (thr A).sem E (D, σ, q)) (yes : Infs (model A).Mt (thr A).sem E D σ q) :
    Infs (model A).Mt (thr A).sem E D (σ.setThr t (Tree.dagger c y) p) q := by
  obtain ⟨_, sound, _⟩ := _root_.SSA.Designated.Ref.RunLimit.same_image_sound
    equivariantD16 noInventD16 Heap.w1 localActD16 sq base sx sy mx my eq ht hk safe
  refine (h.plan sq).same_image sq base sx sy mx my eq ht hk safe ⟨sound, ?_⟩
  simpa only [Infs, shadow, Cfg.setThr_setThr, Cfg.setThr_self ht] using yes

include sq in
/-- Sufficient source contacts in each observer yield the full
standard feedback equation with the original postcondition. -/
theorem equation (h : ∀ (E : Pool.Env A (Heap A) (thr A).Fml Y) [MulAction (FinPerm A) E.Q],
      Contacts E sc J c d τ)
    (base : sc ⊆ D) (input : supp x ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns A).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger d (τ x)) p := by
  apply PlansAt.equation (sq := sq) _ base input mem
  intro E _ U q t L o sub st fit yes
  let H := Square.onStarts equivariantD16 noInventD16 Heap.w1 localActD16 sq
  have can : HasStart (model A).sig Z (thr A).sem ∅ p := (HasStart.of_start (Finset.empty_subset _) st fit).cast
  have arg := Machine.supports_ret_of_supp (S := thrSigF A (thr A).Fml (model A).sig) (input.trans sub)
  have valid := H.toUnifHypR.valid_dagger' (base.trans sub) (supports_ret_image sq.map (base.trans sub) arg)
    ⟨⟨sq.transport x p mem.1 can, can⟩, st.part⟩
  have safe := (valid.valid Heap.w1 subset_rfl st (stopOk_empty _) (fits_one_iff.mp fit)).sound
  refine ⟨_, _, (h E).plan sq, safe, ?_⟩
  simpa only [Infs, shadow, Cfg.setThr_oneD16] using yes

include sq in
/-- A source loop supported on parameters, projected input and
part suffices even when feedback forgets names. -/
theorem equation_of_support
    (hc : ∀ x p, (x, p) ∈ J → Supports (↑(sc ∪ supp (τ x) ∪ supp p) : Set A) (Tree.dagger c x))
    (base : sc ⊆ D) (input : supp x ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns A).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger d (τ x)) p := by
  exact equation sq (fun _ _ => contacts_of_support sq hc) base input mem

end SSA.Designated.SC.Std.ScriptOffers.Proofs
