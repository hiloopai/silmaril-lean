module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Isabelle

/-! # Extracting a valuation-independent meaning from a ground declaration -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core Lem.ToHOL

universe u
variable {D : TypeModel} {F : Fragment} {l : Layout 0} (b : Binding F l)
  {N : HOLLight.Model.{u} l.sig} (A : AtomEquiv D l Fin.elim0 N)
  (ρ σ : HOLLight.TypeValuation.{u})

private theorem arrow {S T : Type} {X X' Y Y' : Type u}
    (a : S ≃ X) (a' : S ≃ X') (c : T ≃ Y) (c' : T ≃ Y')
    (p : X = X') (q : Y = Y') (ea : HEq a a') (ec : HEq c c') :
    HEq (a.arrowCongr c) (a'.arrowCongr c') := by
  cases p; cases q; cases ea; cases ec; rfl

private theorem independent (a : Ty 0) (h : Covers l.types a) :
    (HOLLight.Value N ρ (ty l.types a)).val = (HOLLight.Value N σ (ty l.types a)).val ∧
      HEq (A.encode ρ a h) (A.encode σ a h) := by
  induction a with
  | arr a c i j =>
    obtain ⟨p, ea⟩ := i (covers_arr.mp h).1
    obtain ⟨q, ec⟩ := j (covers_arr.mp h).2
    exact ⟨congrArg₂ (fun X Y : Type u => X → Y) p q, arrow _ _ _ _ p q ea ec⟩
  | _ => exact ⟨rfl, HEq.rfl⟩

private theorem convert {S : Type} {X Y : Type u} (a : S ≃ X) (b : S ≃ Y)
    (e : X = Y) (eq : HEq a b) (y : Y) : HEq (a (b.symm y)) y := by
  cases e; cases eq; exact heq_of_eq (a.apply_symm_apply _)

private theorem move {c : HOLLight.Const} {a a' : HOLLight.Ty}
    {x : HOLLight.Value N ρ a} {y : HOLLight.Value N ρ a'} (e : HOLLight.ConstEval N ρ c a x)
    (ha : a = a') (hx : HEq x y) : HOLLight.ConstEval N ρ c a' y := by
  cases ha; cases hx; exact e

theorem Proofs.ofSlots_ok (unique : b.refs.Nodup) : (Instances.ofSlots b A).Slots b A := by
  classical
  intro v k r hr
  have hit := List.mem_of_getElem? hr
  have same : k = b.refs.idxOf r := by
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hr
    exact (unique.idxOf_getElem k hk).symm
  subst k
  rw [Instances.ofSlots, dite_eq_left hit]
  have hs := b.lookup hr
  obtain ⟨et, eq⟩ := independent A v (HOLLight.Carrier.assignment []) _ (b.covers hit)
  refine move v (.user hs (l.valid.lookup hs) rfl (by simp)) (ground _ _) ?_
  exact (cast_heq _ _).trans (convert _ _ et eq _).symm

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
