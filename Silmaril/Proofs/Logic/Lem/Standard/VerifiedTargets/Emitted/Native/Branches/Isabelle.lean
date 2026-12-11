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

theorem Proofs.ofSlots_eq (unique : b.refs.Nodup)
    (v : Instances D F) (ok : v.Slots b A) {r} (hr : r ∈ b.refs) :
    Instances.ofSlots b A r = v r := by
  classical
  have k := List.getElem?_idxOf hr
  let ρ := HOLLight.Carrier.assignment []
  exact (A.encode ρ r.type (b.covers hr)).injective
    (HOLLight.ConstEval.unique (Proofs.ofSlots_ok b A unique ρ k) (ok ρ k))

variable (M : @Model D F)

private def canonicalAtoms : AtomEquiv D l Fin.elim0 (b.model M Fin.elim0) :=
  fun a h => Equiv.cast (by
    simp only [Binding.model, typeModel, List.getElem?_idxOf h])

private theorem canonical_encode (ρ : HOLLight.TypeValuation.{0}) (a : Ty 0) (h : Covers l.types a) :
    (canonicalAtoms b M).encode ρ a h = encode D Fin.elim0 ρ h := by
  induction a with
  | arr a c i j =>
    apply Equiv.ext
    intro f; funext y
    let e := encode D Fin.elim0 ρ (covers_arr.mp h).1
    obtain ⟨x, rfl⟩ := e.surjective y
    refine Eq.trans ?_ (encode_apply D Fin.elim0 ρ h f x).symm
    rw [AtomEquiv.encode, i, j]
    exact congrArg (fun t => encode D Fin.elim0 ρ (covers_arr.mp h).2 (f t)) (e.symm_apply_apply x)
  | _ => rfl

private theorem ofSlots_canonical (unique : b.refs.Nodup) {r} (hr : r ∈ b.refs) :
    (Instances.ofSlots b (canonicalAtoms b M)).agrees M r := by
  apply Proofs.ofSlots_eq b _ unique (Instances.ofModel M) _ hr
  intro ρ _ _ hk
  rw [canonical_encode]; exact b.eval_global M _ ρ hk

theorem Proofs.canonical_alignment (I : ImportsTable F) (locals : List (Ty 0)) :
    ∃ E : AtomEquiv D (I.layout locals) Fin.elim0 ((I.binding locals).model M Fin.elim0),
      ∀ r ∈ I.instances, (Instances.ofSlots (I.binding locals) E).agrees M r := by
  classical
  exact ⟨canonicalAtoms _ M, fun _ h => ofSlots_canonical _ M (List.nodup_dedup _) (List.mem_dedup.mpr h)⟩

theorem Proofs.isabelle_exists (I : ImportsTable F) (locals : List (Ty 0))
    {base bs} (s : Branch.Specifies I M base bs) (dom : bs.flatMap Branch.domains ⊆ locals) :
    ∃ (Z : ((Isabelle.rooms.{0} Isabelle.HOL.axioms).obj (I.layout locals).sign).Mod)
      (E : AtomEquiv D (I.layout locals) Fin.elim0 Z.obj.as.object),
      (∀ r ∈ I.instances, (Instances.ofSlots (I.binding locals) E).agrees M r) ∧
      ∀ p ∈ I.premises locals s dom, Isabelle.Pure.Valid Z.obj.as p := by
  obtain ⟨E, ok⟩ := Proofs.canonical_alignment M I locals
  exact ⟨Isabelle.HOL.model _, E, ok, I.consistent locals s dom⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
