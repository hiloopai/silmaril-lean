module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Fold

/-! # Unique regular preimages, by induction at changing assignments -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Proofs
open Core

private theorem list_unique {α β : Type} (f : α → β) (ys : List β)
    (ih : ∀ y ∈ ys, ∃! x, f x = y) : ∃! xs : List α, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[], rfl, fun _ e => List.map_eq_nil_iff.mp e⟩
  | cons y ys rec =>
    obtain ⟨x, hx, ux⟩ := ih y (by simp)
    obtain ⟨xs, hs, us⟩ := rec (fun z m => ih z (by simp [m]))
    refine ⟨x :: xs, congrArg₂ List.cons hx hs, ?_⟩
    rintro (_ | ⟨t, ts⟩) e
    · cases e
    · exact congrArg₂ List.cons (ux t (List.cons.inj e).1) (us ts (List.cons.inj e).2)

variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {p : TypeCtor}
  {P : Plan heads} {D J : TypeModel} {x : Point p} {L : Labels G heads} {F : Fields P L}
  (same : Agrees H.old J D) (ν : Sizes 0) (δ : TyEnv 0) (h : L.Realizes D) (r : F.group.Realizes J)

private def Preimage (a : Assignment heads) (y : a.carrier D) : Prop :=
  ∀ k (e : (P.site k).denote D = a), ∃! z, Equiv.cast (congrArg (Assignment.carrier D) e)
    (back same ν δ h r k z) = y

private theorem fields {s} {a : Label heads p s} {f : Field P.header} (m : Route P x a f)
    (y : @Val _ D (x.denote D).2 (a.template.erase x.widths))
    {ready : a.Ready D}
    (ih : Label.All (x.denote D) (fun i q => Preimage same ν δ h r ⟨i, q⟩) a ready y) :
    ∃! z, fieldBack same ν δ h r m z = y := by
  induction m with
  | atom t b e =>
    let u := Equiv.cast (atom_eq same ν δ e)
    exact ⟨u.symm y, u.apply_symm_apply y, fun _ w => u.eq_symm_apply.mpr w⟩
  | child i ws ts k e => exact ih k (child_eq e)
  | prod a b left right =>
    obtain ⟨v, hv, uv⟩ := left y.1 ih.1
    obtain ⟨w, hw, uw⟩ := right y.2 ih.2
    exact ⟨(v, w), Prod.ext hv hw, fun z e =>
      Prod.ext (uv z.1 (congrArg Prod.fst e)) (uw z.2 (congrArg Prod.snd e))⟩
  | @list _ _ f a step =>
    have u := list_unique (fieldBack same ν δ h r a) y (fun v mem => step v (ih v mem))
    change ∃! zs : List _, List.map (a.align same ν δ) (List.map (Field.mapChildren (H := P.header) ν δ (back same ν δ h r) f) zs) = y
    simp only [List.map_map]
    exact u

private theorem step (a : Assignment heads) (c : G.Tag a.1)
    (xs : @Curried.Args _ D _ a.2.2 (L.args a.1 a.2.1 c))
    (ih : ∀ j, Label.All a.2 (fun i q => Preimage same ν δ h r ⟨i, q⟩) (L.slot a.1 c j) (h.ready a.1 c j) (xs j)) :
    Preimage same ν δ h r a (h.make a.1 a.2 c xs) := by
  intro k e
  subst a
  obtain ⟨c, rfl⟩ := (P.tags G k).surjective c
  choose ys he hu using fun j => fields same ν δ h r (F.route k c j) (xs j) (ih j)
  change ∃! v, back same ν δ h r k v = _
  refine ⟨r.make ν δ k c ys, (back_make same ν δ h r k c ys).trans (congrArg _ (funext he)), ?_⟩
  intro v hv
  obtain ⟨t, zs, rfl⟩ := r.exhaustive ν δ k v
  erw [back_make, h.make_iff] at hv
  have e := (P.tags G k).injective hv.1
  subst t
  exact congrArg _ (funext fun j => hu j _ (congrFun (eq_of_heq hv.2) j))

theorem bijective (k : P.header.Index) : Function.Bijective (back same ν δ h r k) := by
  have u (y : P.Source D k) : ∃! v, back same ν δ h r k v = y :=
    h.inductionOn (fun i q => Preimage same ν δ h r ⟨i, q⟩)
      (fun i q => step same ν δ h r ⟨i, q⟩) (P.origin k) (P.inst D k) y k rfl
  exact ⟨fun _ _ e => (u _).unique e rfl, fun y => (u y).exists⟩

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Proofs
