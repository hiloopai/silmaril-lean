module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed

/-! # Agreement with regular branching at stable assignments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed
open Core
variable {H : Header} {G : Group H} {L : Labels G indexed} {V : H.Atom → Type}
  {q : H.Index → At H} {E : Contexts G}

def equiv (h : Stable V q E) {s : Field H} {a : Code s} {u : Context s} (m : Match V q s u) :
    Branching.Tree (forget L) V a ≃ Tree L E a u :=
  ⟨fun x => encode h x m, fun y => decode h y m,
    by exact fun x => Proofs.left h x m, by exact fun y => Proofs.right h y m⟩

variable {I J : TypeModel} {ν : Sizes H.lengths} {δ : TyEnv H.params}
  (A : Stable (H.values I ν δ) q (contexts L J)) (h : (forget L).Realizes I) (r : L.Realizes J)
  (i : H.Index)

noncomputable def carrier : @Val _ I δ (H.self ν i) ≃ @Val _ J (q i).2 (H.self (q i).1 i) :=
  ((h.fieldEquiv ν δ (.member i)).symm.trans (equiv A (.member i))).trans (member r (q i) i)

noncomputable def fields (c : G.Tag i) :
    @Curried.Args _ I _ δ ((forget L).args ν i c) ≃ @Curried.Args _ J _ (q i).2 (L.args (q i).1 i c) :=
  Equiv.piCongrRight fun j =>
    ((h.fieldEquiv ν δ ((L.slot i c j).1)).symm.trans (equiv A (A i c j))).trans
      (field r (q i) (L.slot i c j).1 (L.slot i c j).2)

theorem map_make (c : G.Tag i) (xs : @Curried.Args _ I _ δ ((forget L).args ν i c)) :
    carrier A h r i (h.make ν δ i c xs) = r.make (q i).1 (q i).2 i c (fields A h r i c xs) := by
  refine (congrArg (fun t => member r (q i) i (encode A t (.member i))) (h.tree_make ν δ i c xs)).trans ?_
  exact congrArg (fun ys => member r (q i) i (.node i c ys)) (funext fun _ => (Equiv.symm_apply_apply _ _).symm)

variable (c : G.Tag i) (x : @Val _ I δ (H.self ν i))

theorem map_test : r.test (q i).1 (q i).2 i c (carrier A h r i x) = h.test ν δ i c x := by
  obtain ⟨k, ys, rfl⟩ := h.exhaustive ν δ i x
  simp [map_make]

theorem map_select (hit : h.test ν δ i c x = true) :
    r.select (q i).1 (q i).2 i c (carrier A h r i x) = fields A h r i c (h.select ν δ i c x) := by
  rw [← h.make_select ν δ i c x hit, map_make, r.select_make, h.select_make]

/-- For two installations over the same base no external agreement
or recursive carrier correspondence is needed from the caller. -/
noncomputable def installed (K : Labels G) (ok : G.Checked) (D : TypeModel) (v : At H) (k : H.Index) :
    @Val _ (K.install D ok) v.2 (H.self v.1 k) ≃ @Val _ (install (lift K) D ok) v.2 (H.self v.1 k) :=
  let same := fun d hd => (K.agrees D ok d hd).trans (agrees (lift K) D ok d hd).symm
  carrier (stable _ _ same v K) (K.realizes D ok) (realizes (lift K) D ok) k

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed
