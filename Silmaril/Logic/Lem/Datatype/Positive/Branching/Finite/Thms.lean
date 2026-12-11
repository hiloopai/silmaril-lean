module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Finite.Defs
public import Silmaril.Logic.Lem.Datatype.Indexed.Operators
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Finite

/-! # A whole-carrier bijection on the regular finite overlap -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Finite.Alignment
open Core
variable {H : Header} {heads : H.Index → TypeCtor} {G F : Group H}
  {L : Labels G} {K : Indexed.Labels F heads} {D : TypeModel} {V : H.Atom → Type}
  {q : ∀ i, Indexed.Instance (heads i)} (E : Alignment L V K D q)

theorem bijective {s : Field H} {x : Code s} {a : Indexed.Form H} {u : Indexed.Context heads a}
    (m : Match V q x a u) : Function.Bijective (fun t => E.encode t m) :=
  Proofs.bijective E m

noncomputable def equiv {s : Field H} {x : Code s} {a : Indexed.Form H} {u : Indexed.Context heads a}
    (m : Match V q x a u) : Tree L V x ≃ K.Value D a u :=
  Equiv.ofBijective _ (E.bijective m)

theorem apply_power {s : Field H} {x : Code s} {a : Indexed.Form H} {u : Indexed.Context heads a}
    {d : H.Atom} {b : Indexed.Input} (e : b.Index ≃ V d) (m : Match V q x a u)
    (f : V d → Tree L V x) (i : b.Index) :
    (K.powerEquiv D b u (E.equiv (.power e m) (.power d f))) i = E.equiv m (f (e i)) := rfl

variable {I : TypeModel} {ν : Sizes H.lengths} {δ : TyEnv H.params}
  (A : Alignment L (H.values I ν δ) K D q) (h : L.Realizes I) (r : K.Realizes D) (i : H.Index)

noncomputable def carrier :
    @Val _ I δ (H.self ν i) ≃ @Val _ D (q i).2 (Indexed.Labels.self (heads i) (q i).1) :=
  ((h.fieldEquiv ν δ (.member i)).symm.trans (A.equiv (.member i))).trans
    (Equiv.cast (r.carrier i (q i).1 (q i).2)).symm

noncomputable def fields (c : G.Tag i) :
    @Curried.Args _ I _ δ (L.args ν i c) ≃ @Curried.Args _ D _ (q i).2 (K.args i (q i).1 (A.tag i c)) :=
  ((Equiv.piCongrRight fun j => (h.fieldEquiv ν δ (L.slot i c j)).symm.trans (A.equiv (A.field i c j))).trans
    (Equiv.piCongrLeft (Arg i (A.tag i c)) (A.slot i c))).trans
    (Equiv.piCongrRight fun j => r.fieldEquiv (q i) (K.slot i (A.tag i c) j) (r.ready i (A.tag i c) j))

theorem map_make (c : G.Tag i) (xs : @Curried.Args _ I _ δ (L.args ν i c)) :
    A.carrier h r i (h.make ν δ i c xs) = r.make i (q i) (A.tag i c) (A.fields h r i c xs) := by
  refine (congrArg (fun t => (Equiv.cast (r.carrier i (q i).1 (q i).2)).symm (A.encode t (.member i)))
    (h.tree_make ν δ i c xs)).trans ?_
  exact congrArg (fun z => (Equiv.cast (r.carrier i (q i).1 (q i).2)).symm
    ((K.nodeEquiv D i (q i)).symm ⟨A.tag i c, z⟩)) (funext fun _ => (Equiv.symm_apply_apply _ _).symm)

variable (c : G.Tag i) (x : @Val _ I δ (H.self ν i))

theorem map_test : r.test i (q i) (A.tag i c) (A.carrier h r i x) = h.test ν δ i c x := by
  obtain ⟨k, ys, rfl⟩ := h.exhaustive ν δ i x
  simp [map_make]

/-- Default payloads on misses need not correspond. -/
theorem map_select (hit : h.test ν δ i c x = true) :
    r.select i (q i) (A.tag i c) (A.carrier h r i x) = A.fields h r i c (h.select ν δ i c x) := by
  rw [← h.make_select ν δ i c x hit, map_make, r.select_make, h.select_make]

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Finite.Alignment
