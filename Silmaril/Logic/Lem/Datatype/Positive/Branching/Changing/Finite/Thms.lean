module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Finite.Defs
public import Silmaril.Logic.Lem.Datatype.Indexed.Operators
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Changing.Finite

/-! # A bijection at every corresponding instance of a finite-domain group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Finite.Alignment
open Core
variable {H : Header} {heads : H.Index → TypeCtor}
  {G F : Group H} {L : Labels G indexed} {E : Contexts G} {K : Indexed.Labels F heads}
  {J : TypeModel} {f : Instances heads} (A : Alignment L E K J f)
  {s : Field H} {x : Code s} {u : Context s} {a : Indexed.Form H} {v : Indexed.Context heads a}

theorem bijective (m : Match f x u a v) : Function.Bijective (fun t => A.encode t m) :=
  Proofs.bijective A m

noncomputable def equiv (m : Match f x u a v) : Tree L E x u ≃ K.Value J a v :=
  Equiv.ofBijective _ (A.bijective m)

theorem apply_power {d : H.Atom} {w : HOL.Pointed} {b : Indexed.Input}
    (e : b.Index ≃ w.carrier) (p : Match f x u a v) (xs : w.carrier → Tree L E x u) (j : b.Index) :
    K.powerEquiv J b v (A.equiv (.power e p) (.power d xs)) j = A.equiv p (xs (e j)) := rfl

variable {I : TypeModel} (B : Alignment L (contexts L I) K J f) (h : L.Realizes I) (r : K.Realizes J)
  (i : H.Index) (q : At H)

noncomputable def carrier : @Val _ I q.2 (H.self q.1 i) ≃
    @Val _ J (f i q).2 (Indexed.Labels.self (heads i) (f i q).1) :=
  ((member h q i).symm.trans (B.equiv (.member i q))).trans (Equiv.cast (r.carrier i (f i q).1 (f i q).2).symm)

noncomputable def fields (c : G.Tag i) :
    @Curried.Args _ I _ q.2 (L.args q.1 i c) ≃ @Curried.Args _ J _ (f i q).2 (K.args i (f i q).1 (B.tag i c)) :=
  ((Equiv.piCongrRight fun j =>
    (field h q (L.slot i c j).1 (L.slot i c j).2).symm.trans (B.equiv (B.arg i q c j))).trans (B.reorder i q c)).trans
    (Equiv.piCongrRight fun j => r.fieldEquiv (f i q) (K.slot i (B.tag i c) j) (r.ready i (B.tag i c) j))

theorem map_make (c : G.Tag i) (xs : @Curried.Args _ I _ q.2 (L.args q.1 i c)) :
    B.carrier h r i q (h.make q.1 q.2 i c xs) = r.make i (f i q) (B.tag i c) (B.fields h r i q c xs) := by
  let e := Equiv.cast (r.carrier i (f i q).1 (f i q).2).symm
  refine (congrArg (fun t => e (B.encode t (.member i q))) (tree_makeAt h i q c xs)).trans ?_
  exact congrArg (fun z => e ((K.nodeEquiv J i (f i q)).symm ⟨B.tag i c, z⟩))
    (funext fun _ => (Equiv.symm_apply_apply _ _).symm)

variable (c : G.Tag i) (y : @Val _ I q.2 (H.self q.1 i))

theorem map_test : r.test i (f i q) (B.tag i c) (B.carrier h r i q y) = h.test q.1 q.2 i c y := by
  obtain ⟨k, ys, rfl⟩ := h.exhaustive q.1 q.2 i y
  simp [map_make]

theorem map_select (hit : h.test q.1 q.2 i c y = true) :
    r.select i (f i q) (B.tag i c) (B.carrier h r i q y) = B.fields h r i q c (h.select q.1 q.2 i c y) := by
  rw [← h.make_select q.1 q.2 i c y hit, map_make, r.select_make, h.select_make]

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Finite.Alignment
