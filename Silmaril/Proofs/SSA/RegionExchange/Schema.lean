module

public import Silmaril.Proofs.SSA.RegionExchange.Primitive

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

theorem atom_unframed (f : S.EOp) (a : C.impl.ty (S.esrc f)) (e : (C.contract f a).Ghost) :
    TypedAt (atom C f a) ((C.contract f a).pre e) ((C.contract f a).post e) := by
  simpa only [star_emp] using atom_typed f a e {emp}

theorem pair_typed {r : Code C (.arr A)} {s : Code C (.arr B)}
    {J : Post H (C.Exit (.arr A))} {D : Post H (C.Exit (.arr B))}
    (dr : TypedAt r U J) (ds : TypedAt s V D) :
    TypedAt (bind r (fun x => bind s (fun y => pairCode C A B y x))) (star U V)
      (fun z => star (J z.1) (D z.2)) ∧
    TypedAt (bind s (fun y => bind r (pairCode C A B y))) (star U V)
      (fun z => star (J z.1) (D z.2)) := by
  have hk := pair_binary C A B
  have dp (x : C.Exit (.arr A)) (y : C.Exit (.arr B)) :
      TypedAt (pairCode C A B y x) (star (J x) (D y)) (fun z => star (J z.1) (D z.2)) :=
    typed_pure (L := .arr (.prod A B)) (Q := fun z => star (J z.1) (D z.2)) (x, y)
  exact ⟨TypedAt.bind (hk.delay ds.term) (dr.frame V) (fun x =>
      TypedAt.bind (hk.col x) (ds.frame_left (J x)) (dp x)),
    TypedAt.bind (hk.start dr.term) (ds.frame_left U) (fun y =>
      TypedAt.bind (hk.row y) (dr.frame (D y)) (fun x => dp x y))⟩

theorem primitive_of_schema {f g : S.EOp}
    (law : ∀ a b (e : (C.contract f a).Ghost) (d : (C.contract g b).Ghost),
      G ⟨calls f g, ((.unit, a), b), .unit⟩ ⟨reversed f g, ((.unit, a), b), .unit⟩
        (star ((C.contract f a).pre e) ((C.contract g b).pre d))) : Primitive C G f g := by
  intro a b e d
  have t := pair_typed (atom_unframed f a e) (atom_unframed g b d)
  rw [← at_calls, ← at_reversed] at t
  refine .schema (law a b e d) ?_ (typed_cls.mp t.1) (typed_cls.mp t.2)
  exact fun z hz => ⟨z, emp, hz, Set.mem_univ _, join_emp z⟩

end Silmaril.SSA.RegionExchange.Proofs
