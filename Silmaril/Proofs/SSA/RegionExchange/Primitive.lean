module

public import Silmaril.Proofs.SSA.RegionExchange.Instruction

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

variable {r : Code C (.arr A)} {s : Code C (.arr B)}
    {J : Post H (C.Exit (.arr A))} {D : Post H (C.Exit (.arr B))}

/-- A single equation returning the result pair suffices for *any*
expressible continuation, by typed stoup-let congruence. -/
theorem of_pair (dr : TypedAt r U J) (ds : TypedAt s V D)
    (p : E G (bind r (fun x => bind s (fun y => pairCode C A B y x)))
      (bind s (fun y => bind r (pairCode C A B y))) (star U V)
      (fun z => star (J z.1) (D z.2))) : Moves G r s U V J D := by
  refine ⟨dr, ds, fun {_} k {_} hk d => ?_⟩
  have h := E.bind hk.split hk.split p (fun z => E.refl (d z.2 z.1))
  have b := pair_binary C A B
  rw [bind_assoc dr.term (b.delay ds.term) hk.split,
    bind_assoc ds.term (b.start dr.term) hk.split] at h
  simp only [bind_assoc ds.term (b.col _) hk.split,
    bind_assoc dr.term (b.row _) hk.split] at h
  simpa only [pairCode, bind_pure _ hk.split] using h

theorem shuffle (U V F F' : Set H) :
    star (star U V) (star F F') = star (star U F) (star V F') := by
  rw [star_assoc, ← star_assoc V, star_comm V F, star_assoc F, ← star_assoc U]

variable {f g : S.EOp} {a : C.impl.ty (S.esrc f)} {b : C.impl.ty (S.esrc g)}

theorem move_atom (h : Primitive C G f g) (e : (C.contract f a).Ghost)
    (d : (C.contract g b).Ghost) (F F' : Set H) :
    Moves G (atom C f a) (atom C g b) (star ((C.contract f a).pre e) F)
      (star ((C.contract g b).pre d) F') (fun x => star ((C.contract f a).post e x) F)
      (fun y => star ((C.contract g b).post d y) F') := by
  apply of_pair (atom_typed f a e F) (atom_typed g b d F')
  rw [← at_calls, ← at_reversed]
  have hp := (eq_cls.mpr (h a b e d)).frame (star F F')
  simp only [shuffle _ _ F F'] at hp
  exact hp

end Silmaril.SSA.RegionExchange.Proofs
