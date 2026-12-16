module

public import Silmaril.SSA.AssertionPowerset.Completeness.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Completeness.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open _root_.SSA SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H X Y : Type u}

theorem raw_ret (x : X) (Q : Post H X) : raw (ret x) Q = Q x :=
  Proofs.raw_ret x Q

theorem raw_seq (c : Beh H X) (k : X → Beh H Y) (Q : Post H Y) :
    raw (seq c k) Q = raw c (fun x => raw (k x) Q) :=
  Proofs.raw_seq c k Q

theorem wp_subset_raw [SepAlg H] (c : Beh H X) (Q : Post H X) : wp c Q ⊆ raw c Q :=
  Proofs.wp_subset_raw c Q

variable [SepAlg H] {S : Sig} {C : Spec H S} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

theorem raw_subset_need (hc : C.Precise) (t : LTm S Γ L P) (γ : C.Env Γ)
    (x : C.Arg P) (Q : Post H (C.Exit L)) : raw (C.run t γ x) Q ⊆ C.need t γ x Q :=
  Proofs.raw_subset_need hc t γ x Q

theorem need_eq_wp (v : C.Valid) (h : C.Precise) (t : LTm S Γ L P) (γ : C.Env Γ)
    (x : C.Arg P) (Q : Post H (C.Exit L)) :
    C.need t γ x Q = wp (C.run t γ x) Q :=
  Proofs.need_eq_wp v h t γ x Q

theorem typing_complete (h : C.Precise) {t : LTm S Γ L P}
    {U : C.Refine Γ P} {Q : C.Refine Γ (.lab L)} (v : C.Correct t U Q) : C.Typed t U Q :=
  Proofs.typing_complete h v

theorem relative_complete (h : C.Precise) (v : C.Valid) {G : C.Schemas} (g : C.Models G)
    {t s : LTm S Γ L P} {U : C.Refine Γ P} {Q : C.Refine Γ (.lab L)} :
    C.Proves G true t s U Q ↔ C.Equivalent t s U Q :=
  Proofs.relative_complete h v g

end Silmaril.SSA.AssertionPowerset
