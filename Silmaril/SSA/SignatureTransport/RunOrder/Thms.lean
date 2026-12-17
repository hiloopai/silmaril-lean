module

public import Silmaril.SSA.SignatureTransport.Strict.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Derivations.Thms
import Silmaril.Proofs.SSA.SignatureTransport.RunOrder

/-! Transport across signatures with Neel Krishnaswami's revised law table. -/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open SSA.RunOrder.Ref (CDerOn)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

variable {p V} {G : OpSpecs (p.thread V)} {K : OpSpecs V} {E : CEffAlg (p.thread V)} {H : CEffAlg V}
  {Ax : CAx (p.thread V)} {Ay : CAx V} {R : Bool → CRuleD16 → Prop}
  (m : LogicMap p V G K E H Ax Ay R)

/-- Map a law instance, translating the typings that the law quantifies over. -/
theorem Grades.lawRun (u : Grades p V E H)
    {Ty' : CJudg V H → Prop} {Ty : CJudg (p.thread V) E → Prop} {b : Bool} {ξ : Comp Γ}
    {L : LTyR (p.thread V).parts Γ l} {r s : CTm (p.thread V) Γ ξ l .reg}
    {P : CAssn (p.thread V) Γ}
    (inc : ∀ {Γ ξ l} {L : LTyR (p.thread V).parts Γ l} {x y : CTm (p.thread V) Γ ξ l .reg}
      {P : CAssn (p.thread V) Γ}, Ax L x y P → p.axioms V Ay L x y P)
    (hd : SSA.RunOrder.Ref.CLaw E Ax Ty b L r s P)
    (ht : ∀ j, Ty j → Ty' ((p.annotations V).image u.grade j)) :
    SSA.RunOrder.Ref.CLaw H Ay Ty' b ((p.annotations V).label L)
      ((p.annotations V).term r) ((p.annotations V).term s) ((p.annotations V).assn P) :=
  Proofs.Revised.law u inc hd ht

/-- Transfer all revised rules, with the same flags and rule selection. -/
theorem LogicMap.transportRun {j : CJudg (p.thread V) E} (d : CDerOn G E Ax R j) :
    CDerOn K H Ay R ((p.annotations V).image m.grade j) :=
  Proofs.Revised.transport m d

variable (p V) (g : Restriction.GhostSort (h := h) V K) (H : CEffAlg V)
  (Ay : CAx V) (R : Bool → CRuleD16 → Prop)

/-- Strict restriction. No comparison of grades or operation contracts remains. -/
theorem Restriction.transportRun {j : CJudg (p.thread V) (p.effects V H)}
    (d : CDerOn (p.specs V g) (p.effects V H) (p.axioms V Ay) R j) :
    CDerOn K H Ay R ((p.annotations V).image id j) :=
  (p.strict V g H Ay R).transportRun d

/-- Only enabled laws require inclusion of source axioms. -/
theorem Restriction.transportRun_of_axioms {Ax : CAx (p.thread V)}
    (ha : ∀ {b : Bool}, R b .law → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
      {L : LTyR (p.thread V).parts Γ l} {r s : CTm (p.thread V) Γ ξ l .reg}
      {P : CAssn (p.thread V) Γ}, Ax L r s P → p.axioms V Ay L r s P)
    {j : CJudg (p.thread V) (p.effects V H)} (d : CDerOn (p.specs V g) (p.effects V H) Ax R j) :
    CDerOn K H Ay R ((p.annotations V).image id j) := by
  let m : LogicMap p V (p.specs V g) K (p.effects V H) H Ax Ay R :=
    { p.strict V g H Ay R with axioms := ha }
  exact m.transportRun d

end SSA.SignatureTransport
