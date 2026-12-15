module

public import Silmaril.SSA.Krishnaswami.Ord.RegSink.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/R3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop} {G : Prog P}
  {D D' T : P.KLab keep → Option (P.KLab keep)}

theorem Der.proof_reg_eqv_of_same (hroot : Rooted D) (d d' : P.Der keep D Γ P.inpName L P.exitName none) :
    Rgn.Eqv (d.reg G) (d'.reg G) := by
  have h := RelAt.of_agree (G := G) hroot Set.univ ∅ (fun _ _ _ => Iff.rfl)
    (fun _ _ _ _ => .inl trivial) (fun _ h => h.elim) none trivial d d' P.inpName P.exitName
    (Ren.id _) (Ren.id _) (Ren.id _) (Ren.id _) (NP.id _) (NP.id _) (NP.id _) (NP.id _)
    (Good.root D)
  rwa [Der.rr_id, Der.rr_id] at h

theorem Der.proof_reg_eqv_of_sinks (h : Relation.ReflTransGen (P.flowOn keep).Sink D T)
    (hD : (P.flowOn keep).IsDer D) (d : P.Der keep D Γ P.inpName L P.exitName none)
    (dT : P.Der keep T Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (dT.reg G) := by
  refine Relation.ReflTransGen.head_induction_on
    (motive := fun D _ => (P.flowOn keep).IsDer D →
      ∀ d : P.Der keep D Γ P.inpName L P.exitName none, Rgn.Eqv (d.reg G) (dT.reg G))
    h (fun hT d => Der.proof_reg_eqv_of_same hT.rooted d dT) (fun {D D₁} hs _ ih hD d => ?_) hD d
  have hD₁ := hs.isDer hD
  obtain ⟨d₁⟩ := exists_der hD₁
  exact (Der.reg_eqv_of_sink hs hD.rooted hD₁.rooted d d₁).trans (ih hD₁ d₁)

theorem Der.proof_reg_eqv (hreach : ∀ b, (P.flowOn keep).Reach (some b)) (hroot : Rooted D)
    (hroot' : Rooted D') (d : P.Der keep D Γ P.inpName L P.exitName none)
    (d' : P.Der keep D' Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (d'.reg G) := by
  have hD : (P.flowOn keep).IsDer D := derives_iff.1 ⟨hroot, ⟨d⟩⟩
  have hD' : (P.flowOn keep).IsDer D' := derives_iff.1 ⟨hroot', ⟨d'⟩⟩
  obtain ⟨T, hT⟩ := Flow.exists_domTree hreach
  obtain ⟨dT⟩ := exists_der (hD.domTree hreach hT)
  exact (Der.proof_reg_eqv_of_sinks (hD.sink_domTree hreach hT) hD d dT).trans
    (Der.proof_reg_eqv_of_sinks (hD'.sink_domTree hreach hT) hD' d' dT).symm

end Iface

end SSA.Ord
