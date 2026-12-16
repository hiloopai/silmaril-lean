module

public import Silmaril.SSA.SSANesting.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Dominance.Thms

/-! Constructing Neel Krishnaswami's typed dom witness on the nesting tree. -/

@[expose] public section

namespace SSA.Ord.Iface

variable {S : Sig} {Γ L : Ctx S} (P : Iface S Γ L) {keep : Lab P.N → Prop}

/-- A proof-relevant dom witness. Order of siblings and weakenings are chosen classically. -/
noncomputable def nestingDer (hf : (P.flowOn keep).UseFresh) (h : (P.flowOn keep).Nesting)
    (hr : ∀ b, (P.flowOn keep).Reach (some b)) :
    P.Der keep (P.flowOn keep).nestingTree Γ P.inpName L P.exitName none :=
  Classical.choice (exists_der (Flow.nestingTree_isDer hf h hr))

end SSA.Ord.Iface
