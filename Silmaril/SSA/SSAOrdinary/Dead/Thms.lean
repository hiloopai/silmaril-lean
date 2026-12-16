module

public import Silmaril.SSA.SSAOrdinary.Dead.Defs

import Silmaril.Proofs.SSA.SSAOrdinary.Dead

/-! Recovering global name compatibility from the scope rule. -/

public section

namespace SSA.Ord.Iface

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L} {bnd' : P.Node → Ctx S}
  {θ : ∀ n, Ren (bnd' n) (P.bnd n)}
  {D : P.KLab (fun _ => True) → Option (P.KLab (fun _ => True))}

/-- (DC3) On a full derivation, checking only strict descendants suffices.
Construct the new names, retype the same tree and preserve its lexical meaning. -/
theorem Der.thin_below (G : Prog P) (d : P.Der (fun _ => True) D Γ P.inpName L P.exitName none)
    (hr : Flow.Rooted D) (h : P.RetainsBelow θ D)
    (blocks : ∀ n, Blk S (ent n ++ P.use n) (bnd' n) (P.jmp n))
    (dead : ∀ n, Blk.Dead (Ren.id _) (θ n) (G.blk n) (blocks n)) :
    ∃ ν : ∀ n ⦃A : S.Ty⦄, Var (P.use n) A → GVar Γ P.N bnd' A,
      (∀ n ⦃A : S.Ty⦄ (x : Var (P.use n) A), (ν n x).map θ = P.useName n x) ∧
      let Q := P.thin bnd' ν
      ∃ e : Q.Der (fun _ => True) D Γ Q.inpName L Q.exitName none,
        Rgn.Eqv (d.reg G) (e.reg ⟨blocks⟩) :=
  DeadProofs.thin_below G d hr h blocks dead

end SSA.Ord.Iface
