module

public import Silmaril.SSA.KrishnaswamiRunSafety.Conc.StepRuns.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.Conc.LawsRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LawsRuns.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open _root_.SSA.Guarded.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {l k k' : S.LTy}

/-- The frame law on runs, at a part beside a part of the frame. -/
theorem _root_.SSA.Guarded.SC.ValidP.frame (hW1 : NomSepAlg.W1 𝔸 W) {Post : PostL T l} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml} (h : ValidP Post D c q)
    {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F) (hj : Join q f qf) :
    ValidP (fun e => SepAlg.star (Post e) F) D c qf :=
  _root_.SSA.Guarded.SC.ValidP.proof_frame hW1 h hf hj

/-! ## The laws -/

theorem scRuns_knMono : (scRuns T).KnMono := fun h hK => hK.trans h

theorem scRuns_ret : (scRuns T).Ret :=
  proof_scRuns_ret

theorem scRuns_cons : (scRuns T).Cons := fun hP h =>
  _root_.SSA.Pool.ValidRuns.conseq h (fun _ y ⟨O, hy⟩ => ⟨O, hP y.1 hy⟩) fun _ => subset_rfl

/-- (frame): the interface asks it of a thread that does not stop. -/
theorem scRuns_frame (hW1 : NomSepAlg.W1 𝔸 W) : (scRuns T).Frame := fun h hq hqD => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact ValidP.frame hW1 (h q₁ hq₁ ((supp_left_of_join hW1 hj).trans hqD)) hf hj

theorem scRuns_forget (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (scRuns T).Forget :=
  proof_scRuns_forget hE hW1

section Sim

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hW1 hI hL

/-- (seq): the tree after is asked at the parts of a result whose names are known. -/
theorem scRuns_seq : (scRuns T).Seq :=
  proof_scRuns_seq hE hW1 hI hL

/-- (loop): `M` is an invariant of the body. -/
theorem scRuns_loop : (scRuns T).Loop :=
  proof_scRuns_loop hE hW1 hI hL

end Sim

end Ref

end SSA.Guarded
