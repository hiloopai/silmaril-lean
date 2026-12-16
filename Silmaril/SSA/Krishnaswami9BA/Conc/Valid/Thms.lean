module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Valid.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Valid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Valid.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ}

section Rel

variable {l k k' : S.LTy}

/-- At an exit the names of the part are known, if they are at the start. -/
theorem SafeP.names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {s D : Finset 𝔸}
    {Post : PostL T l} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} (hP : PostSupp s Post)
    (hD : s ⊆ D) (hq : supp q.1 ⊆ D) (h : SafeP Post D c q) :
    I.Mt.SafeDRev T.sem (Machine.namesPost (postP Post q.2)) (fun _ => ∅) D c q.1 :=
  SafeP.proof_names hE hW1 hP hD hq h

/-- The frame law, at a part beside a part of the frame. -/
theorem SafeP.frame {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} (h : SafeP Post D c q) {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F)
    (hj : Join q f qf) : SafeP (fun e => SepAlg.star (Post e) F) D c qf :=
  SafeP.proof_frame h hf hj

/-! ### The laws -/

theorem scPart_knMono : (scPart T).KnMono := fun h hK => hK.trans h

theorem scPart_ret : (scPart T).Ret :=
  proof_scPart_ret

theorem scPart_cons : (scPart T).Cons := fun hP h =>
  Machine.SafeDRev.conseq h (fun _ y ⟨O, hy⟩ => ⟨O, hP y.1 hy⟩) fun _ => subset_rfl

theorem scPart_seq (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Seq :=
  proof_scPart_seq hE hW1

theorem scPart_frame (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Frame := fun h hq hqD => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact SafeP.frame (h q₁ hq₁ ((supp_left_of_joinD16 hW1 hj).trans hqD)) hf hj

theorem scPart_forget (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Forget :=
  proof_scPart_forget hE hW1

/-- The loop law: `M` is an invariant of the body. -/
theorem scPart_loop (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) : (scPart T).Loop :=
  proof_scPart_loop hE hW1

end Rel

end Ref

end SSA
