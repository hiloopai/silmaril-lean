module

public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyX.Defs
import Silmaril.Proofs.SSA.KrishnaswamiErasure.RA.SafetyX

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyX.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem]
  {T : ThrModel I 𝒩} {l : S.LTy}

variable {Er : RAV.Erasure 𝔸 W Mem} {MR : Machine 𝔸 (I.sig.withView 𝔸) Mem}
  {E : RAV.XFam 𝔸 I.sig Mem T.Fml}

/-- The lift of a postcondition that `s` supports is supported by `s`. -/
theorem supports_upQ_erasure {s : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post) (o : Obs) :
    Supports (↑s : Set 𝔸) (Er.upQ (fun _ => poolPost Post o) ∅) :=
  proof_supports_upQ_erasure h o

/-- The lift of the empty postcondition at `stop` is supported by every set. -/
theorem supports_upS_empty_erasure (s : Set 𝔸) :
    Supports s (Er.upS (fun _ => (∅ : Set (Part 𝔸 W T.Fml))) ∅) :=
  proof_supports_upS_empty_erasure s

/-! ## The laws -/

theorem xPart_knMono : (xPart Er MR T E).KnMono :=
  fun h hK => ⟨hK.1, hK.2.1.trans h, hK.2.2.trans h⟩

theorem xPart_ret : (xPart Er MR T E).Ret :=
  proof_xPart_ret

theorem xPart_cons : (xPart Er MR T E).Cons := fun hP h =>
  RAV.RSafeX.conseq h (Er.upQ_mono (fun _ y ⟨O, hy⟩ => ⟨O, hP y.1 hy⟩)) fun _ => subset_rfl

/-- **The frame law.**  The RA part is split over the split of its erasure, and the frame is kept
as an assertion that grows with the view: a part with the erasure of the frame, for which the view
is current.  The view grows on the machine. -/
theorem xPart_frame (hvg : RAV.ViewGrows MR) : (xPart Er MR T E).Frame :=
  proof_xPart_frame hvg

/-- **Sequencing.**  At an exit of the first tree the holding is known: the view is current for
the part (the lifted postcondition says so), and the names of the view and of the part are known
(the clauses have the names of the part at their exits). -/
theorem xPart_seq (hN : RAV.XFam.Names E) : (xPart Er MR T E).Seq :=
  proof_xPart_seq hN

/-- **Forgetting names.**  The machine is equivariant, and the clauses are equivariant and can
forget names. -/
theorem xPart_forget (hE : MR.Equivariant) (hEq : RAV.XFam.Equiv E) (hFg : RAV.XFam.Forget E) :
    (xPart Er MR T E).Forget :=
  proof_xPart_forget hE hEq hFg

/-- **The loop law**: `M` is an invariant of the body. -/
theorem xPart_loop (hN : RAV.XFam.Names E) : (xPart Er MR T E).Loop :=
  proof_xPart_loop hN

end Ref

end SSA.Designated
