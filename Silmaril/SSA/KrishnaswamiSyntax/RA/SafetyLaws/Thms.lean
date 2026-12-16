module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyLaws.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.RA.SafetyRel.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.RA.SafetyLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyLaws.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem}
  {T : ThrModel I.toInterpretation}

/-- The erasure of a part is equivariant. -/
theorem eraseP_smul (R : RAV.Over I.Mt Mem) (π : FinPerm 𝔸) (p : Part 𝔸 Mem T.Fml) :
    R.eraseP (π • p) = π • R.eraseP p :=
  proof_eraseP_smul R π p

/-- The meaning of a formula at a view, in the reading of step 1, is equivariant. -/
theorem semUp_smul (R : RAV.Over I.Mt Mem) (T : ThrModel I.toInterpretation) (π : FinPerm 𝔸)
    (φ : T.Fml)
    (V : RA.View 𝔸) (p : Part 𝔸 Mem T.Fml) (hp : p ∈ R.semUp T.sem φ V) :
    π • p ∈ R.semUp T.sem (π • φ) (π • V) :=
  proof_semUp_smul R T π φ V p hp

/-- The lift of a postcondition that `s` supports is supported by `s`. -/
theorem supports_upQ {l : S.LTy} {s : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post)
    (o : Obs) : Supports (↑s : Set 𝔸) (R.upQ (fun _ => postP Post o) ∅) :=
  proof_supports_upQ h o

/-- The lift of the empty postcondition at `stop` is supported by every set. -/
theorem supports_upS_empty (s : Set 𝔸) :
    Supports s (R.upS (fun _ => (∅ : Set (Part 𝔸 W T.Fml))) ∅) :=
  proof_supports_upS_empty s

/-- **Sequencing.**  At an exit of the first tree the holding is known: the view is current for
the part (the lifted postcondition says so), and the names of the view and of the part are
known. -/
theorem raPart_seq : (raPart R T).Seq :=
  proof_raPart_seq

/-- **Forgetting names.** -/
theorem raPart_forget : (raPart R T).Forget :=
  proof_raPart_forget

/-- **The loop law**: `M` is an invariant of the body. -/
theorem raPart_loop : (raPart R T).Loop :=
  proof_raPart_loop

end Ref

end SSA.Interpreted
