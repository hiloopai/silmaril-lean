module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostOnly.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Par.GhostAlong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlong.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

/-! ## The ghost step -/

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem withGhostT_step_observeD16 {s : Srt} {𝓟 : Fam 𝔸 (El s) W} (hf : 𝓟.Functional) (w : W) :
    (M₀.withGhostTD16 El).step (obsA S₀ s 𝓟) w = orFault (observeSet 𝓟 w) :=
  proof_withGhostT_step_observeD16 hf w

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
/-- `observe` of a functional family, in a frame of a part that has a member of the family. -/
theorem withGhostT_step_observe_ofD16 (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hf : 𝓟.Functional) {e : El s} {w w₀ p : W} (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) :
    (M₀.withGhostTD16 El).step (obsA S₀ s 𝓟) w = some {Res.mk ∅ (e, w)} :=
  proof_withGhostT_step_observe_ofD16 hW1 hf hj hp

/-- `observe`: from a part that has `𝓟(e)`, for a functional `𝓟`, the witness is `e`. -/
theorem agreeNom_observeD16 (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hf : 𝓟.Functional) {e : El s} {h : W} (hh : h ∈ star (𝓟.sat e) Set.univ) (n : Finset 𝔸) :
    (M₀.withGhostTD16 El).AgreeNom n (observeT S₀ s 𝓟) (Tree.ret e) h :=
  (agreeAlong_op_ret (a := obsA S₀ s 𝓟) (b := e) fun g w hj => by
    obtain ⟨p, w₀, hp, hj'⟩ := join_star hh hj
    exact withGhostT_step_observe_ofD16 hW1 hf hj' hp).agreeNom n

/-- `observe-discard`: from a part that has `𝓟(e)` for some `e`, for a functional `𝓟`, an `observe`
whose witness is not used can be dropped. -/
theorem agreeNom_observe_discard (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hf : 𝓟.Functional) {e : El s} {h : W} (hh : h ∈ star (𝓟.sat e) Set.univ) (n : Finset 𝔸) :
    (M₀.withGhostTD16 El).AgreeNom n
      (Tree.bind (observeT S₀ s 𝓟) fun _ =>
        (Tree.ret PUnit.unit : Tree (ghostSig 𝔸 S₀ El W).R PUnit))
      (Tree.ret PUnit.unit) h :=
  proof_agreeNom_observe_discard hW1 hf hh n

end Ghost

end Machine

end SSA
