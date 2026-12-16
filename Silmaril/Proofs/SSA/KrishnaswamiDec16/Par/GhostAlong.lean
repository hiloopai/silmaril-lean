module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostOnly.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlong.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_step_observeD16 {s : Srt} {𝓟 : Fam 𝔸 (El s) W} (hf : 𝓟.Functional) (w : W) :
    (M₀.withGhostTD16 El).step (obsA S₀ s 𝓟) w = orFault (observeSet 𝓟 w) :=
  only_step_of (M := M₀.withGhost El) (a := obsA S₀ s 𝓟) hf w

omit [∀ k, Nominal 𝔸 (S₀.Arg k)] in
theorem proof_withGhostT_step_observe_ofD16 (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hf : 𝓟.Functional) {e : El s} {w w₀ p : W} (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) :
    (M₀.withGhostTD16 El).step (obsA S₀ s 𝓟) w = some {Res.mk ∅ (e, w)} := by
  rw [proof_withGhostT_step_observeD16 hf, observeSet_eq hf hj hp hW1, orFault_singleton]
  rfl

theorem proof_agreeNom_observe_discard (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hf : 𝓟.Functional) {e : El s} {h : W} (hh : h ∈ star (𝓟.sat e) Set.univ) (n : Finset 𝔸) :
    (M₀.withGhostTD16 El).AgreeNom n
      (Tree.bind (observeT S₀ s 𝓟) fun _ =>
        (Tree.ret PUnit.unit : Tree (ghostSig 𝔸 S₀ El W).R PUnit))
      (Tree.ret PUnit.unit) h :=
  agreeNom_op_discard hW1 (a := obsA S₀ s 𝓟) (supp_subset fun _ _ => rfl) fun g w hj => by
    obtain ⟨p, w₀, hp, hj'⟩ := join_star hh hj
    refine ⟨_, proof_withGhostT_step_observe_ofD16 hW1 hf hj' hp, Set.singleton_nonempty _,
      fun B b w' hmem _ _ => ?_⟩
    obtain ⟨heq, -⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.1 hmem)
    exact (Prod.ext_iff.1 heq).2

end Ghost

end Machine

end SSA
