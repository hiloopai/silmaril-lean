module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Triple.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.Atomic.Triple

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Triple.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-- The names of the argument support the tree of one action. -/
theorem supports_opA {k : (asig 𝔸).Kind} {v : (asig 𝔸).Arg k} {D : Finset 𝔸}
    (hv : supp (𝔸 := 𝔸) v ⊆ D) : Supports (↑D : Set 𝔸) (opA Fml k v) :=
  proof_supports_opA hv

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml) {X : Type} [Nominal 𝔸 X]

variable {semR app} {s s' : Finset 𝔸} {A A' : VAssn 𝔸 Fam Fml}
  {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} {B B' : X → VAssn 𝔸 Fam Fml}

/-- A tree with a triple is RA-safe for any postcondition at `stop`. -/
theorem ATriple.safe (h : ATriple semR app s A c B) {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} (hs : s ⊆ D)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : p ∈ A V) : ASafe599 semR app (retPost B) Sp D V c p :=
  (h D V p hs hV hp).conseq (fun _ => subset_rfl) fun _ _ hy => False.elim hy

/-- The names of a value that the names known support. -/
theorem supp_of_supports_ret {x : X} {D : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X)) :
    supp (𝔸 := 𝔸) x ⊆ D :=
  proof_supp_of_supports_ret h

/-- The names of a value support the tree that returns it. -/
theorem supports_ret_of {x : X} {D : Finset 𝔸} (h : supp (𝔸 := 𝔸) x ⊆ D) :
    Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) :=
  proof_supports_ret_of h

/-- `ret`. -/
theorem ATriple.ret {x : X} (hx : supp (𝔸 := 𝔸) x ⊆ s) :
    ATriple semR app s (B x) (Tree.ret x) B := fun _ _ _ hs hV hp =>
  rSafeX_ret_iff.2 ⟨supports_ret_of (hx.trans hs), hV, hp⟩

/-- `ret`, of a value that the names known support. -/
theorem ATriple.ret_of_supports {x : X}
    (hx : Supports (↑s : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X)) :
    ATriple semR app s (B x) (Tree.ret x) B := fun _ _ _ hs hV hp =>
  rSafeX_ret_iff.2 ⟨supports_mono hs hx, hV, hp⟩

/-- The rule of consequence, with more names known. -/
theorem ATriple.conseq (h : ATriple semR app s A c B) (hs : s ⊆ s') (hA : ∀ V, A' V ⊆ A V)
    (hB : ∀ x V, B x V ⊆ B' x V) : ATriple semR app s' A' c B' := fun D V p hsD hV hp =>
  (h D V p (hs.trans hsD) hV (hA V hp)).conseq (fun _ y hy => hB y.1 y.2.1 hy)
    fun _ => subset_rfl

/-- A triple from each part of the precondition. -/
theorem ATriple.of_forall
    (h : ∀ V, ∀ p ∈ A V, ∃ A' : VAssn 𝔸 Fam Fml, p ∈ A' V ∧ ATriple semR app s A' c B) :
    ATriple semR app s A c B := fun D V p hs hV hp => by
  obtain ⟨A', hp', h'⟩ := h V p hp
  exact h' D V p hs hV hp'

/-- **Sequencing.**  The second tree is asked with the names of the result known. -/
theorem ATriple.bind {Y : Type} [Nominal 𝔸 Y] {d : X → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R Y}
    {M : X → VAssn 𝔸 Fam Fml} {B : Y → VAssn 𝔸 Fam Fml} (hd : FunSupports (↑s : Set 𝔸) d)
    (hc : ATriple semR app s A c M)
    (hk : ∀ x, ATriple semR app (s ∪ supp x) (M x) (d x) B) :
    ATriple semR app s A (Tree.bind c d) B := fun D V p hs hV hp =>
  RSafeX.bind hd hs (hc D V p hs hV hp) fun D' x V' p' hDD hx hV' hm =>
    hk x D' V' p' (Finset.union_subset (hs.trans hDD) (supp_of_supports_ret hx)) hV' hm

/-- **The frame rule.**  The frame is an assertion that grows with the view. -/
theorem ATriple.frame {F : VAssn 𝔸 Fam Fml} (hF : F.Mono) (h : ATriple semR app s A c B) :
    ATriple semR app s (vstar A F) c fun x => vstar (B x) F :=
  ATriple.proof_frame hF h

/-- **The loop law.**  `J` is the invariant: the body is safe from it, for the postcondition of the
loop or the invariant again.  A loop that does not end is safe. -/
theorem ATriple.dagger {Y : Type} [Nominal 𝔸 Y]
    {c : X → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Y ⊕ X)} (hc : FunSupports (↑s : Set 𝔸) c)
    {J : X → VAssn 𝔸 Fam Fml} {B : Y → VAssn 𝔸 Fam Fml}
    (h : ∀ x, ATriple semR app (s ∪ supp x) (J x) (c x) (Sum.elim B J)) (x : X) :
    ATriple semR app (s ∪ supp x) (J x) (Tree.dagger c x) B :=
  ATriple.proof_dagger hc h x

end Atomic

end RAV

end SSA
