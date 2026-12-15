module

public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PsiDet

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiDet.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z Z' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Z']

section Bridge

/-- The ends of a segment are carried by permutations. -/
theorem SegEnd.smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D D' : Finset 𝔸} {c : Tree S.R Z}
    {z : Z} {h h' : W} (hx : M.SegEnd D c h D' z h') :
    M.SegEnd (D.map π.toEmbedding) (π • c) (π • h) (D'.map π.toEmbedding) (π • z) (π • h') :=
  SegEnd.proof_smul hE π hx

/-- An exit of a run in one frame is an end of the segment, up to its names: a permutation that
fixes `F`, a finite set with the names known that the names of the run avoid, takes an end to it.
The tree does not fault from its part alone, and the actions of the machine keep the frame.
Uses (W1). -/
theorem Exits.segEnd_perm (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D F : Finset 𝔸} {c : Tree S.R Z} {h g w w' : W} {B : Finset 𝔸} {x : Z}
    (hs : Supports (↑D : Set 𝔸) c) (hnf : ¬ M.Faults c h) (hj : Join h g w)
    (hx : M.Exits c w B x w') (hDF : D ⊆ F) (hB : Disjoint B F) :
    ∃ (π : FinPerm 𝔸) (D' : Finset 𝔸) (z : Z) (h' : W), (∀ a ∈ F, π a = a) ∧
      M.SegEnd D c h D' z h' ∧ π • z = x ∧ Join (π • h') (π • g) w' :=
  Exits.proof_segEnd_perm hE hW hP hs hnf hj hx hDF hB

/-- A predicate on the ends of a segment that holds at each end from `h`, and is carried by the
permutations that fix `F`, holds at each exit of a run in the frame `g` whose names avoid `F`, at a
part beside `g`.  Here `F` has the names known and those of `g`.  The tree does not fault from `h`
alone, and the actions of the machine keep the frame.  Uses (W1). -/
theorem Exits.of_segEnd (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D F : Finset 𝔸} {c : Tree S.R Z} {h g w w' : W} {B : Finset 𝔸} {x : Z}
    {Φ : Finset 𝔸 → Z → W → Prop}
    (hΦ : ∀ (π : FinPerm 𝔸) (D' : Finset 𝔸) (z : Z) (h' : W), (∀ a ∈ F, π a = a) → Φ D' z h' →
      Φ (D'.map π.toEmbedding) (π • z) (π • h'))
    (hs : Supports (↑D : Set 𝔸) c) (hnf : ¬ M.Faults c h) (hj : Join h g w)
    (hend : ∀ D' z h', M.SegEnd D c h D' z h' → Φ D' z h')
    (hx : M.Exits c w B x w') (hDF : D ∪ supp g ⊆ F) (hB : Disjoint B F) :
    ∃ D₁ h₁, D ⊆ D₁ ∧ Join h₁ g w' ∧ Φ D₁ x h₁ :=
  Exits.proof_of_segEnd hE hW hP hΦ hs hnf hj hend hx hDF hB

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The invariant is in its closure. -/
theorem mem_loopInv {I : Finset 𝔸 → X → W → Prop} {D₀ D : Finset 𝔸} {x : X} {h : W}
    (hD : D₀ ⊆ D) (hI : I D x h) : (x, h) ∈ loopInv I D₀ :=
  proof_mem_loopInv hD hI

omit [Infinite 𝔸] in
/-- The closure has the support `D₀`. -/
theorem loopInv_supports (I : Finset 𝔸 → X → W → Prop) (D₀ : Finset 𝔸) :
    Supports (↑D₀ : Set 𝔸) (loopInv I D₀) :=
  proof_loopInv_supports I D₀

omit [Infinite 𝔸] in
/-- `⊤ + loopInv I D₀` has the support `D₀`. -/
theorem loopInv_supports_sumPost (I : Finset 𝔸 → X → W → Prop) (D₀ : Finset 𝔸) :
    Supports (↑D₀ : Set 𝔸) (sumPost (Set.univ : Set (Y × W)) (loopInv I D₀)) :=
  proof_loopInv_supports_sumPost I D₀

/-- The hypothesis of the law for loops, from the closure of the invariant: at each state of the
loop and part in the closure, for some names known, the round has the predicate, and its ends that
return to the loop are in the closure.  The predicate is carried by permutations. -/
theorem loopInv_round (hE : M.Equivariant) {Ψ : M.SegPred} {f : X → Tree S.R (Y ⊕ X)}
    {I : Finset 𝔸 → X → W → Prop} {D₀ : Finset 𝔸}
    (hsmul : ∀ (π : FinPerm 𝔸) (D : Finset 𝔸) (c : Tree S.R (Y ⊕ X)) (h : W),
      Ψ (Y ⊕ X) D c h → Ψ (Y ⊕ X) (D.map π.toEmbedding) (π • c) (π • h))
    (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧ Ψ (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')
    {x : X} {h : W} (hm : (x, h) ∈ loopInv I D₀) :
    ∃ D, D₀ ⊆ D ∧ Supports (↑D : Set 𝔸) (f x) ∧ Ψ (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → (x', h') ∈ loopInv I D₀ :=
  proof_loopInv_round hE hsmul hf H hm

/-- Each round of the loop is a triple from the closure of the invariant to `⊤ + ` the closure: the
hypothesis of `Triple.dagger`, `Det.dagger`, `Ro.dagger` and `Nb.dagger`.  The predicate is carried
by permutations, holds only of a tree that does not fault, and has the frame.  The actions of the
machine keep the frame.  Uses (W1). -/
theorem loopInv_triple (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {Ψ : M.SegPred} {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop} {D₀ : Finset 𝔸}
    (hsafe : ∀ (D : Finset 𝔸) (c : Tree S.R (Y ⊕ X)) (h : W), Ψ (Y ⊕ X) D c h → ¬ M.Faults c h)
    (hframe : ∀ (D : Finset 𝔸) (c : Tree S.R (Y ⊕ X)) (h g w : W),
      Ψ (Y ⊕ X) D c h → Join h g w → Ψ (Y ⊕ X) D c w)
    (hsmul : ∀ (π : FinPerm 𝔸) (D : Finset 𝔸) (c : Tree S.R (Y ⊕ X)) (h : W),
      Ψ (Y ⊕ X) D c h → Ψ (Y ⊕ X) (D.map π.toEmbedding) (π • c) (π • h))
    (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧ Ψ (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')
    (x : X) :
    M.Triple (f x) {h | (x, h) ∈ loopInv I D₀}
      (sumPost (Set.univ : Set (Y × W)) (loopInv I D₀)) :=
  proof_loopInv_triple hE hW hP hsafe hframe hsmul hf H x

end Bridge

/-! ## `Ψ_det` -/

/-- The outcomes of a run are carried by permutations. -/
theorem ExitsTo.smul (hE : M.Equivariant) (π : FinPerm 𝔸) {c : Tree S.R Z} {w : W}
    {o : Res 𝔸 (Z × W)} (h : M.ExitsTo c w o) : M.ExitsTo (π • c) (π • w) (π • o) :=
  ExitsTo.proof_smul hE π h

/-- "`out(c, w)` has one element" is carried by permutations. -/
theorem OneOut.smul (hE : M.Equivariant) (π : FinPerm 𝔸) {c : Tree S.R Z} {w : W}
    (h : M.OneOut c w) : M.OneOut (π • c) (π • w) :=
  OneOut.proof_smul hE π h

theorem psiDet_iff {D : Finset 𝔸} {c : Tree S.R Z} {h : W} :
    psiDet M Z D c h ↔ ∀ g w, Join h g w → M.OneOut c w :=
  proof_psiDet_iff

/-- `Ψ_det` is equivariant. -/
theorem psiDet_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D : Finset 𝔸} {c : Tree S.R Z}
    {h : W} (hc : psiDet M Z D c h) : psiDet M Z (D.map π.toEmbedding) (π • c) (π • h) :=
  proof_psiDet_smul hE π hc

/-- `Ψ_det` holds only of a tree that does not fault from the part alone. -/
theorem psiDet_safe {D : Finset 𝔸} {c : Tree S.R Z} {h : W} (hc : psiDet M Z D c h) :
    ¬ M.Faults c h :=
  proof_psiDet_safe hc

/-- `Ψ_det` holds of `ret`. -/
theorem psiDet_ret (D : Finset 𝔸) (z : Z) (h : W) :
    psiDet M Z D (Tree.ret z : Tree S.R Z) h :=
  proof_psiDet_ret D z h

/-- `Ψ_det` has the frame. -/
theorem psiDet_frame {D : Finset 𝔸} {c : Tree S.R Z} {h g w : W} (hc : psiDet M Z D c h)
    (hj : Join h g w) : psiDet M Z D c w :=
  proof_psiDet_frame hc hj

/-- `;` keeps `Ψ_det`: the second tree has it at each end of the first.  The actions of the machine
keep the frame.  Uses (W1). -/
theorem psiDet_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {D : Finset 𝔸} {c : Tree S.R Z} {k : Z → Tree S.R Z'} {h : W}
    (hs : Supports (↑D : Set 𝔸) c) (hk : FunSupports (↑D : Set 𝔸) k) (hc : psiDet M Z D c h)
    (hend : ∀ D' z h', M.SegEnd D c h D' z h' → psiDet M Z' D' (k z) h') :
    psiDet M Z' D (Tree.bind c k) h :=
  proof_psiDet_bind hE hI hW hP hs hk hc hend

/-- Loops keep `Ψ_det`: each round has it from the invariant, and its ends that return to the loop
are in the invariant.  The actions of the machine keep the frame.  Uses (W1). -/
theorem psiDet_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop}
    {D₀ : Finset 𝔸} (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧
      psiDet M (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')
    (D : Finset 𝔸) (x : X) (h : W) (hD : D₀ ⊆ D) (hx : I D x h) :
    psiDet M Y D (Tree.dagger f x) h :=
  proof_psiDet_dagger hE hI hW hP hf H D x h hD hx

/-- `Ψ_det` has the laws of a predicate on segments.  The actions of the machine keep the frame.
Uses (W1). -/
theorem segLaws_det (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) : M.SegLaws (psiDet M) :=
  proof_segLaws_det hE hI hW hP

/-! ## Along frames -/

/-- An exit of a run beside an environment is an exit of a run from the part alone, with the same
names, for a tree that does not fault from the part alone, in a machine whose actions keep the
frame.  Uses (W1). -/
theorem AExits.exits_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E : Env 𝔸 W}
    {D : Finset 𝔸} {c : Tree S.R Z} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x : Z}
    (hnf : ¬ M.Faults c h) (e : M.AExits E D c h q B N x h' q'') : M.Exits c h B x h' :=
  AExits.proof_exits_alone hW hP hnf e

/-- With `Ψ_det`, an exit of a run beside an environment is the one outcome of the tree from its
part alone: no run from the part alone diverges, and each one that exits has this outcome.  The
actions of the machine keep the frame.  Uses (W1). -/
theorem psiDet_along (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E : Env 𝔸 W}
    {D₁ D : Finset 𝔸} {c : Tree S.R Z} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x : Z}
    (hc : psiDet M Z D₁ c h) (e : M.AExits E D c h q B N x h' q'') :
    M.ExitsTo c h (Res.mk B (x, h')) ∧ ¬ M.Diverges c h ∧
      ∀ o, M.ExitsTo c h o → o = Res.mk B (x, h') := by
  have hex := e.exits_alone hW hP (psiDet_safe hc)
  obtain ⟨hnd, hu⟩ := (psiDet_iff.1 hc _ _ (join_emp h)).of_exit hex
  exact ⟨⟨B, x, h', hex, rfl⟩, hnd, hu⟩

/-- With `Ψ_det`, the runs beside any two environments that exit have the same outcome.  The actions
of the machine keep the frame.  Uses (W1). -/
theorem psiDet_along_unique (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E E' : Env 𝔸 W}
    {D₁ D D' : Finset 𝔸} {c : Tree S.R Z} {h : W} {q q'' : E.Q} {r r'' : E'.Q}
    {N N' : Finset 𝔸} {o o' : Res 𝔸 (Z × W)} (hc : psiDet M Z D₁ c h)
    (e : M.AExitsTo E D c h q N q'' o) (e' : M.AExitsTo E' D' c h r N' r'' o') : o = o' := by
  obtain ⟨B, x, h₁, e, rfl⟩ := e
  obtain ⟨B', x', h₁', e', rfl⟩ := e'
  exact ((psiDet_along hW hP hc e').2.2 _ (psiDet_along hW hP hc e).1)

end Machine

end SSA
