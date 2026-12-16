module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTotLaws.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.SafeTotLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeTotLaws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {tot : Prop} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {lvl : Fml → ℕ} {X : Type} [Nominal 𝔸 X]

/-! ## `⊥` -/

/-- The clauses for `⊥`, outside the total mode. -/
theorem rSafeDTF_bot {R : RSafeRelT 𝔸 S Mem Fml X} {Q : RPostQT 𝔸 Mem Fml X}
    {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hV : supp (𝔸 := 𝔸) V ⊆ D) (ht : ¬ tot) :
    RSafeDTF MR tot semR lvl R Q Sp D V (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p m O :=
  proof_rSafeDTF_bot hV ht

/-- `⊥` is RA-safe with levels exactly if the mode is not the total one and the names of the view
are known. -/
theorem rSafeDTot_bot_iff {Q : RPostQT 𝔸 Mem Fml X} {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ} :
    RSafeDTot MR tot semR lvl Q Sp D V (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p m O ↔
      ¬ tot ∧ supp (𝔸 := 𝔸) V ⊆ D :=
  ⟨fun hs => ⟨hs.unfold.bot rfl, hs.supp_view⟩, fun h => RSafeDTot.fold (rSafeDTF_bot h.2 h.1)⟩

/-! ## More names known, and weaker postconditions -/

section Weaken

variable {Q Q' : RPostQT 𝔸 Mem Fml X} {Sp Sp' : RPostST 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ}
  {O : Finset ℕ}

/-- More names known and weaker postconditions, for a relation `r` between the names known before
and after: `r` is within inclusion, and is kept when names are added on both sides.  The child of a
`fork` keeps its postconditions. -/
theorem RSafeDTot.rel (r : Finset 𝔸 → Finset 𝔸 → Prop) (hsub : ∀ D₁ D₂, r D₁ D₂ → D₁ ⊆ D₂)
    (hun : ∀ D₁ D₂ s, r D₁ D₂ → r (D₁ ∪ s) (D₂ ∪ s))
    (hins : ∀ D₁ D₂ a, r D₁ D₂ → r (insert a D₁) (insert a D₂))
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) (hD : r D D')
    (hQ : ∀ O D₁ D₂, r D₁ D₂ → Q O D₁ ⊆ Q' O D₂)
    (hSp : ∀ O D₁ D₂, r D₁ D₂ → Sp O D₁ ⊆ Sp' O D₂) :
    RSafeDTot MR tot semR lvl Q' Sp' D' V c p m O :=
  RSafeDTot.proof_rel r hsub hun hins hs hD hQ hSp

/-- **The rule of consequence**, for any postconditions.  A child of a `fork` keeps its own. -/
theorem RSafeDTot.conseq (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O)
    (hQ : ∀ O D, Q O D ⊆ Q' O D) (hSp : ∀ O D, Sp O D ⊆ Sp' O D) :
    RSafeDTot MR tot semR lvl Q' Sp' D V c p m O :=
  RSafeDTot.proof_conseq hs hQ hSp

/-- A thread that knows more names is RA-safe with levels, for weaker postconditions. -/
theorem RSafeDTot.weaken (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) (hD : D ⊆ D')
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q' O D₂)
    (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp' O D₂) :
    RSafeDTot MR tot semR lvl Q' Sp' D' V c p m O :=
  RSafeDTot.rel (fun D₁ D₂ => D₁ ⊆ D₂) (fun _ _ h => h)
    (fun _ _ _ h => Finset.union_subset_union_left h)
    (fun _ _ a h => Finset.insert_subset_insert a h) hs hD hQ hSp

end Weaken

/-! ## A node with the same action and other subtrees -/

/-- One unfolding of a node, from one unfolding of a node with the same action.  The subtrees of
the first node are in `R₀`; those of the other node are asked to be in `R`: for the postconditions
of the node, at the level of the thread and at any lockset, and, for the child of a `fork`, for the
postconditions of a child at its level. -/
theorem RSafeDTF.node_map {Y : Type} [Nominal 𝔸 Y] {R₀ : RSafeRelT 𝔸 S Mem Fml X}
    {R : RSafeRelT 𝔸 S Mem Fml Y} {Q : RPostQT 𝔸 Mem Fml X} {Q' : RPostQT 𝔸 Mem Fml Y}
    {Sp Sp' : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : RSafeDTF MR tot semR lvl R₀ Q Sp D V (Tree.node a κ) p m O)
    (hstop : (V, p) ∈ Sp O D → (V, p) ∈ Sp' O D)
    (hmain : ∀ D' V' r p' O', D ⊆ D' → R₀ Q Sp D' V' (κ r) p' m O' →
      R Q' Sp' D' V' (κ' r) p' m O')
    (hchild : ∀ D' V' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ _ => ∅) (stopPostT tot semR Qf) D' V' (κ r) p' (lvl Qf) ∅ →
      R (fun _ _ => ∅) (stopPostT tot semR Qf) D' V' (κ' r) p' (lvl Qf) ∅) :
    RSafeDTF MR tot semR lvl R Q' Sp' D V (Tree.node a κ') p m O :=
  RSafeDTF.proof_node_map hsup hF hstop hmain hchild

/-! ## Sequencing -/

/-- **Sequencing, with levels.**  The second tree is RA-safe from each result, view and part of
the postcondition of the first, at the lockset of the end of the first, whatever names the first
has shown; the names of the view are known.  The postcondition at `stop` is the same.  A child of a
`fork` of the first tree does not return, so nothing is asked of the second tree for it. -/
theorem RSafeDTot.bind {Y : Type} [Nominal 𝔸 Y] {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ} {Q : RPostQT 𝔸 Mem Fml X} {Q' : RPostQT 𝔸 Mem Fml Y}
    {Sp : RPostST 𝔸 Mem Fml} {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : RSafeDTot MR tot semR lvl Q Sp D V c p m O)
    (hk : ∀ O' D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      supp (𝔸 := 𝔸) V' ⊆ D' → (x, V', p') ∈ Q O' D' →
      RSafeDTot MR tot semR lvl Q' Sp D' V' (d x) p' m O') :
    RSafeDTot MR tot semR lvl Q' Sp D V (Tree.bind c d) p m O :=
  RSafeDTot.proof_bind hd hsd hc hk

/-- **The frame rule, with levels.**  A part that the thread does not use is left as it is: at the
end the part is a part of the postcondition beside the frame itself.  At `fork` the frame goes to
the parent; the child keeps its part and its postconditions.  The parts that are asked to have no
held cell are not beside the frame.  Nothing is asked of the frame, of the meaning of the formulas
or of the postconditions. -/
theorem RSafeDTot.frame {Q : RPostQT 𝔸 Mem Fml X} {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸}
    {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) (hj : Join p f pf) :
    RSafeDTot MR tot semR lvl (framePostRT Q f) (frameStopRT Sp f) D V c pf m O :=
  RSafeDTot.proof_frame hs hj

/-- If no step lowers the view, the view at the end is above every view below the view at the
start.  A child of a `fork` keeps its postconditions. -/
theorem RSafeDTot.above_of_le (hmono : ViewGrows MR) {Q : RPostQT 𝔸 Mem Fml X}
    {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V V₀ : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) (hV : V₀ ≤ V) :
    RSafeDTot MR tot semR lvl (abovePostRT Q V₀) (aboveStopRT Sp V₀) D V c p m O :=
  RSafeDTot.proof_above_of_le hmono hs hV

/-- If no step lowers the view, the view at the end is above the view at the start. -/
theorem RSafeDTot.above (hmono : ViewGrows MR) {Q : RPostQT 𝔸 Mem Fml X}
    {Sp : RPostST 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) :
    RSafeDTot MR tot semR lvl (abovePostRT Q V) (aboveStopRT Sp V) D V c p m O :=
  RSafeDTot.proof_above hmono hs

/-- **The frame rule with levels, for a frame in an assertion.**  `F` is a family of sets of parts
that is monotone in the view, and the frame is in it at the view of the start.  If no step lowers
the view, at the end the part is a part of the postcondition beside the frame, and the frame is in
the family at the view of the end. -/
theorem RSafeDTot.frame_sem (hmono : ViewGrows MR) {F : RA.View 𝔸 → Set (Part 𝔸 Mem Fml)}
    (hF : ∀ V V', V ≤ V' → F V ⊆ F V') {Q : RPostQT 𝔸 Mem Fml X} {Sp : RPostST 𝔸 Mem Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot MR tot semR lvl Q Sp D V c p m O) (hj : Join p f pf) (hf : f ∈ F V) :
    RSafeDTot MR tot semR lvl
      (fun O D => {y | ∃ p' f', Join p' f' y.2.2 ∧ (y.1, y.2.1, p') ∈ Q O D ∧ f' ∈ F y.2.1})
      (fun O D => {y | ∃ p' f', Join p' f' y.2 ∧ (y.1, p') ∈ Sp O D ∧ f' ∈ F y.1}) D V c pf m O :=
  RSafeDTot.proof_frame_sem hmono hF hs hj hf

end RAV

end SSA
