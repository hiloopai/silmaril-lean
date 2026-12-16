module

public import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.ConsTotLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ConsTotLaws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The laws of RA-safety with levels, for lifted postconditions (notes/concurrent/ra/proofs.md (RA-D))

The total-mode companions of the laws of `RA/Cons.lean`, from (RA-C) with levels
(`Over.rSafeDTot_iff`) and the laws of `Machine.SafeDTot`.

* `Over.rSafeDTot_iff_const`: (RA-C) with levels for postconditions that do not read the names
  known.  `Over.rSafeDTot_iff_names`: the form with SC-safety knowing fewer names.
* `Over.rSafeDTot_view`: RA-safety with levels for lifted postconditions is the same at all current
  views whose names are known.
* `Over.mem_upQT_frame`, `Over.rSafeDTot_frame`: the frame rule.
* `Over.rSafeDTot_bind`: sequencing.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X] {tot : Prop}
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

/-- (RA-C) with levels for postconditions that do not read the names known, as those of a typing
judgement are (`Ref.SafeAtT`). -/
theorem rSafeDTot_iff_const {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)}
    {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hc : R.Cur V p.1) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT fun O _ => Q₀ O) (R.upST fun O _ => S₀ O) D V c p
        m O ↔
      M.SafeDTotRev tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) D c (R.eraseP p) m O :=
  proof_rSafeDTot_iff_const R hc hV hp

/-- **(RA-C) with levels, with SC-safety knowing fewer names.**  The SC thread knows `D₀`, which
has the names of the erased part and supports the tree and the postconditions; the RA thread knows
also the names of the view and of the memory.  From RA to SC the names are forgotten by
`SafeDTot.forget_names`, which asks that the meaning of the formulas is equivariant and that the
level does not read names. -/
theorem rSafeDTot_iff_names
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (q : Part 𝔸 W Fml), q ∈ sem φ → π • q ∈ sem (π • φ))
    (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl (π • φ) = lvl φ)
    {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)} {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ}
    (hQ : ∀ O, Supports (↑D₀ : Set 𝔸) (Q₀ O)) (hS : ∀ O, Supports (↑D₀ : Set 𝔸) (S₀ O))
    (hc : Supports (↑D₀ : Set 𝔸) c) (hp : supp (𝔸 := 𝔸) (R.eraseP p) ⊆ D₀)
    (hcur : R.Cur V p.1) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT fun O _ => Q₀ O) (R.upST fun O _ => S₀ O)
        (D₀ ∪ (supp V ∪ supp p.1)) V c p m O ↔
      M.SafeDTotRev tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) D₀ c (R.eraseP p) m O :=
  proof_rSafeDTot_iff_names R hsem hlvl hQ hS hc hp hcur

/-! ## The view -/

/-- For lifted postconditions RA-safety with levels does not depend on the view, among the views
that are current for the part and whose names are known. -/
theorem rSafeDTot_view {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    {D : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hc : R.Cur V p.1) (hc' : R.Cur V' p.1)
    (hV' : supp (𝔸 := 𝔸) V' ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D)
    (hs : RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V' c p m O :=
  R.rSafeDTot_of_safeDTot hQ hSp hc' hV' (R.safeDTot_of_rSafeDTot hc hp hs)

/-! ## The frame rule and sequencing -/

omit [Nominal 𝔸 X] in
/-- The lift of a postcondition beside the erasure of a frame (`mem_upQ_frame`). -/
theorem mem_upQT_frame {Q : PostT 𝔸 W Fml X} {f : Part 𝔸 Mem Fml} {O : Finset ℕ} {D : Finset 𝔸}
    {x : X} {V : RA.View 𝔸} {pf : Part 𝔸 Mem Fml} :
    (x, V, pf) ∈ R.upQT (Machine.framePostT Q (R.eraseP f)) O D ↔
      ∃ p' f', Join p' f' pf ∧ R.eraseP f' = R.eraseP f ∧ (x, V, p') ∈ R.upQT Q O D ∧
        R.Cur V f'.1 :=
  R.mem_upQ_frame (Q := Q O)

/-- **The frame rule with levels**, for lifted postconditions, from the SC rule.  The view is
current for the frame and the names of its memory are known; at the end the erasure of the frame is
beside the part, and the view at the end is current for the whole (`mem_upQT_frame`). -/
theorem rSafeDTot_frame {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hj : Join p f pf) (hc : R.Cur V pf.1)
    (hp : supp (𝔸 := 𝔸) pf.1 ⊆ D)
    (hs : RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT (Machine.framePostT Q (R.eraseP f)))
      (R.upST (Machine.frameStop Sp (R.eraseP f))) D V c pf m O :=
  proof_rSafeDTot_frame R hQ hSp hj hc hp hs

/-- **Sequencing with levels**, for lifted postconditions, from the SC rule.  The second tree is
RA-safe from each view and part of the lifted postcondition of the first, at the lockset of the end
of the first, with the names of the view and of the memory known.  The postcondition of the first
tree bounds the names of the state by the names known, as in `rSafeD_bind`. -/
theorem rSafeDTot_bind {Y : Type} [Nominal 𝔸 Y] {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y}
    {Sp : PostP 𝔸 W Fml}
    (hQn : ∀ O D x (h : Part 𝔸 W Fml), (x, h) ∈ Q O D → supp (𝔸 := 𝔸) h.1 ⊆ D)
    (hQ' : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q' O D₁ ⊆ Q' O D₂)
    (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : R.Cur V p.1)
    (hp : supp (𝔸 := 𝔸) p.1 ⊆ D)
    (hs : RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O)
    (hk : ∀ O' D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, V', p') ∈ R.upQT Q O' D' → supp (𝔸 := 𝔸) V' ⊆ D' → supp (𝔸 := 𝔸) p'.1 ⊆ D' →
      RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q') (R.upST Sp) D' V' (d x) p' m O') :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q') (R.upST Sp) D V (Tree.bind c d) p m O :=
  proof_rSafeDTot_bind R hQn hQ' hSp hd hsd hc hp hs hk

end Over

end RAV

end SSA
