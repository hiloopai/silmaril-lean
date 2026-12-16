module

public import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ConsTotLaws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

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

theorem proof_rSafeDTot_iff_const {Q₀ : Finset ℕ → Set (X × Part 𝔸 W Fml)}
    {S₀ : Finset ℕ → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hc : R.Cur V p.1) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT fun O _ => Q₀ O) (R.upST fun O _ => S₀ O) D V c p
        m O ↔
      M.SafeDTotRev tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) D c (R.eraseP p) m O :=
  R.rSafeDTot_iff (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl) hc hV hp

theorem proof_rSafeDTot_iff_names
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
      M.SafeDTotRev tot sem lvl (fun O _ => Q₀ O) (fun O _ => S₀ O) D₀ c (R.eraseP p) m O := by
  have hV : supp (𝔸 := 𝔸) V ⊆ D₀ ∪ (supp V ∪ supp p.1) :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have hpm : supp (𝔸 := 𝔸) p.1 ⊆ D₀ ∪ (supp V ∪ supp p.1) :=
    Finset.subset_union_right.trans Finset.subset_union_right
  rw [R.proof_rSafeDTot_iff_const hcur hV hpm]
  exact ⟨fun h => (Machine.SafeDTotRev.forget_names R.sc_equivariant R.sc_w1 hsem hlvl hQ hS hc hp
      h).conseq (fun _ _ _ hy => hy.1) (fun _ _ _ hy => hy.1),
    fun h => h.weaken Finset.subset_union_left (fun _ _ _ _ => subset_rfl)
      (fun _ _ _ _ => subset_rfl)⟩

theorem proof_rSafeDTot_frame {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp O D₂)
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml}
    {m : WithTop ℕ} {O : Finset ℕ} (hj : Join p f pf) (hc : R.Cur V pf.1)
    (hp : supp (𝔸 := 𝔸) pf.1 ⊆ D)
    (hs : RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q) (R.upST Sp) D V c p m O) :
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT (Machine.framePostT Q (R.eraseP f)))
      (R.upST (Machine.frameStop Sp (R.eraseP f))) D V c pf m O := by
  have ok := (CurIn.split (R := R) ⟨hc, hp⟩ hj).1
  exact R.rSafeDTot_of_safeDTot
    (Q := Machine.framePostT Q (R.eraseP f)) (Sp := Machine.frameStop Sp (R.eraseP f))
    (fun O D₁ D₂ hD _ hy => hy.imp fun _ hq => ⟨hq.1, hQ O D₁ D₂ hD hq.2⟩)
    (fun O D₁ D₂ hD _ hy => hy.imp fun _ hq => ⟨hq.1, hSp O D₁ D₂ hD hq.2⟩) hc hs.supp_view
    ((R.safeDTot_of_rSafeDTot ok.1 ok.2 hs).frame (R.eraseP_join hj))

theorem proof_rSafeDTot_bind {Y : Type} [Nominal 𝔸 Y] {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y}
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
    RSafeDTot R.MR tot (R.semUp sem) lvl (R.upQT Q') (R.upST Sp) D V (Tree.bind c d) p m O := by
  refine R.rSafeDTot_of_safeDTot hQ' hSp hc hs.supp_view
    (Machine.SafeDTotRev.bind hd hsd (R.safeDTot_of_rSafeDTot hc hp hs)
      fun O' D' x h' hD hsup hm => ?_)
  have hn := hQn O' D' x h' hm
  have hl : supp (𝔸 := 𝔸) (R.liftP h').1 ⊆ D' := by
    show supp (𝔸 := 𝔸) (R.lift h'.1) ⊆ D'
    rw [R.supp_lift]
    exact hn
  have := R.safeDTot_of_rSafeDTot (R.cur_lift h'.1) hl
    (hk O' D' x (R.vlift h'.1) (R.liftP h') hD hsup
      ⟨(R.eraseP_liftP h').symm ▸ hm, R.cur_lift h'.1⟩ ((R.supp_vlift h'.1).trans hn) hl)
  rwa [R.eraseP_liftP] at this

end Over

end RAV

end SSA
