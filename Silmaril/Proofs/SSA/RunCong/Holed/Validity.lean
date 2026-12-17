module

public import Silmaril.SSA.RunCong.Holed.Defs
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
import Silmaril.SSA.Refinement.RunValidityBridge.Thms

/-! Neel Krishnaswami's *ssa-v2*, refinement §4.15, row 6.
Silmaril proofs, 17 December 2026. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.RunCong.Holed.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

open Refinement.RunValidity.Bridge in
/-- Keep the return in the outbox and let the observer learn exactly the extra names. -/
theorem stable (hW : NomSepAlg.W1 𝔸 W) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : ValidRuns M sem Q Sp D c p) : ValidRuns M sem (stablePost Q) Sp D c p := by
  refine ⟨h.sup, ?_⟩
  intro E inst D₁ q t T o hd he ho hf K σ q' hr
  have ok := h.runs E D₁ q t T o hd he ho hf K σ q' hr
  refine ⟨ok.nofault, ?_, ok.stop⟩
  intro i x r hx
  refine ⟨(ok.out i x r hx).1, fun L hK => ?_⟩
  obtain ⟨z, hz⟩ := fits_reach hr hf
  have hk := Known.reach hW hr (he.known (h.sup.mono hd))
  have hm := enlarge (M := M) hz hK ((hk.supp_whole hz).trans hK)
  have run := (lift hr).trans (Sys.Reach.move hm)
  exact ((h.runs (extend E) D₁ q t T o hd (start he) ho hf L σ q' run).out i x r hx).2

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hM hE hI hsem

/-- Strengthen the body on the exit branch only. Keep the invariant on the back edge. -/
theorem dagger {A : Type u} [Nominal 𝔸 A] {a : A} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (X ⊕ A)}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    (hs : FunSupports (↑sd : Set 𝔸) c)
    (hc : ∀ K a r, sd ⊆ K →
      Supports (↑K : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, r) ∈ J K →
      ValidRuns M sem (fun L => sumPost (Q L) (J L)) Sp K (c a) r)
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) :
    ValidRuns M sem Q Sp D (Tree.dagger c a) p := by
  have grow : ∀ K L, K ⊆ L → stablePost Q K ⊆ stablePost Q L :=
    fun _ _ h _ hx N hN => hx N (h.trans hN)
  refine (ValidRuns.dagger hW hM hE hI hsem grow hs ?_ hsd ha hm).conseq
    (fun K _ hx => hx K (Finset.Subset.refl K)) (fun _ => subset_rfl)
  intro K a r hs ha hm
  refine (stable hW (hc K a r hs ha hm)).conseq ?_ (fun _ => subset_rfl)
  rintro L ⟨y | b, q⟩ hy
  · exact hy
  · exact hy L (Finset.Subset.refl L)

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r : Fill 𝔸 S Fml H}
  {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}

theorem validRuns (hr : Fill.HasRuns M sem ty sr r) (h : HoledRuns M sem ty Φ Q Sp D p)
    (hsr : sr ⊆ D) : ValidRuns M sem Q Sp D (Φ r) p := by
  induction h with
  | tree hc => exact hc
  | hole hj hp hγ hp₁ hQ =>
    exact ((hr.2 _ _ _ _ hsr hγ hp₁ hp).frame hW hsem hj).conseq hQ fun _ _ h => h.elim
  | bind _ _ hsΨ hΨ _ _ ihΦ ihΨ =>
    exact ValidRuns.bind hW hM hE hI hsem (hΨ sr r hr.1) (Finset.union_subset hsΨ hsr)
      ((ihΦ hsr).conseq (fun _ => subset_rfl) fun _ _ h => h.elim)
      fun K z q hD hz hm => ihΨ K z q hD hz hm (hsr.trans hD)
  | fork hP hpc hj hsK hact hK _ _ ihc ihp =>
    exact ValidRuns.fork hW hM hE hI hsem
      (supports_node_fun hact (hK sr r hr.1) (Finset.union_subset hsK hsr)) hP ⟨_, _, hpc, hj⟩
      (fun a ha pc pp hp hj => ihc a ha pc pp hp hj (hsr.trans (Finset.subset_insert _ _)))
      (fun a ha pc pp pp' hp hj hh => ihp a ha pc pp pp' hp hj hh
        (hsr.trans (Finset.subset_insert _ _)))
  | loop _ hsC hC _ ha hm ih =>
    exact dagger hW hM hE hI hsem (hC sr r hr.1)
      (fun K a q hs ha hm => ih K a q (Finset.subset_union_left.trans hs) ha hm
        (Finset.subset_union_right.trans hs))
      (Finset.union_subset hsC hsr) ha hm
  | conseq _ hQ hS ih => exact (ih hsr).conseq hQ hS

end SSA.RunCong.Holed.Proofs
