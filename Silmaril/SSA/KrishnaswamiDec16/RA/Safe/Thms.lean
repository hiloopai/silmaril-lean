module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Safe.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Safe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Safe.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] (MR : Machine 𝔸 (S.withView 𝔸) Mem) {Fml : Type} [Nominal 𝔸 Fml]
  (semR : RSem 𝔸 Mem Fml) {X : Type} [Nominal 𝔸 X]

variable {MR semR}

section Basic

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

theorem RSafeDF.mono {R R' : RSafeRel 𝔸 S Mem Fml X}
    (hR : ∀ Q Sp D V c p, R Q Sp D V c p → R' Q Sp D V c p)
    (hF : RSafeDF MR semR R Q Sp D V c p) : RSafeDF MR semR R' Q Sp D V c p :=
  RSafeDF.proof_mono hR hF

theorem RSafeD.unfold (hs : RSafeD MR semR Q Sp D V c p) :
    RSafeDF MR semR (RSafeD MR semR) Q Sp D V c p :=
  RSafeD.proof_unfold hs

/-- A thread that is RA-safe after one unfolding is RA-safe. -/
theorem RSafeD.fold (h : RSafeDF MR semR (RSafeD MR semR) Q Sp D V c p) :
    RSafeD MR semR Q Sp D V c p :=
  ⟨fun Q Sp D V c p => RSafeDF MR semR (RSafeD MR semR) Q Sp D V c p, h,
    fun _ _ _ _ _ _ h => h.mono fun _ _ _ _ _ _ hs => hs.unfold⟩

/-- Coinduction: a relation with the clauses is within RA-safety. -/
theorem RSafeD.coind {R : RSafeRel 𝔸 S Mem Fml X}
    (hstep : ∀ Q Sp D V c p, R Q Sp D V c p → RSafeDF MR semR R Q Sp D V c p)
    (h : R Q Sp D V c p) : RSafeD MR semR Q Sp D V c p :=
  RSafeD.proof_coind hstep h

theorem RSafeD.supports (hs : RSafeD MR semR Q Sp D V c p) : Supports (↑D : Set 𝔸) c :=
  hs.unfold.sup

/-- The names known have the names of the view. -/
theorem RSafeD.supp_view (hs : RSafeD MR semR Q Sp D V c p) : supp (𝔸 := 𝔸) V ⊆ D :=
  hs.unfold.view

end Basic

/-! ## It holds of something -/

section Leaves

variable {R : RSafeRel 𝔸 S Mem Fml X} {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}

/-- The clauses for `ret x`. -/
theorem rSafeDF_ret {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (x, V, p) ∈ Q D) :
    RSafeDF MR semR R Q Sp D V (Tree.ret x) p :=
  proof_rSafeDF_ret hx hV hm

/-- The clauses for `⊥`. -/
theorem rSafeDF_bot (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    RSafeDF MR semR R Q Sp D V (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  proof_rSafeDF_bot hV

/-- `ret x` is RA-safe exactly if the names known support it and have the names of the view, and
the result, the view and the part are in the postcondition. -/
theorem rSafeD_ret_iff {x : X} :
    RSafeD MR semR Q Sp D V (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p ↔
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧ (x, V, p) ∈ Q D :=
  ⟨fun hs => ⟨hs.supports, hs.supp_view, hs.unfold.ret x rfl⟩,
    fun h => RSafeD.fold (rSafeDF_ret h.1 h.2.1 h.2.2)⟩

/-- `⊥` is RA-safe, at a view whose names are known. -/
theorem rSafeD_bot (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml) {D : Finset 𝔸}
    {V : RA.View 𝔸} (hV : supp (𝔸 := 𝔸) V ⊆ D) (p : Part 𝔸 Mem Fml) :
    RSafeD MR semR Q Sp D V (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  RSafeD.fold (rSafeDF_bot hV)

end Leaves

/-! ## More names known, and weaker postconditions -/

section Weaken

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

/-- More names known and weaker postconditions, for a relation `r` between the names known before
and after: `r` is within inclusion, and is kept when names are added on both sides.  The child of a
`fork` keeps its postconditions. -/
theorem RSafeD.rel (r : Finset 𝔸 → Finset 𝔸 → Prop) (hsub : ∀ D₁ D₂, r D₁ D₂ → D₁ ⊆ D₂)
    (hun : ∀ D₁ D₂ s, r D₁ D₂ → r (D₁ ∪ s) (D₂ ∪ s))
    (hins : ∀ D₁ D₂ a, r D₁ D₂ → r (insert a D₁) (insert a D₂))
    (hs : RSafeD MR semR Q Sp D V c p) (hD : r D D')
    (hQ : ∀ D₁ D₂, r D₁ D₂ → Q D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, r D₁ D₂ → Sp D₁ ⊆ Sp' D₂) :
    RSafeD MR semR Q' Sp' D' V c p :=
  RSafeD.proof_rel r hsub hun hins hs hD hQ hSp

/-- **The rule of consequence**, for any postconditions.  A child of a `fork` keeps its own. -/
theorem RSafeD.conseq (hs : RSafeD MR semR Q Sp D V c p) (hQ : ∀ D, Q D ⊆ Q' D)
    (hSp : ∀ D, Sp D ⊆ Sp' D) : RSafeD MR semR Q' Sp' D V c p :=
  RSafeD.rel (fun D₁ D₂ => D₁ = D₂) (fun _ _ e => e ▸ subset_rfl) (fun _ _ _ e => e ▸ rfl)
    (fun _ _ _ e => e ▸ rfl) hs rfl (fun D₁ _ e => e ▸ hQ D₁) (fun D₁ _ e => e ▸ hSp D₁)

/-- A thread that knows more names is RA-safe, for weaker postconditions. -/
theorem RSafeD.weaken (hs : RSafeD MR semR Q Sp D V c p) (hD : D ⊆ D')
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) :
    RSafeD MR semR Q' Sp' D' V c p :=
  RSafeD.rel (fun D₁ D₂ => D₁ ⊆ D₂) (fun _ _ h => h)
    (fun _ _ _ h => Finset.union_subset_union_left h)
    (fun _ _ a h => Finset.insert_subset_insert a h) hs hD hQ hSp

end Weaken

end RAV

end SSA
