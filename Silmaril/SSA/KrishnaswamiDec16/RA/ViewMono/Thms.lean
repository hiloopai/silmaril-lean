module

public import Silmaril.SSA.KrishnaswamiDec16.RA.ViewMono.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.ViewMono

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewMono.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Base

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X] {R : RSafeRel 𝔸 S Mem Fml X}
  {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {p : Part 𝔸 Mem Fml}

/-- One unfolding of an action of the model, at a view. -/
theorem rSafeDF_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D)
    (h : ∀ g m, Join p.1 g m →
      MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ none ∧
        ∀ B b V' m', MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' →
          Disjoint B D → ∃ p', Join p' g m' ∧
            R Q Sp (D ∪ supp m ∪ supp (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem)) V' (κ b)
              (p', p.2)) :
    RSafeDF MR semR R Q Sp D V (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeDF_base hs hV h

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- The names of the new view are names of the outcome. -/
theorem supp_view_subset_out {k : S.Kind} (b : S.Ret k) (V' : RA.View 𝔸)
    (m' : Mem) :
    supp (𝔸 := 𝔸) V' ⊆ supp (𝔸 := 𝔸) (((b, V'), m') : (S.Ret k × RA.View 𝔸) × Mem) :=
  proof_supp_view_subset_out b V' m'

end Base

variable {Fml : Type} [Nominal 𝔸 Fml]

theorem supports_writeT (l : 𝔸) (v : Val 𝔸) :
    Supports (↑(supp (𝔸 := 𝔸) (writeA Fml l v)) : Set 𝔸) (writeT Fml l v) :=
  proof_supports_writeT l v

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- It is closed under larger views of the thread: it does not read them. -/
theorem lastVwPost_view (l a : 𝔸) (D : Finset 𝔸) (x : PUnit) (V₁ V₂ : RA.View 𝔸)
    (q : Part 𝔸 (Mem 𝔸) Fml) (h : (x, V₁, q) ∈ lastVwPost (Fml := Fml) l a D) :
    (x, V₂, q) ∈ lastVwPost (Fml := Fml) l a D :=
  proof_lastVwPost_view l a D x V₁ V₂ q h

/-- `write l v` is RA-safe for "the view of the last entry of `l` is `0` at `a`" from a view that
has seen the entry of `l` and is `0` at `a`: the message of the write has the view of the thread,
with the new timestamp at `l`. -/
theorem rSafeD_writeT (semR : RSem 𝔸 (Mem 𝔸) Fml) {l a : 𝔸} (hla : a ≠ l) (v v₀ : Val 𝔸)
    (V₀ : RA.View 𝔸) {V : RA.View 𝔸} (hVl : 1 ≤ V.ts l) (hVa : V.ts a = 0) {D : Finset 𝔸}
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hc : Supports (↑D : Set 𝔸) (writeT Fml l v)) :
    RSafeD (mach 𝔸) semR (lastVwPost l a) (fun _ => ∅) D V (writeT Fml l v)
      (onePart l v₀ V₀) :=
  proof_rSafeD_writeT semR hla v v₀ V₀ hVl hVa hV hc

/-- `write l v` is not RA-safe for it from a view that is not `0` at `a`. -/
theorem not_rSafeD_writeT (semR : RSem 𝔸 (Mem 𝔸) Fml) {l a : 𝔸} (hla : a ≠ l) (v v₀ : Val 𝔸)
    (V₀ : RA.View 𝔸) {V : RA.View 𝔸} (hVl : 1 ≤ V.ts l) (hVa : V.ts a ≠ 0) {D : Finset 𝔸} :
    ¬ RSafeD (mach 𝔸) semR (lastVwPost l a) (fun _ => ∅) D V (writeT Fml l v)
      (onePart l v₀ V₀) :=
  proof_not_rSafeD_writeT semR hla v v₀ V₀ hVl hVa

/-- **RA-safety at the RA machine is not monotone in the view**, for a postcondition that is
closed under larger views of the thread, at views that are current for the part: `write l v`, from
the part with one entry at `l`, is safe at `[l ↦ 1]` for "the view of the last entry of `l` is `0`
at `a`", and is not safe at `[l ↦ 1, a ↦ 1]`. -/
theorem not_rSafeD_view_mono_write (semR : RSem 𝔸 (Mem 𝔸) Fml) {l a : 𝔸} (hla : a ≠ l)
    (v v₀ : Val 𝔸) :
    ∃ (Q : RPostQ 𝔸 (Mem 𝔸) Fml PUnit) (V V' : RA.View 𝔸) (p : Part 𝔸 (Mem 𝔸) Fml)
      (D : Finset 𝔸),
      (∀ D x V₁ V₂ q, V₁ ≤ V₂ → (x, V₁, q) ∈ Q D → (x, V₂, q) ∈ Q D) ∧
      V ≤ V' ∧ Cur V p.1 ∧ supp (𝔸 := 𝔸) V' ⊆ D ∧
      RSafeD (mach 𝔸) semR Q (fun _ => ∅) D V (writeT Fml l v) p ∧
      ¬ RSafeD (mach 𝔸) semR Q (fun _ => ∅) D V' (writeT Fml l v) p :=
  proof_not_rSafeD_view_mono_write semR hla v v₀

end RAV

end SSA
