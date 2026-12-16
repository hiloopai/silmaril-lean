module

public import Silmaril.SSA.MixedDerivations.Control.Defs
public import Silmaril.SSA.MixedDerivations.Parts.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeLoop.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg Pointwise

variable {𝔸 F L X Y : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {N : Machine 𝔸 (S.withView 𝔸) (Atomic.CMem 𝔸 F)} {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L}
  {E : XFam 𝔸 S (Atomic.CMem 𝔸 F) L} {V : RA.View 𝔸} {p : Atomic.APart 𝔸 F L}
  {A : Post 𝔸 F L X} {B : Post 𝔸 F L Y} {D s : Finset 𝔸} {o : Obs}
  {c : SSA.Tree (thrSigF 𝔸 L S).R X}

/-- Sequence from every known return, accounting for the obligation
set chosen by the first computation. -/
theorem held_bind (hn : E.Names) {d : X → SSA.Tree (thrSigF 𝔸 L S).R Y}
    (hd : FunSupports (↑s : Set 𝔸) d) (hs : s ⊆ D) (hk : Known D V p)
    (hc : Held N sem E A D V c p o)
    (h : ∀ x U q t D', D ⊆ D' → supp (𝔸 := 𝔸) x ⊆ D' → Known D' U q →
      (project q, t) ∈ A x → Held N sem E B D' U (d x) q t) :
    Held N sem E B D V (c.bind d) p o := by
  have h₁ := RSafeX.names Atomic.cmem_w1 hn hc hk.2.2
  refine RSafeX.bind hd hs (h₁.conseq (fun _ => subset_rfl) fun _ _ hz => hz.1) ?_
  rintro D' x U q hD hx hU ⟨⟨⟨O, ha⟩, hcur⟩, hq⟩
  have h₂ := h x U q (o.set O) D' hD (Ref.supp_of_supports_ret hx) ⟨hcur, hU, hq⟩ ha
  unfold Held at h₂
  rwa [result_set] at h₂

/-- Unbounded iteration. The back edge restores the typed invariant
and the support bound for the next iteration. -/
theorem held_loop (hn : E.Names) {b : X → SSA.Tree (thrSigF 𝔸 L S).R (Y ⊕ X)} {x : X}
    (hb : FunSupports (↑s : Set 𝔸) b) (hs : s ⊆ D)
    (h : ∀ x U q t D', s ⊆ D' → supp (𝔸 := 𝔸) x ⊆ D' → Known D' U q →
      (project q, t) ∈ A x → Held N sem E (Sum.elim B A) D' U (b x) q t)
    (hx : supp (𝔸 := 𝔸) x ⊆ D) (hk : Known D V p) (hp : (project p, o) ∈ A x) :
    Held N sem E B D V (Tree.dagger b x) p o := by
  obtain ⟨O, ho⟩ := o.exists_set
  let J : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L X := fun D => {y |
    y ∈ resultSet A o ∧ supp (𝔸 := 𝔸) y.2.2 ⊆ D}
  refine RSafeX.dagger hb (J := J) ?_ hs (Ref.supports_ret_of hx) hk.2.1
    ⟨⟨⟨O, by rw [ho]; exact hp⟩, hk.1⟩, hk.2.2⟩
  rintro D' x U q hD hx hU ⟨⟨⟨O', ha⟩, hcur⟩, hq⟩
  have h₁ := h x U q (o.set O') D' hD (Ref.supp_of_supports_ret hx) ⟨hcur, hU, hq⟩ ha
  unfold Held at h₁
  rw [result_set] at h₁
  refine (RSafeX.names Atomic.cmem_w1 hn h₁ hq).conseq ?_ fun _ _ hz => hz.1
  rintro _ ⟨y | z, U', q'⟩ hy
  · exact hy.1
  · exact hy

/-- Forget extraneous names even when intermediate nodes use the
extra atomic clauses. -/
theorem held_forget (hE : N.Equivariant) (he : E.Equiv) (hf : E.Forget)
    (hm : ∀ (π : FinPerm 𝔸) φ U q, q ∈ sem φ U → π • q ∈ sem (π • φ) (π • U))
    (ha : ∀ (π : FinPerm 𝔸), (∀ i ∈ D, π i = i) → ∀ x q, q ∈ A x → π • q ∈ A (π • x))
    (hc : Supports (↑D : Set 𝔸) c) (hd : D ⊆ s) (hk : Known D V p)
    (hs : Held N sem E A s V c p o) : Held N sem E A D V c p o := by
  have hp : Supports (↑D : Set 𝔸) (resultSet A o) := by
    apply supports_set
    rintro π hπ ⟨x, U, q⟩ ⟨⟨O, hq⟩, hu⟩
    refine ⟨⟨O, ?_⟩, hu.smul π⟩
    change (project (π • q), o.set O) ∈ A (π • x)
    rw [project_perm]
    exact ha π hπ _ _ hq
  have h₁ : Held N sem E A (D ∪ s) V c p o := by rwa [Finset.union_eq_right.mpr hd]
  have h₂ := RSafeX.forget_names hE Atomic.cmem_w1 he hf hm (S₀ := ∅) hp
    (supports_set fun _ _ _ h => h.elim) hc hk.2.1 hk.2.2 h₁
  exact h₂.conseq (fun _ _ h => h.1) fun _ _ h => h.1

end Silmaril.Proofs.SSA.MixedDerivations
