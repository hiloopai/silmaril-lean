module

public import Silmaril.SSA.MixedDerivations.Control.Defs
public import Silmaril.SSA.MixedDerivations.Parts.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeLoop.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Control

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg Pointwise

variable {𝔸 F L X Y : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {N : Machine 𝔸 (S.withView 𝔸) (Atomic.CMem 𝔸 F)} {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L}
  {E : XFam 𝔸 S (Atomic.CMem 𝔸 F) L} {V : RA.View 𝔸} {p : Atomic.APart 𝔸 F L}
  {A : Post 𝔸 F L X} {B : Post 𝔸 F L Y} {D s : Finset 𝔸} {o : Obs}
  {c : SSA.Tree (thrSigF 𝔸 L S).R X}

theorem held_ret {x : X} (hx : supp (𝔸 := 𝔸) x ⊆ D) (hk : Known D V p)
    (hp : (project p, o) ∈ A x) : Held N sem E A D V (Tree.ret x) p o := by
  obtain ⟨O, ho⟩ := o.exists_set
  exact rSafeX_ret_iff.mpr ⟨Ref.supports_ret_of hx, hk.2.1, ⟨O, by rw [ho]; exact hp⟩, hk.1⟩

theorem held_conseq {A' : Post 𝔸 F L X} (h : ∀ x, A x ⊆ A' x) (hs : Held N sem E A D V c p o) :
    Held N sem E A' D V c p o :=
  hs.conseq (fun _ _ ⟨⟨O, hp⟩, hc⟩ => ⟨⟨O, h _ hp⟩, hc⟩) fun _ => subset_rfl

/-- Sequence from every known return, accounting for the obligation
set chosen by the first computation. -/
theorem held_bind (hn : E.Names) {d : X → SSA.Tree (thrSigF 𝔸 L S).R Y}
    (hd : FunSupports (↑s : Set 𝔸) d) (hs : s ⊆ D) (hk : Known D V p)
    (hc : Held N sem E A D V c p o)
    (h : ∀ x U q t D', D ⊆ D' → supp (𝔸 := 𝔸) x ⊆ D' → Known D' U q →
      (project q, t) ∈ A x → Held N sem E B D' U (d x) q t) :
    Held N sem E B D V (c.bind d) p o :=
  Proofs.SSA.MixedDerivations.held_bind hn hd hs hk hc h

/-- Unbounded iteration. The back edge restores the typed invariant
and the support bound for the next iteration. -/
theorem held_loop (hn : E.Names) {b : X → SSA.Tree (thrSigF 𝔸 L S).R (Y ⊕ X)} {x : X}
    (hb : FunSupports (↑s : Set 𝔸) b) (hs : s ⊆ D)
    (h : ∀ x U q t D', s ⊆ D' → supp (𝔸 := 𝔸) x ⊆ D' → Known D' U q →
      (project q, t) ∈ A x → Held N sem E (Sum.elim B A) D' U (b x) q t)
    (hx : supp (𝔸 := 𝔸) x ⊆ D) (hk : Known D V p) (hp : (project p, o) ∈ A x) :
    Held N sem E B D V (Tree.dagger b x) p o :=
  Proofs.SSA.MixedDerivations.held_loop hn hb hs h hx hk hp

/-- Forget extraneous names even when intermediate nodes use the
extra atomic clauses. -/
theorem held_forget (hE : N.Equivariant) (he : E.Equiv) (hf : E.Forget)
    (hm : ∀ (π : FinPerm 𝔸) φ U q, q ∈ sem φ U → π • q ∈ sem (π • φ) (π • U))
    (ha : ∀ (π : FinPerm 𝔸), (∀ i ∈ D, π i = i) → ∀ x q, q ∈ A x → π • q ∈ A (π • x))
    (hc : Supports (↑D : Set 𝔸) c) (hd : D ⊆ s) (hk : Known D V p)
    (hs : Held N sem E A s V c p o) : Held N sem E A D V c p o :=
  Proofs.SSA.MixedDerivations.held_forget hE he hf hm ha hc hd hk hs

end Silmaril.SSA.MixedDerivations
