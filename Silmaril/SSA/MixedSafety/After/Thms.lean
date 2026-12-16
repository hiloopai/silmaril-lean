module

public import Silmaril.SSA.MixedSafety.After.Defs
public import Silmaril.SSA.MixedSafety.Stage.Thms
import Silmaril.Proofs.SSA.MixedSafety.After

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable {𝔸 F L X I : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  [Nominal 𝔸 L] [Nominal 𝔸 X] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L} {app : F → Val 𝔸 → L}
  {Q : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L X} {Z : RPostS 𝔸 (Atomic.CMem 𝔸 F) L}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p : Atomic.APart 𝔸 F L}
  {i : I} {P : Fam 𝔸 (El i) (State 𝔸 F)}

/-- Exact framed test. No hypothesis on the family or the continuation.
The returned part and the view are unchanged, but the known names grow. -/
theorem observe_iff {d : El i → SSA.Tree (thrSigF 𝔸 L (signature 𝔸 F El)).R X} :
    let c := SSA.Tree.node (⟨.inl (.inr (.observe i)), P⟩ : (thrSigF 𝔸 L (signature 𝔸 F El)).Act) d
    ASafeG El sem app Q Z D V c p ↔ Supports (↑D : Set 𝔸) c ∧ supp (𝔸 := 𝔸) V ⊆ D ∧
      ∀ g m, Join p.1 g m → ∃ b, read P (physical F m.1) = some b ∧
        ASafeG El sem app Q Z (D ∪ supp m ∪ supp ((b, V), m)) V (d b) p :=
  Proofs.SSA.MixedSafety.observe_iff El

/-- A mixed rule for arbitrary atomic computations. Every allowed
return must own a witness for the ghost reply and imply the new post. -/
theorem readAfter_safe {c : SSA.Tree (thrSigF 𝔸 L (Atomic.asig 𝔸)).R X}
    {R : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L (X × El i)}
    (hs : Atomic.Protocols.ASafe sem app Q Z D V c p) (hf : P.Functional) (hn : NoCell P)
    (hp : supp (𝔸 := 𝔸) P ⊆ D) (hR : ∀ a b, a ⊆ b → R a ⊆ R b)
    (hr : ∀ D' x V' p', D ⊆ D' → (x, V', p') ∈ Q D' →
      ∃ b, Reads P (logical p'.1) b ∧ ((x, b), V', p') ∈ R D') :
    ASafeG El sem app R Z D V (readAfter El i P c) p :=
  Proofs.SSA.MixedSafety.readAfter_safe El hs hf hn hp hR hr

end Silmaril.SSA.MixedSafety
