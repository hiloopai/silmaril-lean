module

public import Silmaril.SSA.MixedSafety.Stage.Defs
public import Silmaril.SSA.MixedSafety.Laws.Thms
import Silmaril.Proofs.SSA.MixedSafety.Stage

public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open scoped ProdAlg

variable {𝔸 F L X I : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  [Nominal 𝔸 L] [Nominal 𝔸 X] (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  {sem : RSem 𝔸 (Atomic.CMem 𝔸 F) L} {app : F → Val 𝔸 → L}
  {Q : RPostQ 𝔸 (Atomic.CMem 𝔸 F) L X} {Z : RPostS 𝔸 (Atomic.CMem 𝔸 F) L}
  {D : Finset 𝔸} {V : RA.View 𝔸} {p g z : Atomic.APart 𝔸 F L}

theorem pool_equivariant : (pool 𝔸 F El).Equivariant :=
  equivariant El _ state_w1 Atomic.equivariant physical_smul

theorem parts_equivariant : (parts 𝔸 F El).Equivariant :=
  equivariant El _ state_w1 Atomic.equivariantC (fun π m => physical_smul π m.1)

theorem pool_noInvent : (pool 𝔸 F El).NoInvent :=
  noInvent El _ state_w1 Atomic.noInvent physical_smul

theorem parts_noInvent : (parts 𝔸 F El).NoInvent :=
  noInvent El _ state_w1 Atomic.noInventC (fun π m => physical_smul π m.1)

/-- Every atomic tree, with the same parts, views, return and stop posts. -/
theorem atomic_iff {c : SSA.Tree (thrSigF 𝔸 L (Atomic.asig 𝔸)).R X} :
    ASafeG El sem app Q Z D V
      (Tree.relabel (ghostIncl 𝔸 (Atomic.asig 𝔸) El (State 𝔸 F)) ghostIncl_retBij c) p ↔
    Atomic.Protocols.ASafe sem app Q Z D V c p :=
  embedded_iff El (Atomic.machC 𝔸 F) (physical F ∘ Prod.fst) (auxiliary 𝔸 F)

variable {El} {σ : St 𝔸 (signature 𝔸 F El) X} {vs : Views 𝔸} {m m' : Mem 𝔸}
  {d : WData 𝔸 (signature 𝔸 F El) (Atomic.CMem 𝔸 F) L X}

/-- Initialize from one safe tree beside an arbitrary compatible frame,
with no previous protocol cells, handles or locks. -/
theorem initial [Nonempty L] {c : SSA.Tree (thrSigF 𝔸 L (signature 𝔸 F El)).R X}
    (hs : ASafeG El sem app Q Z D V c p) (hj : Join p g z)
    (ha : z.1.2 = FMap.empty) (hh : z.2.1 = FMap.empty) (hl : z.2.2.1 = FMap.empty)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) :
    ∃ d, AGoodG El sem app Q Z g D (St.init (Tree.forget c)) (Views.init V) z.1.1 d z :=
  Proofs.SSA.MixedSafety.initial hs hj ha hh hl hz

variable (hQ : ∀ a b, a ⊆ b → Q a ⊆ Q b) (hZ : ∀ a b, a ⊆ b → Z a ⊆ Z b)

include hQ hZ in
/-- No fault anywhere along any finite physical pool run. -/
theorem not_faults (h : AGoodG El sem app Q Z g D σ vs m d z) :
    ¬ RPoolFaults (pool 𝔸 F El) (σ, vs) m :=
  Good.not_faults (pool_equivariant El) Atomic.cmem_w1 hQ hZ h

include hQ hZ in
/-- Every physical exit has a representative satisfying the logical
return post. Newly allocated names can be renamed. -/
theorem exits {B : Finset 𝔸} {x : X} (h : AGoodG El sem app Q Z g D σ vs m d z)
    (hx : RPoolExitsV (pool 𝔸 F El) (σ, vs) m B x V m') :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸)
      (D₁ : Finset 𝔸) (p₁ : Atomic.APart 𝔸 F L),
      Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧ D ⊆ D₁ ∧ (x₁, V₁, p₁) ∈ Q D₁ :=
  Good.exits (pool_equivariant El) Atomic.cmem_w1 hQ hZ h hx

end Silmaril.SSA.MixedSafety
