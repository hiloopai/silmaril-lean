module

public import Silmaril.SSA.ParallelAudit.Select.Thms
public import Silmaril.SSA.ParallelAudit.Witness.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Observe

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/lab-assertions-threads.md` §10.5.
New Silmaril proofs for the observable cases using his functional ghost action.
See NOTICES/KrishnaswamiSSA for provenance. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 W Fml : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Srt : Type u} {El : Srt → Type u} [∀ t, Nominal 𝔸 (El t)] {t : Srt}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A heap can contain parts witnessing at most one reply exactly when the
fibers remain disjoint after extending each by arbitrary frames. -/
theorem Fam.functional_iff_disjoint_frames {X : Type u} [Nominal 𝔸 X] (F : Fam 𝔸 X W) :
    F.Functional ↔ ∀ a b, a ≠ b → Disjoint (star (F.sat a) Set.univ) (star (F.sat b) Set.univ) :=
  Pool.ParallelProofs.functional_iff_disjoint_frames F

namespace Pool

variable {F : Fam 𝔸 (El t) W} {D : Finset 𝔸} {p : Part 𝔸 W Fml} {a : El t}

/-- The pinned ghost observation selects the unique owned witness in
every frame. It preserves the entire part including tokens, introduces
no unknown witness names, and is invisible to open pool tests. -/
theorem observe_selects (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (q : Part 𝔸 W Fml), q ∈ sem φ → π • q ∈ sem (π • φ))
    (hf : F.Functional) (hF : supp F ⊆ D) (hp : supp p ⊆ D) (ha : p.1 ∈ star (F.sat a) Set.univ) :
    supp a ⊆ D ∧
      (M.withGhostT El).SafeD sem (fun _ => {(a, p)}) (fun _ => ∅) D (Tree.thrF (observeT S t F)) p ∧
      Equiv (M.withGhostT El) sem D (Tree.thrF (observeT S t F)) (Tree.ret a) p :=
  ParallelProofs.observe_selects hW hE hI hsem hf hF hp ha

section Exists

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {ty : HoleTy 𝔸 W Fml H} {r r' : Fill 𝔸 (ghostSig 𝔸 S El W) Fml H} {s : Finset 𝔸}
  (P : El t → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))
  (G : (k : H.Kind) → H.Arg k → Fam 𝔸 (El t) W)

/-- Forget a uniform witness in a closed contextual equality. Every
admitted branch must carry a subheap witnessing it for a functional
family in the ghost signature. No extra name hypothesis is needed. -/
theorem Fill.ctxEq_functional_exists [Nonempty Fml] [Nonempty (El t)]
    (hs : ∀ k, FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (G k))
    (hf : ∀ k z, (G k z).Functional)
    (hP : ∀ a k z p, p ∈ P a k z → p.1 ∈ star ((G k z).sat a) Set.univ)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (he : Fill.CtxEq (M.withGhostT El) sem (ty.withWitness P) s r.ignoreWitness r'.ignoreWitness) :
    Fill.CtxEq (M.withGhostT El) sem (ty.unionPre P) s r r' :=
  ParallelProofs.ctxEq_functional_exists P G hs hf hP hW hL hE hI hsem he

end Exists

section Binary

variable {𝔸 W Fml : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S H : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Srt : Type} {El : Srt → Type} [∀ t, Nominal 𝔸 (El t)] {t : Srt}
  {ty : HoleTy 𝔸 W Fml H} {r r' : Fill 𝔸 (ghostSig 𝔸 S El W) Fml H}
  (P : Bool → (k : H.Kind) → H.Arg k → Set (Part 𝔸 W Fml))
  (G : (k : H.Kind) → H.Arg k → Fam 𝔸 (El t) W) (bit : El t → Bool)

/-- Combine two closed contextual equalities with a common post.
A functional ghost observation on the owned heap identifies the
branch, via a permutation-invariant decoding of its reply. -/
theorem Fill.ctxEq_functional_union [Nonempty Fml]
    (hs : ∀ k, FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (G k))
    (hf : ∀ k z, (G k z).Functional) (hb : ∀ (π : FinPerm 𝔸) a, bit (π • a) = bit a)
    (hP : ∀ i k z p, p ∈ P i k z → ∃ a, bit a = i ∧ p.1 ∈ star ((G k z).sat a) Set.univ)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (he : ∀ i, Fill.CtxEq (M.withGhostT El) sem {ty with pre := P i} ∅ r r') :
    Fill.CtxEq (M.withGhostT El) sem (ty.unionPre P) ∅ r r' :=
  ParallelProofs.ctxEq_functional_union P G bit hs hf hb hP hW hL hE hI hsem he

end Binary

end Pool

end SSA
