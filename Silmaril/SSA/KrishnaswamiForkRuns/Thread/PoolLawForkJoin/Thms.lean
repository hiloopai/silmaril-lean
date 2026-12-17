module

public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkJoin.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkJoin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkJoin.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

namespace V4b3f8f5b.SC.Pool

/-- Obtain the singleton pool invariant from threadwise safety at a fitting start. -/
theorem Valid.of_safeD
    [MulAction (FinPerm 𝔸) E.Q] {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D D₁ : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {q : E.Q} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p) (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hSo : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    Valid M sem E (fun _ => Set.univ) Sp t (D₁, Cfg.one T t c p o, q) :=
  Ve04d168e.SC.Pool.Proofs.Valid.of_safeD hSp hs hD hK hSo hF

/-- Enlarge the known names when both indexed postconditions grow with them. -/
theorem Valid.mono {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Post D₁ ⊆ Post D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {t : 𝔸} {D D' : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (h : Valid M sem E Post Sp t (D, σ, q)) (hD : D ⊆ D') :
    Valid M sem E Post Sp t (D', σ, q) :=
  Ve04d168e.SC.Pool.Proofs.Valid.mono hQ hSp h hD

/-- Recover a single unfolding of safety at any live thread. Successors and both posts are
unrestricted. -/
theorem Sound.safeDF {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : Sound M sem E (D, σ, q)) {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (c, p)) :
    M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) (fun _ => Set.univ) D c p :=
  Ve04d168e.SC.Pool.Proofs.Sound.safeDF h hs

/-- Recover a single unfolding for the distinguished thread, retaining its stop post. -/
theorem Valid.safeDF
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (h : Valid M sem E (fun _ => Set.univ) Sp t (D, σ, q))
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) Sp D c p :=
  Ve04d168e.SC.Pool.Proofs.Valid.safeDF h ht

/-- Soundness and the child's token place its part in the promised post at stop. -/
theorem FJ.stop_mem
    {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X} (h : FJ a t Q σ τ)
    {D : Finset 𝔸} {q : E.Q} (hG : Sound M sem E (D, τ, q))
    {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {px : Part 𝔸 W Fml} (hta : τ.pool.val a = some (stopN κs, px)) : px ∈ sem Q :=
  Ve04d168e.SC.Pool.Proofs.FJ.stop_mem h hG hta

end V4b3f8f5b.SC.Pool

section Sim

variable {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Z : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

namespace Ve04d168e.SC.Pool

/-- Simulate the fork and immediate join against the serial body using the index of `FJRel`. -/
theorem fj_isim (hc : Tree.ChildStops c) :
    (sys M sem E).ISim (sys M sem E) (FJRel M sem E t P Q κs c r p) :=
  Proofs.fj_isim hc

/-- The observer states agree, and an empty source pool implies equality of configurations. -/
theorem FJRel.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FJRel M sem E t P Q κs c r p n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  Proofs.FJRel.same h

/-- Compare the immediate join with the inline body in the threadwise order. -/
theorem LeS.fork_join {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (Tree.bind c fun _ => r) p :=
  Proofs.LeS.fork_join hc hs hs'

/-- Simulate the serial body against the fork and join using the index of `JFRel`. -/
theorem jf_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (JFRel M sem E t Q κs Z r) :=
  Proofs.jf_isim hW

/-- The observer states agree, and an empty source pool implies equality of configurations. -/
theorem JFRel.same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : JFRel M sem E t Q κs Z r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  Proofs.JFRel.same h

end Ve04d168e.SC.Pool

namespace V4b3f8f5b.SC.Pool

/-- Take the first fork step and establish the reverse simulation from the two pool invariants. -/
theorem jf_start
    [MulAction (FinPerm 𝔸) E.Q] (hc : Tree.ChildStops c) {D₁ : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hK : Known E D₁ (Cfg.one T t (Tree.bind c fun _ => r) p o) q)
    (hV : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.bind c fun _ => r) p o, q))
    (hG' : Sound M sem E
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p o, q)) :
    ∃ (D₂ : Finset 𝔸) (τ : Cfg 𝔸 S W Fml X), D₁ ⊆ D₂ ∧
      (sys M sem E).step
        (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p o, q) (D₂, τ, q) ∧
      Ve04d168e.SC.Pool.JFRel M sem E t Q κs Z r 0 (D₂, Cfg.one T t (Tree.bind c fun _ => r) p o, q) (D₂, τ, q) :=
  Ve04d168e.SC.Pool.Proofs.jf_start hc hK hV hG'

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

/-- Compare the inline body with the immediate join in the threadwise order. -/
theorem LeS.join_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hc : Tree.ChildStops c)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.bind c fun _ => r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p :=
  Proofs.LeS.join_fork hW hE hsem hc hs hs'

end Ve04d168e.SC.Pool

end Sim

end SSA

namespace SSA.SC.Pool.Valid
export _root_.SSA.V4b3f8f5b.SC.Pool.Valid (of_safeD mono safeDF)
end SSA.SC.Pool.Valid

namespace SSA.SC.Pool.Sound
export _root_.SSA.V4b3f8f5b.SC.Pool.Sound (safeDF)
end SSA.SC.Pool.Sound

namespace SSA.SC.Pool.FJ
export _root_.SSA.V4b3f8f5b.SC.Pool.FJ (stop_mem)
end SSA.SC.Pool.FJ

namespace SSA.SC.Pool
export _root_.SSA.V4b3f8f5b.SC.Pool (jf_start)
end SSA.SC.Pool

namespace SSA.Pool.Valid
export _root_.SSA.V4b3f8f5b.SC.Pool.Valid (of_safeD mono safeDF)
end SSA.Pool.Valid

namespace SSA.Pool.Sound
export _root_.SSA.V4b3f8f5b.SC.Pool.Sound (safeDF)
end SSA.Pool.Sound

namespace SSA.Pool.FJ
export _root_.SSA.V4b3f8f5b.SC.Pool.FJ (stop_mem)
end SSA.Pool.FJ

namespace SSA.Pool
export _root_.SSA.V4b3f8f5b.SC.Pool (jf_start)
end SSA.Pool
