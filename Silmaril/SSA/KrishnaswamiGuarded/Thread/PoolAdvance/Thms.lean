module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvance.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolIdle.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSafe.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolAdvance

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdvance.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸}
  {b₀ : S.Ret k₀} {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X}
  {u u' v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}

/-- **A step of the other threads, beside the thread after its step.**  The names that the step
of the thread makes are not names of the whole, before or after, and are not among those that
the step of the others makes.  Of the thread that steps two facts are asked (`hthr`): at an action
it does not fault from its part alone, and the names known support its tree. -/
theorem AdvR.step_of (hW : NomSepAlg.W1 𝔸 W) (hL : M.LocalAct ⟨k₀, v₀⟩) (hP : ∀ a, M.PersAct a)
    (hR : AdvR M E s k₀ v₀ B₀ b₀ h' c' u v)
    (hthr : ∀ t c p, u.2.1.pool.val t = some (c, p) →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X),
        c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑u.1 : Set 𝔸) c)
    (hoff : ∀ z, FitsAt sem u.2.1 u.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hoff' : ∀ z, FitsAt sem u'.2.1 u'.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hfr : ∀ B, Disjoint B u.1 → B ⊆ u'.1 → Disjoint B B₀)
    (hs : (W3 M sem E).a u u') :
    ∃ v', (W3 M sem E).a v v' ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' u' v' :=
  AdvR.proof_step_of hW hL hP hR hthr hoff hoff' hfr hs

/-- **A step of the other threads, beside the thread after its step**, for good pools: each
thread is safe. -/
theorem AdvR.step_via_sound (hW : NomSepAlg.W1 𝔸 W) (hL : M.LocalAct ⟨k₀, v₀⟩) (hP : ∀ a, M.PersAct a)
    (hR : AdvR M E s k₀ v₀ B₀ b₀ h' c' u v) (hG : GoodRev M sem u.1 u.2.1 u.2.2.2.1)
    (hoff : ∀ z, FitsAt sem u.2.1 u.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hoff' : ∀ z, FitsAt sem u'.2.1 u'.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hfr : ∀ B, Disjoint B u.1 → B ⊆ u'.1 → Disjoint B B₀)
    (hs : (W3 M sem E).a u u') :
    ∃ v', (W3 M sem E).a v v' ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' u' v' :=
  hR.step_of hW hL hP (fun t c p ht =>
    ⟨fun k v κ e => ((hG.safe t c p ht).unfold.base k v κ e emp p.1 (join_emp p.1)).1,
      (hG.safe t c p ht).unfold.sup⟩) hoff hoff' hfr hs

end Pool

end SSA
