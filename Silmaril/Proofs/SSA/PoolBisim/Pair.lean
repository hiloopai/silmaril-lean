module

public import Silmaril.Proofs.SSA.PoolBisim.Named
public import Silmaril.Proofs.SSA.PoolBisim.Project
public import Silmaril.Proofs.SSA.PoolBisim.Embed
public import Silmaril.Proofs.SSA.PoolBisim.Cases
import Silmaril.Proofs.SSA.PoolBisim.Precision

/-!
# Setting up two first segments against the same passive environment

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}

variable {σ τ : Cfg 𝔸 S W Fml X} {t : 𝔸} {q : E.Q} {n : Nat} {p : Part 𝔸 W Fml}
  {c d : Tree (thrSigF 𝔸 Fml S).R X}

def treeOf (e : Tree.End 𝔸 Fml S X) : Tree (thrSigF 𝔸 Fml S).R X :=
  Sum.elim Tree.ret (fun s => s.1) e

/-- The new end may be edited back to the old one at the next turn. -/
def Linked (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (k : Tok 𝔸 Fml)
    (G : Finset 𝔸) (e e' : Tree.End 𝔸 Fml S X) (w : W) : Prop :=
  ∀ B, Disjoint B G → Relation.ReflTransGen (Edit M sem (w, k) B) (treeOf e') (treeOf e)

theorem twin_of_teq {Q Sp D} (h : M.TEq sem Q Sp D c d p) : Twin M sem p c d :=
  Or.inl ⟨D, h.weaken subset_rfl (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)⟩

theorem Twin.symm (h : Twin M sem p c d) : Twin M sem p d c := by
  rcases h with ⟨G, h⟩ | ⟨ho, hb⟩
  · exact Or.inl ⟨G, h.symm⟩
  · exact Or.inr ⟨ho.imp_right (fun ⟨G, hc, hd⟩ => ⟨G, hd, hc⟩), hb.symm⟩

/-- A matched pair at the start of a focused interval. -/
structure Pairing (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (K : Finset 𝔸)
    (t : 𝔸) (p : Part 𝔸 W Fml) (c d : Tree (thrSigF 𝔸 Fml S).R X)
    (s : (side M sem E F K t).Q) (x y : RPos S E) : Prop where
  law : Laws M sem E F K
  id : t ∈ K
  src : Focus M sem E F K t x (K, Tree.cut c, p.1, s)
  dst : Focus M sem E F K t y (K, Tree.cut d, p.1, s) ∧ Ready M sem E t y
  ok : LocalEnabled M ∨ SafeAt M sem K c p
  tok : s.pool.pool.val t = some (⊥, (emp, p.2))
  half : M.RelHalf (Linked M sem p.2) K (Tree.cut c) (Tree.cut d) p.1

/-- Adapt the argument of Krishnaswami's `Machine.Bisim.tEq` to a single
segment. The edit needs precision only when the pool takes the action. -/
private theorem safe_half (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hb : M.Bisim c d) (hc : SafeAt M sem K c p) (hd : SafeAt M sem K d p) (hp : supp p.1 ⊆ K) :
    M.RelHalf (Linked M sem p.2) K (Tree.cut c) (Tree.cut d) p.1 := by
  apply (hb.unfold.seg K p.1 hc.supports hd.supports hp).left.mono_exits
  intro E _ D q hD hN hq _ B N e w q' B' e' ex ex' he A hA
  rcases he with ⟨x, rfl, rfl⟩ | ⟨f, g, k, v, κ, κ', rfl, rfl, hf, hg, hκ⟩
  · exact .refl
  · have kn : AKnown E D (Tree.cut c) p.1 q :=
      ⟨hN, (Tree.supports_cut hc.supports).mono (Finset.coe_subset.2 hD), hp.trans hD, hq⟩
    have kn' : AKnown E D (Tree.cut d) p.1 q :=
      ⟨hN, (Tree.supports_cut hd.supports).mono (Finset.coe_subset.2 hD), hp.trans hD, hq⟩
    obtain ⟨_, h₁, _, hs₁⟩ := Machine.SafeD.aexits (τ := p.2) hI hW ex rfl kn hD hc
    obtain ⟨_, h₂, _, hs₂⟩ := Machine.SafeD.aexits (τ := p.2) hI hW ex' rfl kn' hD hd
    let G := D ∪ N ∪ (B ∪ B')
    have u : SafeAt M sem G f.1 (w, p.2) := (hs₁ f rfl).1.weaken (h₁.trans Machine.ends_sub_left)
      (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    have u' : SafeAt M sem G g.1 (w, p.2) := (hs₂ g rfl).1.weaken (h₂.trans Machine.ends_sub_right)
      (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    rw [hf] at u
    rw [hg] at u'
    refine .single ⟨k, v, κ', κ, G, hg, hf, hA, ?_⟩
    intro hL r m G' p' hgive
    exact Or.inr ⟨Or.inr ⟨G', safe_gives u' hL hgive, safe_gives u hL hgive⟩, (hκ r).symm⟩

private theorem Twin.segment (h : Twin M sem p c d) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (D : Finset 𝔸) :
    ∃ K : Finset 𝔸, D ⊆ K ∧ Supports (↑K : Set 𝔸) d ∧
      (LocalEnabled M ∨ (SafeAt M sem K c p ∧ SafeAt M sem K d p)) ∧
      M.RelHalf (Linked M sem p.2) K (Tree.cut c) (Tree.cut d) p.1 := by
  rcases h with ⟨G, h⟩ | ⟨ho | ⟨G, hc, hd⟩, hb⟩
  · have hh := (h.weaken (D' := D ∪ G) Finset.subset_union_right
      (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)).unfold
    refine ⟨D ∪ G, Finset.subset_union_left, hh.safe'.supports, Or.inr ⟨hh.safe, hh.safe'⟩,
      hh.seg.left.mono subset_rfl ?_⟩
    rintro G e e' w (⟨x, rfl, rfl⟩ | ⟨f, f', k, v, κ, κ', rfl, rfl, hf, hf', hκ⟩) B hd
    · exact .refl
    · exact .single ⟨k, v, κ', κ, G, hf', hf, hd, fun _ r m G' p' hg =>
        twin_of_teq (hκ r m G' p' hg).symm⟩
  · obtain ⟨G, hc⟩ := hb.unfold.fs
    obtain ⟨H, hd⟩ := hb.unfold.fs'
    let K := (D ∪ G) ∪ (H ∪ supp p.1)
    have hc' : Supports (↑K : Set 𝔸) c := hc.mono (Finset.coe_subset.2
      (Finset.subset_union_right.trans Finset.subset_union_left))
    have hd' : Supports (↑K : Set 𝔸) d := hd.mono (Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_right))
    have hh := hb.unfold.seg K p.1 hc' hd'
      (Finset.subset_union_right.trans Finset.subset_union_right)
    refine ⟨K, Finset.subset_union_left.trans Finset.subset_union_left, hd', Or.inl ho,
      hh.left.mono subset_rfl ?_⟩
    rintro G e e' w (⟨x, rfl, rfl⟩ | ⟨f, f', k, v, κ, κ', rfl, rfl, hf, hf', hκ⟩) B hBG
    · exact .refl
    · exact .single ⟨k, v, κ', κ, G, hf', hf, hBG, fun _ r _ _ _ _ =>
        Or.inr ⟨Or.inl ho, (hκ r).symm⟩⟩
  · let K := D ∪ G ∪ supp p.1
    have hGK : G ⊆ K := Finset.subset_union_right.trans Finset.subset_union_left
    have hc' : SafeAt M sem K c p := hc.weaken hGK (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    have hd' : SafeAt M sem K d p := hd.weaken hGK (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    exact ⟨K, Finset.subset_union_left.trans Finset.subset_union_left, hd'.supports, Or.inr ⟨hc', hd'⟩,
      safe_half hI hW hb hc' hd' Finset.subset_union_right⟩

theorem pairing_start (law : Laws M sem E F K) (known : ∃ D, Known E D σ q)
    (hf : Fits sem σ (E.part q)) (hs : Swap M sem σ τ) (n : Nat) :
    ∃ G, K ⊆ G ∧ ∃ t p c d s, Pairing M sem E F G t p c d s (G, τ, q, n) (G, σ, q, n) := by
  obtain ⟨D, hD⟩ := known
  obtain ⟨t, c, d, p, ht, tw, rfl⟩ := hs
  obtain ⟨G₀, hG₀, hd, _, _⟩ := tw.segment law.invent law.world (K ∪ D)
  obtain ⟨G, hG, _, hok, half⟩ := tw.symm.segment law.invent law.world G₀
  have hKG : K ⊆ G := (Finset.subset_union_left.trans hG₀).trans hG
  have k₁ := hD.mono ((Finset.subset_union_right.trans hG₀).trans hG)
  have k₂ := k₁.setThr ht (hd.mono (Finset.coe_subset.2 hG))
  obtain ⟨z, hz⟩ := hf
  obtain ⟨z₀, hz₀, hj, -⟩ := hz.hole (h := p.1) (k := p.2) ht
  refine ⟨G, hKG, t, p, d, c, Desk.mk (σ.hole t p.2) q n z₀, law.mono hKG,
    (Cfg.supports_thr k₁.pool ht).1,
    ⟨⟨subset_rfl, k₂⟩, rfl, d, p.2, z₀, FMap.val_insert_self _ _ _, rfl, ?_, ?_, _, hj⟩,
    ⟨⟨⟨subset_rfl, k₁⟩, rfl, c, p.2, z₀, ht, rfl, rfl, hz₀, _, hj⟩,
      hok.imp_right (fun h => ⟨c, p, ht, h.2⟩)⟩,
    hok.imp_right And.left, Cfg.hole_val σ t p.2, half⟩
  · rw [Cfg.hole_setThr]
  · rwa [Cfg.hole_setThr]

end SSA.PoolBisim.Proofs
