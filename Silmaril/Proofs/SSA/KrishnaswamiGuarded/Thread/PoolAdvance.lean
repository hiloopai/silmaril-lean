module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvance.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolIdle.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSafe.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms
public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdvance.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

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

theorem AdvR.proof_step_of (hW : NomSepAlg.W1 𝔸 W) (hL : M.LocalAct ⟨k₀, v₀⟩) (hP : ∀ a, M.PersAct a)
    (hR : AdvR M E s k₀ v₀ B₀ b₀ h' c' u v)
    (hthr : ∀ t c p, u.2.1.pool.val t = some (c, p) →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X),
        c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑u.1 : Set 𝔸) c)
    (hoff : ∀ z, FitsAt sem u.2.1 u.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hoff' : ∀ z, FitsAt sem u'.2.1 u'.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hfr : ∀ B, Disjoint B u.1 → B ⊆ u'.1 → Disjoint B B₀)
    (hs : (W3 M sem E).a u u') :
    ∃ v', (W3 M sem E).a v v' ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' u' v' := by
  cases hR with
  | @mk D Da σ₁ σ₂ g₁ ga q c p hs₂ hout hside hside' ho hDa hh' =>
    have hs' : EStep M sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
        (D, σ₁, (σ₂, g₁, q)) u' := hs
    cases hs' with
    | @mk _ _ σ₁' _ t B N z hF hst hd =>
      have hBz := hoff z hF
      obtain ⟨hk, hsup⟩ := side_keeps hW hL hs₂ hside hside' ho
        (hBz.mono_right (hF.supp_env hW))
      obtain ⟨za, hFa, -, hza⟩ := FitsAt.keeps hW hk hsup hF hBz
      obtain ⟨z'', hF''⟩ := hst.fits ⟨z, hF⟩
      have hBB : Disjoint B B₀ := hfr B (hd.mono_right Finset.subset_union_left)
        (hst.made_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left))
      obtain ⟨Na, hsta, hNa⟩ := Step.keeps hW hP hk hsup hst hF hBz
        (fun z' hz' => by rw [hz'.func hF''.prod]; exact hoff' z'' hF'')
        (fun k v κ p₁ ht =>
          ⟨(hthr t _ p₁ ht).1 k v κ rfl,
            (hd.mono_right Finset.subset_union_left).mono_right
              (supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := Sum.inl k)
                (v := v) (Tree.supports_node_act (hthr t _ p₁ ht).2)))⟩)
        (hd.mono_right Finset.subset_union_right)
        ((Finset.disjoint_union_right.2
          ⟨hd.mono_right Finset.subset_union_left, hBB⟩).mono_right hh')
      have hda : Disjoint B (Da ∪ supp za.1) := names_disj hDa hza hh' hd hBB
      refine ⟨(Da ∪ Na ∪ supp za.1, σ₁', (σ₂.setThr s c' (h', p.2), ga, q)),
        EStep.mk (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
          (q := (σ₂.setThr s c' (h', p.2), ga, q)) hFa hsta hda,
        AdvR.mk hs₂ hout hside hside' ho (names_sub hDa hNa hza hh') (hh'.trans ?_)⟩
      exact Finset.union_subset_union_left
        (Finset.subset_union_left.trans Finset.subset_union_left)

end Pool

end SSA
