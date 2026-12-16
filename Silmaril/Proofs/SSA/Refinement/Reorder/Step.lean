module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolAdvance.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem fits_reach {u v} (h : (sys M sem E).Reach u v) (hf : Fits sem u.2.1 (E.part u.2.2)) :
    Fits sem v.2.1 (E.part v.2.2) := by
  rcases Relation.ReflTransGen.cases_tail h with eq | ⟨_, _, st | ⟨_, mv⟩⟩
  · exact eq.symm ▸ hf
  · cases st with
    | mk fit step _ => exact step.fits ⟨_, fit⟩
  · cases mv with
    | mk _ _ _ fit _ => exact fit

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem base_ok {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (nf : ¬ LocalOutcomes.LocalFault M sem D σ) (val : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p)) :
    ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D → ∃ h', Join h' g w' :=
  LocalOutcomes.not_actionFault_iff.mp (fun bad => nf ⟨t, _, p, val, _, _, rfl, fun ok => ok bad⟩)

omit [Nominal 𝔸 X] in
theorem free_idle (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ a, M.PersAct a)
    {u v} (j : JRel sem E u v) (nf : Free M sem E u) :
    Free M sem (E.idle S sem) v := by
  apply free_iff_no_lFault.mpr
  intro y hy fault
  obtain ⟨x, hx, rel⟩ := (merge_sim hw hp).reach j (Sys3.alone_reach hy)
  cases rel with
  | mk split _ _ sub _ =>
    have hf := (nf.reach hx).more sub
    exact free_iff_no_lFault.mp hf _ (.refl _) ((lFault_split split).mpr (.inl fault))

variable {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸}
  {b₀ : S.Ret k₀} {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X}
  {u u' v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}

theorem advance_step (hW : NomSepAlg.W1 𝔸 W) (hL : M.LocalAct ⟨k₀, v₀⟩) (hP : ∀ a, M.PersAct a)
    (hR : AdvR M E s k₀ v₀ B₀ b₀ h' c' u v)
    (hK : Supports (↑u.1 : Set 𝔸) u.2.1) (hG : ¬ LocalOutcomes.LocalFault M sem u.1 u.2.1)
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
          ⟨(base_ok hG ht emp p₁.1 (join_emp p₁.1)).1,
            (hd.mono_right Finset.subset_union_left).mono_right
              (supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := Sum.inl k)
                (v := v) (Tree.supports_node_act (Cfg.supports_thr hK ht).2.1)))⟩)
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

end SSA.Refinement.Reorder.Proofs
