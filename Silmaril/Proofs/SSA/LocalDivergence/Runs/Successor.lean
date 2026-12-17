module

public import Silmaril.Proofs.SSA.LocalDivergence.Runs.Frontier
import Silmaril.Proofs.SSA.LocalDivergence.Instruction
import Silmaril.Proofs.SSA.LocalDivergence.Choose
import Silmaril.Proofs.SSA.LocalDivergence.Rename

/-!
# Compactness of internal steps on a sound run

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {t : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {p : Part 𝔸 W Fml}

namespace Proofs

open LocalDivergence.Proofs

variable {ρ : Cfg 𝔸 S W Fml (Y ⊕ A)}
  (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
  (hf : FiniteOutcomes M)

include hw hp he hs hf in
/-- Only the base node at the scheduled thread has to be defined.
This also applies to a sound pool without a typing of all its trees. -/
theorem node_representatives {ρ : Cfg 𝔸 S W Fml Y} {a : Part 𝔸 W Fml}
    (sup : Supports (↑D : Set 𝔸) ρ) (g : supp a ⊆ D) (fits : Fits sem ρ a) (t : 𝔸)
    (defined : ∀ k (v : S.Arg k) κ p, ρ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
      M.step ⟨k, v⟩ p.1 ≠ none) :
    ∃ s : Finset (Finset 𝔸 × Cfg 𝔸 S W Fml Y), ∀ B N v,
      Step M sem ρ a t B N v → Disjoint B D →
      ∃ π : FinPerm 𝔸, (∀ x ∈ D, π x = x) ∧ ((D ∪ N).map π.toEmbedding, π • v) ∈ s := by
  classical
  by_cases base : ∃ k v κ p, ρ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p)
  · obtain ⟨k, v, κ, p, ht⟩ := base
    obtain ⟨O, out⟩ := Option.ne_none_iff_exists'.mp (defined k v κ p ht)
    choose C x rep apart using (fun o : Res 𝔸 (S.Ret k × W) => Res.exists_rep_disjoint o D)
    let f (o : Res 𝔸 (S.Ret k × W)) := (D ∪ supp (x o), ρ.setThr t (κ (x o).1) ((x o).2, p.2))
    refine ⟨(hf _ _ _ out).toFinset.image f, fun B N w st disjoint => ?_⟩
    obtain ⟨a, r, mem, names, rfl⟩ := base_outcome hw (hp _) sup g ht out st disjoint
    let o := Res.mk B (a, r)
    obtain ⟨π, fix, rename, target⟩ := outcome_orbit sup ht (rep o) disjoint (apart o)
    exact ⟨π, fix, Finset.mem_image.mpr
      ⟨o, (hf _ _ _ out).mem_toFinset.mpr mem, by rw [names, rename, target]⟩⟩
  push Not at base
  by_cases enabled : ∃ B N w, Step M sem ρ a t B N w ∧ Disjoint B D
  swap
  · exact ⟨∅, fun _ _ _ st apart => (enabled ⟨_, _, _, st, apart⟩).elim⟩
  obtain ⟨B, N, w, st, apart⟩ := enabled
  obtain ⟨_, fit⟩ := fits
  have id := FMap.dom_subset_of_supports (fun π fix => congrArg Cfg.pool (sup π fix)) st.mem_pool
  refine ⟨{(D ∪ N, w)}, fun _ _ _ other disjoint => ?_⟩
  obtain ⟨π, fix, _, names, target⟩ :=
    LocalDivergence.structural_orbit he hs fit.good sup g id base other st disjoint apart
  exact ⟨π, fix, by simp only [Finset.map_union, FinPerm.map_eq_of_fixes fix, names, target,
    Finset.mem_singleton]⟩

include hw hp he hs hf in
/-- The unbound pool need not be good. To bound its choices we
inspect only the base head of the actual scheduled thread. -/
private theorem representatives (h : Frontier M sem E c D ρ σ q) (ok : Ok M sem E (D, σ, q))
    (known : Known E D σ q) (t : 𝔸) :
    ∃ s : Finset (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A)), ∀ B N v,
      Step M sem ρ (E.part q) t B N v → Disjoint B D →
      ∃ π : FinPerm 𝔸, (∀ x ∈ D, π x = x) ∧ ((D ∪ N).map π.toEmbedding, π • v) ∈ s := by
  apply node_representatives hw hp he hs hf h.sup (known.env.supp_part subset_rfl known.state)
    (h.whole.fits_iff.mp ok.fits) t
  intro k v κ p ht
  obtain ⟨u, hu, eq⟩ := h.whole.thr ht
  rw [show u = Tree.bind _ _ from eq, Tree.bind_node] at hu
  exact not_thrFault_step (fun fault => ok.nofault ⟨_, _, _, hu, fault⟩)

omit [MulAction (FinPerm 𝔸) E.Q] in
private theorem raw_next (h : Frontier M sem E c D ρ σ q) (hb : ¬ σ.AtBot)
    (hn : ∀ s z p, ρ.pool.val s ≠ some (Tree.ret (Sum.inr z), p))
    (hg : supp (E.part q) ⊆ D) (n : ℕ) :
    ∃ s B N ρ' v, Step M sem ρ (E.part q) s B N ρ' ∧ Disjoint B D ∧
      PRel (CutGE c (fun _ => ⊥) n) InlRel ρ' v ∧ (sys M sem E).Div (D ∪ N, v, q) := by
  obtain ⟨w, hcut, hd⟩ := h.cuts n
  have hhead {s u v p} (hu : ρ.pool.val s = some (u, p)) (hv : w.pool.val s = some (v, p)) :
      Head (CutGE c (fun _ => ⊥) n) InlRel u v := by
    have hnb : u ≠ ⊥ := by
      rintro rfl
      obtain ⟨_, ht, he⟩ := h.whole.thr hu
      rw [show _ = Tree.bind _ _ from he, Tree.bot_bind] at ht
      exact hb ⟨_, _, ht⟩
    obtain ⟨v', hv', m, hm, eq⟩ := hcut.thr hu
    have ev := (Prod.mk.inj (Option.some.inj (hv.symm.trans hv'))).1
    rw [ev, eq]
    exact head_cutGE hnb (fun z he => hn s z p (he ▸ hu)) hm
  rcases hd.unfold with ⟨s, p, ht⟩ | ⟨_, he, hv⟩
  · obtain ⟨_, hu, _⟩ := hcut.thr' ht
    have hh := hhead hu ht
    generalize eq : (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = b at hh
    cases hh with
    | ret => exact (Tree.bot_ne_ret _ eq).elim
    | node => exact (Tree.bot_ne_node _ _ eq).elim
  cases he with
  | mk hf hs hd =>
    obtain ⟨_, ht, hr⟩ := hs.rel hcut.flip fun _ _ _ hv hu _ => (hhead hu hv).flip
    have hh := supp_subset (Cfg.supports_prod h.sup (supports_iff_supp.mpr hg)
      (hcut.fitsAt_iff.mp hf).prod)
    rw [supp_prod] at hh
    rw [Finset.union_eq_left.mpr ((Finset.union_subset_iff.mp hh).1.trans Finset.subset_union_left)] at hv
    exact ⟨_, _, _, _, _, ht, Disjoint.mono_right Finset.subset_union_left hd, hr.flip, hv⟩

include hw hp he hs hf in
theorem successor (body : FunSupports (↑D : Set 𝔸) c)
    (h : Frontier M sem E c D ρ σ q) (hb : ¬ σ.AtBot)
    (hn : ∀ s z p, ρ.pool.val s ≠ some (Tree.ret (Sum.inr z), p))
    (hk : Known E D σ q) (ok : Ok M sem E (D, σ, q)) :
    ∃ s B N ρ', Step M sem ρ (E.part q) s B N ρ' ∧ Disjoint B D ∧
      ∀ n, ∃ v, PRel (CutGE c (fun _ => ⊥) n) InlRel ρ' v ∧
        (sys M sem E).Div (D ∪ N, v, q) := by
  classical
  have hg := hk.env.supp_part subset_rfl hk.state
  choose reps cover using representatives hw hp he hs hf h ok hk
  let s := ρ.pool.dom.biUnion reps
  let P (k : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A)) (n : ℕ) :=
    (∃ i B N, Step M sem ρ (E.part q) i B N k.2 ∧ Disjoint B D ∧ k.1 = D ∪ N) ∧
      ∃ v, PRel (CutGE c (fun _ => ⊥) n) InlRel k.2 v ∧ (sys M sem E).Div (k.1, v, q)
  have hm : ∀ k m n, m ≤ n → P k n → P k m := by
    rintro _ _ _ hmn ⟨hh, v, hr, hd⟩
    exact ⟨hh, v, hr.mono (fun _ _ ⟨a, ha, he⟩ => ⟨a, hmn.trans ha, he⟩) (fun _ _ h => h), hd⟩
  have haveCut : ∀ n, ∃ k ∈ s, P k n := by
    intro n
    obtain ⟨i, B, N, ρ', v, ht, hd, hr, hv⟩ := raw_next h hb hn hg n
    obtain ⟨π, fix, hmem⟩ := cover i B N ρ' ht hd
    have hD := FinPerm.map_eq_of_fixes fix
    have ht' := ht.smul he hs π
    rw [h.sup π fix, (supports_iff_supp.mpr hg) π fix] at ht'
    have hd' := (Finset.disjoint_map π.toEmbedding).mpr hd
    rw [hD] at hd'
    have hv' := (sys_smul he hs hk.env fix).div rfl hv
    unfold stSmul at hv'
    rw [hk.state π fix] at hv'
    refine ⟨_, Finset.mem_biUnion.mpr ⟨i, ht.mem_pool, hmem⟩, ⟨_, _, _, ht', hd', ?_⟩, _,
      perm_cuts body π fix hr, hv'⟩
    rw [Finset.map_union, hD]
  obtain ⟨k, _, h⟩ := all_at_one hm haveCut
  obtain ⟨i, B, N, ht, hd, he⟩ := (h 0).1
  exact ⟨i, B, N, k.2, ht, hd, fun n => he ▸ (h n).2⟩

end Proofs
end SSA.Pool.RunLimit
