module

public import Silmaril.SSA.HeapTypicality.Blocks.Defs
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
import Silmaril.Proofs.SSA.HeapTypicality.Local
import Silmaril.Proofs.SSA.HeapTypicality.Normalize

/-! Name the pre-heap, derive the equation in the extended context, then hide the ghost. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty}
  {P : Assn (model N) Γ} {Q : Assn (model N) (B :: Γ)} {U : Assn (model N) (A :: Γ)}
  {r s : RTm (model N) Γ (.arr A) .reg} {d n d' n' : ℕ}

omit [Infinite N] in
private theorem empty_heap {w : Heap N} (h : w.dom = ∅) : w = emp := by
  apply Heap.ext_val
  funext a
  exact not_not.mp (mt (w.hdom a).mpr (by simp [h]))

/-- A finite sum of tuples of pairs of locations and values suffices.
Decoding is equivariant. Encoding needs no equivariant order on names. -/
private theorem codec (k : ℕ) :
    ∃ (B : sig.Ty) (f : (model N).ty B → Heap N),
      (∀ (π : FinPerm N) x, f (π • x) = π • f x) ∧ ∀ w, w.dom.card ≤ k → ∃ x, f x = w := by
  induction k with
  | zero =>
    refine ⟨.unit, fun _ => emp, fun π _ => (NomSepAlg.smul_emp π).symm, fun w hw => ?_⟩
    exact ⟨PUnit.unit, (empty_heap (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hw))).symm⟩
  | succ k ih =>
    obtain ⟨B, f, hs, hc⟩ := ih
    let C : sig.Ty := .sum .unit (.prod (.base .loc) (.prod (.base .val) B))
    let g : (model N).ty C → Heap N
      | .inl _ => emp
      | .inr (l, v, x) => (f x).set l v
    refine ⟨C, g, ?_, ?_⟩
    · rintro π (_ | ⟨l, v, x⟩)
      · exact (NomSepAlg.smul_emp π).symm
      · exact (congrArg (fun w => Heap.set w (π l) (π • v)) (hs π x)).trans (Heap.smul_set π _ _ _).symm
    · intro w hw
      rcases Finset.eq_empty_or_nonempty w.dom with he | ⟨l, hl⟩
      · exact ⟨.inl PUnit.unit, (empty_heap he).symm⟩
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((w.hdom l).mp hl)
      obtain ⟨x, hx⟩ := hc (w.erase l) (by rw [Heap.erase_dom, Finset.card_erase_of_mem hl]; omega)
      exact ⟨.inr (l, v, x), (congrArg (fun u => Heap.set u l v) hx).trans
        (of_join_single (join_erase_single hv)).2.2.1.symm⟩

theorem bounded_named (k : ℕ) (hk : ∀ γ w, w ∈ P.sat γ → w.dom.card ≤ k) : Named P := by
  obtain ⟨B, f, hs, hc⟩ := codec (N := N) k
  let Q : Assn (model N) (B :: Γ) := {
    sat δ := {w | w ∈ P.sat δ.1 ∧ f δ.2 = w}
    smul_mem π δ w h := ⟨P.smul_mem π _ _ h.1, (hs π δ.2).trans (congrArg (π • ·) h.2)⟩ }
  refine ⟨B, Q, fun _ _ h _ h' => h.2.symm.trans h'.2, Assn.ext fun γ => Set.ext fun w => ?_⟩
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => let ⟨x, hx⟩ := hc w (hk γ w h); ⟨x, h, hx⟩⟩

private theorem local_named (h : LocalPost n r Q.ex U) : LocalPost n r.wk Q (liftPost U) := by
  rintro ⟨γ, x⟩ w hw
  rw [RTm.den_wk]
  obtain ⟨hf, he⟩ := h γ w ⟨x, hw⟩
  exact ⟨hf, fun C a u hx hd hc => he C a u hx (disjoint_prev γ x hd) hc⟩

theorem named_total (hr : Block A d n r) (hp : Named P) (ok : LocalPost n r P U) :
    Der (specs N) (effects N) (.reg .tot (.arr A U .one) r P Fx.detNb) := by
  obtain ⟨_, Q, hq, rfl⟩ := hp
  exact .exReg (block_total (block_ren hr Ren.wk) hq (local_named ok))

theorem named_complete {φ : Fx} (hr : Block A d n r) (hs : Block A d' n' s) (hp : Named P)
    (hb : OneLive n r P) (ok : LocalPost n r P U)
    (he : ∀ γ w, w ∈ P.sat γ → (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w) :
    Der (specs N) (effects N) (.eqReg (.arr A U φ) r s P) := by
  obtain ⟨_, Q, hq, rfl⟩ := hp
  refine .exEq (complete (block_ren hr Ren.wk) (block_ren hs Ren.wk) hq ?_ (local_named ok) ?_)
  · rintro ⟨γ, x⟩ w hw C a u hx hd hc
    rw [RTm.den_wk] at hx
    exact hb γ w ⟨x, hw⟩ C a u hx (disjoint_prev γ x hd) hc
  · rintro ⟨γ, x⟩ w hw
    rw [RTm.den_wk, RTm.den_wk]
    exact he γ w ⟨x, hw⟩

private theorem typeBound (A : sig.Ty) : ∃ k, ∀ a : (model N).ty A, (supp (𝔸 := N) a).card ≤ k := by
  induction A with
  | base b =>
    refine ⟨1, ?_⟩
    cases b with
    | loc | tid | lck =>
      change ∀ a : N, (supp (𝔸 := N) a).card ≤ 1
      simp [supp_name]
    | val =>
      change ∀ a : Val N, (supp (𝔸 := N) a).card ≤ 1
      intro a; cases a <;> simp [Val.supp_num, Val.supp_name]
  | unit => exact ⟨0, fun a => by rw [show supp (𝔸 := N) a = ∅ from supp_punit a]; rfl⟩
  | zero => exact ⟨0, fun a => a.elim⟩
  | prod A B ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    refine ⟨i + j, fun ⟨a, b⟩ => ?_⟩
    rw [supp_prod]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hi a) (hj b))
  | sum A B ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    refine ⟨max i j, ?_⟩
    rintro (a | b)
    · refine (Finset.card_le_card (supp_subset ?_)).trans ((hi a).trans (le_max_left ..))
      exact fun π hπ => congrArg Sum.inl (smul_eq_of_fixes_supp hπ)
    · refine (Finset.card_le_card (supp_subset ?_)).trans ((hj b).trans (le_max_right ..))
      exact fun π hπ => congrArg Sum.inr (smul_eq_of_fixes_supp hπ)

private theorem envBound (Γ : Ctx sig) : ∃ k, ∀ γ : (model N).env Γ, (supp (𝔸 := N) γ).card ≤ k := by
  induction Γ with
  | nil => exact ⟨0, fun γ => by rw [show supp (𝔸 := N) γ = ∅ from supp_punit γ]; rfl⟩
  | cons A Γ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := typeBound (N := N) A
    refine ⟨i + j, fun ⟨γ, a⟩ => ?_⟩
    rw [supp_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hi γ) (hj a))

theorem named_bounded (h : Named P) : ∃ k, ∀ γ w, w ∈ P.sat γ → w.dom.card ≤ k := by
  obtain ⟨B, Q, hq, rfl⟩ := h
  obtain ⟨k, hk⟩ := envBound (N := N) (B :: Γ)
  refine ⟨k, ?_⟩
  rintro γ w ⟨b, hb⟩
  exact (Finset.card_le_card ((Heap.dom_subset_supp w).trans (supp_exact hq hb))).trans (hk (γ, b))

end SSA.HeapTypicality.Proofs
