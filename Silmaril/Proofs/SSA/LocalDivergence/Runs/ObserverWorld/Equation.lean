module

public import Silmaril.SSA.LocalDivergence.Runs.ObserverWorld.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Uniformity

/-!
# Fresh-name witnesses for failure of outer uniformity

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`,
and (E1) at `6c4d10a5469c7167da77163bcb62081540d55578`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ObserverWorld

open _root_.SSA.Std (equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref.RunLimit
open Nom Pool SepAlg
open Pool.UniformSwap.Contact
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {Q : Set (Y × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)} {J : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)}
  {J' : Set (Z × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)} {sc D : Finset 𝔸}
  {c : X → (thr 𝔸).Tr (Y ⊕ X)} {c' : Z → (thr 𝔸).Tr (Y ⊕ Z)} {τ : X → Z}
  {x y : X} {p : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml}
  {E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {σ : Cfg 𝔸 (model 𝔸).sig (Heap 𝔸) (thr 𝔸).Fml Y} {t : 𝔸} {q z : E.Q}

variable (sq : Square (poolEqRuns 𝔸) Q J J' sc c c' τ)
  (base : sc ⊆ D) (sx : supp x ⊆ D) (sy : supp y ⊆ D)
  (mx : (x, p) ∈ J) (my : (y, p) ∈ J) (image : τ x = τ y)
  (ht : σ.pool.val t = some (Tree.dagger c x, p))
  (hk : Known E D σ q) (hs : Sound (model 𝔸).Mt (thr 𝔸).sem E (D, σ, q))

namespace Proofs

open _root_.SSA.Designated.Ref.RunLimit.Proofs (restrict_square admitted reverse)

include sq base sx in
theorem alternative (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns 𝔸).Rel (Machine.namesPost Q) (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∨
      Obstruction J sc c τ := by
  rcases _root_.SSA.Designated.Ref.RunLimit.alternative equivariantD16 noInventD16 Heap.w1 localActD16
    finiteOutcomes sq base (Machine.supports_ret_of_supp sx) mem with win | ⟨test, _⟩
  · exact .inl win
  right
  obtain ⟨E, _, U, q, t, L, o, sub, st, fit, yes, fail⟩ := test
  by_contra no
  have H := restrict_square equivariantD16 noInventD16 Heap.w1 localActD16 sq
  have ok : ¬ FreshWorld.Obstruction (model 𝔸).Mt (thr 𝔸).sem (admitted (thr 𝔸) J) sc c τ := by
    rintro ⟨u, r, h, s, w⟩
    exact no ⟨u, r, h.1, s, w⟩
  have start := HasStart.of_start (Finset.empty_subset _) st fit
  exact fail (FreshWorld.infs H (fun V a r b u h => (sq.commutes V a r b u ⟨h.1.1, h.2⟩).2.2.2)
    ok ((Finset.union_subset base sx).trans sub) ⟨mem.1, start.cast⟩ st fit yes)

include sq base sx sy mx my image ht hk hs in
theorem infs_same_image (no : ¬ Obstruction J sc c τ) :
    Infs (model 𝔸).Mt (thr 𝔸).sem E D σ q ↔
      Infs (model 𝔸).Mt (thr 𝔸).sem E D (σ.setThr t (Tree.dagger c y) p) q := by
  have part := (Cfg.supports_thr hk.pool ht).2.2
  have left := ((alternative sq base sx ⟨mx, part⟩).resolve_right no).2.2
  have right := ((alternative sq base sy ⟨my, part⟩).resolve_right no).2.2
  rw [image] at left
  have there := left.1.trans right.2
  have back := right.1.trans left.2
  have H := restrict_square equivariantD16 noInventD16 Heap.w1 localActD16 sq
  obtain ⟨k, _, s⟩ := same_image_sound equivariantD16 noInventD16 Heap.w1 localActD16
    sq base sx sy mx my image ht hk hs
  refine ⟨(there.shows.replace H.hW H.hM H.hE H.hI H.hsem there.valid'.sup
    subset_rfl ht hk hs (stopOk_empty _)).2.2.2, fun yes => ?_⟩
  have win := (back.shows.replace H.hW H.hM H.hE H.hI H.hsem back.valid'.sup
    subset_rfl (FMap.val_insert_self _ _ _) k s (stopOk_empty _)).2.2.2 yes
  rwa [Cfg.setThr_setThr, Cfg.setThr_self ht] at win

variable (s : Test sc c τ x p) {j : 𝔸} (hj : j ∉ s.names)

include sq mx hj in
/-- Necessity uses only forward refinement at this very entry.
The square supplies reverse refinement at the swapped input. -/
theorem moved_of_le (le : LeRet (model 𝔸).Mt (thr 𝔸).sem s.names (Tree.dagger c x) (Tree.dagger c' (τ x)) p)
    (yes : s.marked (model 𝔸).Mt) : s.moved (model 𝔸).Mt j := by
  let _ := s.action
  have H := restrict_square equivariantD16 noInventD16 Heap.w1 localActD16 sq
  let V := insert j s.names
  have sub : s.names ⊆ V := Finset.subset_insert _ _
  have st := s.start.mono sub
  have base := (s.base.trans s.sub).trans sub
  have e : (x, p) ∈ Machine.namesPost (admitted (thr 𝔸) J) V :=
    ⟨⟨mx, (HasStart.of_start (Finset.empty_subset _) st s.fit).cast⟩, st.part⟩
  obtain ⟨eq, mem, sy, _⟩ := swap_data H (Finset.union_subset base (s.input.trans sub))
    (Finset.mem_insert_self ..) e (s.privateSwap H hj)
  have back := reverse equivariantD16 noInventD16 Heap.w1 localActD16 sq base
    (Machine.supports_ret_of_supp sy) mem
  rw [eq] at back
  let σ := Cfg.one s.table s.root (Tree.dagger c x) p s.token
  have padding : MoreRel s.env s.names V (s.names, σ, s.state) (V, σ, s.state) := by
    refine ⟨subset_rfl, s.start.known le.valid.sup, 1, fun _ _ => rfl, ?_⟩
    have fixed := FinPerm.map_eq_of_fixes (π := (1 : FinPerm 𝔸)) (B := s.names) (fun _ _ => rfl)
    simp only [one_smul, fixed, Finset.union_eq_right.mpr sub]
  have win := (more_sim H.hW H.hE H.hsem s.start.env V).inf padding yes
  have proj := le.shows.infs s.env V _ _ _ _ sub st (stopOk_empty _) s.fit win
  exact (s.moved_iff H hj).mpr
    (back.shows.infs s.env V _ _ _ _ subset_rfl st (stopOk_empty _) (fits_one_iff.mp s.fit) proj)

include sq mx hj in
theorem endpoint (z : s.env.Q) :
    letI := s.action
    let π := FinPerm.swap s.atom j
    DivAt (model 𝔸).Mt (thr 𝔸).sem s.env (insert j s.names) (Cfg.one s.table s.root (Tree.dagger c x) p s.token)
      s.state z ↔
    DivAt (model 𝔸).Mt (thr 𝔸).sem s.env (insert j s.names) (Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token)
      (π • s.state) (π • z) := by
  let _ := s.action
  have H := restrict_square equivariantD16 noInventD16 Heap.w1 localActD16 sq
  have sub := Finset.subset_insert j s.names
  have st := s.start.mono sub
  have base := (s.base.trans s.sub).trans sub
  have e : (x, p) ∈ Machine.namesPost (admitted (thr 𝔸) J) (insert j s.names) :=
    ⟨⟨mx, (HasStart.of_start (Finset.empty_subset _) st s.fit).cast⟩, st.part⟩
  have sx := s.input.trans sub
  obtain ⟨eq, mem, sy, _⟩ := swap_data H (Finset.union_subset base sx)
    (Finset.mem_insert_self ..) e (s.privateSwap H hj)
  have valid := H.toUnifHypR.valid_dagger base (Machine.supports_ret_of_supp sx) e
  have test := divAt_same_image (z := z) sq base sx sy mx mem.1.1 eq.symm
    (FMap.val_single_self s.root _) (st.known valid.sup) (valid.valid Heap.w1 subset_rfl st (stopOk_empty _) s.fit).sound
  rw [Cfg.setThr_oneD16] at test
  exact test.trans (s.endpoint_iff H hj z).symm

include sq base sx in
/-- (E1) at a permutation, with the original projected post. -/
theorem projected (π : FinPerm 𝔸) (fix : ∀ i ∈ sc, π i = i) (img : π • τ x = τ x)
    (own : π • p = p) (sub : supp (π • x) ⊆ D) (mem : (x, p) ∈ Machine.namesPost J D) :
    (poolEqRuns 𝔸).Rel (fun V => sumPost (Machine.namesPost Q V) (Machine.namesPost J' V))
      (fun _ => ∅) D (Tree.bind (c x) (Tree.rmap τ)) (Tree.bind (c (π • x)) (Tree.rmap τ)) p := by
  have m : (π • x, π • p) ∈ J := by
    rw [← sq.leftSupp π fix]
    exact Set.smul_mem_smul_set mem.1
  rw [own] at m
  have a := sq.commutes D x p base (Machine.supports_ret_of_supp sx) mem
  have b := sq.commutes D (π • x) p base (Machine.supports_ret_of_supp sub) ⟨m, mem.2⟩
  rw [← sq.map π fix x, img] at b
  exact ⟨a.1, b.1, a.2.2.1.trans b.2.2.2, b.2.2.1.trans a.2.2.2⟩

theorem criterion :
    (poolEqRuns 𝔸).Unif ↔
      ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
        {Q J J' sc} {c : X → (thr 𝔸).Tr (Y ⊕ X)} {d : Z → (thr 𝔸).Tr (Y ⊕ Z)} {τ : X → Z},
        Square (poolEqRuns 𝔸) Q J J' sc c d τ → ¬ Obstruction J sc c τ := by
  constructor
  · rintro h X Y Z _ _ _ Q J J' sc c d τ sq ⟨x, p, mem, s, yes, no⟩
    let _ := s.action
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset s.names
    have win := h sq.exitSupp sq.leftSupp sq.rightSupp sq.left sq.right sq.map sq.transport trivial
      sq.valid sq.valid' sq.commutes (s.base.trans s.sub) (Machine.supports_ret_of_supp s.input) ⟨mem, s.start.part⟩
    exact no j hj (moved_of_le sq mem s hj win.2.2.1 yes)
  intro h X Y Z _ _ _ Q J J' sc c d τ e l r a b m tr _ v w cmp D x p base arg mem
  let sq : Square (poolEqRuns 𝔸) Q J J' sc c d τ := ⟨e, l, r, a, b, m, tr, v, w, cmp⟩
  exact (alternative sq base (Machine.supported_ret_subset arg) mem).resolve_right (h sq)

include sq in
theorem legal (s : Test sc c τ x p) {j : 𝔸} (hj : j ∉ s.names) (mx : (x, p) ∈ J) :
    letI := s.action
    let π := FinPerm.swap s.atom j
    let σ := Cfg.one (π • s.table) s.root (Tree.dagger c x) p s.token
    Known s.env (insert j s.names) σ (π • s.state) ∧
      Sound (model 𝔸).Mt (thr 𝔸).sem s.env (insert j s.names, σ, π • s.state) := by
  let _ := s.action
  have H := restrict_square equivariantD16 noInventD16 Heap.w1 localActD16 sq
  obtain ⟨st, fit⟩ := s.moved_start H hj
  have sub := Finset.subset_insert j s.names
  have valid := H.toUnifHypR.valid_dagger ((s.base.trans s.sub).trans sub)
    (Machine.supports_ret_of_supp (s.input.trans sub)) ⟨⟨mx, (HasStart.of_start (Finset.empty_subset _) st fit).cast⟩, st.part⟩
  exact ⟨st.known valid.sup, (valid.valid Heap.w1 subset_rfl st (stopOk_empty _) fit).sound⟩

include sq in
theorem probe_iff (s : Test sc c τ x p) {j k : 𝔸} (hj : j ∉ s.names) (hk : k ∉ s.names) :
    s.moved (model 𝔸).Mt j ↔ s.moved (model 𝔸).Mt k := by
  exact s.probe_iff (restrict_square equivariantD16 noInventD16 Heap.w1 localActD16 sq) hj hk

end Proofs
end SSA.Designated.SC.Std.ObserverWorld
