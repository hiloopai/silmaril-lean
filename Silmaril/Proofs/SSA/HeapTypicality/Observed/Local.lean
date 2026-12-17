module

public import Silmaril.Proofs.SSA.HeapTypicality.Observed.Steps

/-! Synthesize a total staged block from the original block's bare-heap runs. -/

public section
namespace SSA.HeapTypicality.Observed.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure HeapTypicality.Proofs BasePreservation
open StagedObservation ObservedBlock Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {d n : ℕ}
  {r : RTm (model N) Γ (.arr A) .reg} {s : RTm (model N) (B :: Γ) (.arr A) .reg}
  {P : Assn (model N) Γ} {V : Assn (model N) (A :: Γ)} {H : Assn (model N) (B :: Γ)}

private theorem branch (ok : LocalPost n r P V)
    (he : ∀ γ b w, w ∈ H.sat (γ, b) → r.den γ = s.den (γ, b)) :
    LocalPost n s (P.wk.and H) (liftPost V) := by
  rintro ⟨γ, b⟩ w ⟨hw, h⟩
  rw [← he γ b w h]
  exact ⟨(ok γ w hw).1, fun C a u hx hd hc => (ok γ w hw).2 C a u hx (disjoint_prev γ b hd) hc⟩

private theorem generate {t : RTm (model N) (Addr :: Γ) (.arr A) .reg} (hp : Exact P)
    (ok : LocalPost (1 + n) (.new t) P V) : LocalPost n t (P.wk.and .fresh) (liftPost V) := by
  apply step ok
  rintro γ b w ⟨hw, hb⟩
  change N at b
  change Disjoint (supp (𝔸 := N) b) (supp γ) at hb
  rw [supp_name] at hb
  have hd := hb.mono_right (supp_exact hp hw)
  refine ⟨w, hw, {b}, by simp, hb, ⟨.inr .new, ()⟩, fun x => t.den (γ, x), newSet w,
    b, ?_, rfl, ⟨b, Finset.disjoint_singleton_left.mp hd, rfl⟩, ?_, ⟨_, (RTm.new t).supports_den γ, hb⟩, hd, rfl⟩
  · rw [RTm.den, Tree.node_eq_bind]; rfl
  · change {b} ⊆ supp (𝔸 := N) (b, w)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left

private theorem witness (hf : ∀ γ, (H.fam γ).Functional) (ok : LocalPost n (.observe B H s) P V) :
    P.Entails (H.star .top).ex ∧ LocalPost n s (reached H P) (liftPost V) := by
  let act (γ : (model N).env Γ) : (model N).sig.Act := ⟨.inr (.observe B), H.fam γ⟩
  have node (γ : (model N).env Γ) : (RTm.observe B H s).den γ = Tree.node (act γ) (fun b => s.den (γ, b)) := by
    rw [RTm.den, Tree.node_eq_bind]; rfl
  constructor
  · intro γ w hw
    have hn : observeSet (H.fam γ) w ≠ ∅ := by
      intro e
      apply (ok γ w hw).1
      refine ⟨_, _, _, _, .refl _ _, node γ, ?_⟩
      change orFault (observeSet (H.fam γ) w) = none
      rw [orFault, ite_eq_left e]
    obtain ⟨_, b, f, p, j, h, _⟩ := Set.nonempty_iff_ne_empty.mpr hn
    exact ⟨b, p, f, h, trivial, join_comm j⟩
  apply step (k := 0) (Nat.zero_add n ▸ ok)
  rintro γ b w ⟨⟨p, f, h, _, j⟩, hw⟩
  have eq := observeSet_eq (hf γ) (join_comm j) h Heap.w1
  refine ⟨w, hw, ∅, by simp, Finset.disjoint_empty_left _, act γ, _, {Res.mk ∅ (b, w)}, b, node γ, ?_, rfl,
    Finset.empty_subset _, ⟨_, (RTm.observe B H s).supports_den γ, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, rfl⟩
  change orFault (observeSet (H.fam γ) w) = some _
  rw [eq, orFault_singleton]
  rfl

private theorem stage_ren (r : RTm (model N) Γ (.arr A) .reg) (ρ : Ren Γ Δ) :
    (stage true r).ren ρ = stage true (r.ren ρ) := by
  rw [← subst_ofRen, ← stage_subst, subst_ofRen]

theorem exact_total (hr : Path A d n r) (hp : Exact P) (ok : LocalPost n r P V) :
    Proven (.reg .tot (.arr A V .one) (stage true r) P Fx.nbOnly) := by
  induction d using Nat.strong_induction_on generalizing Γ n with
  | ind d ih =>
    cases hr with
    | jump v =>
      refine .conseq (.app .stoup v (Fx.one_le _)) ?_
      exact fun γ w hw => (ok γ w hw).2 _ _ _ (.ret _ _) (Finset.disjoint_empty_left _) (Nat.zero_le n)
    | abort v => exact .subEffectReg (.abort v) (Fx.one_le _)
    | op f v h =>
      have go : stop true f = false := by cases f <;> rfl
      simp only [stage, go, Bool.false_eq_true, ↓reduceIte]
      apply action v hp ok
      intro Δ ρ R W hx post
      rw [stage_ren]
      have a := reindex h (Subst.ofRen ρ)
      rw [subst_ofRen] at a
      exact ih _ (Nat.lt_succ_self _) a hx post
    | observe H hf h =>
      obtain ⟨enabled, post⟩ := witness hf ok
      have k := ih _ (Nat.lt_succ_self _) (P := reached H P) h (fun δ _ a _ b => hp δ.1 a.2 b.2) post
      have a := (ObservedBlock.relay hf enabled).thenReg Fx.nbOnly
      refine .sletReg (.lam (𝓔 := effects N) k) ?_
      exact .subEffectReg (.narrowReg a (.arr (fun _ _ x => x) ⟨And.right, And.right, And.right⟩))
        ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩
    | new h =>
      have k := ih _ (Nat.lt_succ_self _) (P := P.wk.and .fresh) h
        (fun γ _ a _ b => hp γ.1 a.1 b.1) (generate hp ok)
      exact .subEffectReg (.new (𝓔 := effects N) (ε := Fx.nbOnly) k)
        ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩
    | let_ v h =>
      refine .let_ (ih _ (Nat.lt_succ_self _) h (fun δ _ a _ b => hp δ.1 a.1 b.1) (branch ok ?_))
      rintro γ b _ hb
      change b = (model N).val v γ at hb
      subst b
      rfl
    | @letpair _ _ _ B C t v h =>
      refine .letpair (ih _ (Nat.lt_succ_self _) h (fun δ _ a _ b => hp δ.1.1 a.1 b.1) ?_)
      rintro ⟨⟨γ, b⟩, c⟩ w ⟨hw, he⟩
      change (model N).val v γ = (b, c) at he
      have k := ok γ w hw
      simp only [RTm.den, he] at k
      exact ⟨k.1, fun D a u hx hd hc =>
        k.2 D a u hx (disjoint_prev γ b (disjoint_prev (N := N) (Γ := B :: _) (γ, b) c hd)) hc⟩
    | case v hl hr =>
      refine .subEffectReg (ε := Fx.nbOnly.both Fx.nbOnly)
        (.case (𝓔 := effects N) (ε := Fx.nbOnly) (ε' := Fx.nbOnly) ?_ ?_) ?_
      · refine ih _ (Nat.lt_succ_self _) hl (fun δ _ a _ b => hp δ.1 a.1 b.1) (branch ok ?_)
        intro γ b w he
        change (model N).val v γ = Sum.inl b at he
        simp only [RTm.den, he]
      · refine ih _ (Nat.lt_succ_self _) hr (fun δ _ a _ b => hp δ.1 a.1 b.1) (branch ok ?_)
        intro γ b w he
        change (model N).val v γ = Sum.inr b at he
        simp only [RTm.den, he]
      · exact Fx.le_both (Fx.le_refl _) (Fx.le_refl _)

theorem total (hr : Path A d n r) (hp : Named P) (ok : LocalPost n r P V) :
    Proven (.reg .tot (.arr A V .one) (stage true r) P Fx.nbOnly) := by
  obtain ⟨B, U, hU, rfl⟩ := hp
  have h := reindex hr (Subst.ofRen (Ren.wk (A := B)))
  rw [← wk_eq_subst] at h
  have d := exact_total h hU (fun δ w hw => wkPost ok δ w ⟨δ.2, hw⟩)
  rw [RTm.wk, ← stage_ren] at d
  exact .exReg d

end SSA.HeapTypicality.Observed.Proofs
