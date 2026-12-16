module

public import Silmaril.SSA.HeapTypicality.Blocks.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Footprint

/-! Backward proof of the typing rules from unframed runs. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty} {d n : ℕ}
  {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}

theorem local_of_typ {r : RTm (model N) Γ (.arr A) .reg} {φ : Fx}
    (h : TypReg (.arr A U φ) r P) : LocalPost n r P U := by
  intro γ w hw
  refine ⟨(h γ w hw _ _ (join_emp w)).1, fun C a u hx hd _ => ?_⟩
  obtain ⟨q, hj, hq⟩ := (h γ).exits ((LTyR.arr A U φ).supports_post γ) hw (join_emp w) hx
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd)
  obtain rfl := join_func hj (join_emp q)
  exact hq

theorem supp_exact (hp : Exact P) {γ : (model N).env Γ} {w : Heap N}
    (hw : w ∈ P.sat γ) : supp (𝔸 := N) w ⊆ supp γ := by
  refine supp_subset fun π hπ => hp γ ?_ hw
  have hh := P.smul_mem π γ w hw
  rwa [smul_eq_of_fixes_supp hπ] at hh

theorem block_ren {r : RTm (model N) Γ (.arr A) .reg} (hr : Block A d n r)
    {Δ : Ctx sig} (ρ : Ren Γ Δ) : Block A d n (r.ren ρ) := by
  induction hr generalizing Δ with
  | jump => exact .jump _
  | abort => exact .abort _
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ ih ih' => exact .case _ (ih _) (ih' _)
  | op f _ hf _ ih => exact .op f _ hf (ih _)

@[expose] noncomputable def liftPost (U : Assn (model N) (A :: Γ)) : Assn (model N) (A :: B :: Γ) :=
  U.map (fun γ => (γ.1.1, γ.2)) fun _ _ => rfl

theorem disjoint_prev (γ : (model N).env Γ) (b : (model N).ty B) {C : Finset N}
    (h : Disjoint C (supp ((γ, b) : (model N).env (B :: Γ)))) : Disjoint C (supp γ) :=
  h.mono_right (by rw [supp_cons]; exact Finset.subset_union_left)

private theorem local_wk {r : RTm (model N) Γ (.arr A) .reg} (h : LocalPost n r P U) :
    LocalPost n (r.wk (A := B)) P.wk (liftPost U) := by
  rintro ⟨γ, b⟩ w hw
  rw [RTm.den_wk]
  exact ⟨(h γ w hw).1, fun C a u he hd hc => (h γ w hw).2 C a u he (disjoint_prev γ b hd) hc⟩

section Op

variable {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))
  (e : Tm sig .pure Γ ((specs N).sp f).G) (r : RTm (model N) (sig.etrg f :: Γ) (.arr A) .reg)

theorem op_node (γ : (model N).env Γ) :
    (RTm.op f v r).den γ = Tree.node (R := (model N).sig.R) ⟨.inl f, (model N).val v γ⟩
      (fun a => r.den (γ, a)) := by
  refine (Tree.bind_node _ _ _).trans (congrArg (Tree.node _) ?_)
  funext b
  exact Tree.ret_bind _ _

private theorem op_safe {γ : (model N).env Γ} {w : Heap N}
    (hs : ¬ (model N).M.Faults ((RTm.op f v r).den γ) w) :
    (mach N).step ⟨f, (model N).val v γ⟩ w ≠ none :=
  fun h => hs ⟨_, _, _, _, .refl _ _, op_node v r γ, h⟩

/-- The possible remainders on removing the specified footprint from P. -/
private noncomputable def rest (P : Assn (model N) Γ) : Assn (model N) Γ where
  sat γ := {g | ∃ w h, w ∈ P.sat γ ∧ h ∈ (((specs N).sp f).preAt v e).sat γ ∧ Join h g w}
  smul_mem π _ _ := fun ⟨w, h, hw, hh, hj⟩ =>
    ⟨π • w, π • h, P.smul_mem π _ _ hw, (((specs N).sp f).preAt v e).smul_mem π _ _ hh,
      NomSepAlg.join_smul π hj⟩

private theorem rest_exact (hp : Exact P) : Exact (rest v e P) := by
  rintro γ g ⟨w, h, hw, hh, hj⟩ g' ⟨w', h', hw', hh', hj'⟩
  obtain rfl := hp γ hw hw'
  exact uniqueRest hh hj hh' hj'

private noncomputable def next (P : Assn (model N) Γ) :=
  (((specs N).sp f).postAt v e).star (rest v e P).wk

private theorem next_exact (hp : Exact P) : Exact (next v e P) := by
  rintro ⟨γ, b⟩ u ⟨h, g, hh, hg, hj⟩ u' ⟨h', g', hh', hg', hj'⟩
  obtain rfl := rest_exact v e hp γ hg hg'
  obtain rfl := uniquePost hh hh'
  exact join_func hj hj'

private theorem local_next (hf : f ≠ .ch) (hp : Exact P)
    (ok : LocalPost (cost f + n) (.op f v r) P U) {Q : Assn (model N) (sig.etrg f :: Γ)}
    (hq : Q.Entails (next v e P)) (hb : f = .alloc → Q.Entails .fresh) :
    LocalPost n r Q (liftPost U) := by
  rintro ⟨γ, b⟩ u hu
  obtain ⟨h', g, hh', ⟨w, h, hw, hh, hj⟩, hj'⟩ := hq _ hu
  obtain ⟨C, hc, hsub, hd, he⟩ := reconstruct hf hh hj hh' hj' (supp_val v γ) (supp_exact hp hw)
    (fun ha => hb ha _ hu)
  have st : (model N).M.Step ((RTm.op f v r).den γ) w C (r.den (γ, b)) u :=
    ⟨⟨.inl f, (model N).val v γ⟩, _, _, b, op_node v r γ, he, Set.mem_singleton _, hsub,
      ⟨_, (RTm.op f v r).supports_den γ, hd⟩, hd.mono_right (supp_exact hp hw), rfl⟩
  obtain ⟨hs, ho⟩ := ok γ w hw
  refine ⟨?_, fun D a q hx hd' hc' => ho (C ∪ D) a q (.step st hx) ?_ ?_⟩
  · rintro ⟨_, _, _, _, hr, hn, he⟩
    exact hs ⟨_, _, _, _, .step st hr, hn, he⟩
  · exact Finset.disjoint_union_left.mpr ⟨hd, disjoint_prev γ b hd'⟩
  · exact (Finset.card_union_le C D).trans (Nat.add_le_add hc hc')

private theorem effect_bound (hf : f ≠ .ch) : ((actFx f).both Fx.detNb).le Fx.detNb := by
  apply Fx.le_both _ (Fx.le_refl _)
  cases f with
  | read => exact Fx.one_le _
  | write | alloc | free => exact Fx.le_refl _
  | ch => exact (hf rfl).elim

private theorem typed_step (hf : f ≠ .ch) (hp : Exact P) (ok : LocalPost (cost f + n) (.op f v r) P U)
    (ih : ∀ Q, Exact Q → LocalPost n r Q (liftPost U) →
      Der (specs N) (effects N) (.reg .tot (.arr A (liftPost U) .one) r Q Fx.detNb)) :
    Der (specs N) (effects N) (.reg .tot (.arr A U .one) (.op f v r)
      ((((specs N).sp f).preAt v e).star (rest v e P)) Fx.detNb) := by
  refine .subEffectReg (ε := (actFx f).both Fx.detNb) ?_ ?_
  swap; exact effect_bound hf
  by_cases ha : f = .alloc
  · refine Der.opFresh (𝓔 := effects N) (ε := Fx.detNb) v e ha ?_
    exact ih _ (fun γ _ h _ h' => next_exact v e hp γ h.1 h'.1)
      (local_next v e r hf hp ok (fun _ _ h => h.1) (fun _ _ _ h => h.2))
  · refine Der.op (𝓔 := effects N) (ε := Fx.detNb) v e ?_
    exact ih _ (next_exact v e hp) (local_next v e r hf hp ok (fun _ _ h => h) (fun h => (ha h).elim))

/-- Existentially name the ghost argument. It need not be denoted by a
pure term in the original context (in particular on reads). -/
private theorem typed_op (hf : f ≠ .ch) (hp : Exact P) (ok : LocalPost (cost f + n) (.op f v r) P U)
    (ih : ∀ {Δ} (ρ : Ren (sig.etrg f :: Γ) Δ) Q V, Exact Q → LocalPost n (r.ren ρ) Q V →
      Der (specs N) (effects N) (.reg .tot (.arr A V .one) (r.ren ρ) Q Fx.detNb)) :
    Der (specs N) (effects N) (.reg .tot (.arr A U .one) (.op f v r) P Fx.detNb) := by
  let G := ((specs N).sp f).G
  let v' := v.ren (Ren.wk (A := G))
  let e : Tm sig .pure (G :: Γ) G := .var .z
  let R := (((specs N).sp f).preAt v' e).star (rest v' e P.wk)
  refine .conseq (P := R.ex) (.exReg ?_) ?_
  · exact typed_step v' e (r.ren Ren.wk.lift) hf (fun δ => hp δ.1)
      (local_wk ok) (fun Q => ih _ Q _)
  · intro γ w hw
    obtain ⟨x, h, g, hh, hj⟩ := footprint hf (op_safe v r (ok γ w hw).1)
    have eq : (model N).val v' (γ, x) = (model N).val v γ :=
      ((model N).val_ren v _ _).trans (congrArg _ ((model N).renEnv_wk γ x))
    have hv : h ∈ (((specs N).sp f).preAt v' e).sat (γ, x) := by
      change h ∈ ((specs N).sp f).pre ((model N).val v' (γ, x)) ((model N).val e (γ, x))
      rw [eq]
      simpa only [e, Model.val, Model.var] using hh
    exact ⟨x, h, g, hv, ⟨w, h, hw, hv, hj⟩, hj⟩

end Op

private theorem local_branch {s : RTm (model N) Γ (.arr A) .reg}
    {r : RTm (model N) (B :: Γ) (.arr A) .reg} {Q : Assn (model N) (B :: Γ)}
    (ok : LocalPost n s P U)
    (he : ∀ γ b w, w ∈ Q.sat (γ, b) → s.den γ = r.den (γ, b)) :
    LocalPost n r (P.wk.and Q) (liftPost U) := by
  rintro ⟨γ, b⟩ w ⟨hw, hq⟩
  rw [← he γ b w hq]
  exact ⟨(ok γ w hw).1, fun C a u hx hd hc => (ok γ w hw).2 C a u hx (disjoint_prev γ b hd) hc⟩

theorem block_total {r : RTm (model N) Γ (.arr A) .reg} (hr : Block A d n r)
    (hp : Exact P) (ok : LocalPost n r P U) :
    Der (specs N) (effects N) (.reg .tot (.arr A U .one) r P Fx.detNb) := by
  induction d using Nat.strong_induction_on generalizing Γ n with
  | ind d ih =>
    cases hr with
    | jump v =>
      refine .conseq (.app .stoup v (Fx.one_le _)) ?_
      exact fun γ w hw => (ok γ w hw).2 _ _ _ (.ret _ _) (Finset.disjoint_empty_left _) (Nat.zero_le n)
    | abort v => exact .subEffectReg (.abort v) (Fx.one_le _)
    | op f v hf ht =>
      exact typed_op v _ hf hp ok fun ρ _ _ => ih _ (Nat.lt_succ_self _) (block_ren ht ρ)
    | let_ v ht =>
      refine .let_ (ih _ (Nat.lt_succ_self _) ht (fun γ _ h _ h' => hp γ.1 h.1 h'.1) ?_)
      refine local_branch ok ?_
      rintro γ b w hb
      change b = (model N).val v γ at hb
      subst b
      rfl
    | @letpair _ _ _ B C r v ht =>
      refine .letpair (ih _ (Nat.lt_succ_self _) ht (fun γ _ h _ h' => hp γ.1.1 h.1 h'.1) ?_)
      rintro ⟨⟨γ, b⟩, c⟩ w ⟨hw, he⟩
      change (model N).val v γ = (b, c) at he
      have h := ok γ w hw
      simp only [RTm.den, he] at h
      exact ⟨h.1, fun D a u hx hd hc =>
        h.2 D a u hx (disjoint_prev γ b (disjoint_prev (N := N) (Γ := B :: _) (γ, b) c hd)) hc⟩
    | case v hl hr =>
      refine .subEffectReg (ε := Fx.detNb.both Fx.detNb)
        (.case (𝓔 := effects N) (ε := Fx.detNb) (ε' := Fx.detNb) ?_ ?_) ?_
      · refine ih _ (Nat.lt_succ_self _) hl (fun γ _ h _ h' => hp γ.1 h.1 h'.1) (local_branch ok ?_)
        intro γ b w he
        change (model N).val v γ = Sum.inl b at he
        simp only [RTm.den, he]
      · refine ih _ (Nat.lt_succ_self _) hr (fun γ _ h _ h' => hp γ.1 h.1 h'.1) (local_branch ok ?_)
        intro γ b w he
        change (model N).val v γ = Sum.inr b at he
        simp only [RTm.den, he]
      · exact Fx.le_both (Fx.le_refl _) (Fx.le_refl _)

open Silmaril.SSA.AssertionCompleteness

theorem real_block {r : RTm (model N) Γ (.arr A) .reg} (hr : Block A d n r) :
    ∃ t : Reg sig Γ (.arr A), heapStraight t ∧ realize (model N) t = r := by
  induction hr with
  | jump v => exact ⟨.app .stoup v, trivial, rfl⟩
  | abort v => exact ⟨.abort v, trivial, rfl⟩
  | op f v hf _ ih =>
    obtain ⟨t, ht, rfl⟩ := ih
    exact ⟨.op f v t, ⟨hf, ht⟩, rfl⟩
  | let_ v _ ih =>
    obtain ⟨t, ht, rfl⟩ := ih
    exact ⟨.let_ v t, ht, rfl⟩
  | letpair v _ ih =>
    obtain ⟨t, ht, rfl⟩ := ih
    exact ⟨.letpair v t, ht, rfl⟩
  | case v _ _ h k =>
    obtain ⟨r, hr, rfl⟩ := h
    obtain ⟨s, hs, rfl⟩ := k
    exact ⟨.case v r s, ⟨hr, hs⟩, rfl⟩

end SSA.HeapTypicality.Proofs
