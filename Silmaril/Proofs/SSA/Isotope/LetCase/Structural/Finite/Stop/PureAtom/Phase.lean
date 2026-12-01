module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged

/-! # Ranked test phases

Reflection carries a path invariant, `PinsLe rk d P`: every pin on the path
has rank at most `d`.
- It holds at the root, and survives request binders (`pinsLe_req`).
- Extending a path through a common basis keeps it at depth `d`, because the
  union basis of two depth-`d` segments, including tests omitted by one of
  them, has ranks at most `d` (`nodesLe_basis`).
- At a request leaf at depth `d`, a next-segment key of rank `d + 1` cannot
  be any pin. A key that mentions the reply cannot be one either. So the
  next segments avoid every pin of the reflected path, and the child path
  satisfies `PinsLe rk (d + 1)`.

`RankOK` is preserved by renaming (`rankOK_up`): renaming keeps the
operation, and keeps a mention of the newest slot under `X.up`. So common
basis replay, which renames and contracts residuals, keeps every leaf `ok`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PhaseProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumTreeProofs (tail compat Distinct build separated_tail)
open DeepSegProofs (Lawful GFill gTerm gDeriv GOK replay_kit)
open RaggedProofs (Cross)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {C : Ty α} (rk : Φ → Nat)
set_option backward.isDefEq.respectTransparency false

section Lawful

omit [HasEff Φ ε] in
theorem rankOK_up (d : Nat) {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (X : BoundCtx.Renaming Γ Γ') (R : Ty α) (q : Query Φ (Γ.snoc R)) (h : RankOK rk d q) :
    RankOK rk d (q.rename (X.up R)) :=
  ⟨h.1, h.2.imp id (fun hu => TwoSegProofs.usesTop_up X R q.arg hu)⟩

omit [HasEff Φ ε] in
/-- With rank zero everywhere, the condition is `UsesTop`. -/
theorem rankOK_zero (d : Nat) {n : Nat} {Δ : BoundCtx (Ty α) (n + 1)} (q : Query Φ Δ) :
    RankOK (fun _ => 0) (d + 1) q ↔ q.UsesTop :=
  ⟨fun h => h.2.resolve_left (fun h0 => Nat.succ_ne_zero d h0.symm),
    fun h => ⟨Nat.zero_le _, .inr h⟩⟩

variable {rk}

theorem lawful_step {KO : {n : Nat} → {Δ : BoundCtx (Ty α) (n + 1)} → Query Φ Δ → Prop}
    (hKO : ∀ {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
      (X : BoundCtx.Renaming Γ Γ') (R : Ty α) (q : Query Φ (Γ.snoc R)), KO q → KO (q.rename (X.up R)))
    {K : LeafKit Φ C} (hK : Lawful K) : Lawful (stepKit pe KO K) := by
  refine ⟨fun {n m Γ Γ'} X L => ?_, fun {n m Γ Γ'} X L h => ?_⟩
  · let R := instrTrg (τ := Ty α) L.g
    change Tm.let₁ (.op L.g ((L.a.rename X).term))
        ((L.next.mapKeys (X.up R)).term (.id _)
          ((L.next.mapKeys (X.up R)).toFillL K (L.next.mapLF K (X.up R) (X.up R) L.fill))) =
      Tm.let₁ (.op L.g (L.a.term.rename X.toFun))
        ((L.next.term (.id _) (L.next.toFillL K L.fill)).rename (X.up R).toFun)
    rw [Symbol.rename_term,
      DeepSegProofs.mapLF_term K hK (X.up R) L.next (.id _) (.id _) (X.up R) (fun _ => rfl)]
  · refine ⟨h.1, DeepSegProofs.mapKeys_pure _ L.next h.2.1, fun k hk => ?_,
      DeepSegProofs.mapLF_ok K hK _ L.next _ L.fill h.2.2.2⟩
    change k ∈ (L.next.mapKeys (X.up _)).keys at hk
    rw [DeepSegProofs.mapKeys_keys] at hk
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
    exact hKO X _ k₀ (h.2.2.1 k₀ hk₀)

variable (rk) in
theorem lawful_phase : (d k : Nat) → Lawful (phaseKit (Φ := Φ) (C := C) pe rk d k)
  | _, 0 => RaggedProofs.lawful_ret
  | d, k + 1 => RaggedProofs.lawful_or RaggedProofs.lawful_ret
      (lawful_step (fun X R q h => rankOK_up rk (d + 1) X R q h) (lawful_phase d.succ k))

end Lawful

section Reflect

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : ρ = BoundEnv.snoc (tail ρ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- Every pin on the path has rank at most `d`. -/
@[expose] def PinsLe (d : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ) : Prop :=
  ∀ q ∈ P.keys, rk q.op ≤ d

/-- Every case node has rank at most `d`. -/
@[expose] def NodesLe (d : Nat) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → ControlTree Φ Γ → Prop
  | _, _, .leaf => True
  | _, _, .node f _ _ l r => rk f ≤ d ∧ NodesLe d l ∧ NodesLe d r
  | _, _, .req _ _ t => NodesLe d t
  | _, _, .pair _ _ _ t => NodesLe d t
  | _, _, .sum _ _ _ l r => NodesLe d l ∧ NodesLe d r

/-- Reflection of two `ok` residuals below any distinct path whose pins have
rank at most `d`. -/
@[expose] def ReflectsAt (pe : ε) (d : Nat) (K : LeafKit Φ C) : Prop :=
  ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ), Distinct P → PinsLe rk d P →
    ∀ x y : K.Leaf Γ, K.ok x → K.ok y →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (K.deriv x) ρ = mrun (choiceModel pe ch) (K.deriv y) ρ) →
    AbortEquiv pe Γ₀ Γ (K.term x) (K.term y) C

variable {rk}

omit [HasEff Φ ε] in
theorem pinsLe_left {d n : Nat} {Γ : BoundCtx (Ty α) n} {P : TreePath Φ Γ} (h : PinsLe rk d P)
    (f : Φ) (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (hf : rk f ≤ d) :
    PinsLe rk d (P.left f arg htrg) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    exact h k hk
  · rw [List.mem_singleton] at hq
    subst hq
    exact hf

omit [HasEff Φ ε] in
theorem pinsLe_right {d n : Nat} {Γ : BoundCtx (Ty α) n} {P : TreePath Φ Γ} (h : PinsLe rk d P)
    (f : Φ) (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (hf : rk f ≤ d) :
    PinsLe rk d (P.right f arg htrg) := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    exact h k hk
  · rw [List.mem_singleton] at hq
    subst hq
    exact hf

omit [HasEff Φ ε] in
theorem pinsLe_req {d n : Nat} {Γ : BoundCtx (Ty α) n} {P : TreePath Φ Γ} (h : PinsLe rk d P)
    (R : Ty α) : PinsLe rk d (P.req R) := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  exact h k hk

omit [HasEff Φ ε] in
theorem pinsLe_mono {d e n : Nat} {Γ : BoundCtx (Ty α) n} {P : TreePath Φ Γ} (h : PinsLe rk d P)
    (hde : d ≤ e) : PinsLe rk e P :=
  fun q hq => Nat.le_trans (h q hq) hde

omit [HasEff Φ ε] in
/-- The common basis inherits the ranks of its keys. -/
theorem nodesLe_basis {d e : Nat} {Δ : BoundCtx (Ty α) e} :
    (ks : List (TKey Φ Δ)) → (∀ k ∈ ks, rk k.key.op ≤ d) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
      (W : BoundCtx.Renaming Δ Γ) → NodesLe rk d (basisTree ks W)
  | [], _, _, _, _ => trivial
  | k :: ks, h, _, _, _ =>
    ⟨h k (List.mem_cons_self ..), nodesLe_basis ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')) _,
      nodesLe_basis ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')) _⟩

/-- **Control-tree reflection, carrying the rank of the pins.** -/
theorem g_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {d : Nat} {K : LeafKit Φ C}
    (hR : ReflectsAt rk pe d K) :
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → (T : ControlTree Φ Γ) →
    (F F' : GFill K T) → Distinct P → PinsLe rk d P → NodesLe rk d T → T.KeysOK pe P →
    GOK K T F → GOK K T F' →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (gDeriv K T F) ρ = mrun (choiceModel pe ch) (gDeriv K T F') ρ) →
    AbortEquiv pe Γ₀ Γ (gTerm K T F) (gTerm K T F') C
  | _, _, P, .leaf, F, F', hd, hI, _, _, hF, hF', h => hR P hd hI F F' hF hF' h
  | _, _, P, .node f arg htrg l r, F, F', hd, hI, hN, hk, hF, hF', h => by
    obtain ⟨hf, hnew, hkl, hkr⟩ := hk
    obtain ⟨hFl, hFr⟩ := hF
    obtain ⟨hFl', hFr'⟩ := hF'
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have left := g_reflect hps hR (P.left f arg htrg) l F.1 F'.1 ⟨hnew, hd⟩
      (pinsLe_left hI f arg htrg hN.1) hN.2.1 hkl hFl hFl' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inl htrg arg (gDeriv K l F.1) (gDeriv K r F.2) (tail ρ)
        pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (gDeriv K l F'.1)
          (gDeriv K r F'.2) (tail ρ) pinned)))
    have right := g_reflect hps hR (P.right f arg htrg) r F.2 F'.2 ⟨hnew, hd⟩
      (pinsLe_right hI f arg htrg hN.1) hN.2.2 hkr hFr hFr' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inr htrg arg (gDeriv K l F.1) (gDeriv K r F.2) (tail ρ)
        pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inr htrg arg (gDeriv K l F'.1)
          (gDeriv K r F'.2) (tail ρ) pinned)))
    exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right
  | _, _, P, .req g a t, F, F', hd, hI, hN, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := g_reflect hps hR (P.req _) t F F' hd (pinsLe_req hI _) hN hkt hF hF' (by
      intro ch htot ρ sep hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      change mrun _ (.let₁ (.op (f := g) a.derivation) (gDeriv K t F)) (tail ρ) =
        mrun _ (.let₁ (.op (f := g) a.derivation) (gDeriv K t F')) (tail ρ) at run
      rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg] at run
      rw [env_snoc_eta ρ]
      exact ReplyQueryProofs.pending_cancel run (ρ 0))
    exact ReplyQueryProofs.request_congr a child
  | _, _, P, .pair g a htrg t, F, F', hd, hI, hN, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := g_reflect hps hR ((P.req _).req _) t F F' hd (pinsLe_req (pinsLe_req hI _) _) hN
      hkt hF hF' (fun ch htot ρ sep hc =>
        ControlTreeProofs.pair_child hg a htrg _ _ ρ
          (h ch htot (tail (tail ρ)) (separated_tail (separated_tail sep)) hc))
    exact ControlTreeProofs.pair_congr a htrg child
  | _, _, P, .sum g a htrg l r, F, F', hd, hI, hN, hk, hF, hF', h => by
    obtain ⟨hg, hkl, hkr⟩ := hk
    have left := g_reflect hps hR (P.req _) l F.1 F'.1 hd (pinsLe_req hI _) hN.1 hkl hF.1 hF'.1
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_left hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    have right := g_reflect hps hR (P.req _) r F.2 F'.2 hd (pinsLe_req hI _) hN.2 hkr hF.2 hF'.2
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_right hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    exact ControlTreeProofs.sum_congr a htrg left right

/-- **Two segments below a ranked path.** The union basis, including tests
that only one segment has, keeps the pins at rank at most `d`. -/
theorem basis_path_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {d : Nat} {K : LeafKit Φ C}
    (hK : Lawful K) (hR : ReflectsAt rk pe d K) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (P : TreePath Φ Γ) (hd : Distinct P) (hI : PinsLe rk d P)
    (T T' : TestTree Φ Γ Γ) (F : T.LFill K) (F' : T'.LFill K) (hP : T.TestsPure pe)
    (hP' : T'.TestsPure pe) (hF : T.LOK K F) (hF' : T'.LOK K F')
    (hr : ∀ k ∈ T.keys, rk k.op ≤ d) (hr' : ∀ k ∈ T'.keys, rk k.op ≤ d)
    (hA : ∀ k ∈ T.keys, k ∉ P.keys) (hA' : ∀ k ∈ T'.keys, k ∉ P.keys)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (T.derivation (.id Γ) (T.toFillL K F)) ρ =
          mrun (choiceModel pe ch) (T'.derivation (.id Γ) (T'.toFillL K F')) ρ) :
    AbortEquiv pe Γ₀ Γ (T.term (.id Γ) (T.toFillL K F)) (T'.term (.id Γ) (T'.toFillL K F')) C := by
  let B := TestBasisProofs.unionBasis T T'
  have hnd := TestBasisProofs.unionBasis_nodup T T'
  have hpure := TestBasisProofs.unionBasis_pure T T' hP hP'
  obtain ⟨hcov, hcov'⟩ := TestBasisProofs.unionBasis_cover T T'
  obtain ⟨G, hG, E⟩ := replay_kit hK T B hnd hpure hP hcov F hF
  obtain ⟨G', hG', E'⟩ := replay_kit hK T' B hnd hpure hP' hcov' F' hF'
  have inB : ∀ k ∈ B, k.key ∈ T.keys ∨ k.key ∈ T'.keys := fun k hk => by
    rcases TestBasisProofs.unionBasis_mem.mp hk with h | h
    · exact .inl (by rw [TestBasisProofs.keys_tkeys]; exact List.mem_map_of_mem h)
    · exact .inr (by rw [TestBasisProofs.keys_tkeys]; exact List.mem_map_of_mem h)
  have fresh : ∀ k ∈ B, k.key ∉ P.keys := fun k hk => by
    rcases inB k hk with h | h
    · exact hA _ h
    · exact hA' _ h
  have hN : NodesLe rk d (basisTree B (BoundCtx.Renaming.id Γ)) :=
    nodesLe_basis B (fun k hk => (inB k hk).elim (hr _) (hr' _)) _
  have hk : (basisTree B (BoundCtx.Renaming.id Γ)).KeysOK pe P :=
    TestBasisProofs.keysOK_basis B _ (fun _ _ h => h) P.keys P
      (by rw [List.map_congr_left (fun q _ => TwoSegProofs.query_rename_id q)]; simp) hnd fresh hpure
  have R := ReplyQueryProofs.choiceRuns_of_abortEquiv (T.derivation (.id Γ) (T.toFillL K F))
    (gDeriv K _ G) (.equiv E)
  have R' := ReplyQueryProofs.choiceRuns_of_abortEquiv (T'.derivation (.id Γ) (T'.toFillL K F'))
    (gDeriv K _ G') (.equiv E')
  have core := g_reflect hps hR P _ G G' hd hI hN hk hG hG'
    (fun ch htot ρ sep hc => (R ch htot ρ sep).symm.trans ((h ch htot ρ sep hc).trans (R' ch htot ρ sep)))
  have N : AbortEquiv pe Γ₀ Γ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Γ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

/-- **Ranked request steps reflect.** At depth `d`, the next segments'
keys avoid every pin: rank `d + 1` exceeds them all, and a key mentioning
the reply is never a weakened pin. -/
theorem reflects_step (hps : PureSum (α := α) (Φ := Φ) pe) {d : Nat} {K : LeafKit Φ C}
    (hK : Lawful K) (hR : ReflectsAt rk pe (d + 1) K) :
    ReflectsAt rk pe d (stepKit pe (RankOK rk (d + 1)) K) := by
  intro n Γ P hd hI L L' hL hL' h
  rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
  · obtain ⟨g, a, next, fill⟩ := L
    obtain ⟨g', a', next', fill'⟩ := L'
    have htot0 : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
      fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
    obtain ⟨ch', htot', hc, -⟩ := build P hd _ htot0 ρ sep
    have run := h ch' htot' ρ sep hc
    change mrun _ (.let₁ (.op (f := g) a.derivation) (next.derivation _ _)) ρ =
      mrun _ (.let₁ (.op (f := g') a'.derivation) (next'.derivation _ _)) ρ at run
    rw [ReplyQueryProofs.mrun_request hL.1, ReplyQueryProofs.mrun_request hL'.1] at run
    have mine := (MixedProofs.request_log_one (f := g)
      (x := (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ)
      (k := fun y => mrun (choiceModel pe ch') (next.derivation (.id _) (next.toFillL K fill))
        (ρ.snoc y))
      (r := .error ⟨g, (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ⟩)).mpr rfl
    rw [run, MixedProofs.request_log_one] at mine
    obtain ⟨hg, hx⟩ := CCall.mk.inj (Except.error.inj mine)
    subst hg
    have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
    subst ha
    have avoid : ∀ {m : Nat} {Θ : BoundCtx (Ty α) m}
        (T : TestTree Φ (Γ.snoc (instrTrg (τ := Ty α) g)) Θ), (∀ k ∈ T.keys, RankOK rk (d + 1) k) →
        ∀ k ∈ T.keys, k ∉ (P.req (instrTrg (τ := Ty α) g)).keys := by
      intro _ _ T hT k hk hm
      rcases (hT k hk).2 with h1 | h1
      · have := pinsLe_req hI _ k hm
        omega
      · exact TwoSegProofs.usesTop_avoids P _ h1 hm
    have child := basis_path_reflect hps hK hR (P.req _)
      (show Distinct (P.req (instrTrg (τ := Ty α) g)) from hd)
      (pinsLe_mono (pinsLe_req hI _) (Nat.le_succ d)) next next' fill fill' hL.2.1 hL'.2.1
      hL.2.2.2 hL'.2.2.2 (fun k hk => (hL.2.2.1 k hk).1) (fun k hk => (hL'.2.2.1 k hk).1)
      (avoid next hL.2.2.1) (avoid next' hL'.2.2.1) (by
        intro ch htot ρ' sep' hc'
        have run' := h ch htot (tail ρ') (separated_tail sep') hc'
        change mrun _ (.let₁ (.op (f := g) a.derivation) (next.derivation _ _)) (tail ρ') =
          mrun _ (.let₁ (.op (f := g) a.derivation) (next'.derivation _ _)) (tail ρ') at run'
        rw [ReplyQueryProofs.mrun_request hL.1, ReplyQueryProofs.mrun_request hL.1] at run'
        rw [env_snoc_eta ρ']
        exact ReplyQueryProofs.pending_cancel run' (ρ' 0))
    exact ReplyQueryProofs.request_congr a child
  · exact DeadReplyProofs.dead_collapse hdead ((stepKit pe (RankOK rk (d + 1)) K).deriv L)
      ((stepKit pe (RankOK rk (d + 1)) K).deriv L')

/-- **Return against request step.** -/
theorem cross_ret_step (hps : PureSum (α := α) (Φ := Φ) pe)
    (KO : {n : Nat} → {Δ : BoundCtx (Ty α) (n + 1)} → Query Φ Δ → Prop) (K : LeafKit Φ C) :
    Cross pe (retKit (Φ := Φ) (C := C) pe) (stepKit pe KO K) := by
  intro n Γ P hd x L hx hL h
  rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
  · have htot0 : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
      fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
    obtain ⟨ch', htot', hc, -⟩ := build P hd _ htot0 ρ sep
    have run := h ch' htot' ρ sep hc
    change mrun _ x.deriv ρ =
      mrun _ (.let₁ (.op (f := L.g) L.a.derivation) (L.next.derivation _ _)) ρ at run
    rw [ReplyQueryProofs.mrun_request hL.1] at run
    obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (ch := ch') x.deriv hx.1 hx.2 ρ
    rw [hv] at run
    exact absurd run SpineAlignProofs.pure_ne_pending
  · exact DeadReplyProofs.dead_collapse hdead x.deriv ((stepKit pe KO K).deriv L)

theorem reflects_or {d : Nat} {K₁ K₂ : LeafKit Φ C} (h₁ : ReflectsAt rk pe d K₁)
    (h₂ : ReflectsAt rk pe d K₂) (hc : Cross pe K₁ K₂) : ReflectsAt rk pe d (orKit K₁ K₂) := by
  intro n Γ P hd hI x y hx hy h
  match x, y, hx, hy with
  | .inl x, .inl y, hx, hy => exact h₁ P hd hI x y hx hy h
  | .inr x, .inr y, hx, hy => exact h₂ P hd hI x y hx hy h
  | .inl x, .inr y, hx, hy => exact hc P hd x y hx hy h
  | .inr x, .inl y, hx, hy =>
    exact AbortEquiv.symm (hc P hd y x hy hx (fun ch htot ρ sep hcp => (h ch htot ρ sep hcp).symm))

variable (rk) in
theorem reflects_phase (hps : PureSum (α := α) (Φ := Φ) pe) :
    (d k : Nat) → ReflectsAt rk pe d (phaseKit (Φ := Φ) (C := C) pe rk d k)
  | _, 0 => fun P hd _ => RaggedProofs.reflects_ret hps P hd
  | d, k + 1 => reflects_or (fun P hd _ => RaggedProofs.reflects_ret hps P hd)
      (reflects_step hps (lawful_phase rk (d + 1) k) (reflects_phase hps (d + 1) k))
      (cross_ret_step hps _ _)

variable (rk) in
/-- **Completeness at a common bound.** -/
theorem phase_iff_at (hps : PureSum (α := α) (Φ := Φ) pe) (d k : Nat) {e : Nat}
    {Δ : BoundCtx (Ty α) e} (T T' : TestTree Φ Δ Δ) (F : T.LFill (phaseKit (C := C) pe rk d k))
    (F' : T'.LFill (phaseKit (C := C) pe rk d k)) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hr : ∀ q ∈ T.keys, rk q.op ≤ d) (hr' : ∀ q ∈ T'.keys, rk q.op ≤ d)
    (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (.id Δ) (T.toFillL _ F)) (T'.term (.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (.id Δ) (T.toFillL _ F))
        (T'.derivation (.id Δ) (T'.toFillL _ F')) :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h =>
    basis_path_reflect hps (lawful_phase rk d k) (reflects_phase rk hps d k) .root
      (show Distinct (TreePath.root (Φ := Φ) (Δ := Δ)) from trivial) (fun _ h => by cases h)
      T T' F F' hP hP' hF hF' hr hr' (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Reflect

section Lift

variable {d₀ : Nat} {Δ : BoundCtx (Ty α) d₀}

theorem step_congr {KO KO' : {n : Nat} → {Δ : BoundCtx (Ty α) (n + 1)} → Query Φ Δ → Prop}
    {K K' : LeafKit Φ C} {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g))
    (next : TestTree Φ (Γ.snoc (instrTrg (τ := Ty α) g)) (Γ.snoc (instrTrg (τ := Ty α) g)))
    (F : next.LFill K) (F' : next.LFill K') (h : next.toFillL K F = next.toFillL K' F') :
    (⟨(stepKit pe KO K).term ⟨g, a, next, F⟩, (stepKit pe KO K).deriv ⟨g, a, next, F⟩⟩ :
        LeafBody Φ Γ C) =
      ⟨(stepKit pe KO' K').term ⟨g, a, next, F'⟩, (stepKit pe KO' K').deriv ⟨g, a, next, F'⟩⟩ := by
  change (⟨.let₁ (.op g a.term) (next.term (.id _) (next.toFillL K F)),
      .let₁ (.op (f := g) a.derivation) (next.derivation (.id _) (next.toFillL K F))⟩ :
        LeafBody Φ Γ C) =
    ⟨.let₁ (.op g a.term) (next.term (.id _) (next.toFillL K' F')),
      .let₁ (.op (f := g) a.derivation) (next.derivation (.id _) (next.toFillL K' F'))⟩
  rw [h]

/-- Lifting keeps the body and the derivation. -/
theorem lift_body : (d k : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (x : (phaseKit (Φ := Φ) (C := C) pe rk d k).Leaf Γ) →
    (⟨(phaseKit pe rk d (k + 1)).term (liftPhase pe rk d k x),
        (phaseKit pe rk d (k + 1)).deriv (liftPhase pe rk d k x)⟩ : LeafBody Φ Γ C) =
      ⟨(phaseKit pe rk d k).term x, (phaseKit pe rk d k).deriv x⟩
  | _, 0, _, _, _ => rfl
  | _, _ + 1, _, _, .inl _ => rfl
  | d, k + 1, _, _, .inr L =>
    step_congr (pe := pe) (KO := RankOK rk (d + 1)) (KO' := RankOK rk (d + 1))
      (K := phaseKit pe rk (d + 1) (k + 1)) (K' := phaseKit pe rk (d + 1) k)
      L.g L.a L.next _ L.fill
      (RaggedProofs.toFillL_map (liftPhase pe rk (d + 1) k) (lift_body (d + 1) k) L.next L.fill)

/-- Lifting keeps `ok`. -/
theorem lift_ok : (d k : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (x : (phaseKit (Φ := Φ) (C := C) pe rk d k).Leaf Γ) → (phaseKit pe rk d k).ok x →
      (phaseKit pe rk d (k + 1)).ok (liftPhase pe rk d k x)
  | _, 0, _, _, _, h => h
  | _, _ + 1, _, _, .inl _, h => h
  | d, k + 1, _, _, .inr L, h =>
    ⟨h.1, h.2.1, h.2.2.1,
      RaggedProofs.mapLeaves_ok (liftPhase pe rk (d + 1) k) (lift_ok (d + 1) k) L.next L.fill
        h.2.2.2⟩

theorem exists_lift (d : Nat) {k m : Nat} (hkm : k ≤ m) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (T : TestTree Φ Δ Γ) (F : T.LFill (phaseKit (C := C) pe rk d k)) (hF : T.LOK _ F) :
    ∃ G : T.LFill (phaseKit (C := C) pe rk d m), T.toFillL _ G = T.toFillL _ F ∧ T.LOK _ G := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨F, rfl, hF⟩
  | succ m _ ih =>
    obtain ⟨G, hG, hok⟩ := ih
    exact ⟨T.mapLeaves (liftPhase pe rk d m) G,
      (RaggedProofs.toFillL_map _ (lift_body rk d m) T G).trans hG,
      RaggedProofs.mapLeaves_ok _ (lift_ok rk d m) T G hok⟩

/-- **Completeness for ranked phases, at different bounds.** -/
theorem phase_iff (hps : PureSum (α := α) (Φ := Φ) pe) (d k k' : Nat) (T T' : TestTree Φ Δ Δ)
    (F : T.LFill (phaseKit (C := C) pe rk d k)) (F' : T'.LFill (phaseKit (C := C) pe rk d k'))
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hr : ∀ q ∈ T.keys, rk q.op ≤ d) (hr' : ∀ q ∈ T'.keys, rk q.op ≤ d)
    (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (.id Δ) (T.toFillL _ F)) (T'.term (.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (.id Δ) (T.toFillL _ F))
        (T'.derivation (.id Δ) (T'.toFillL _ F')) := by
  obtain ⟨G, hG, hGok⟩ := exists_lift rk d (Nat.le_max_left k k') T F hF
  obtain ⟨G', hG', hGok'⟩ := exists_lift rk d (Nat.le_max_right k k') T' F' hF'
  rw [← hG, ← hG']
  exact phase_iff_at rk hps d _ T T' G G' hP hP' hr hr' hGok hGok'

end Lift

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PhaseProofs
