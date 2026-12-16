module

public import Silmaril.SSA.LocalDivergence.Relay.Hidden.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! Preserving secrecy through steps and moves in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs
open Nom Pool SepAlg
open scoped ProdAlg

variable {X : Type} {σ τ : Config X} {t x : ℤ} {D D' B N : Finset ℤ} {p g : PartR} {c : Code X}

private theorem erased_rel (σ : Config X) : PRel (fun _ _ => True) Eq σ (eraseTrees σ) where
  tbl := rfl
  rest := rfl
  tok := rfl
  pool t := by
    cases h : σ.pool.val t with
    | none => exact .inl ⟨rfl, by simp [eraseTrees, h]⟩
    | some e => exact .inr ⟨e, (⊥, e.2), rfl, by simp [eraseTrees, h], trivial, rfl⟩
  out t := by
    cases h : σ.out.val t with
    | none => exact .inl ⟨rfl, h⟩
    | some e => exact .inr ⟨e, e, rfl, h, rfl, rfl⟩

private theorem erased_eq (hr : PRel (fun _ _ => True) Eq σ τ) :
    eraseTrees σ = eraseTrees τ := by
  unfold eraseTrees
  rw [hr.tbl, hr.rest, hr.tok]
  congr 1
  · apply FMap.ext_val
    funext i
    rcases hr.pool i with ⟨e, e'⟩ | ⟨a, b, e, e', _, hp⟩
    · simp [e, e']
    · simp [e, e', hp]
  · apply FMap.ext_val
    funext i
    rcases hr.out i with ⟨e, e'⟩ | ⟨a, b, e, e', hv, hp⟩
    · rw [e, e']
    · rw [e, e', Prod.ext hv hp.symm]

variable [Nominal ℤ X]

private theorem smul_eraseTrees (π : FinPerm ℤ) (σ : Config X) :
    π • eraseTrees σ = eraseTrees (π • σ) := by
  obtain ⟨T, m, k, o, p⟩ := σ
  unfold eraseTrees
  rw [Cfg.smul_mk, Cfg.smul_mk]
  congr 1
  apply FMap.ext_val
  funext i
  simp only [FMap.smul_val, FMap.val_mapVal]
  cases m.val (π⁻¹ i) <;> simp [Tree.smul_bot]

theorem supports_eraseTrees (h : Supports (↑D : Set ℤ) σ) :
    Supports (↑D : Set ℤ) (eraseTrees σ) :=
  fun π hπ => (smul_eraseTrees π σ).trans (congrArg eraseTrees (h π hπ))

theorem hidden_setThr (h : Hidden x D σ) (ht : t ∈ D.erase x) (hp : supp p ⊆ D.erase x) :
    Hidden x D (σ.setThr t c p) := by
  have he := (erased_rel σ).setThr t (c := c) (c' := ⊥) trivial p
  unfold Hidden
  rw [erased_eq he]
  exact supports_eraseTrees (Cfg.supports_setThr h ht (fun π _ => Tree.smul_bot π)
    (supports_iff_supp.mpr hp))

theorem hidden_noCredential (h : Hidden x D σ) {ℓ : ℤ} {e : LockE PartR} :
    σ.lk.val ℓ ≠ some (Formula.credential (.inr x), e) := by
  intro he
  have sub := (Tbl.supports_lk (Cfg.supports_tbl h) he).2.1
  simp at sub

omit [Nominal ℤ X] in
private theorem erase_move {g' : PartR} {l : MvLbl ℤ World Formula X}
    (hm : Move sem σ g l τ g') : Move sem (eraseTrees σ) g l (eraseTrees τ) g' := by
  cases hm with
  | quiet e => exact .quiet e
  | node he hd => exact .node he hd
  | cont hv hj hj' => exact .cont hv hj hj'

/-- Old visible names and freshly made names are still visible. -/
private theorem visible_made (hx : x ∈ D) (hd : Disjoint B D) (hB : B ⊆ N) :
    D.erase x ∪ B ⊆ (D ∪ N).erase x := by
  refine Finset.union_subset (Finset.erase_subset_erase _ Finset.subset_union_left) ?_
  intro a ha
  exact Finset.mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp hd ha (e ▸ hx),
    Finset.mem_union_right D (hB ha)⟩

theorem hidden_move {E : Env ℤ World Formula X} [MulAction (FinPerm ℤ) E.Q]
    {q q' : E.Q} {acc : Bool} (h : Hidden x D σ) (hx : x ∈ D)
    (he : E.Named (D.erase x)) (hq : Supports (↑(D.erase x) : Set ℤ) q)
    (hm : (sys engine sem E).move (D, σ, q) acc (D', τ, q')) :
    Hidden x D' τ ∧ E.Named (D'.erase x) ∧ Supports (↑(D'.erase x) : Set ℤ) q' := by
  cases hm with
  | @mk _ _ _ _ _ _ N _ z _ hm hv _ hd =>
    have hk : Known E (D.erase x) (eraseTrees σ) q := ⟨he, h, hq⟩
    have hmade := hk.made hm (erase_move hv)
    have hnew := visible_made hx (Disjoint.mono_right Finset.subset_union_left hd)
      (he.known _ _ _ _ _ _ hm)
    have hK : Known E ((D ∪ N ∪ supp z.1).erase x) (eraseTrees τ) q' :=
      hmade.mono (hnew.trans (Finset.erase_subset_erase _ Finset.subset_union_left))
    exact ⟨hK.pool, hK.env, hK.state⟩

theorem hidden_thread (h : Hidden x D σ) (ht : σ.pool.val t = some (c, p)) :
    t ∈ D.erase x ∧ supp p ⊆ D.erase x := by
  have e : (eraseTrees σ).pool.val t = some (⊥, p) := by simp [eraseTrees, ht]
  obtain ⟨hi, _, hp⟩ := Cfg.supports_thr h e
  exact ⟨hi, hp⟩

/-- The root can be retained with no continuation. -/
private theorem supported_head (h : RootSupported D c) :
    ∃ d : Code X, Head (fun _ _ => True) Eq c d ∧ Supports (↑D : Set ℤ) d := by
  cases h with
  | @ret v hv =>
    exact ⟨Tree.ret v, .ret rfl, fun π hπ => by rw [Tree.smul_ret, hv π hπ]⟩
  | @node a κ ha =>
    refine ⟨Tree.node a (fun _ => ⊥), .node (fun _ => trivial), ?_⟩
    intro π hπ
    simp only [Tree.smul_node, Tree.smul_bot]
    exact congrArg (fun b => Tree.node b (fun _ => (⊥ : Code X))) (ha π hπ)

/-- A base action can show only names of its argument and input world or newly bound names. -/
private theorem base_names {k : sig.Kind} {v : sig.Arg k} {b : sig.Ret k} {w w' : World}
    (ha : Supports (↑D : Set ℤ) v) (hw : supp w ⊆ D)
    (hs : engine.ActStep ⟨k, v⟩ w B b w') : supp (b, w') ⊆ D ∪ B := by
  obtain ⟨O, hO, ho, _⟩ := hs
  have h := noInvent _ _ _ hO _ ho
  rw [Res.supp_mk] at h
  have hv : supp (⟨k, v⟩ : sig.Act) ⊆ D :=
    supp_subset (fun π hπ => congrArg (ActSig.Act.mk k) (ha π hπ))
  intro a ha'
  by_cases hb : a ∈ B
  · exact Finset.mem_union_right D hb
  · exact Finset.mem_union_left B (Finset.union_subset hv hw (h (Finset.mem_sdiff.mpr ⟨ha', hb⟩)))

private theorem step_names (hs : Step engine sem σ g t B N τ) (hσ : Supports (↑D : Set ℤ) σ)
    (hg : supp g ⊆ D) : N ⊆ D ∪ B := by
  cases hs with
  | base ht he hj ha _ =>
    have hi := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
    have hz := BigJoin.of_take hi he (by rw [Cfg.part_thr_of ht]; exact hj)
    have hp := Cfg.supports_prod hσ (supports_iff_supp.mpr hg) hz
    have hw := supp_subset (t := D) fun π hπ => congrArg Prod.fst (hp π hπ)
    have hv := Tree.supports_node_arg (Cfg.supports_thr hσ ht).2.1
    exact Finset.union_subset (hw.trans Finset.subset_union_left) (base_names hv hw ha)
  | fork | newlock => exact Finset.subset_union_right
  | stop | stopRest | ret | detach | release => exact Finset.empty_subset _
  | join _ ha | acquire _ ha | destroy _ ha =>
    exact (ha.given_subset (Cfg.supports_tbl hσ)).trans Finset.subset_union_left

/-- Replay the same step with all unrelated trees erased and only the
scheduled root retained. The calculus preserves parts and outbox values. -/
theorem hidden_step (h : Hidden x D σ) (hx : x ∈ D) (hg : supp g ⊆ D.erase x)
    (hs : Step engine sem σ g t B N τ) (hB : Disjoint B D)
    (ht : σ.pool.val t = some (c, p)) (hc : RootSupported (D.erase x) c) :
    Hidden x (D ∪ N) τ := by
  obtain ⟨d, hd, hsup⟩ := supported_head hc
  have hr := (erased_rel σ).setThr t (c := c) (c' := d) trivial p
  rw [Cfg.setThr_self ht] at hr
  obtain ⟨τ', hs', hr'⟩ := Step.rel hr hs (by
    intro c' d' p' e e' _
    rw [ht] at e
    have e'' : ((eraseTrees σ).setThr t d p).pool.val t = some (d, p) := by simp [Cfg.setThr]
    rw [e''] at e'
    rw [← (Prod.mk.inj (Option.some.inj e)).1, ← (Prod.mk.inj (Option.some.inj e')).1]
    exact hd)
  obtain ⟨hi, hp⟩ := hidden_thread h ht
  have hσ := Cfg.supports_setThr h hi hsup (supports_iff_supp.mpr hp)
  have hv := visible_made hx hB hs.made_subset
  have hN := (step_names hs' hσ hg).trans hv
  have hnew := Finset.union_subset (Finset.subset_union_left.trans hv) hN
  unfold Hidden
  rw [erased_eq hr']
  exact supports_eraseTrees ((hs'.supports w1 hσ).mono (Finset.coe_subset.mpr hnew))

end SSA.LocalDivergence.Relay.Proofs
