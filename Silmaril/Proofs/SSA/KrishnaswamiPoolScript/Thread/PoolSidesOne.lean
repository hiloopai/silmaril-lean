module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolSidesOne.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesOne.lean
   Revision 289d585a765bc1737371ed5ef57352dee26cf747. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool.Proofs

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable {sem : Fml → Set (Part 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem disjoint_grow {x NB NB' D : Finset 𝔸} (hN : ∀ b ∈ NB', b ∈ NB ∨ b ∉ D) (hx : x ⊆ D)
    (h : Disjoint x NB) : Disjoint x NB' :=
  Finset.disjoint_left.2 fun b hb hb' =>
    (hN b hb').elim (Finset.disjoint_left.1 h hb) fun h' => h' (hx hb)

omit [NomSepAlg 𝔸 W] in
theorem TokNamed.tk_sub (hF : TokNamed sem) {φ : Fml} {r : Part 𝔸 W Fml} (hr : r ∈ sem φ) :
    tk r ⊆ supp φ :=
  (tk_subset_supp r).trans (hF φ r hr)

theorem TAct.lk_of {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (hl : T'.lk.val n = some (φ, e)) :
    (∃ e₀, T.lk.val n = some (φ, e₀)) ∨ (n ∈ l.made ∧ ∃ pR ∈ sem φ, tk pR ⊆ tk p) := by
  cases h with
  | fork a Q hn hj => exact Or.inl ⟨e, hl⟩
  | stop a Q pq ht hq hj => exact Or.inl ⟨e, hl⟩
  | join a Q pq hj ht hj' => exact Or.inl ⟨e, hl⟩
  | detach a Q e' hj hemp ht he => exact Or.inl ⟨e, hl⟩
  | newlock ℓ R pR hP hn hR hj hj' =>
    rcases FMap.val_insert_eq_some hl with h1 | ⟨rfl, h2⟩
    · exact Or.inl ⟨e, h1⟩
    · obtain rfl := (Prod.mk.inj h2).1
      exact Or.inr ⟨Finset.mem_singleton_self _, pR, hR, tk_subset_left hj⟩
  | acquire ℓ cl r hheld hj ht hj₁ hj' =>
    rcases FMap.val_insert_eq_some hl with h1 | ⟨rfl, h2⟩
    · exact Or.inl ⟨e, h1⟩
    · obtain rfl := (Prod.mk.inj h2).1
      exact Or.inl ⟨_, ht⟩
  | release ℓ cl pR hheld hj ht hR hj₁ hj' =>
    rcases FMap.val_insert_eq_some hl with h1 | ⟨rfl, h2⟩
    · exact Or.inl ⟨e, h1⟩
    · obtain rfl := (Prod.mk.inj h2).1
      exact Or.inl ⟨_, ht⟩
  | destroy ℓ R r hj ht hj' => exact Or.inl ⟨e, FMap.val_erase_eq_some hl⟩

theorem TAct.th_of {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {n : 𝔸} {φ : Fml} {e : ThrE (Part 𝔸 W Fml)}
    (hl : T'.th.val n = some (φ, e)) :
    T.th.val n = some (φ, e) ∨ (l = .fork n φ ∧ e = .running) ∨
      (∃ pq, l = .stop n pq ∧ e = .stopped pq ∧ T.th.val n = some (φ, .running) ∧ pq ∈ sem φ ∧
        tk pq ⊆ tk p) := by
  cases h with
  | fork a Q hn hj =>
    rcases FMap.val_insert_eq_some hl with h1 | ⟨rfl, h2⟩
    · exact Or.inl h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | stop a Q pq ht hq hj =>
    rcases FMap.val_insert_eq_some hl with h1 | ⟨rfl, h2⟩
    · exact Or.inl h1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact Or.inr (Or.inr ⟨pq, rfl, rfl, ht, hq, tk_subset_left hj⟩)
  | join a Q pq hj ht hj' => exact Or.inl (FMap.val_erase_eq_some hl)
  | detach a Q e' hj hemp ht he => exact Or.inl (FMap.val_erase_eq_some hl)
  | newlock ℓ R pR hP hn hR hj hj' => exact Or.inl hl
  | acquire ℓ cl r hheld hj ht hj₁ hj' => exact Or.inl hl
  | release ℓ cl pR hheld hj ht hR hj₁ hj' => exact Or.inl hl
  | destroy ℓ R r hj ht hj' => exact Or.inl hl

theorem TAct.tk_one {NB : Finset 𝔸} {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hp : Disjoint (tk p) NB) (hmade : Disjoint l.made NB)
    (hkeep : ∀ n φ r, T.Keeps n φ r → n ∉ NB → Disjoint (tk r) NB) : Disjoint (tk p') NB := by
  cases h with
  | fork a Q hn hj =>
    simp only [Lbl.made] at hmade
    rw [tk_join hj, tk_hdl]
    exact Finset.disjoint_union_left.2 ⟨hp, hmade⟩
  | stop a Q pq ht hq hj => exact hp.mono_left (tk_subset_right hj)
  | join a Q pq hj ht hj' =>
    have ha : a ∉ NB := Finset.disjoint_left.1 hp (by
      rw [tk_join hj, tk_hdl]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self a))
    rw [tk_join hj']
    exact Finset.disjoint_union_left.2
      ⟨hp.mono_left (tk_subset_left hj), hkeep a Q pq (Or.inr ht) ha⟩
  | detach a Q e hj hemp ht he => exact hp.mono_left (tk_subset_left hj)
  | newlock ℓ R pR hP hn hR hj hj' =>
    simp only [Lbl.made] at hmade
    rw [tk_join hj', tk_cell]
    exact Finset.disjoint_union_left.2 ⟨hp.mono_left (tk_subset_right hj), hmade⟩
  | acquire ℓ cl r hheld hj ht hj₁ hj' =>
    have hℓ : ℓ ∉ NB := Finset.disjoint_left.1 hp (by
      rw [tk_join hj, tk_cell]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ))
    rw [tk_join hj', tk_join hj₁, tk_cell]
    exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hp.mono_left (tk_subset_left hj), Finset.disjoint_singleton_left.2 hℓ⟩,
      hkeep ℓ cl.fml r (Or.inl ht) hℓ⟩
  | release ℓ cl pR hheld hj ht hR hj₁ hj' =>
    have hℓ : ℓ ∉ NB := Finset.disjoint_left.1 hp (by
      rw [tk_join hj, tk_cell]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ))
    rw [tk_join hj', tk_cell]
    exact Finset.disjoint_union_left.2
      ⟨(hp.mono_left (tk_subset_left hj)).mono_left (tk_subset_right hj₁),
        Finset.disjoint_singleton_left.2 hℓ⟩
  | destroy ℓ R r hj ht hj' =>
    have hℓ : ℓ ∉ NB := Finset.disjoint_left.1 hp (by
      rw [tk_join hj, tk_cell]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self ℓ))
    rw [tk_join hj']
    exact Finset.disjoint_union_left.2
      ⟨hp.mono_left (tk_subset_left hj), hkeep ℓ R r (Or.inl ht) hℓ⟩

theorem EAct.lk_of {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (hl : T'.lk.val n = some (φ, e)) : (∃ e₀, T.lk.val n = some (φ, e₀)) ∨ n ∈ l.made := by
  cases h with
  | fork a Q hact hj => exact (TAct.lk_of hact hl).imp id And.left
  | stop a Q pq hj ht hact => exact (TAct.lk_of hact hl).imp id And.left
  | gone a Q pq hj ht hq => exact Or.inl ⟨e, hl⟩
  | node hpl hact => exact (TAct.lk_of hact hl).imp id And.left

theorem EAct.th_of {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') {n : 𝔸} {φ : Fml} {e : ThrE (Part 𝔸 W Fml)}
    (hl : T'.th.val n = some (φ, e)) :
    T.th.val n = some (φ, e) ∨ n ∈ l.made ∨
      (T.th.val n = some (φ, .running) ∧ ∃ g₁, Join g₁ (runTok W n φ) g) := by
  cases h with
  | fork a Q hact hj =>
    rcases TAct.th_of hact hl with h0 | ⟨e1, -⟩ | ⟨pq, e1, -⟩
    · exact Or.inl h0
    · cases e1
      exact Or.inr (Or.inl (Finset.mem_singleton_self _))
    · cases e1
  | stop a Q pq hj ht hact =>
    rcases TAct.th_of hact hl with h0 | ⟨e1, -⟩ | ⟨pq', e1, -, h0, -⟩
    · exact Or.inl h0
    · cases e1
    · cases e1
      rw [ht] at h0
      obtain rfl := (Prod.mk.inj (Option.some.inj h0)).1
      exact Or.inr (Or.inr ⟨ht, _, hj⟩)
  | gone a Q pq hj ht hq => exact Or.inl hl
  | node hpl hact =>
    rcases TAct.th_of hact hl with h0 | ⟨e1, -⟩ | ⟨pq, e1, -⟩
    · exact Or.inl h0
    · subst e1
      exact hpl.elim
    · subst e1
      exact hpl.elim

theorem FitsAt.no_env_run {σ : Cfg 𝔸 S W Fml X} {g z g₁ : Part 𝔸 W Fml} {a : 𝔸} {Q Q' : Fml}
    (hFit : FitsAt sem σ g z) (hj : Join g₁ (runTok W a Q) g) (htok : σ.tok.val a = some Q') :
    False := by
  obtain ⟨r, hr, hjr⟩ := hFit.prod.take (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some htok))
  rw [Cfg.part_tok_of htok] at hjr
  have er := join_runTok_eq hjr
  obtain ⟨r', -, hj'⟩ := hr.take (Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩)
  have hj'' : Join g r' r := hj'
  have h1 : r.2.2.2.val a = some ⟨Q⟩ :=
    runTok_sub (Sub.trans ⟨g₁, hj⟩ ⟨r', join_comm hj''⟩)
  rw [er] at h1
  have h2 : (z.2.2.2.erase a).val a = some ⟨Q⟩ := h1
  rw [FMap.val_erase_self] at h2
  cases h2

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {E : _root_.SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D₀ A NB D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q}

theorem SidesOne.init (hK : Known E D σ q) (hA : A ⊆ D) : SidesOne sem E D A ∅ (D, σ, q) where
  known := hK
  d₀ := Finset.Subset.refl _
  a := hA
  nb := Finset.empty_subset _
  nbD := Finset.disjoint_empty_left _
  aNB := Finset.disjoint_empty_right _
  out t ht := by
    obtain ⟨⟨x, r⟩, e⟩ := FMap.mem_dom_iff.1 ht
    exact (Cfg.supports_out hK.pool e).1
  thrA _ _ _ _ _ := Finset.disjoint_empty_right _
  lkF _ _ _ _ _ _ _ := Finset.disjoint_empty_right _
  thF _ _ _ _ _ := Or.inl fun _ _ => Finset.disjoint_empty_right _

theorem Known.supp_lk (hK : Known E D σ q) {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (h : σ.lk.val n = some (φ, e)) : supp φ ⊆ D :=
  (Tbl.supports_lk (Cfg.supports_tbl hK.pool) h).2.1

theorem Known.supp_th (hK : Known E D σ q) {n : 𝔸} {φ : Fml} {e : ThrE (Part 𝔸 W Fml)}
    (h : σ.th.val n = some (φ, e)) : supp φ ⊆ D :=
  (Tbl.supports_th (Cfg.supports_tbl hK.pool) h).2.1

theorem SidesOne.frame (hF : TokNamed sem) {A' NB' : Finset 𝔸}
    (h : SidesOne sem E D₀ A NB (D, σ, q)) (hK : Known E D' σ' q') (hD : D ⊆ D')
    (hAs : A ⊆ A') (hNs : NB ⊆ NB') (hA' : A' ⊆ D') (hNB' : NB' ⊆ D')
    (hAf : ∀ a ∈ A', a ∈ A ∨ a ∉ D) (hNf : ∀ b ∈ NB', b ∈ NB ∨ b ∉ D)
    (hAN : Disjoint A' NB') (hout : σ'.out.dom ⊆ D₀)
    (hpool : ∀ t c' p', σ'.pool.val t = some (c', p') → t ∈ A' →
      (∃ c p, σ.pool.val t = some (c, p) ∧ tk p' ⊆ tk p) ∨ Disjoint (tk p') NB')
    (hlk : ∀ n φ e, σ'.lk.val n = some (φ, e) → n ∉ NB' →
      (∃ e₀, σ.lk.val n = some (φ, e₀)) ∨ ∀ r ∈ sem φ, Disjoint (tk r) NB')
    (hth : ∀ n φ e, σ'.th.val n = some (φ, e) → n ∉ NB' →
      (σ.th.val n = some (φ, e) ∧ (σ.tok.val n ≠ none → σ'.tok.val n ≠ none)) ∨
        (∀ r ∈ sem φ, Disjoint (tk r) NB') ∨
          (n ∉ D₀ ∧ n ∈ A' ∧ σ'.tok.val n ≠ none ∧ e = .running)) :
    SidesOne sem E D₀ A' NB' (D', σ', q') where
  known := hK
  d₀ := h.d₀.trans hD
  a := hA'
  nb := hNB'
  nbD := Finset.disjoint_left.2 fun b hb hb' =>
    (hNf b hb).elim (fun h1 => Finset.disjoint_left.1 h.nbD h1 hb') fun h1 => h1 (h.d₀ hb')
  aNB := hAN
  out := hout
  thrA t c' p' e htA := by
    rcases hpool t c' p' e htA with ⟨c, p, e₀, hsub⟩ | h1
    · have htA' : t ∈ A :=
        (hAf t htA).elim id fun h1 => (h1 (Cfg.supports_thr h.known.pool e₀).1).elim
      exact disjoint_grow hNf (hsub.trans (h.known.tk_thr e₀))
        ((h.thrA t c p e₀ htA').mono_left hsub)
    · exact h1
  lkF n φ e hl hn := by
    rcases hlk n φ e hl hn with ⟨e₀, h0⟩ | h1
    · intro r hr
      exact disjoint_grow hNf ((TokNamed.tk_sub hF hr).trans (Known.supp_lk h.known h0))
        (h.lkF n φ e₀ h0 (fun h' => hn (hNs h')) r hr)
    · exact h1
  thF n φ e ht hn := by
    rcases hth n φ e ht hn with ⟨h0, htok⟩ | h1 | h1
    · rcases h.thF n φ e h0 (fun h' => hn (hNs h')) with hl | ⟨h1, h2, h3, h4⟩
      · exact Or.inl fun r hr =>
          disjoint_grow hNf ((TokNamed.tk_sub hF hr).trans (Known.supp_th h.known h0)) (hl r hr)
      · exact Or.inr ⟨h1, hAs h2, htok h3, h4⟩
    · exact Or.inl h1
    · exact Or.inr h1

theorem SidesOne.both (hF : TokNamed sem) {Bm : Finset 𝔸} (h : SidesOne sem E D₀ A NB (D, σ, q))
    (hK : Known E D' σ' q') (hD : D ⊆ D') (hBm : Disjoint Bm D) (hBm' : Bm ⊆ D')
    (hout : σ'.out.dom ⊆ D₀)
    (hpool : ∀ t c' p', σ'.pool.val t = some (c', p') →
      ∃ c p, σ.pool.val t = some (c, p) ∧ tk p' ⊆ tk p)
    (hlk : ∀ n φ e, σ'.lk.val n = some (φ, e) → ∃ e₀, σ.lk.val n = some (φ, e₀))
    (hth : ∀ n φ e, σ'.th.val n = some (φ, e) → n ∉ NB →
      (σ.th.val n = some (φ, e) ∧ (σ.tok.val n ≠ none → σ'.tok.val n ≠ none)) ∨
        ((∃ e₀, σ.th.val n = some (φ, e₀)) ∧ ∀ r ∈ sem φ, Disjoint (tk r) NB)) :
    SidesOne sem E D₀ (A ∪ Bm) NB (D', σ', q') ∧ SidesOne sem E D₀ A (NB ∪ Bm) (D', σ', q') := by
  have hNf : ∀ b ∈ NB ∪ Bm, b ∈ NB ∨ b ∉ D := fun b hb =>
    (Finset.mem_union.1 hb).imp id fun h1 => Finset.disjoint_left.1 hBm h1
  refine ⟨SidesOne.frame hF h hK hD Finset.subset_union_left (Finset.Subset.refl _)
      (Finset.union_subset (h.a.trans hD) hBm') (h.nb.trans hD)
      (fun a ha => (Finset.mem_union.1 ha).imp id fun h1 => Finset.disjoint_left.1 hBm h1)
      (fun _ hb => Or.inl hb)
      (Finset.disjoint_union_left.2 ⟨h.aNB, hBm.mono_right h.nb⟩) hout
      (fun t c' p' e _ => Or.inl (hpool t c' p' e)) (fun n φ e hl _ => Or.inl (hlk n φ e hl))
      (fun n φ e hn hnB => ?_),
    SidesOne.frame hF h hK hD (Finset.Subset.refl _) Finset.subset_union_left (h.a.trans hD)
      (Finset.union_subset (h.nb.trans hD) hBm') (fun _ ha => Or.inl ha) hNf
      (Finset.disjoint_union_right.2 ⟨h.aNB, (hBm.mono_right h.a).symm⟩) hout
      (fun t c' p' e _ => Or.inl (hpool t c' p' e)) (fun n φ e hl _ => Or.inl (hlk n φ e hl))
      (fun n φ e hn hnB => ?_)⟩
  · rcases hth n φ e hn hnB with h0 | ⟨-, hl⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl hl)
  · rcases hth n φ e hn (fun h' => hnB (Finset.mem_union_left _ h')) with h0 | ⟨⟨e₀, h0⟩, hl⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl fun r hr =>
        disjoint_grow hNf ((TokNamed.tk_sub hF hr).trans (Known.supp_th h.known h0)) (hl r hr))

theorem SidesOne.keeps (h : SidesOne sem E D₀ A NB (D, σ, q)) (hG : σ.toTbl.Good sem) {n : 𝔸}
    {φ : Fml} {r : Part 𝔸 W Fml} (hk : σ.toTbl.Keeps n φ r) (hn : n ∉ NB) :
    Disjoint (tk r) NB := by
  rcases hk with hk | hk
  · exact h.lkF n φ _ hk hn r (hG.free n φ r hk)
  · rcases h.thF n φ _ hk hn with hl | ⟨-, -, -, h4⟩
    · exact hl r (hG.stopped n φ r hk)
    · cases h4

theorem SidesOne.node (hF : TokNamed sem) (hF' : TokSame sem) {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p₀ p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
    {Bm : Finset 𝔸} (h : SidesOne sem E D₀ A NB (D, σ, q)) (hG : σ.toTbl.Good sem)
    (ht : σ.pool.val t = some (c, p₀)) (hsub : tk p ⊆ tk p₀)
    (hact : TAct sem σ.toTbl p l T' p') (hlB : l.made ⊆ Bm) (hBm : Disjoint Bm D)
    (hns : ∀ a pq, l ≠ .stop a pq)
    (hK : Known E D' σ' q) (hD : D ⊆ D') (hBm' : Bm ⊆ D')
    (htbl : σ'.toTbl = T') (hout : σ'.out = σ.out)
    (htok : ∀ n, σ.tok.val n ≠ none → σ'.tok.val n ≠ none)
    (htok' : ∀ a ∈ l.new, σ'.tok.val a ≠ none)
    (hpool : ∀ t' c' p'', σ'.pool.val t' = some (c', p'') →
      (∃ c₁, σ.pool.val t' = some (c₁, p'')) ∨ (t' = t ∧ p'' = p') ∨
        (t' ∈ l.new ∧ tk p'' ⊆ tk p₀)) :
    (t ∈ A → SidesOne sem E D₀ (A ∪ Bm) NB (D', σ', q)) ∧
      (t ∉ A → SidesOne sem E D₀ A (NB ∪ Bm) (D', σ', q)) := by
  have hnew : l.new ⊆ l.made := by cases l <;> simp [Lbl.new, Lbl.made]
  have hl : Disjoint l.made D := hBm.mono_left hlB
  have hout' : σ'.out.dom ⊆ D₀ := by
    rw [hout]
    exact h.out
  subst htbl
  refine ⟨fun htA => ?_, fun htA => ?_⟩
  ·
    have hpt : Disjoint (tk p) NB := (h.thrA t c p₀ ht htA).mono_left hsub
    have hp' : Disjoint (tk p') NB :=
      TAct.tk_one hact hpt (hl.mono_right h.nb) fun n φ r hk hn => SidesOne.keeps h hG hk hn
    refine SidesOne.frame hF h hK hD Finset.subset_union_left (Finset.Subset.refl _)
      (Finset.union_subset (h.a.trans hD) hBm') (h.nb.trans hD)
      (fun a ha => (Finset.mem_union.1 ha).imp id fun h1 => Finset.disjoint_left.1 hBm h1)
      (fun _ hb => Or.inl hb)
      (Finset.disjoint_union_left.2 ⟨h.aNB, hBm.mono_right h.nb⟩) hout'
      (fun t' c' p'' e _ => ?_) (fun n φ e hn _ => ?_) (fun n φ e hn _ => ?_)
    · rcases hpool t' c' p'' e with ⟨c₁, e₁⟩ | ⟨-, e2⟩ | ⟨-, h2⟩
      · exact Or.inl ⟨c₁, p'', e₁, Finset.Subset.refl _⟩
      · rw [e2]
        exact Or.inr hp'
      · exact Or.inr ((h.thrA t c p₀ ht htA).mono_left h2)
    · rcases TAct.lk_of hact hn with h0 | ⟨-, pR, hR, hs⟩
      · exact Or.inl h0
      · refine Or.inr fun r hr => ?_
        rw [hF' φ r pR hr hR]
        exact hpt.mono_left hs
    · rcases TAct.th_of hact hn with h0 | ⟨rfl, rfl⟩ | ⟨pq, e1, -⟩
      · exact Or.inl ⟨h0, htok n⟩
      · have hn' : n ∈ (Lbl.fork n φ : Lbl 𝔸 W Fml).made := Finset.mem_singleton_self n
        have hn'' : n ∈ (Lbl.fork n φ : Lbl 𝔸 W Fml).new := Finset.mem_singleton_self n
        exact Or.inr (Or.inr ⟨fun h1 => Finset.disjoint_left.1 hl hn' (h.d₀ h1),
          Finset.mem_union_right _ (hlB hn'), htok' n hn'', rfl⟩)
      · exact (hns n pq e1).elim
  ·
    refine SidesOne.frame hF h hK hD (Finset.Subset.refl _) Finset.subset_union_left (h.a.trans hD)
      (Finset.union_subset (h.nb.trans hD) hBm') (fun _ ha => Or.inl ha)
      (fun b hb => (Finset.mem_union.1 hb).imp id fun h1 => Finset.disjoint_left.1 hBm h1)
      (Finset.disjoint_union_right.2 ⟨h.aNB, (hBm.mono_right h.a).symm⟩) hout'
      (fun t' c' p'' e ht'A => ?_) (fun n φ e hn hnB => ?_) (fun n φ e hn hnB => ?_)
    · rcases hpool t' c' p'' e with ⟨c₁, e₁⟩ | ⟨e1, -⟩ | ⟨h1, -⟩
      · exact Or.inl ⟨c₁, p'', e₁, Finset.Subset.refl _⟩
      · rw [e1] at ht'A
        exact (htA ht'A).elim
      · exact (Finset.disjoint_left.1 hl (hnew h1) (h.a ht'A)).elim
    · rcases TAct.lk_of hact hn with h0 | ⟨hm, -⟩
      · exact Or.inl h0
      · exact (hnB (Finset.mem_union_right _ (hlB hm))).elim
    · rcases TAct.th_of hact hn with h0 | ⟨rfl, rfl⟩ | ⟨pq, e1, -⟩
      · exact Or.inl ⟨h0, htok n⟩
      · exact (hnB (Finset.mem_union_right _ (hlB (Finset.mem_singleton_self n)))).elim
      · exact (hns n pq e1).elim

theorem SidesOne.node_set (hF : TokNamed sem) (hF' : TokSame sem) {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
    {Bm : Finset 𝔸} (h : SidesOne sem E D₀ A NB (D, σ, q)) (hG : σ.toTbl.Good sem)
    (ht : σ.pool.val t = some (c, p)) (hact : TAct sem σ.toTbl p l T' p')
    (hlB : l.made ⊆ Bm) (hBm : Disjoint Bm D) (hplain : l.plain)
    (hK : Known E D' ((σ.withTbl T').setThr t c' p') q) (hD : D ⊆ D') (hBm' : Bm ⊆ D') :
    (t ∈ A → SidesOne sem E D₀ (A ∪ Bm) NB (D', (σ.withTbl T').setThr t c' p', q)) ∧
      (t ∉ A → SidesOne sem E D₀ A (NB ∪ Bm) (D', (σ.withTbl T').setThr t c' p', q)) := by
  have hnew : l.new = ∅ := by
    cases l <;> first | rfl | exact hplain.elim
  refine SidesOne.node hF hF' h hG ht (Finset.Subset.refl _) hact hlB hBm
    (fun a pq e => by subst e; exact hplain) hK hD hBm' rfl rfl (fun _ hn => hn)
    (fun a ha => ?_) (fun t' c'' p'' e' => ?_)
  · rw [hnew] at ha
    exact (Finset.notMem_empty a ha).elim
  · rcases FMap.val_insert_eq_some e' with e₁ | ⟨e1, e2⟩
    · exact Or.inl ⟨c'', e₁⟩
    · exact Or.inr (Or.inl ⟨e1, (Prod.mk.inj e2).2⟩)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.made_sub {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') : B ⊆ N := by
  cases h with
  | base ht hbj hj hact hj' =>
    obtain ⟨O, -, -, hsub, -⟩ := hact
    exact hsub.trans Finset.subset_union_right
  | fork => exact Finset.Subset.refl _
  | stop => exact Finset.Subset.refl _
  | stopRest => exact Finset.Subset.refl _
  | ret => exact Finset.Subset.refl _
  | join => exact Finset.empty_subset _
  | detach => exact Finset.Subset.refl _
  | newlock => exact Finset.Subset.refl _
  | acquire => exact Finset.empty_subset _
  | release => exact Finset.Subset.refl _
  | destroy => exact Finset.empty_subset _

theorem Known.move_env {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} (z : Part 𝔸 W Fml)
    (hK : Known E D σ q) (hm : E.move q B N l acc q')
    (hmv : Move sem σ (E.part q) l σ' (E.part q')) : Known E (D ∪ N ∪ supp z.1) σ' q' := by
  have hD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨hq', hl⟩ := hK.env.made D q B N l acc q' (Finset.Subset.refl _) hK.state hm
  have hsub : D ∪ B ∪ l.given ⊆ D ∪ N ∪ supp z.1 :=
    Finset.union_subset (Finset.union_subset hD
      ((hK.env.known q B N l acc q' hm).trans
        (Finset.subset_union_right.trans Finset.subset_union_left)))
      ((hmv.given_subset hK.pool).trans hD)
  exact ⟨hK.env.mono hD,
    hmv.supports (hK.pool.mono (Finset.coe_subset.2 hD))
      ((MvLbl.supports_iff.1 hl).trans hsub),
    hq'.mono (Finset.coe_subset.2 hsub)⟩

theorem SidesOne.step_thr (hF : TokNamed sem) (hF' : TokSame sem) (hW : NomSepAlg.W1 𝔸 W)
    {t : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (h : SidesOne sem E D₀ A NB (D, σ, q)) (hFit : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) t B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hret : ∀ x p, σ.pool.val t = some (Tree.ret x, p) → t ∈ D₀) :
    (t ∈ A → SidesOne sem E D₀ (A ∪ B) NB (D ∪ N ∪ supp z.1, σ', q)) ∧
    (t ∉ A → SidesOne sem E D₀ A (NB ∪ B) (D ∪ N ∪ supp z.1, σ', q)) := by
  have hK' : Known E (D ∪ N ∪ supp z.1) σ' q :=
    h.known.step hW (s := (D, σ, q)) (s' := (D ∪ N ∪ supp z.1, σ', q)) (EStep.mk hFit hs hd)
  have hD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hBN : B ⊆ D ∪ N ∪ supp z.1 :=
    (Step.made_sub hs).trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have hB : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hG : σ.toTbl.Good sem := hFit.good
  cases hs with
  | @base k v κ p e z₁ B b w' h' ht hbj hj hact hj' =>
    have hb := SidesOne.both hF h hK' hD hB hBN h.out (fun t' c' p' e' => ?_)
      (fun n φ e hl => ⟨e, hl⟩) (fun n φ e hn _ => Or.inl ⟨hn, id⟩)
    · exact ⟨fun _ => hb.1, fun _ => hb.2⟩
    · rcases FMap.val_insert_eq_some e' with e₁ | ⟨e1, e2⟩
      · exact ⟨c', p', e₁, Finset.Subset.refl _⟩
      · rw [e1, (Prod.mk.inj e2).2]
        exact ⟨_, p, ht, Finset.Subset.refl _⟩
  | @fork P Q κ p pc pp pp' z₁ a T' ht hP hpc hsplit hap hao hact hz haz =>
    refine SidesOne.node hF hF' h hG ht (tk_subset_right hsplit) hact (Finset.Subset.refl _) hB
      (fun a' pq e => by cases e) hK' hD hBN rfl rfl (fun n hn => ?_) (fun a' ha' => ?_)
      (fun t' c' p'' e' => ?_)
    · show (σ.tok.insert a Q).val n ≠ none
      by_cases hna : n = a
      · rw [hna, FMap.val_insert_self]
        exact Option.some_ne_none _
      · rw [FMap.val_insert_of_ne _ hna]
        exact hn
    · have e1 : a' = a := Finset.mem_singleton.1 ha'
      show (σ.tok.insert a Q).val a' ≠ none
      rw [e1, FMap.val_insert_self]
      exact Option.some_ne_none _
    · rcases FMap.val_insert_eq_some e' with e₁ | ⟨e1, e2⟩
      · rcases FMap.val_insert_eq_some e₁ with e₀ | ⟨e1, e2⟩
        · exact Or.inl ⟨c', e₀⟩
        · rw [e1, (Prod.mk.inj e2).2]
          exact Or.inr (Or.inr ⟨Finset.mem_singleton_self a, tk_subset_left hsplit⟩)
      · exact Or.inr (Or.inl ⟨e1, (Prod.mk.inj e2).2⟩)
  | @stop κ p Q ht htok hth hpQ =>
    have hb := SidesOne.both hF h hK' hD hB hBN h.out
      (fun t' c' p' e' => ⟨c', p', FMap.val_erase_eq_some e', Finset.Subset.refl _⟩)
      (fun n φ e hl => ⟨e, hl⟩) (fun n φ e hn hnB => ?_)
    · exact ⟨fun _ => hb.1, fun _ => hb.2⟩
    · have hn' : (σ.th.insert t (Q, ThrE.stopped p)).val n = some (φ, e) := hn
      by_cases hnt : n = t
      · rw [hnt, FMap.val_insert_self] at hn'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hn')
        rw [hnt] at hnB ⊢

        refine Or.inr ⟨⟨_, hth⟩, ?_⟩
        rcases h.thF t Q .running hth hnB with hl | ⟨-, h2, -, -⟩
        · exact hl
        · intro r hr
          rw [hF' Q r p hr hpQ]
          exact h.thrA t _ p ht h2
      · rw [FMap.val_insert_of_ne _ hnt] at hn'
        refine Or.inl ⟨hn', fun h3 => ?_⟩
        show (σ.tok.erase t).val n ≠ none
        rw [FMap.val_erase_of_ne _ hnt]
        exact h3
  | @stopRest κ p r' Q ht htok hpQ hth hj =>
    have hb := SidesOne.both hF h hK' hD hB hBN h.out
      (fun t' c' p' e' => ⟨c', p', FMap.val_erase_eq_some e', Finset.Subset.refl _⟩)
      (fun n φ e hl => ⟨e, hl⟩) (fun n φ e hn _ => ?_)
    · exact ⟨fun _ => hb.1, fun _ => hb.2⟩
    · have hn' : σ.th.val n = some (φ, e) := hn
      have hnt : n ≠ t := fun e' => by
        rw [e', hth] at hn'
        cases hn'
      refine Or.inl ⟨hn', fun h3 => ?_⟩
      show (σ.tok.erase t).val n ≠ none
      rw [FMap.val_erase_of_ne _ hnt]
      exact h3
  | @ret x p ht =>
    have hb := SidesOne.both hF h hK' hD hB hBN ?_
      (fun t' c' p' e' => ⟨c', p', FMap.val_erase_eq_some e', Finset.Subset.refl _⟩)
      (fun n φ e hl => ⟨e, hl⟩) (fun n φ e hn _ => Or.inl ⟨hn, id⟩)
    · exact ⟨fun _ => hb.1, fun _ => hb.2⟩
    · intro t' ht'
      obtain ⟨⟨x', r⟩, e'⟩ := FMap.mem_dom_iff.1 ht'
      rcases FMap.val_insert_eq_some e' with e₁ | ⟨e1, -⟩
      · exact h.out (FMap.mem_dom_of_eq_some e₁)
      · rw [e1]
        exact hret x p ht
  | @join a κ p pq p' T' ht hact =>
    exact SidesOne.node_set hF hF' h hG ht hact (Finset.Subset.refl _) hB trivial hK' hD hBN
  | @detach a κ p p' T' ht hact =>
    exact SidesOne.node_set hF hF' h hG ht hact (Finset.Subset.refl _) hB trivial hK' hD hBN
  | @newlock R κ p r p' ℓ T' ht hact =>
    exact SidesOne.node_set hF hF' h hG ht hact (Finset.Subset.refl _) hB trivial hK' hD hBN
  | @acquire ℓ κ p r p' T' ht hact =>
    exact SidesOne.node_set hF hF' h hG ht hact (Finset.Subset.refl _) hB trivial hK' hD hBN
  | @release ℓ κ p r p' T' ht hact =>
    exact SidesOne.node_set hF hF' h hG ht hact (Finset.Subset.refl _) hB trivial hK' hD hBN
  | @destroy ℓ κ p r p' T' ht hact =>
    exact SidesOne.node_set hF hF' h hG ht hact (Finset.Subset.refl _) hB trivial hK' hD hBN

theorem SidesOne.move_env (hF : TokNamed sem) {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {z : Part 𝔸 W Fml} {acc : Bool}
    (h : SidesOne sem E D₀ A NB (D, σ, q)) (hFit : FitsAt sem σ (E.part q) z)
    (hm : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    SidesOne sem E D₀ A (NB ∪ B) (D ∪ N ∪ supp z.1, σ', q') := by
  have hK' : Known E (D ∪ N ∪ supp z.1) σ' q' := Known.move_env z h.known hm hmv
  have hD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hB : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hBN : B ⊆ D ∪ N ∪ supp z.1 := (h.known.env.known q B N l acc q' hm).trans
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have hlB : l.made ⊆ B := h.known.env.fresh q B N l acc q' hm
  cases hmv with
  | quiet hg =>
    exact (SidesOne.both hF h hK' hD hB hBN h.out (fun t c p e => ⟨c, p, e, Finset.Subset.refl _⟩)
      (fun n φ e hl => ⟨e, hl⟩) (fun n φ e hn _ => Or.inl ⟨hn, id⟩)).2
  | @node _ l₀ T' hact hn =>
    have hNf : ∀ b ∈ NB ∪ B, b ∈ NB ∨ b ∉ D := fun b hb =>
      (Finset.mem_union.1 hb).imp id fun h1 => Finset.disjoint_left.1 hB h1
    refine SidesOne.frame hF h hK' hD (Finset.Subset.refl _) Finset.subset_union_left (h.a.trans hD)
      (Finset.union_subset (h.nb.trans hD) hBN) (fun _ ha => Or.inl ha) hNf
      (Finset.disjoint_union_right.2 ⟨h.aNB, (hB.mono_right h.a).symm⟩) h.out
      (fun t c p e _ => Or.inl ⟨c, p, e, Finset.Subset.refl _⟩)
      (fun n φ e hl' hnB => ?_) (fun n φ e hn' hnB => ?_)
    · rcases EAct.lk_of hact hl' with h0 | h1
      · exact Or.inl h0
      · exact (hnB (Finset.mem_union_right _ (hlB h1))).elim
    · rcases EAct.th_of hact hn' with h0 | h1 | ⟨h0, g₁, hj⟩
      · exact Or.inl ⟨h0, id⟩
      · exact (hnB (Finset.mem_union_right _ (hlB h1))).elim
      ·
        rcases h.thF n φ .running h0 (fun h' => hnB (Finset.mem_union_left _ h')) with
          hl1 | ⟨-, -, h3, -⟩
        · exact Or.inr (Or.inl fun r hr =>
            disjoint_grow hNf ((TokNamed.tk_sub hF hr).trans (Known.supp_th h.known h0)) (hl1 r hr))
        · obtain ⟨Q', hQ'⟩ := Option.ne_none_iff_exists'.1 h3
          exact (FitsAt.no_env_run hFit hj hQ').elim
  | @cont _ t x p p' ho hpp' hj =>
    refine (SidesOne.both hF h hK' hD hB hBN ?_
      (fun t' c' p'' e => ⟨c', p'', e, Finset.Subset.refl _⟩)
      (fun n φ e hl => ⟨e, hl⟩) (fun n φ e hn hnB => ?_)).2
    · intro t' ht'
      obtain ⟨v, e'⟩ := FMap.mem_dom_iff.1 ht'
      exact h.out (FMap.mem_dom_of_eq_some (FMap.val_erase_eq_some e'))
    · have hn' : σ.th.val n = some (φ, e) := hn
      rcases h.thF n φ e hn' hnB with hl | ⟨h1, -, h3, -⟩
      · exact Or.inr ⟨⟨e, hn'⟩, hl⟩
      ·
        have hnt : n ≠ t := fun e' => by
          rw [e'] at h1
          exact h1 (h.out (FMap.mem_dom_of_eq_some ho))
        refine Or.inl ⟨hn', fun _ => ?_⟩
        show (σ.tok.erase t).val n ≠ none
        rw [FMap.val_erase_of_ne _ hnt]
        exact h3

theorem SidesOne.step (hF : TokNamed sem) (hF' : TokSame sem) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : SidesOne sem E D₀ A NB s)
    (hs : (sys M sem E).step s s')
    (hret : ∀ t x p, s.2.1.pool.val t = some (Tree.ret x, p) → t ∈ D₀) :
    ∃ A' NB', A ⊆ A' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧ SidesOne sem E D₀ A' NB' s' := by
  have hs' : EStep M sem E.part s s' := hs
  cases hs' with
  | @mk D σ σ' q t B N z₀ hFit hstep hd =>
    obtain ⟨h1, h2⟩ := SidesOne.step_thr hF hF' hW h hFit hstep hd (fun x p e => hret t x p e)
    have hB : Disjoint B D := hd.mono_right Finset.subset_union_left
    by_cases htA : t ∈ A
    · exact ⟨A ∪ B, NB, Finset.subset_union_left, Finset.Subset.refl _,
        fun a ha => (Finset.mem_union.1 ha).imp id fun hb => Finset.disjoint_left.1 hB hb,
        h1 htA⟩
    · exact ⟨A, NB ∪ B, Finset.Subset.refl _, Finset.subset_union_left, fun a ha => Or.inl ha,
        h2 htA⟩

theorem SidesOne.move (hF : TokNamed sem) {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {acc : Bool}
    (h : SidesOne sem E D₀ A NB s) (hm : (sys M sem E).move s acc s') :
    ∃ NB', NB ⊆ NB' ∧ SidesOne sem E D₀ A NB' s' := by
  have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') s s' := hm
  cases hm' with
  | @mk D σ σ' q q' B N l z hFit hmv hmove hfit hd =>
    exact ⟨NB ∪ B, Finset.subset_union_left, SidesOne.move_env hF h hFit hmv hmove hfit hd⟩

theorem SidesOne.reach (hF : TokNamed sem) (hF' : TokSame sem) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : SidesOne sem E D₀ A NB s)
    (hr : (sys M sem E).Reach s s')
    (hret : ∀ s₁, (sys M sem E).Reach s s₁ → ∀ t x p,
      s₁.2.1.pool.val t = some (Tree.ret x, p) → t ∈ D₀) :
    ∃ A' NB', A ⊆ A' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧ SidesOne sem E D₀ A' NB' s' := by
  have key : s.1 ⊆ s'.1 ∧ ∃ A' NB', A ⊆ A' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧
      SidesOne sem E D₀ A' NB' s' := by
    induction hr with
    | refl =>
      exact ⟨Finset.Subset.refl _, A, NB, Finset.Subset.refl _, Finset.Subset.refl _,
        fun a ha => Or.inl ha, h⟩
    | @tail s₁ s₂ hr₁ ht ih =>
      obtain ⟨hsub, A₁, NB₁, hA, hNB, hfr, h₁⟩ := ih
      rcases ht with hs | ⟨acc, hm⟩
      · obtain ⟨A₂, NB₂, hA', hNB', hfr', h₂⟩ := SidesOne.step hF hF' hW h₁ hs (hret s₁ hr₁)
        refine ⟨hsub.trans ?_, A₂, NB₂, hA.trans hA', hNB.trans hNB', fun a ha => ?_, h₂⟩
        · cases hs with
          | mk _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left
        · rcases hfr' a ha with h1 | h1
          · exact hfr a h1
          · exact Or.inr fun h2 => h1 (hsub h2)
      · obtain ⟨NB₂, hNB', h₂⟩ := SidesOne.move hF h₁ hm
        refine ⟨hsub.trans ?_, A₁, NB₂, hA, hNB.trans hNB', hfr, h₂⟩
        cases hm with
        | mk _ _ _ _ _ => exact Finset.subset_union_left.trans Finset.subset_union_left
  exact key.2

theorem SidesOne.reach_init (hF : TokNamed sem) (hF' : TokSame sem) (hW : NomSepAlg.W1 𝔸 W)
    {s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hK : Known E D σ q) (hA : A ⊆ D)
    (hr : (sys M sem E).Reach (D, σ, q) s')
    (hret : ∀ s₁, (sys M sem E).Reach (D, σ, q) s₁ → ∀ t x p,
      s₁.2.1.pool.val t = some (Tree.ret x, p) → t ∈ D) :
    ∃ A' NB', A ⊆ A' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ D) ∧ SidesOne sem E D A' NB' s' := by
  obtain ⟨A', NB', hA', -, hfr, h'⟩ :=
    SidesOne.reach hF hF' hW (SidesOne.init (sem := sem) hK hA) hr hret
  exact ⟨A', NB', hA', hfr, h'⟩

end SSA.SC.Pool.Proofs
