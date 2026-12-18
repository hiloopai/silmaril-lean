module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdPriv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdPriv.lean
   Revision 3d458426bf8193e9c250397f91c85c21fafa2091. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V3d458426.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.SC.Pool (LibSt tk tk_subset_left)

theorem PrivOk.proof_anti {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    {T : Tbl 𝔸 W Fml} {A P P' : Finset 𝔸} (h : PrivOk sem T A P)
    (hP : P' ⊆ P) : PrivOk sem T A P' :=
  ⟨h.1, fun n φ e hn => (h.2 n φ e hn).imp id fun h' => ⟨h'.1, fun h3 => h'.2 (hP h3)⟩⟩

theorem proof_fwdp_tokSame {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    (hS : SSA.SC.Pool.TokSame sem) {φ : Fml} {pq p : Part 𝔸 W Fml} {A : Finset 𝔸}
    (hq : pq ∈ sem φ) (hsub : tk pq ⊆ tk p) (hp : Disjoint (tkn p) A) :
    ∀ r ∈ sem φ, Disjoint (tkn r) A := fun r hr => by
  have e : tk r = tk pq := hS φ r pq hr hq
  show Disjoint (tk r) A
  rw [e]
  exact hp.mono_left hsub

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_fwdp_tact (hS : SSA.SC.Pool.TokSame sem) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {A P : Finset 𝔸} (h : TAct sem T p l T' p') (hT : PrivOk sem T A P)
    (hp : Disjoint (tkn p) A) (hf : ∀ a Q, l = .fork a Q → a ∉ P) : PrivOk sem T' A P := by
  refine ⟨fun n φ e hl => ?_, fun n φ e hl => ?_⟩
  · rcases h.lk_of hl with ⟨e₀, h0⟩ | ⟨-, pR, hR, hsub⟩
    · exact hT.1 n φ e₀ h0
    · exact proof_fwdp_tokSame hS hR hsub hp
  · rcases h.th_of hl with h0 | ⟨hl', rfl⟩ | ⟨pq, -, -, -, hq, hsub⟩
    · exact hT.2 n φ e h0
    · exact Or.inr ⟨rfl, hf n φ hl'⟩
    · exact Or.inl (proof_fwdp_tokSame hS hq hsub hp)

theorem proof_fwdp_eact (hS : SSA.SC.Pool.TokSame sem) {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {A P : Finset 𝔸} (h : EAct sem T g l T' g') (hT : PrivOk sem T A P)
    (hg : Disjoint (tkn g) A) (hf : ∀ a Q, l = .fork a Q → a ∉ P) : PrivOk sem T' A P := by
  cases h with
  | fork a Q hact _ => exact proof_fwdp_tact hS hact hT hg hf
  | stop a Q pq hj _ hact =>
    exact proof_fwdp_tact hS hact hT (hg.mono_left (tk_subset_left hj)) (fun _ _ e => by cases e)
  | gone => exact hT
  | node _ hact => exact proof_fwdp_tact hS hact hT hg hf

end

theorem proof_fwdp_cpHeld {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {O T T' : Tbl 𝔸 W Fml} {A B : Finset 𝔸}
    (h : ∀ (ℓ : 𝔸) (R : Fml), O.lk.val ℓ = some (R, .held) → ℓ ∉ A →
      ∀ (R' : Fml) (e : LockE (Part 𝔸 W Fml)), T.lk.val ℓ = some (R', e) → R' = R)
    (hT : ∀ (n : 𝔸) (φ : Fml) (e : LockE (Part 𝔸 W Fml)), T'.lk.val n = some (φ, e) →
      (∃ e₀, T.lk.val n = some (φ, e₀)) ∨ n ∈ B)
    (hB : Disjoint B O.lk.dom) :
    ∀ (ℓ : 𝔸) (R : Fml), O.lk.val ℓ = some (R, .held) → ℓ ∉ A →
      ∀ (R' : Fml) (e : LockE (Part 𝔸 W Fml)), T'.lk.val ℓ = some (R', e) → R' = R := by
  intro ℓ R hO hA R' e hl
  rcases hT ℓ R' e hl with ⟨e₀, h0⟩ | hB'
  · exact h ℓ R hO hA R' e₀ h0
  · exact absurd (FMap.mem_dom_of_eq_some hO) (Finset.disjoint_left.1 hB hB')

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_fwdp_slot_known [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q) {i : Slot 𝔸} (hi : i ∈ σ.slots) :
    tkn (σ.part (E.part q) i) ⊆ D := by
  cases i with
  | thr t =>
    obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.1 (Cfg.thr_mem_slots.1 hi)
    rw [Cfg.part_thr_of ht]
    exact hK.tk_thr ht
  | tok t =>
    have htd := Cfg.tok_mem_slots.1 hi
    obtain ⟨Q, ht⟩ := FMap.mem_dom_iff.1 htd
    have e1 : σ.part (E.part q) (.tok t) = runTok W t Q := by
      rw [← Cfg.tokPart_of ht]; rfl
    rw [e1]
    exact (tkn_runTok t Q).trans (Finset.singleton_subset_iff.2
      (FMap.dom_subset_of_supports (Cfg.supports_iff.1 hK.pool).2.2.2.2 htd))
  | lock ℓ =>
    obtain ⟨⟨R, e⟩, hl⟩ := FMap.mem_dom_iff.1 (Cfg.lock_mem_slots.1 hi)
    have e1 : σ.part (E.part q) (.lock ℓ) = e.part := by simp [Cfg.part, hl]
    rw [e1]
    cases e with
    | free r => exact hK.tk_keeps (Or.inl hl)
    | held => show tkn (LockE.held.part) ⊆ D; simp [LockE.part, tkn_emp]
  | ent a =>
    obtain ⟨⟨Q, e⟩, hl⟩ := FMap.mem_dom_iff.1 (Cfg.ent_mem_slots.1 hi)
    have e1 : σ.part (E.part q) (.ent a) = e.part := by simp [Cfg.part, hl]
    rw [e1]
    cases e with
    | stopped r => exact hK.tk_keeps (Or.inr hl)
    | running => show tkn (ThrE.running.part) ⊆ D; simp [ThrE.part, tkn_emp]
  | out t =>
    obtain ⟨⟨v, r⟩, ho⟩ := FMap.mem_dom_iff.1 (Cfg.out_mem_slots.1 hi)
    have e1 : σ.part (E.part q) (.out t) = r := by simp [Cfg.part, ho]
    rw [e1]
    exact hK.tk_out ho
  | rest => exact tkn_subset_of_supports (Cfg.supports_iff.1 hK.pool).2.2.2.1
  | env => exact hK.tk_env

end

theorem proof_fwdp_step {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    (hS : SSA.SC.Pool.TokSame sem) {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
    {B N A P : Finset 𝔸} (h : Step M sem σ g t B N σ') (hT : PrivOk sem σ.toTbl A P)
    (hs : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) (hBP : Disjoint B P) :
    PrivOk sem σ'.toTbl A P := by
  have hthr : ∀ {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml},
      σ.pool.val t = some (c, p) → Disjoint (tkn p) A := fun {c p} ht => by
    have := hs _ (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
    rwa [Cfg.part_thr_of ht] at this
  cases h with
  | base => exact hT
  | @fork P' Q κ p pc pp pp' z a T' ht _ _ hsplit _ _ hact _ _ =>
    exact proof_fwdp_tact hS hact hT ((hthr ht).mono_left (SSA.SC.Pool.tk_subset_right hsplit))
      (fun a' Q' e => by cases e; exact Finset.disjoint_singleton_left.1 hBP)
  | @stop κ p Q ht _ hth hpQ =>
    refine ⟨hT.1, fun n φ e hn => ?_⟩
    have hn' : (σ.th.insert t (Q, ThrE.stopped p)).val n = some (φ, e) := hn
    rcases FMap.val_insert_eq_some hn' with h1 | ⟨rfl, h2⟩
    · exact hT.2 n φ e h1
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact Or.inl (proof_fwdp_tokSame hS hpQ subset_rfl (hthr ht))
  | stopRest => exact hT
  | ret => exact hT
  | join ht hact | detach ht hact | newlock ht hact | acquire ht hact | release ht hact
    | destroy ht hact =>
    exact proof_fwdp_tact hS hact hT (hthr ht) (fun _ _ e => by cases e)

theorem proof_fwdp_move {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    (hS : SSA.SC.Pool.TokSame sem) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {A P : Finset 𝔸} (h : Move sem σ g l σ' g')
    (hT : PrivOk sem σ.toTbl A P) (hg : Disjoint (tkn g) A) (hm : Disjoint l.made P) :
    PrivOk sem σ'.toTbl A P := by
  cases h with
  | quiet => exact hT
  | node hact _ =>
    refine proof_fwdp_eact hS hact hT hg fun a Q e => ?_
    subst e
    exact Finset.disjoint_singleton_left.1 hm
  | cont => exact hT

theorem proof_fwdp_step_lk {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (hl : σ'.lk.val n = some (φ, e)) : (∃ e₀, σ.lk.val n = some (φ, e₀)) ∨ n ∈ B := by
  cases h with
  | base => exact Or.inl ⟨e, hl⟩
  | fork _ _ _ _ _ _ hact _ _ => exact (hact.lk_of hl).imp id fun h => h.1
  | stop => exact Or.inl ⟨e, hl⟩
  | stopRest => exact Or.inl ⟨e, hl⟩
  | ret => exact Or.inl ⟨e, hl⟩
  | newlock _ hact => exact (hact.lk_of hl).imp id fun h => h.1
  | join _ hact | detach _ hact | acquire _ hact | release _ hact | destroy _ hact =>
    exact (hact.lk_of hl).imp id fun h => absurd h.1 (by simp [Lbl.made])

theorem proof_fwdp_move_lk {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (hl : σ'.lk.val n = some (φ, e)) : (∃ e₀, σ.lk.val n = some (φ, e₀)) ∨ n ∈ l.made := by
  cases h with
  | quiet => exact Or.inl ⟨e, hl⟩
  | node hact _ => exact hact.lk_of hl
  | cont => exact Or.inl ⟨e, hl⟩

theorem proof_fwdp_step_held {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') {n : 𝔸} {R : Fml} (hl : σ'.lk.val n = some (R, .held)) :
    σ.lk.val n = some (R, .held) ∨ n ∈ B ∨ ∃ r, σ.lk.val n = some (R, .free r) := by
  have tact : ∀ {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml},
      TAct sem σ.toTbl p l T' p' → T'.lk.val n = some (R, .held) → l.made ⊆ B →
      σ.lk.val n = some (R, .held) ∨ n ∈ B ∨ ∃ r, σ.lk.val n = some (R, .free r) := by
    intro p p' l T' hact hl hB
    cases hact with
    | fork => exact Or.inl hl
    | stop => exact Or.inl hl
    | join => exact Or.inl hl
    | detach => exact Or.inl hl
    | newlock ℓ R₀ pR _ _ _ _ _ =>
      rcases FMap.val_insert_eq_some hl with h1 | ⟨rfl, -⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hB (Finset.mem_singleton_self _)))
    | acquire ℓ cl r _ _ h3 _ _ =>
      rcases FMap.val_insert_eq_some hl with h1 | ⟨rfl, h2⟩
      · exact Or.inl h1
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h2
        exact Or.inr (Or.inr ⟨r, h3⟩)
    | release ℓ cl pR _ _ _ _ _ _ =>
      rcases FMap.val_insert_eq_some hl with h1 | ⟨rfl, h2⟩
      · exact Or.inl h1
      · cases (Prod.mk.inj h2).2
    | destroy ℓ R₀ r _ _ _ => exact Or.inl (FMap.val_erase_eq_some hl)
  cases h with
  | base => exact Or.inl hl
  | stop => exact Or.inl hl
  | stopRest => exact Or.inl hl
  | ret => exact Or.inl hl
  | fork _ _ _ _ _ _ hact _ _ => exact tact hact hl subset_rfl
  | newlock _ hact => exact tact hact hl subset_rfl
  | join _ hact | detach _ hact | acquire _ hact | release _ hact | destroy _ hact =>
    exact tact hact hl (by simp [Lbl.made])

theorem proof_fwdp_release_free {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t ℓ : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g t B N σ')
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h3 : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p)) (R : Fml) :
    σ'.lk.val ℓ ≠ some (R, .held) := by
  have hk : ∀ {a' : (thrSigF 𝔸 Fml S).Act}
      {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml},
      σ.pool.val t = some (Tree.node a' κ', p') → a'.kind = Sum.inr ThrKind.release :=
    fun h => congrArg (fun a => a.kind)
      (Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans h3))).1)
  intro hl
  cases h with
  | base ht => exact absurd (hk ht) (by intro h; cases h)
  | fork ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stop ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stopRest ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | ret ht =>
    exact absurd (Prod.mk.inj (Option.some.inj (ht.symm.trans h3))).1 (Tree.ret_ne_node _ _ _)
  | join ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | detach ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | newlock ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | acquire ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | destroy ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | @release ℓ' κ' p₁ r₁ p' T' ht hact =>
    obtain ⟨hte, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans h3))
    cases Tree.node_act_inj hte
    cases hact with
    | release =>
      simp [Cfg.withTbl, Cfg.setThr, Tbl.lkIns] at hl

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

theorem proof_fwdp_own_held {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ g : Part 𝔸 W Fml} {B N : Finset 𝔸} (hk : OwnKind σ₂ P s T₁ k₀)
    (hst : Step M sem (σ₂.withTbl T₁) g s B N σ₂') {n : 𝔸} {R : Fml}
    (hl : σ₂'.lk.val n = some (R, .held)) :
    σ₂.lk.val n = some (R, .held) ∨ n ∈ B ∨ ∃ r, σ₂.lk.val n = some (R, .free r) := by
  have h0 := proof_fwdp_step_held hst hl
  cases hk with
  | plain => exact h0
  | @deferRel ℓ R₀ κ p h1 h2 h3 =>
    by_cases hn : n = ℓ
    · subst hn
      exact absurd hl (proof_fwdp_release_free hst h3 R)
    · have e : (σ₂.withTbl (σ₂.toTbl.lkIns ℓ (R₀, .held))).lk.val n = σ₂.lk.val n :=
        FMap.val_insert_of_ne _ hn _
      rw [e] at h0
      exact h0
  | deferStop => exact h0
  | destroy => exact h0
  | join => exact h0
  | detach => exact h0

end

theorem proof_fwdp_step_pool {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') : σ'.pool.dom ⊆ σ.pool.dom ∪ B := by
  have ins : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸) (v : β), t ∈ m.dom →
      (m.insert t v).dom ⊆ m.dom ∪ B :=
    fun m t v ht => by
      rw [FMap.dom_insert, Finset.insert_eq_of_mem ht]; exact Finset.subset_union_left
  have era : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸), (m.erase t).dom ⊆ m.dom ∪ B :=
    fun m t => by
      rw [FMap.dom_erase]; exact (Finset.erase_subset _ _).trans Finset.subset_union_left
  cases h with
  | base ht _ _ _ _ => exact ins _ _ _ (FMap.mem_dom_of_eq_some ht)
  | @fork P Q κ p pc pp pp' z b T' ht _ _ _ _ _ hact _ _ =>
    have htm := FMap.mem_dom_of_eq_some ht
    intro a ha
    simp only [Cfg.setTok, Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | ha
    · exact Or.inl htm
    · exact Or.inr rfl
    · exact Or.inl ha
  | stop ht _ _ _ => exact era _ _
  | stopRest ht _ _ _ _ => exact era _ _
  | ret ht => exact era _ _
  | join ht _ | detach ht _ | newlock ht _ | acquire ht _ | release ht _ | destroy ht _ =>
    exact ins _ _ _ (FMap.mem_dom_of_eq_some ht)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 X] in
theorem proof_fwdp_bstep_pool {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ t B N l σ') (hm : l.made = ∅) : σ'.pool.dom ⊆ σ.pool.dom := by
  have ins : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸) (v : β), t ∈ m.dom → (m.insert t v).dom ⊆ m.dom :=
    fun m t v ht => by rw [FMap.dom_insert, Finset.insert_eq_of_mem ht]
  have era : ∀ {β : Type u} (m : FMap 𝔸 β) (t : 𝔸), (m.erase t).dom ⊆ m.dom :=
    fun m t => by rw [FMap.dom_erase]; exact Finset.erase_subset _ _
  cases h with
  | base ht _ _ _ _ _ _ => exact ins _ _ _ (FMap.mem_dom_of_eq_some ht)
  | fork => delta MvLbl.made Lbl.made at hm; simp at hm
  | stop ht _ _ => exact era _ _
  | stopRest ht _ _ _ => exact era _ _
  | ret ht => exact era _ _
  | node ht _ _ => exact ins _ _ _ (FMap.mem_dom_of_eq_some ht)

omit [Nominal 𝔸 X] in
theorem proof_fwdp_bstep_lk {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ t B N l σ') : σ'.lk = σ.lk := by
  cases h <;> rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

theorem FwdAt.proof_lz_known {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    x.priv ⊆ l.1 ∧ x.pool.pool.dom ⊆ l.1 ∧ x.pool.lk.dom ⊆ l.1 := by
  have hK := hat.knownL
  rw [hat.st] at hK
  have hx : Supports (↑l.1 : Set 𝔸) x :=
    supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) hK.state
  obtain ⟨h1, -, -, -, h5, -⟩ := LzSt.supports_iff.1 hx
  have hc := Cfg.supports_iff.1 h1
  exact ⟨h5, FMap.dom_subset_of_supports hc.2.1,
    FMap.dom_subset_of_supports (Tbl.supports_iff.1 hc.1).1⟩

theorem FwdAt.proof_priv_keys {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint (l.2.1.pool.dom ∪ l.2.1.out.dom ∪ l.2.1.lk.dom ∪ l.2.1.th.dom) x.priv := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, ho, hI⟩
  · have e : x.priv = ∅ := by rw [hx]; rfl
    rw [e]
    exact Finset.disjoint_empty_right _
  · have hlo : l.2.1.out = FMap.empty := by
      have hR := hat.round
      refine FMap.ext_val (funext fun a => ?_)
      rw [hR.out a, Cfg.smul_out, ho, FMap.smul_empty]
      rfl
    have h1 : Disjoint x.priv (l.2.1.lk.dom ∪ l.2.1.th.dom) := hI.privApart
    have h2 : Disjoint x.priv l.2.1.pool.dom := hI.privThr
    rw [hlo, FMap.dom_empty]
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨h2.symm, Finset.disjoint_empty_left _⟩,
        (Finset.disjoint_union_right.1 h1).1.symm⟩, (Finset.disjoint_union_right.1 h1).2.symm⟩

end

end SSA.V3d458426.SC.Pool
