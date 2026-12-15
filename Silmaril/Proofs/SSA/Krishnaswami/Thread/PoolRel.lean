module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolRel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

section MRel

variable {𝔸 : Type*} {β γ : Type*}

namespace MRel

variable {r : β → γ → Prop} {m : FMap 𝔸 β} {m' : FMap 𝔸 γ}

theorem proof_left (h : MRel r m m') {a : 𝔸} {x : β} (e : m.val a = some x) :
    ∃ y, m'.val a = some y ∧ r x y := by
  rcases h a with ⟨e', -⟩ | ⟨x', y, e', ey, hr⟩
  · rw [e] at e'
    cases e'
  · obtain rfl : x = x' := Option.some.inj (e.symm.trans e')
    exact ⟨y, ey, hr⟩

theorem proof_right (h : MRel r m m') {a : 𝔸} {y : γ} (e : m'.val a = some y) :
    ∃ x, m.val a = some x ∧ r x y := by
  rcases h a with ⟨-, e'⟩ | ⟨x, y', ex, e', hr⟩
  · rw [e] at e'
    cases e'
  · obtain rfl : y = y' := Option.some.inj (e.symm.trans e')
    exact ⟨x, ex, hr⟩

theorem proof_none_left (h : MRel r m m') {a : 𝔸} (e : m.val a = none) : m'.val a = none := by
  rcases h a with ⟨-, e'⟩ | ⟨x, y, ex, -, -⟩
  · exact e'
  · rw [e] at ex
    cases ex

theorem proof_none_right (h : MRel r m m') {a : 𝔸} (e : m'.val a = none) : m.val a = none := by
  rcases h a with ⟨e', -⟩ | ⟨x, y, -, ey, -⟩
  · exact e'
  · rw [e] at ey
    cases ey

theorem proof_dom_eq (h : MRel r m m') : m'.dom = m.dom := by
  ext a
  constructor
  · intro ha
    obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 ha
    obtain ⟨x, hx, -⟩ := h.proof_right hy
    exact FMap.mem_dom_of_eq_some hx
  · intro ha
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
    obtain ⟨y, hy, -⟩ := h.proof_left hx
    exact FMap.mem_dom_of_eq_some hy

theorem proof_flip (h : MRel r m m') : MRel (fun y x => r x y) m' m := fun a => by
  rcases h a with ⟨e, e'⟩ | ⟨x, y, ex, ey, hr⟩
  · exact Or.inl ⟨e', e⟩
  · exact Or.inr ⟨y, x, ey, ex, hr⟩

theorem proof_mono {r' : β → γ → Prop} (h : MRel r m m') (hr : ∀ x y, r x y → r' x y) :
    MRel r' m m' := fun a => by
  rcases h a with h | ⟨x, y, ex, ey, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, y, ex, ey, hr x y h⟩

variable [DecidableEq 𝔸]

theorem proof_insert (h : MRel r m m') (a : 𝔸) {x : β} {y : γ} (hr : r x y) :
    MRel r (m.insert a x) (m'.insert a y) := fun b => by
  by_cases hb : b = a
  · subst hb
    exact Or.inr ⟨x, y, by simp, by simp, hr⟩
  · simpa [FMap.val_insert_of_ne _ hb] using h b

theorem proof_erase (h : MRel r m m') (a : 𝔸) : MRel r (m.erase a) (m'.erase a) := fun b => by
  by_cases hb : b = a
  · subst hb
    exact Or.inl ⟨by simp, by simp⟩
  · simpa [FMap.val_erase_of_ne _ hb] using h b

theorem proof_single (a : 𝔸) {x : β} {y : γ} (hr : r x y) :
    MRel r (FMap.single a x) (FMap.single a y) := fun b => by
  by_cases hb : b = a
  · subst hb
    exact Or.inr ⟨x, y, by simp, by simp, hr⟩
  · exact Or.inl ⟨by simp [hb], by simp [hb]⟩

end MRel

end MRel

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

namespace PRel

variable {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {Rx : X → Y → Prop} {σ : Cfg 𝔸 S W Fml X} {τ : Cfg 𝔸 S W Fml Y}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_thr (h : PRel Rt Rx σ τ) {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (c, p)) : ∃ c', τ.pool.val s = some (c', p) ∧ Rt c c' := by
  obtain ⟨⟨c', p'⟩, e, hr, rfl⟩ := h.pool.proof_left hs
  exact ⟨c', e, hr⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_slots_eq (h : PRel Rt Rx σ τ) : τ.slots = σ.slots := by
  simp only [Cfg.slots, h.pool.proof_dom_eq, h.out.proof_dom_eq, h.tok, show τ.lk = σ.lk from congrArg Tbl.lk h.tbl,
    show τ.th = σ.th from congrArg Tbl.th h.tbl]

theorem proof_part_eq (h : PRel Rt Rx σ τ) (g : Part 𝔸 W Fml) : τ.part g = σ.part g := by
  funext i
  cases i with
  | thr t =>
    rcases h.pool t with ⟨e, e'⟩ | ⟨x, y, ex, ey, -, hp⟩
    · simp [Cfg.part, e, e']
    · simp [Cfg.part, ex, ey, hp]
  | tok t => simp [Cfg.part, Cfg.tokPart, h.tok]
  | lock ℓ => simp [Cfg.part, show τ.lk = σ.lk from congrArg Tbl.lk h.tbl]
  | ent a => simp [Cfg.part, show τ.th = σ.th from congrArg Tbl.th h.tbl]
  | out t =>
    rcases h.out t with ⟨e, e'⟩ | ⟨x, y, ex, ey, -, hp⟩
    · simp [Cfg.part, e, e']
    · simp [Cfg.part, ex, ey, hp]
  | rest => exact h.rest
  | env => rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_withTbl (h : PRel Rt Rx σ τ) (T : Tbl 𝔸 W Fml) : PRel Rt Rx (σ.withTbl T) (τ.withTbl T) :=
  ⟨rfl, h.rest, h.pool, h.out, h.tok⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_setThr (h : PRel Rt Rx σ τ) (s : 𝔸) {c : Tree (thrSigF 𝔸 Fml S).R X}
    {c' : Tree (thrSigF 𝔸 Fml S).R Y} (hc : Rt c c') (p : Part 𝔸 W Fml) :
    PRel Rt Rx (σ.setThr s c p) (τ.setThr s c' p) :=
  ⟨h.tbl, h.rest, h.pool.proof_insert s ⟨hc, rfl⟩, h.out, h.tok⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropThr (h : PRel Rt Rx σ τ) (s : 𝔸) : PRel Rt Rx (σ.dropThr s) (τ.dropThr s) :=
  ⟨h.tbl, h.rest, h.pool.proof_erase s, h.out, h.tok⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_putOut (h : PRel Rt Rx σ τ) (s : 𝔸) {x : X} {y : Y} (hx : Rx x y) (p : Part 𝔸 W Fml) :
    PRel Rt Rx (σ.putOut s x p) (τ.putOut s y p) :=
  ⟨h.tbl, h.rest, h.pool, h.out.proof_insert s ⟨hx, rfl⟩, h.tok⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropOut (h : PRel Rt Rx σ τ) (s : 𝔸) : PRel Rt Rx (σ.dropOut s) (τ.dropOut s) :=
  ⟨h.tbl, h.rest, h.pool, h.out.proof_erase s, h.tok⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_setRest (h : PRel Rt Rx σ τ) (r : Part 𝔸 W Fml) :
    PRel Rt Rx (σ.setRest r) (τ.setRest r) :=
  ⟨h.tbl, rfl, h.pool, h.out, h.tok⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_setTok (h : PRel Rt Rx σ τ) (s : 𝔸) (Q : Fml) :
    PRel Rt Rx (σ.setTok s Q) (τ.setTok s Q) :=
  ⟨h.tbl, h.rest, h.pool, h.out, congrArg (fun m => m.insert s Q) h.tok⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropTok (h : PRel Rt Rx σ τ) (s : 𝔸) : PRel Rt Rx (σ.dropTok s) (τ.dropTok s) :=
  ⟨h.tbl, h.rest, h.pool, h.out, congrArg (fun m => m.erase s) h.tok⟩

theorem proof_tokPart_eq (h : PRel Rt Rx σ τ) (s : 𝔸) : τ.tokPart s = σ.tokPart s := by
  unfold Cfg.tokPart
  rw [h.tok]

end PRel

namespace Head

variable {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {Rx : X → Y → Prop}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_ret_inv {x : X} {c' : Tree (thrSigF 𝔸 Fml S).R Y} (h : Head Rt Rx (Tree.ret x) c') :
    ∃ y, c' = Tree.ret y ∧ Rx x y := by
  generalize e : (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) = c at h
  cases h with
  | ret hx =>
    obtain rfl := Tree.ret_inj e
    exact ⟨_, rfl, hx⟩
  | node _ => exact (Tree.ret_ne_node _ _ _ e).elim

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_node_inv {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {c' : Tree (thrSigF 𝔸 Fml S).R Y} (h : Head Rt Rx (Tree.node a κ) c') :
    ∃ κ', c' = Tree.node a κ' ∧ ∀ r, Rt (κ r) (κ' r) := by
  generalize e : Tree.node a κ = c at h
  cases h with
  | ret _ => exact (Tree.ret_ne_node _ _ _ e.symm).elim
  | @node a₁ κ₁ κ' hκ =>
    obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨κ', rfl, hκ⟩

end Head

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem Step.proof_rel {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {Rx : X → Y → Prop} {σ σ' : Cfg 𝔸 S W Fml X} {τ : Cfg 𝔸 S W Fml Y} {g : Part 𝔸 W Fml}
    {s : 𝔸} {B N : Finset 𝔸} (hR : PRel Rt Rx σ τ) (h : Step M sem σ g s B N σ')
    (hh : ∀ c c' p, σ.pool.val s = some (c, p) → τ.pool.val s = some (c', p) → c ≠ ⊥ →
      Head Rt Rx c c') :
    ∃ τ', Step M sem τ g s B N τ' ∧ PRel Rt Rx σ' τ' := by
  cases h with
  | @base k v κ p e z B b w' h' ht he hpe hact hj' =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, hκ⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    exact ⟨_, Step.base ht' (by rw [hR.proof_part_eq, hR.proof_slots_eq]; exact he) hpe hact hj',
      hR.proof_setThr _ (hκ b) _⟩
  | @fork P Q κ p pc pp pp' z a T' ht hP hpc hsplit hap hao hact hz haz =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, hκ⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    exact ⟨_, Step.fork ht' hP hpc hsplit (by rw [hR.pool.proof_dom_eq]; exact hap)
      (by rw [hR.out.proof_dom_eq]; exact hao) (by rw [hR.tbl]; exact hact)
      (by rw [hR.proof_part_eq, hR.proof_slots_eq]; exact hz) haz,
      ((((hR.proof_setThr _ (hκ _) _).proof_withTbl T').proof_setThr _ (hκ _) _).proof_setTok _ _)⟩
  | @stop κ p Q ht htok hth hpQ =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, -⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    have e : τ.toTbl.thIns s (Q, .stopped p) = σ.toTbl.thIns s (Q, .stopped p) := by rw [hR.tbl]
    refine ⟨_, Step.stop ht' (by rw [hR.tok]; exact htok)
      (by rw [show τ.th = σ.th from congrArg Tbl.th hR.tbl]; exact hth) hpQ, ?_⟩
    rw [e]
    exact ((hR.proof_withTbl _).proof_dropThr _).proof_dropTok _
  | @stopRest κ p r' Q ht htok hpQ hth hr =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, -⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    exact ⟨_, Step.stopRest ht' (by rw [hR.tok]; exact htok) hpQ
      (by rw [show τ.th = σ.th from congrArg Tbl.th hR.tbl]; exact hth)
      (by rw [hR.rest]; exact hr), ((hR.proof_dropThr _).proof_setRest _).proof_dropTok _⟩
  | @ret x p ht =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨y, rfl, hy⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_ret _).symm).proof_ret_inv
    exact ⟨_, Step.ret ht', (hR.proof_dropThr _).proof_putOut _ hy _⟩
  | @join a κ p pq p' T' ht hact =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, hκ⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    exact ⟨_, Step.join ht' (by rw [hR.tbl]; exact hact), (hR.proof_withTbl T').proof_setThr _ (hκ _) _⟩
  | @detach a κ p p' T' ht hact =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, hκ⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    exact ⟨_, Step.detach ht' (by rw [hR.tbl]; exact hact), (hR.proof_withTbl T').proof_setThr _ (hκ _) _⟩
  | @newlock Rf κ p r p' ℓ T' ht hact =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, hκ⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    exact ⟨_, Step.newlock ht' (by rw [hR.tbl]; exact hact), (hR.proof_withTbl T').proof_setThr _ (hκ _) _⟩
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, hκ⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    exact ⟨_, Step.acquire ht' (by rw [hR.tbl]; exact hact), (hR.proof_withTbl T').proof_setThr _ (hκ _) _⟩
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, hκ⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    exact ⟨_, Step.release ht' (by rw [hR.tbl]; exact hact), (hR.proof_withTbl T').proof_setThr _ (hκ _) _⟩
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨c', ht', -⟩ := hR.proof_thr ht
    obtain ⟨κ', rfl, hκ⟩ := (hh _ _ _ ht ht' (Tree.bot_ne_node _ _).symm).proof_node_inv
    exact ⟨_, Step.destroy ht' (by rw [hR.tbl]; exact hact), (hR.proof_withTbl T').proof_setThr _ (hκ _) _⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] in
theorem LRel.proof_flip {Rx : X → Y → Prop} {l : MvLbl 𝔸 W Fml X} {l' : MvLbl 𝔸 W Fml Y}
    (h : LRel Rx l l') : LRel (fun y x => Rx x y) l' l := by
  cases h with
  | quiet => exact .quiet
  | node l₀ => exact .node l₀
  | cont t p o hx => exact .cont t p o hx

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] in
theorem Move.proof_rel {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {Rx : X → Y → Prop} {σ σ' : Cfg 𝔸 S W Fml X} {τ : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hR : PRel Rt Rx σ τ) (h : Move sem σ g l σ' g') :
    ∃ l' τ', Move sem τ g l' τ' g' ∧ PRel Rt Rx σ' τ' ∧ LRel Rx l l' := by
  cases h with
  | quiet h => exact ⟨_, τ, .quiet h, hR, .quiet⟩
  | @node _ l₀ T' hact hn =>
    exact ⟨_, _, .node (by rw [hR.tbl]; exact hact)
      (by rw [hR.pool.proof_dom_eq, hR.out.proof_dom_eq]; exact hn), hR.proof_withTbl T', .node l₀⟩
  | @cont _ t x p p' ho hpp' hj =>
    obtain ⟨⟨y, p₁⟩, e, hy, rfl⟩ := hR.out.proof_left ho
    have hpp : Join p₁ (τ.tokPart t) p' := by rw [hR.proof_tokPart_eq]; exact hpp'
    have hm := Move.cont (sem := sem) e hpp hj
    rw [hR.tok] at hm
    exact ⟨_, _, hm, (hR.proof_dropOut t).proof_dropTok t, .cont t _ _ hy⟩

end Pool

end SSA
