module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSide.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolSide

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSide.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

/-- `(a · b) · (c · d) = (a · c) · (b · d)`. -/
theorem join_inter {L : Type*} [SepAlg L] {a b c d ab cd z : L} (h₁ : Join a b ab)
    (h₂ : Join c d cd) (h : Join ab cd z) : ∃ ac bd, Join a c ac ∧ Join b d bd ∧ Join ac bd z :=
  proof_join_inter h₁ h₂ h

/-- Two slots of a product compose. -/
theorem bigJoin_join {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {i j : ι} {x : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hx : BigJoin f s x) : ∃ y, Join (f i) (f j) y := by
  obtain ⟨e, E, -, hje, -, hiE⟩ := BigJoin.take2 hi hj hij hx
  obtain ⟨y, hy, -⟩ := join_assoc' hiE hje
  exact ⟨y, hy⟩

/-- The part of the slot `i` goes to the slot `j`, and the slot `i` is left out. -/
theorem bigJoin_merge {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {i j : ι} {y x : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hx : BigJoin f s x) (hy : Join (f i) (f j) y) :
    BigJoin (Function.update (Function.update f j y) i emp) (s.erase i) x :=
  proof_bigJoin_merge hi hj hij hx hy

/-- Two slots of a product compose. -/
theorem bigJoin_join2 {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {i j : ι} {x : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hx : BigJoin f s x) : ∃ y, Join (f i) (f j) y :=
  proof_bigJoin_join2 hi hj hij hx

section Mix

variable {𝔸 : Type*} {β : Type*}

namespace Mix

variable {m m' m₁ m₂ : FMap 𝔸 β}

theorem symm (h : Mix m m₁ m₂) : Mix m m₂ m₁ :=
  proof_symm h

theorem left (h : Mix m m₁ m₂) {a : 𝔸} {x : β} (ha : m₁.val a = some x) : m.val a = some x :=
  proof_left h ha

theorem right (h : Mix m m₁ m₂) {a : 𝔸} {x : β} (ha : m₂.val a = some x) : m.val a = some x :=
  proof_right h ha

theorem right_none (h : Mix m m₁ m₂) {a : 𝔸} {x : β} (ha : m₁.val a = some x) :
    m₂.val a = none :=
  proof_right_none h ha

theorem left_none (h : Mix m m₁ m₂) {a : 𝔸} {x : β} (ha : m₂.val a = some x) : m₁.val a = none :=
  h.symm.right_none ha

theorem cases (h : Mix m m₁ m₂) {a : 𝔸} {x : β} (ha : m.val a = some x) :
    (m₁.val a = some x ∧ m₂.val a = none) ∨ (m₂.val a = some x ∧ m₁.val a = none) :=
  proof_cases h ha

theorem none_iff (h : Mix m m₁ m₂) {a : 𝔸} :
    m.val a = none ↔ m₁.val a = none ∧ m₂.val a = none :=
  proof_none_iff h

theorem mem_dom (h : Mix m m₁ m₂) {a : 𝔸} : a ∈ m.dom ↔ a ∈ m₁.dom ∨ a ∈ m₂.dom :=
  proof_mem_dom h

theorem dom_left (h : Mix m m₁ m₂) : m₁.dom ⊆ m.dom := fun _ ha => h.mem_dom.2 (Or.inl ha)

theorem dom_right (h : Mix m m₁ m₂) : m₂.dom ⊆ m.dom := fun _ ha => h.mem_dom.2 (Or.inr ha)

theorem disjoint (h : Mix m m₁ m₂) : Disjoint m₁.dom m₂.dom :=
  proof_disjoint h

theorem func (h : Mix m m₁ m₂) (h' : Mix m' m₁ m₂) : m = m' :=
  proof_func h h'

theorem empty_right (m : FMap 𝔸 β) : Mix m m FMap.empty :=
  proof_empty_right m

variable [DecidableEq 𝔸]

theorem insert_left (h : Mix m m₁ m₂) {a : 𝔸} (ha : m₂.val a = none) (x : β) :
    Mix (m.insert a x) (m₁.insert a x) m₂ :=
  proof_insert_left h ha x

theorem erase_left (h : Mix m m₁ m₂) {a : 𝔸} (ha : m₂.val a = none) :
    Mix (m.erase a) (m₁.erase a) m₂ :=
  proof_erase_left h ha

theorem insert_right (h : Mix m m₁ m₂) {a : 𝔸} (ha : m₁.val a = none) (x : β) :
    Mix (m.insert a x) m₁ (m₂.insert a x) :=
  proof_insert_right h ha x

theorem erase_right (h : Mix m m₁ m₂) {a : 𝔸} (ha : m₁.val a = none) :
    Mix (m.erase a) m₁ (m₂.erase a) :=
  proof_erase_right h ha

theorem single_erase {a : 𝔸} {x : β} (h : m.val a = some x) :
    Mix m (FMap.single a x) (m.erase a) :=
  proof_single_erase h

end Mix

end Mix

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

namespace Cfg

variable {σ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem mem_core_thr {a : 𝔸} : Slot.thr a ∈ σ.core ↔ a ∈ σ.pool.dom :=
  proof_mem_core_thr

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem mem_core_lock {ℓ : 𝔸} : Slot.lock ℓ ∈ σ.core ↔ ℓ ∈ σ.lk.dom :=
  proof_mem_core_lock

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem mem_core_ent {a : 𝔸} : Slot.ent a ∈ σ.core ↔ a ∈ σ.th.dom :=
  proof_mem_core_ent

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem mem_core_out {a : 𝔸} : Slot.out a ∈ σ.core ↔ a ∈ σ.out.dom :=
  proof_mem_core_out

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem mem_core_tok {a : 𝔸} : Slot.tok a ∈ σ.core ↔ a ∈ σ.tok.dom :=
  proof_mem_core_tok

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem rest_not_mem_core : Slot.rest ∉ σ.core :=
  proof_rest_not_mem_core

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem env_not_mem_core : Slot.env ∉ σ.core :=
  proof_env_not_mem_core

/-- The product of a pool is the product of its core, with its rest and the part of the
environment. -/
theorem prod_iff {g z : Part 𝔸 W Fml} :
    BigJoin (σ.part g) σ.slots z ↔
      ∃ x y, BigJoin (σ.part g) σ.core x ∧ Join σ.rest x y ∧ Join g y z :=
  proof_prod_iff

/-- The product of the pool without the thread `s` is the product of the other slots. -/
theorem prod_dropThr {s : 𝔸} {g e : Part 𝔸 W Fml} :
    BigJoin ((σ.dropThr s).part g) (σ.dropThr s).slots e ↔
      BigJoin (σ.part g) (σ.slots.erase (.thr s)) e :=
  proof_prod_dropThr

/-- The part of a thread, and the product of the other slots. -/
theorem take_thr {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p g z : Part 𝔸 W Fml}
    (h : BigJoin (σ.part g) σ.slots z) (hs : σ.pool.val s = some (c, p)) :
    ∃ R, BigJoin (σ.part g) (σ.slots.erase (.thr s)) R ∧ Join p R z := by
  obtain ⟨R, hR, hj⟩ := h.take (thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
  rw [part_thr_of hs] at hj
  exact ⟨R, hR, hj⟩

/-- The product of the other slots, after the thread `s` is put. -/
theorem setThr_others {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p g R : Part 𝔸 W Fml} :
    BigJoin ((σ.setThr s c p).part g) ((σ.setThr s c p).slots.erase (.thr s)) R ↔
      BigJoin (σ.part g) (σ.slots.erase (.thr s)) R :=
  proof_setThr_others

/-- The part of the environment, and the product of the other slots. -/
theorem take_env {g z : Part 𝔸 W Fml} (h : BigJoin (σ.part g) σ.slots z) :
    ∃ R, BigJoin (σ.part g) (σ.slots.erase .env) R ∧ Join g R z :=
  h.take env_mem_slots

/-- The product of the slots other than the environment does not depend on its part. -/
theorem env_others {g g' R : Part 𝔸 W Fml} (h : BigJoin (σ.part g) (σ.slots.erase .env) R) :
    BigJoin (σ.part g') (σ.slots.erase .env) R := by
  rw [part_env σ g g']
  exact h.congr fun i hi => (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A run token that is put, and taken: the pool had none of the id. -/
theorem dropTok_setTok {a : 𝔸} (h : σ.tok.val a = none) (Q : Fml) :
    (σ.setTok a Q).dropTok a = σ :=
  proof_dropTok_setTok h Q

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A run token that the pool has not is taken: nothing changes. -/
theorem dropTok_of_none {a : 𝔸} (h : σ.tok.val a = none) : σ.dropTok a = σ :=
  proof_dropTok_of_none h

/-- A result goes to the environment with the run token of its thread: the product of the parts
is the same. -/
theorem bigJoin_cont {g g' z p p' : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    (h : BigJoin (σ.part g) σ.slots z) (ho : σ.out.val t = some (x, p))
    (hp : Join p (σ.tokPart t) p') (hj : Join g p' g') :
    BigJoin (((σ.dropOut t).dropTok t).part g') ((σ.dropOut t).dropTok t).slots z :=
  proof_bigJoin_cont h ho hp hj

/-- The part of a result composes with the run token of its thread, and the two with the part of
the environment. -/
theorem cont_exists {g z p : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    (h : BigJoin (σ.part g) σ.slots z) (ho : σ.out.val t = some (x, p)) :
    ∃ p' g', Join p (σ.tokPart t) p' ∧ Join g p' g' :=
  proof_cont_exists h ho

/-- A thread is put with its run token, or with none: the product of the parts has its part and
the token besides. -/
theorem bigJoin_resume {g z p p' z' : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {o : Option Fml}
    (h : BigJoin (σ.part g) σ.slots z) (ht : t ∉ σ.pool.dom) (hk : σ.tok.val t = none)
    (hp : Join p (optTok W t o) p') (hj : Join z p' z') :
    BigJoin (((σ.setThr t c p).putTok t o).part g) ((σ.setThr t c p).putTok t o).slots z' :=
  proof_bigJoin_resume h ht hk hp hj

/-- The tokens of the parts of a pool do not depend on the tree of a thread, or on the model
state of its part. -/
theorem part_snd_setThr {s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (c, p)) (hp : p'.2 = p.2) (g : Part 𝔸 W Fml) (i : Slot 𝔸) :
    ((σ.setThr s c' p').part g i).2 = (σ.part g i).2 :=
  proof_part_snd_setThr hs hp g i

end Cfg

/-- The tokens of a product are the product of the tokens. -/
theorem bigJoin_snd {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {x : Part 𝔸 W Fml} (h : BigJoin f s x) : BigJoin (fun i => (f i).2) s x.2 :=
  h.map Prod.snd rfl fun _ _ _ hj => hj.2

namespace Split

variable {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}

theorem lk_left (h : Split σ σ₁ σ₂) : σ₁.lk = σ.lk :=
  proof_lk_left h

theorem th_left (h : Split σ σ₁ σ₂) : σ₁.th = σ.th :=
  proof_th_left h

theorem lk_right (h : Split σ σ₁ σ₂) : σ₂.lk = FMap.empty :=
  proof_lk_right h

theorem th_right (h : Split σ σ₁ σ₂) : σ₂.th = FMap.empty :=
  proof_th_right h

theorem core_eq (h : Split σ σ₁ σ₂) : σ.core = σ₁.core ∪ σ₂.core :=
  proof_core_eq h

theorem core_disj (h : Split σ σ₁ σ₂) : Disjoint σ₁.core σ₂.core :=
  proof_core_disj h

theorem part_left (h : Split σ σ₁ σ₂) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₁.core) :
    σ.part g i = σ₁.part g' i :=
  proof_part_left h g g' hi

theorem part_right (h : Split σ σ₁ σ₂) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₂.core) :
    σ.part g i = σ₂.part g' i :=
  proof_part_right h g g' hi

/-- The product of the core is the product of the two cores. -/
theorem core_iff (h : Split σ σ₁ σ₂) (g g₁ g₂ : Part 𝔸 W Fml) {x : Part 𝔸 W Fml} :
    BigJoin (σ.part g) σ.core x ↔
      ∃ x₁ x₂, BigJoin (σ₁.part g₁) σ₁.core x₁ ∧ BigJoin (σ₂.part g₂) σ₂.core x₂ ∧
        Join x₁ x₂ x :=
  proof_core_iff h g g₁ g₂

/-- **The product is the same in the two readings.**  The product of `σ` beside `g` is the product
of `σ₁` beside `g₁`, the product of `σ₂` beside `g`. -/
theorem prod_iff (h : Split σ σ₁ σ₂) {g g₁ z : Part 𝔸 W Fml}
    (hs : BigJoin (σ₂.part g) σ₂.slots g₁) :
    BigJoin (σ.part g) σ.slots z ↔ BigJoin (σ₁.part g₁) σ₁.slots z :=
  proof_prod_iff h hs

/-- The product of `σ₂` beside `g` is defined, if the product of `σ` is. -/
theorem side_exists (h : Split σ σ₁ σ₂) {g z : Part 𝔸 W Fml} (hz : BigJoin (σ.part g) σ.slots z) :
    ∃ g₁, BigJoin (σ₂.part g) σ₂.slots g₁ :=
  proof_side_exists h hz

theorem pool_sub_left (h : Split σ σ₁ σ₂) : σ₁.pool.dom ⊆ σ.pool.dom := h.pool.dom_left

theorem pool_sub_right (h : Split σ σ₁ σ₂) : σ₂.pool.dom ⊆ σ.pool.dom := h.pool.dom_right

theorem out_sub_left (h : Split σ σ₁ σ₂) : σ₁.out.dom ⊆ σ.out.dom := h.out.dom_left

theorem out_sub_right (h : Split σ σ₁ σ₂) : σ₂.out.dom ⊆ σ.out.dom := h.out.dom_right

/-- The fit is the same condition: from the pool to its first part. -/
theorem fitsAt_left (h : Split σ σ₁ σ₂) {g g₁ z : Part 𝔸 W Fml}
    (hs : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z) : FitsAt sem σ₁ g₁ z :=
  ⟨(h.prod_iff hs).1 hF.prod, by rw [h.tbl]; exact hF.agree, by rw [h.tbl]; exact hF.good,
    Disjoint.mono h.pool_sub_left h.out_sub_left hF.out⟩

/-- The fit is the same condition: from the first part to the pool, in which no thread has a
result in the outbox. -/
theorem fitsAt_of_left (h : Split σ σ₁ σ₂) {g g₁ z : Part 𝔸 W Fml}
    (hs : BigJoin (σ₂.part g) σ₂.slots g₁) (hd : Disjoint σ.pool.dom σ.out.dom)
    (hF : FitsAt sem σ₁ g₁ z) : FitsAt sem σ g z :=
  ⟨(h.prod_iff hs).2 hF.prod, by rw [← h.tbl]; exact hF.agree, by rw [← h.tbl]; exact hF.good, hd⟩

/-! ### Changes -/

theorem withTbl (h : Split σ σ₁ σ₂) (T : Tbl 𝔸 W Fml) : Split (σ.withTbl T) (σ₁.withTbl T) σ₂ :=
  proof_withTbl h T

/-- A thread is put in the first: the second has no run token of it. -/
theorem setThr_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.pool.val s = none)
    (hk : σ₂.tok.val s = none) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Split (σ.setThr s c p) (σ₁.setThr s c p) σ₂ :=
  proof_setThr_left h hs hk c p

theorem dropThr_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.pool.val s = none) :
    Split (σ.dropThr s) (σ₁.dropThr s) σ₂ :=
  proof_dropThr_left h hs

/-- A run token is put in the first: the thread is not of the second. -/
theorem setTok_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.pool.val s = none)
    (ho : σ₂.out.val s = none) (hk : σ₂.tok.val s = none) (Q : Fml) :
    Split (σ.setTok s Q) (σ₁.setTok s Q) σ₂ :=
  proof_setTok_left h hs ho hk Q

theorem dropTok_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hk : σ₂.tok.val s = none) :
    Split (σ.dropTok s) (σ₁.dropTok s) σ₂ :=
  proof_dropTok_left h hk

/-- A result is put in the first: the second has no run token of it. -/
theorem putOut_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.out.val s = none)
    (hk : σ₂.tok.val s = none) (x : X) (p : Part 𝔸 W Fml) :
    Split (σ.putOut s x p) (σ₁.putOut s x p) σ₂ :=
  proof_putOut_left h hs hk x p

theorem dropOut_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.out.val s = none) :
    Split (σ.dropOut s) (σ₁.dropOut s) σ₂ :=
  proof_dropOut_left h hs

theorem setRest_left (h : Split σ σ₁ σ₂) {r₁ r : Part 𝔸 W Fml} (hr : Join r₁ σ₂.rest r) :
    Split (σ.setRest r) (σ₁.setRest r₁) σ₂ :=
  { h with rest := hr }

/-- A thread is put in the second: the first has no run token of it. -/
theorem setThr_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.pool.val s = none)
    (hk : σ₁.tok.val s = none) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Split (σ.setThr s c p) σ₁ (σ₂.setThr s c p) :=
  proof_setThr_right h hs hk c p

theorem dropThr_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.pool.val s = none) :
    Split (σ.dropThr s) σ₁ (σ₂.dropThr s) :=
  proof_dropThr_right h hs

/-- A run token is put in the second: the thread is not of the first. -/
theorem setTok_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.pool.val s = none)
    (ho : σ₁.out.val s = none) (hk : σ₁.tok.val s = none) (Q : Fml) :
    Split (σ.setTok s Q) σ₁ (σ₂.setTok s Q) :=
  proof_setTok_right h hs ho hk Q

theorem dropTok_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hk : σ₁.tok.val s = none) :
    Split (σ.dropTok s) σ₁ (σ₂.dropTok s) :=
  proof_dropTok_right h hk

/-- A result is put in the second: the first has no run token of it. -/
theorem putOut_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.out.val s = none)
    (hk : σ₁.tok.val s = none) (x : X) (p : Part 𝔸 W Fml) :
    Split (σ.putOut s x p) σ₁ (σ₂.putOut s x p) :=
  proof_putOut_right h hs hk x p

theorem dropOut_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.out.val s = none) :
    Split (σ.dropOut s) σ₁ (σ₂.dropOut s) :=
  proof_dropOut_right h hs

/-- A run token, or none, is put in the second: the thread is not of the first. -/
theorem putTok_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.pool.val s = none)
    (ho : σ₁.out.val s = none) (hk : σ₁.tok.val s = none) (o : Option Fml) :
    Split (σ.putTok s o) σ₁ (σ₂.putTok s o) := by
  cases o with
  | none => exact h.dropTok_right hk
  | some Q => exact h.setTok_right hs ho hk Q

theorem setRest_right (h : Split σ σ₁ σ₂) {r₂ r : Part 𝔸 W Fml} (hr : Join σ₁.rest r₂ r) :
    Split (σ.setRest r) σ₁ (σ₂.setRest r₂) :=
  { h with rest := hr }

/-- The run token of a thread, or of a result, of the first is with the first. -/
theorem tok_left' (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : s ∈ σ₁.pool.dom ∪ σ₁.out.dom) :
    σ₁.tok.val s = σ.tok.val s := by
  rcases h.tok s with ⟨e, -⟩ | ⟨e, e'⟩
  · exact e.symm
  · rw [e, h.tokR s hs]; exact e'

/-- The run token of a thread, or of a result, of the second is with the second. -/
theorem tok_right' (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : s ∈ σ₂.pool.dom ∪ σ₂.out.dom) :
    σ₂.tok.val s = σ.tok.val s := by
  rcases h.tok s with ⟨e, e'⟩ | ⟨e, -⟩
  · rw [e, h.tokL s hs]; exact e'
  · exact e.symm

/-- The run token of a thread of the first is with the first. -/
theorem tok_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : s ∈ σ₁.pool.dom) :
    σ₁.tok.val s = σ.tok.val s := h.tok_left' (Finset.mem_union_left _ hs)

/-- The run token of a thread of the second is with the second. -/
theorem tok_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : s ∈ σ₂.pool.dom) :
    σ₂.tok.val s = σ.tok.val s := h.tok_right' (Finset.mem_union_left _ hs)

/-- The run token of a result of the first is with the first. -/
theorem tok_left_out (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : s ∈ σ₁.out.dom) :
    σ₁.tok.val s = σ.tok.val s := h.tok_left' (Finset.mem_union_right _ hs)

/-- The run token of a result of the second is with the second. -/
theorem tok_right_out (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : s ∈ σ₂.out.dom) :
    σ₂.tok.val s = σ.tok.val s := h.tok_right' (Finset.mem_union_right _ hs)

/-- The part of the run token of a result of the first. -/
theorem tokPart_left_out (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : s ∈ σ₁.out.dom) :
    σ₁.tokPart s = σ.tokPart s := by
  unfold Cfg.tokPart
  rw [h.tok_left_out hs]

/-- The part of the run token of a result of the second. -/
theorem tokPart_right_out (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : s ∈ σ₂.out.dom) :
    σ₂.tokPart s = σ.tokPart s := by
  unfold Cfg.tokPart
  rw [h.tok_right_out hs]

/-- The part of the run token of a thread of the second. -/
theorem tokPart_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : s ∈ σ₂.pool.dom) :
    σ₂.tokPart s = σ.tokPart s := by
  unfold Cfg.tokPart
  rw [h.tok_right hs]

/-- The first has no run token of an id of which the whole has none. -/
theorem tok_left_none (h : Split σ σ₁ σ₂) {g z : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) {a : 𝔸} (ha : a ∉ z.2.2.2.dom) :
    σ₁.tok.val a = none := by
  cases hQ : σ₁.tok.val a with
  | none => rfl
  | some Q => exact absurd (FMap.mem_dom_of_eq_some (Cfg.tok_whole hz (h.tok.left hQ))) ha

/-- The second has no run token of an id of which the whole has none. -/
theorem tok_right_none (h : Split σ σ₁ σ₂) {g z : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) {a : 𝔸} (ha : a ∉ z.2.2.2.dom) :
    σ₂.tok.val a = none := by
  cases hQ : σ₂.tok.val a with
  | none => rfl
  | some Q => exact absurd (FMap.mem_dom_of_eq_some (Cfg.tok_whole hz (h.tok.right hQ))) ha

/-- The pool is determined by its two parts. -/
theorem func (h : Split σ σ₁ σ₂) (h' : Split σ' σ₁ σ₂) : σ = σ' :=
  proof_func h h'

/-- A thread at `⊥` is in one of the two. -/
theorem atBot_iff (h : Split σ σ₁ σ₂) : σ.AtBot ↔ σ₁.AtBot ∨ σ₂.AtBot :=
  proof_atBot_iff h

/-- A change in the first part is a change in the pool. -/
theorem carries (σ₂ : Cfg 𝔸 S W Fml X) :
    Carries (fun σ σ₁ => Split σ σ₁ σ₂)
      (fun s => σ₂.pool.val s = none ∧ σ₂.out.val s = none ∧ σ₂.tok.val s = none) :=
  proof_carries σ₂

/-- A pool is one of its threads with its run token, and the rest of it, side by side. -/
theorem start {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hto : t ∉ σ.out.dom) :
    Split σ (Cfg.one σ.toTbl t c p (σ.tok.val t)) (((σ.dropThr t).dropTok t).withTbl Tbl.nil) :=
  proof_start ht hto

end Split

end Pool

end SSA
