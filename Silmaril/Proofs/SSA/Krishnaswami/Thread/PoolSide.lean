module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSide.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSide.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

theorem proof_join_inter {L : Type*} [SepAlg L] {a b c d ab cd z : L} (h₁ : Join a b ab)
    (h₂ : Join c d cd) (h : Join ab cd z) : ∃ ac bd, Join a c ac ∧ Join b d bd ∧ Join ac bd z := by
  obtain ⟨y, hy, hay⟩ := join_assoc h₁ h
  obtain ⟨bc, hbc, hbcd⟩ := join_assoc' hy h₂
  obtain ⟨bd, hbd, hcbd⟩ := join_assoc (join_comm hbc) hbcd
  obtain ⟨ac, hac, hz⟩ := join_assoc' hay hcbd
  exact ⟨ac, bd, hac, hbd, hz⟩

theorem proof_bigJoin_merge {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {i j : ι} {y x : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hx : BigJoin f s x) (hy : Join (f i) (f j) y) :
    BigJoin (Function.update (Function.update f j y) i emp) (s.erase i) x := by
  obtain ⟨e, E, he, hje, -, hiE⟩ := BigJoin.take2 hi hj hij hx
  obtain ⟨y', hy', hx'⟩ := join_assoc' hiE hje
  obtain rfl := join_func hy hy'
  have h := BigJoin.replace (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩) he hx'
  exact h.congr fun k hk => (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _).symm

theorem proof_bigJoin_join2 {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {i j : ι} {x : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hx : BigJoin f s x) : ∃ y, Join (f i) (f j) y := by
  obtain ⟨e, E, -, hje, -, hiE⟩ := BigJoin.take2 hi hj hij hx
  obtain ⟨y, hy, -⟩ := join_assoc' hiE hje
  exact ⟨y, hy⟩

section Mix

variable {𝔸 : Type*} {β : Type*}

namespace Mix

variable {m m' m₁ m₂ : FMap 𝔸 β}

theorem proof_symm (h : Mix m m₁ m₂) : Mix m m₂ m₁ := fun a => (h a).symm

theorem proof_left (h : Mix m m₁ m₂) {a : 𝔸} {x : β} (ha : m₁.val a = some x) : m.val a = some x := by
  rcases h a with ⟨e, -⟩ | ⟨-, e⟩
  · rw [e, ha]
  · rw [ha] at e
    cases e

theorem proof_right (h : Mix m m₁ m₂) {a : 𝔸} {x : β} (ha : m₂.val a = some x) : m.val a = some x :=
  h.proof_symm.proof_left ha

theorem proof_right_none (h : Mix m m₁ m₂) {a : 𝔸} {x : β} (ha : m₁.val a = some x) :
    m₂.val a = none := by
  rcases h a with ⟨-, e⟩ | ⟨-, e⟩
  · exact e
  · rw [ha] at e
    cases e

theorem proof_cases (h : Mix m m₁ m₂) {a : 𝔸} {x : β} (ha : m.val a = some x) :
    (m₁.val a = some x ∧ m₂.val a = none) ∨ (m₂.val a = some x ∧ m₁.val a = none) := by
  rcases h a with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact Or.inl ⟨e.symm.trans ha, e'⟩
  · exact Or.inr ⟨e.symm.trans ha, e'⟩

theorem proof_none_iff (h : Mix m m₁ m₂) {a : 𝔸} :
    m.val a = none ↔ m₁.val a = none ∧ m₂.val a = none := by
  rcases h a with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e]
    exact ⟨fun h => ⟨h, e'⟩, fun h => h.1⟩
  · rw [e]
    exact ⟨fun h => ⟨e', h⟩, fun h => h.2⟩

theorem proof_mem_dom (h : Mix m m₁ m₂) {a : 𝔸} : a ∈ m.dom ↔ a ∈ m₁.dom ∨ a ∈ m₂.dom := by
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
    rcases h.proof_cases hx with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl (FMap.mem_dom_of_eq_some e)
    · exact Or.inr (FMap.mem_dom_of_eq_some e)
  · rintro (ha | ha)
    · obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
      exact FMap.mem_dom_of_eq_some (h.proof_left hx)
    · obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
      exact FMap.mem_dom_of_eq_some (h.proof_right hx)

theorem proof_disjoint (h : Mix m m₁ m₂) : Disjoint m₁.dom m₂.dom :=
  Finset.disjoint_left.2 fun a h₁ h₂ => by
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 h₁
    obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 h₂
    rw [h.proof_right_none hx] at hy
    cases hy

theorem proof_func (h : Mix m m₁ m₂) (h' : Mix m' m₁ m₂) : m = m' :=
  FMap.ext_val (funext fun a => by
    rcases h a with ⟨e, e₂⟩ | ⟨e, e₁⟩ <;> rcases h' a with ⟨e', e₂'⟩ | ⟨e', e₁'⟩
    · rw [e, e']
    · rw [e, e', e₂, e₁']
    · rw [e, e', e₁, e₂']
    · rw [e, e'])

theorem proof_empty_right (m : FMap 𝔸 β) : Mix m m FMap.empty := fun _ => Or.inl ⟨rfl, rfl⟩

variable [DecidableEq 𝔸]

theorem proof_insert_left (h : Mix m m₁ m₂) {a : 𝔸} (ha : m₂.val a = none) (x : β) :
    Mix (m.insert a x) (m₁.insert a x) m₂ := by
  intro b
  by_cases hb : b = a
  · subst hb
    exact Or.inl ⟨by simp, ha⟩
  · simpa [FMap.val_insert_of_ne _ hb] using h b

theorem proof_erase_left (h : Mix m m₁ m₂) {a : 𝔸} (ha : m₂.val a = none) :
    Mix (m.erase a) (m₁.erase a) m₂ := by
  intro b
  by_cases hb : b = a
  · subst hb
    exact Or.inl ⟨by simp, ha⟩
  · simpa [FMap.val_erase_of_ne _ hb] using h b

theorem proof_insert_right (h : Mix m m₁ m₂) {a : 𝔸} (ha : m₁.val a = none) (x : β) :
    Mix (m.insert a x) m₁ (m₂.insert a x) :=
  (h.proof_symm.proof_insert_left ha x).proof_symm

theorem proof_erase_right (h : Mix m m₁ m₂) {a : 𝔸} (ha : m₁.val a = none) :
    Mix (m.erase a) m₁ (m₂.erase a) :=
  (h.proof_symm.proof_erase_left ha).proof_symm

theorem proof_single_erase {a : 𝔸} {x : β} (h : m.val a = some x) :
    Mix m (FMap.single a x) (m.erase a) := by
  intro b
  by_cases hb : b = a
  · subst hb
    exact Or.inl ⟨by simp [h], by simp⟩
  · exact Or.inr ⟨by simp [hb], by simp [hb]⟩

end Mix

end Mix

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

namespace Cfg

variable {σ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_mem_core_thr {a : 𝔸} : Slot.thr a ∈ σ.core ↔ a ∈ σ.pool.dom := by simp [core]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_mem_core_lock {ℓ : 𝔸} : Slot.lock ℓ ∈ σ.core ↔ ℓ ∈ σ.lk.dom := by simp [core]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_mem_core_ent {a : 𝔸} : Slot.ent a ∈ σ.core ↔ a ∈ σ.th.dom := by simp [core]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_mem_core_out {a : 𝔸} : Slot.out a ∈ σ.core ↔ a ∈ σ.out.dom := by simp [core]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_mem_core_tok {a : 𝔸} : Slot.tok a ∈ σ.core ↔ a ∈ σ.tok.dom := by simp [core]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_rest_not_mem_core : Slot.rest ∉ σ.core := by simp [core]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_env_not_mem_core : Slot.env ∉ σ.core := by simp [core]

theorem proof_prod_iff {g z : Part 𝔸 W Fml} :
    BigJoin (σ.part g) σ.slots z ↔
      ∃ x y, BigJoin (σ.part g) σ.core x ∧ Join σ.rest x y ∧ Join g y z := by
  constructor
  · intro h
    obtain ⟨y, hy, hgy⟩ := h.take env_mem_slots
    obtain ⟨x, hx, hrx⟩ := hy.take (Finset.mem_erase.2 ⟨by simp, rest_mem_slots⟩)
    exact ⟨x, y, hx, hrx, hgy⟩
  · rintro ⟨x, y, hx, hrx, hgy⟩
    exact BigJoin.of_take env_mem_slots
      (BigJoin.of_take (Finset.mem_erase.2 ⟨by simp, rest_mem_slots⟩) hx hrx) hgy

theorem proof_prod_dropThr {s : 𝔸} {g e : Part 𝔸 W Fml} :
    BigJoin ((σ.dropThr s).part g) (σ.dropThr s).slots e ↔
      BigJoin (σ.part g) (σ.slots.erase (.thr s)) e := by
  rw [slots_dropThr, part_dropThr]
  constructor
  · intro h
    exact h.congr fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  · intro h
    exact h.congr fun i hi => (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm

theorem proof_setThr_others {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p g R : Part 𝔸 W Fml} :
    BigJoin ((σ.setThr s c p).part g) ((σ.setThr s c p).slots.erase (.thr s)) R ↔
      BigJoin (σ.part g) (σ.slots.erase (.thr s)) R := by
  rw [slots_setThr, Finset.erase_insert_eq_erase, part_setThr]
  constructor
  · intro h
    exact h.congr fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  · intro h
    exact h.congr fun i hi => (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropTok_setTok {a : 𝔸} (h : σ.tok.val a = none) (Q : Fml) :
    (σ.setTok a Q).dropTok a = σ := by
  have e : (σ.tok.insert a Q).erase a = σ.tok := FMap.ext_val (funext fun k => by
    by_cases hk : k = a
    · subst hk
      simp [h]
    · simp [hk])
  show ({ σ with tok := (σ.tok.insert a Q).erase a } : Cfg 𝔸 S W Fml X) = σ
  rw [e]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropTok_of_none {a : 𝔸} (h : σ.tok.val a = none) : σ.dropTok a = σ := by
  have e : σ.tok.erase a = σ.tok := FMap.ext_val (funext fun k => by
    by_cases hk : k = a
    · subst hk
      simp [h]
    · simp [hk])
  show ({ σ with tok := σ.tok.erase a } : Cfg 𝔸 S W Fml X) = σ
  rw [e]

theorem proof_bigJoin_cont {g g' z p p' : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    (h : BigJoin (σ.part g) σ.slots z) (ho : σ.out.val t = some (x, p))
    (hp : Join p (σ.tokPart t) p') (hj : Join g p' g') :
    BigJoin (((σ.dropOut t).dropTok t).part g') ((σ.dropOut t).dropTok t).slots z := by
  obtain ⟨gp, hgp, hg'⟩ := join_assoc' hj hp
  have h1 : BigJoin ((σ.dropOut t).part gp) (σ.dropOut t).slots z := by
    rw [slots_dropOut, part_dropOut, part_env σ g gp]
    exact proof_bigJoin_merge (i := Slot.out t) (j := Slot.env)
      (out_mem_slots.2 (FMap.mem_dom_of_eq_some ho)) env_mem_slots (by simp) h
      (by rw [part_out_of ho]; exact join_comm hgp)
  cases hk : σ.tok.val t with
  | none =>
    have hk' : (σ.dropOut t).tok.val t = none := hk
    rw [tokPart_none hk] at hg'
    obtain rfl : gp = g' := join_func (join_comm (join_emp gp)) (join_comm hg')
    rw [proof_dropTok_of_none hk']
    exact h1
  | some Q =>
    have hk' : (σ.dropOut t).tok.val t = some Q := hk
    rw [slots_dropTok, part_dropTok, part_env (σ.dropOut t) gp g']
    exact proof_bigJoin_merge (i := Slot.tok t) (j := Slot.env)
      (tok_mem_slots.2 (FMap.mem_dom_of_eq_some hk')) env_mem_slots (by simp) h1
      (by rw [part_tok_of hk']; rw [tokPart_of hk] at hg'; exact join_comm hg')

theorem proof_cont_exists {g z p : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    (h : BigJoin (σ.part g) σ.slots z) (ho : σ.out.val t = some (x, p)) :
    ∃ p' g', Join p (σ.tokPart t) p' ∧ Join g p' g' := by
  have hom : Slot.out t ∈ σ.slots := out_mem_slots.2 (FMap.mem_dom_of_eq_some ho)
  cases hk : σ.tok.val t with
  | none =>
    obtain ⟨g', hg'⟩ := proof_bigJoin_join2 (i := Slot.env) (j := Slot.out t) env_mem_slots hom
      (by simp) h
    rw [part_out_of ho] at hg'
    exact ⟨p, g', by rw [tokPart_none hk]; exact join_emp p, hg'⟩
  | some Q =>
    have hkm : Slot.tok t ∈ σ.slots := tok_mem_slots.2 (FMap.mem_dom_of_eq_some hk)
    obtain ⟨p', hp'⟩ := proof_bigJoin_join2 (i := Slot.tok t) (j := Slot.out t) hkm hom (by simp) h
    have h1 := proof_bigJoin_merge (i := Slot.tok t) (j := Slot.out t) hkm hom (by simp) h hp'
    obtain ⟨g', hg'⟩ := proof_bigJoin_join2 (i := Slot.env) (j := Slot.out t)
      (Finset.mem_erase.2 ⟨by simp, env_mem_slots⟩) (Finset.mem_erase.2 ⟨by simp, hom⟩)
      (by simp) h1
    rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
      Function.update_of_ne (by simp), Function.update_self] at hg'
    rw [part_tok_of hk, part_out_of ho] at hp'
    exact ⟨p', g', by rw [tokPart_of hk]; exact join_comm hp', hg'⟩

theorem proof_bigJoin_resume {g z p p' z' : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {o : Option Fml}
    (h : BigJoin (σ.part g) σ.slots z) (ht : t ∉ σ.pool.dom) (hk : σ.tok.val t = none)
    (hp : Join p (optTok W t o) p') (hj : Join z p' z') :
    BigJoin (((σ.setThr t c p).putTok t o).part g) ((σ.setThr t c p).putTok t o).slots z' := by
  obtain ⟨zp, hzp, hz'⟩ := join_assoc' hj hp
  have h1 : BigJoin ((σ.setThr t c p).part g) (σ.setThr t c p).slots zp := by
    rw [part_setThr, slots_setThr]
    exact BigJoin.put (by rw [thr_mem_slots]; exact ht) h (join_comm hzp)
  have hk' : (σ.setThr t c p).tok.val t = none := hk
  cases o with
  | none =>
    obtain rfl : zp = z' := join_func (join_comm (join_emp zp)) (join_comm hz')
    rw [putTok_none, proof_dropTok_of_none hk']
    exact h1
  | some Q =>
    rw [putTok_some, part_setTok, slots_setTok]
    exact BigJoin.put (by rw [tok_mem_slots]; exact FMap.not_mem_dom_iff.2 hk') h1
      (join_comm hz')

theorem proof_part_snd_setThr {s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (c, p)) (hp : p'.2 = p.2) (g : Part 𝔸 W Fml) (i : Slot 𝔸) :
    ((σ.setThr s c' p').part g i).2 = (σ.part g i).2 := by
  rw [part_setThr]
  by_cases hi : i = .thr s
  · subst hi
    rw [Function.update_self, part_thr_of hs, hp]
  · rw [Function.update_of_ne hi]

end Cfg

namespace Split

variable {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}

theorem proof_lk_left (h : Split σ σ₁ σ₂) : σ₁.lk = σ.lk := congrArg Tbl.lk h.tbl

theorem proof_th_left (h : Split σ σ₁ σ₂) : σ₁.th = σ.th := congrArg Tbl.th h.tbl

theorem proof_lk_right (h : Split σ σ₁ σ₂) : σ₂.lk = FMap.empty := congrArg Tbl.lk h.nil

theorem proof_th_right (h : Split σ σ₁ σ₂) : σ₂.th = FMap.empty := congrArg Tbl.th h.nil

theorem proof_core_eq (h : Split σ σ₁ σ₂) : σ.core = σ₁.core ∪ σ₂.core := by
  ext i
  cases i with
  | thr a => simp [Cfg.proof_mem_core_thr, h.pool.proof_mem_dom]
  | tok a => simp [Cfg.proof_mem_core_tok, h.tok.proof_mem_dom]
  | lock ℓ => simp [Cfg.proof_mem_core_lock, h.proof_lk_left, h.proof_lk_right]
  | ent a => simp [Cfg.proof_mem_core_ent, h.proof_th_left, h.proof_th_right]
  | out a => simp [Cfg.proof_mem_core_out, h.out.proof_mem_dom]
  | rest => simp [Cfg.proof_rest_not_mem_core]
  | env => simp [Cfg.proof_env_not_mem_core]

theorem proof_core_disj (h : Split σ σ₁ σ₂) : Disjoint σ₁.core σ₂.core :=
  Finset.disjoint_left.2 fun i h₁ h₂ => by
    cases i with
    | thr a =>
      exact Finset.disjoint_left.1 h.pool.proof_disjoint (Cfg.proof_mem_core_thr.1 h₁) (Cfg.proof_mem_core_thr.1 h₂)
    | tok a =>
      exact Finset.disjoint_left.1 h.tok.proof_disjoint (Cfg.proof_mem_core_tok.1 h₁) (Cfg.proof_mem_core_tok.1 h₂)
    | lock ℓ =>
      have := Cfg.proof_mem_core_lock.1 h₂
      rw [h.proof_lk_right] at this
      simp at this
    | ent a =>
      have := Cfg.proof_mem_core_ent.1 h₂
      rw [h.proof_th_right] at this
      simp at this
    | out a =>
      exact Finset.disjoint_left.1 h.out.proof_disjoint (Cfg.proof_mem_core_out.1 h₁) (Cfg.proof_mem_core_out.1 h₂)
    | rest => exact Cfg.proof_rest_not_mem_core h₁
    | env => exact Cfg.proof_env_not_mem_core h₁

theorem proof_part_left (h : Split σ σ₁ σ₂) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₁.core) :
    σ.part g i = σ₁.part g' i := by
  cases i with
  | thr a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.proof_mem_core_thr.1 hi)
    rw [Cfg.part_thr_of hx, Cfg.part_thr_of (h.pool.proof_left hx)]
  | tok a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.proof_mem_core_tok.1 hi)
    rw [Cfg.part_tok_of hx, Cfg.part_tok_of (h.tok.proof_left hx)]
  | lock ℓ => simp [Cfg.part, h.proof_lk_left]
  | ent a => simp [Cfg.part, h.proof_th_left]
  | out a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.proof_mem_core_out.1 hi)
    rw [Cfg.part_out_of hx, Cfg.part_out_of (h.out.proof_left hx)]
  | rest => exact absurd hi Cfg.proof_rest_not_mem_core
  | env => exact absurd hi Cfg.proof_env_not_mem_core

theorem proof_part_right (h : Split σ σ₁ σ₂) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₂.core) :
    σ.part g i = σ₂.part g' i := by
  cases i with
  | thr a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.proof_mem_core_thr.1 hi)
    rw [Cfg.part_thr_of hx, Cfg.part_thr_of (h.pool.proof_right hx)]
  | tok a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.proof_mem_core_tok.1 hi)
    rw [Cfg.part_tok_of hx, Cfg.part_tok_of (h.tok.proof_right hx)]
  | lock ℓ =>
    have := Cfg.proof_mem_core_lock.1 hi
    rw [h.proof_lk_right] at this
    simp at this
  | ent a =>
    have := Cfg.proof_mem_core_ent.1 hi
    rw [h.proof_th_right] at this
    simp at this
  | out a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.proof_mem_core_out.1 hi)
    rw [Cfg.part_out_of hx, Cfg.part_out_of (h.out.proof_right hx)]
  | rest => exact absurd hi Cfg.proof_rest_not_mem_core
  | env => exact absurd hi Cfg.proof_env_not_mem_core

theorem proof_core_iff (h : Split σ σ₁ σ₂) (g g₁ g₂ : Part 𝔸 W Fml) {x : Part 𝔸 W Fml} :
    BigJoin (σ.part g) σ.core x ↔
      ∃ x₁ x₂, BigJoin (σ₁.part g₁) σ₁.core x₁ ∧ BigJoin (σ₂.part g₂) σ₂.core x₂ ∧
        Join x₁ x₂ x := by
  rw [h.proof_core_eq]
  constructor
  · intro hx
    obtain ⟨x₁, x₂, h₁, h₂, hj⟩ := BigJoin.split h.proof_core_disj hx
    exact ⟨x₁, x₂, h₁.congr fun i hi => h.proof_part_left g g₁ hi,
      h₂.congr fun i hi => h.proof_part_right g g₂ hi, hj⟩
  · rintro ⟨x₁, x₂, h₁, h₂, hj⟩
    exact BigJoin.union h.proof_core_disj (h₁.congr fun i hi => (h.proof_part_left g g₁ hi).symm)
      (h₂.congr fun i hi => (h.proof_part_right g g₂ hi).symm) hj

theorem proof_prod_iff (h : Split σ σ₁ σ₂) {g g₁ z : Part 𝔸 W Fml}
    (hs : BigJoin (σ₂.part g) σ₂.slots g₁) :
    BigJoin (σ.part g) σ.slots z ↔ BigJoin (σ₁.part g₁) σ₁.slots z := by
  obtain ⟨x₂, y₂, hx₂, hr₂, hg₂⟩ := Cfg.proof_prod_iff.1 hs
  refine Cfg.proof_prod_iff.trans (Iff.trans ?_ Cfg.proof_prod_iff.symm)
  constructor
  · rintro ⟨x, y, hx, hrx, hgy⟩
    obtain ⟨x₁, x₂', h₁, h₂, hj⟩ := (h.proof_core_iff g g₁ g).1 hx
    obtain rfl := h₂.func hx₂
    obtain ⟨a, b, ha, hb, hab⟩ := proof_join_inter h.rest hj hrx
    obtain rfl := join_func hb hr₂
    obtain ⟨gb, hgb, hz⟩ := join_assoc' hgy (join_comm hab)
    obtain rfl := join_func hgb hg₂
    exact ⟨x₁, a, h₁, ha, hz⟩
  · rintro ⟨x₁, a, h₁, ha, hz⟩
    obtain ⟨ba, hba, hgz⟩ := join_assoc hg₂ hz
    obtain ⟨r, x, hr, hx, hrx⟩ := proof_join_inter hr₂ ha hba
    obtain rfl := join_func (join_comm hr) h.rest
    exact ⟨x, ba, (h.proof_core_iff g g₁ g).2 ⟨x₁, x₂, h₁, hx₂, join_comm hx⟩, hrx, hgz⟩

theorem proof_side_exists (h : Split σ σ₁ σ₂) {g z : Part 𝔸 W Fml} (hz : BigJoin (σ.part g) σ.slots z) :
    ∃ g₁, BigJoin (σ₂.part g) σ₂.slots g₁ := by
  obtain ⟨x, y, hx, hrx, hgy⟩ := Cfg.proof_prod_iff.1 hz
  obtain ⟨x₁, x₂, h₁, h₂, hj⟩ := (h.proof_core_iff g g g).1 hx
  obtain ⟨a, b, ha, hb, hab⟩ := proof_join_inter h.rest hj hrx
  obtain ⟨gb, hgb, -⟩ := join_assoc' hgy (join_comm hab)
  exact ⟨gb, Cfg.proof_prod_iff.2 ⟨x₂, b, h₂, hb, hgb⟩⟩

theorem proof_withTbl (h : Split σ σ₁ σ₂) (T : Tbl 𝔸 W Fml) : Split (σ.withTbl T) (σ₁.withTbl T) σ₂ :=
  { h with tbl := rfl }

theorem proof_setThr_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.pool.val s = none)
    (hk : σ₂.tok.val s = none) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Split (σ.setThr s c p) (σ₁.setThr s c p) σ₂ :=
  { h with
    pool := h.pool.proof_insert_left hs _
    tokR := fun a ha => by
      rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_insert.1 (show a ∈ insert s σ₁.pool.dom from ha) with rfl | ha
        · exact hk
        · exact h.tokR a (Finset.mem_union_left _ ha)
      · exact h.tokR a (Finset.mem_union_right _ ha) }

theorem proof_dropThr_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.pool.val s = none) :
    Split (σ.dropThr s) (σ₁.dropThr s) σ₂ :=
  { h with
    pool := h.pool.proof_erase_left hs
    tokR := fun a ha => h.tokR a (Finset.union_subset_union_left
      (show (σ₁.dropThr s).pool.dom ⊆ σ₁.pool.dom from Finset.erase_subset _ _) ha) }

theorem proof_setTok_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.pool.val s = none)
    (ho : σ₂.out.val s = none) (hk : σ₂.tok.val s = none) (Q : Fml) :
    Split (σ.setTok s Q) (σ₁.setTok s Q) σ₂ :=
  { h with
    tok := h.tok.proof_insert_left hk _
    tokL := fun a ha => by
      have has : a ≠ s := fun e => (Finset.mem_union.1 ha).elim
        (fun ha => FMap.not_mem_dom_iff.2 hs (e ▸ ha))
        (fun ha => FMap.not_mem_dom_iff.2 ho (e ▸ ha))
      exact (FMap.val_insert_of_ne _ has _).trans (h.tokL a ha) }

theorem proof_dropTok_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hk : σ₂.tok.val s = none) :
    Split (σ.dropTok s) (σ₁.dropTok s) σ₂ :=
  { h with
    tok := h.tok.proof_erase_left hk
    tokL := fun a ha => by
      by_cases has : a = s
      · subst has
        exact FMap.val_erase_self _ _
      · exact (FMap.val_erase_of_ne _ has).trans (h.tokL a ha) }

theorem proof_putOut_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.out.val s = none)
    (hk : σ₂.tok.val s = none) (x : X) (p : Part 𝔸 W Fml) :
    Split (σ.putOut s x p) (σ₁.putOut s x p) σ₂ :=
  { h with
    out := h.out.proof_insert_left hs _
    tokR := fun a ha => by
      rcases Finset.mem_union.1 ha with ha | ha
      · exact h.tokR a (Finset.mem_union_left _ ha)
      · rcases Finset.mem_insert.1 (show a ∈ insert s σ₁.out.dom from ha) with rfl | ha
        · exact hk
        · exact h.tokR a (Finset.mem_union_right _ ha) }

theorem proof_dropOut_left (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₂.out.val s = none) :
    Split (σ.dropOut s) (σ₁.dropOut s) σ₂ :=
  { h with
    out := h.out.proof_erase_left hs
    tokR := fun a ha => h.tokR a (Finset.union_subset_union_right
      (show (σ₁.dropOut s).out.dom ⊆ σ₁.out.dom from Finset.erase_subset _ _) ha) }

theorem proof_setThr_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.pool.val s = none)
    (hk : σ₁.tok.val s = none) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Split (σ.setThr s c p) σ₁ (σ₂.setThr s c p) :=
  { h with
    pool := h.pool.proof_insert_right hs _
    tokL := fun a ha => by
      rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_insert.1 (show a ∈ insert s σ₂.pool.dom from ha) with rfl | ha
        · exact hk
        · exact h.tokL a (Finset.mem_union_left _ ha)
      · exact h.tokL a (Finset.mem_union_right _ ha) }

theorem proof_dropThr_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.pool.val s = none) :
    Split (σ.dropThr s) σ₁ (σ₂.dropThr s) :=
  { h with
    pool := h.pool.proof_erase_right hs
    tokL := fun a ha => h.tokL a (Finset.union_subset_union_left
      (show (σ₂.dropThr s).pool.dom ⊆ σ₂.pool.dom from Finset.erase_subset _ _) ha) }

theorem proof_setTok_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.pool.val s = none)
    (ho : σ₁.out.val s = none) (hk : σ₁.tok.val s = none) (Q : Fml) :
    Split (σ.setTok s Q) σ₁ (σ₂.setTok s Q) :=
  { h with
    tok := h.tok.proof_insert_right hk _
    tokR := fun a ha => by
      have has : a ≠ s := fun e => (Finset.mem_union.1 ha).elim
        (fun ha => FMap.not_mem_dom_iff.2 hs (e ▸ ha))
        (fun ha => FMap.not_mem_dom_iff.2 ho (e ▸ ha))
      exact (FMap.val_insert_of_ne _ has _).trans (h.tokR a ha) }

theorem proof_dropTok_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hk : σ₁.tok.val s = none) :
    Split (σ.dropTok s) σ₁ (σ₂.dropTok s) :=
  { h with
    tok := h.tok.proof_erase_right hk
    tokR := fun a ha => by
      by_cases has : a = s
      · subst has
        exact FMap.val_erase_self _ _
      · exact (FMap.val_erase_of_ne _ has).trans (h.tokR a ha) }

theorem proof_putOut_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.out.val s = none)
    (hk : σ₁.tok.val s = none) (x : X) (p : Part 𝔸 W Fml) :
    Split (σ.putOut s x p) σ₁ (σ₂.putOut s x p) :=
  { h with
    out := h.out.proof_insert_right hs _
    tokL := fun a ha => by
      rcases Finset.mem_union.1 ha with ha | ha
      · exact h.tokL a (Finset.mem_union_left _ ha)
      · rcases Finset.mem_insert.1 (show a ∈ insert s σ₂.out.dom from ha) with rfl | ha
        · exact hk
        · exact h.tokL a (Finset.mem_union_right _ ha) }

theorem proof_dropOut_right (h : Split σ σ₁ σ₂) {s : 𝔸} (hs : σ₁.out.val s = none) :
    Split (σ.dropOut s) σ₁ (σ₂.dropOut s) :=
  { h with
    out := h.out.proof_erase_right hs
    tokL := fun a ha => h.tokL a (Finset.union_subset_union_right
      (show (σ₂.dropOut s).out.dom ⊆ σ₂.out.dom from Finset.erase_subset _ _) ha) }

theorem proof_func (h : Split σ σ₁ σ₂) (h' : Split σ' σ₁ σ₂) : σ = σ' := by
  obtain ⟨T, pool, tok, out, rest⟩ := σ
  obtain ⟨T', pool', tok', out', rest'⟩ := σ'
  obtain rfl : T = T' := h.tbl.symm.trans h'.tbl
  obtain rfl : pool = pool' := h.pool.proof_func h'.pool
  obtain rfl : tok = tok' := h.tok.proof_func h'.tok
  obtain rfl : out = out' := h.out.proof_func h'.out
  obtain rfl : rest = rest' := join_func h.rest h'.rest
  rfl

theorem proof_atBot_iff (h : Split σ σ₁ σ₂) : σ.AtBot ↔ σ₁.AtBot ∨ σ₂.AtBot := by
  constructor
  · rintro ⟨a, p, ha⟩
    rcases h.pool.proof_cases ha with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl ⟨a, p, e⟩
    · exact Or.inr ⟨a, p, e⟩
  · rintro (⟨a, p, ha⟩ | ⟨a, p, ha⟩)
    · exact ⟨a, p, h.pool.proof_left ha⟩
    · exact ⟨a, p, h.pool.proof_right ha⟩

theorem proof_carries (σ₂ : Cfg 𝔸 S W Fml X) :
    Carries (fun σ σ₁ => Split σ σ₁ σ₂)
      (fun s => σ₂.pool.val s = none ∧ σ₂.out.val s = none ∧ σ₂.tok.val s = none) where
  tbl T h := h.proof_withTbl T
  setThr c p h hs := h.proof_setThr_left hs.1 hs.2.2 c p
  dropThr h hs := h.proof_dropThr_left hs.1
  putOut x p h hs := h.proof_putOut_left hs.2.1 hs.2.2 x p
  dropOut h hs := h.proof_dropOut_left hs.2.1
  setTok Q h hs := h.proof_setTok_left hs.1 hs.2.1 hs.2.2 Q
  dropTok h hs := h.proof_dropTok_left hs.2.2

theorem proof_start {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hto : t ∉ σ.out.dom) :
    Split σ (Cfg.one σ.toTbl t c p (σ.tok.val t)) (((σ.dropThr t).dropTok t).withTbl Tbl.nil) where
  tbl := rfl
  nil := rfl
  pool := Mix.proof_single_erase ht
  tok := fun b => by
    show (σ.tok.val b = (tokOne t (σ.tok.val t)).val b ∧ (σ.tok.erase t).val b = none) ∨
      (σ.tok.val b = (σ.tok.erase t).val b ∧ (tokOne t (σ.tok.val t)).val b = none)
    by_cases hb : b = t
    · subst hb
      exact Or.inl ⟨(tokOne_val_self b _).symm, FMap.val_erase_self _ _⟩
    · exact Or.inr ⟨(FMap.val_erase_of_ne _ hb).symm, tokOne_val_of_ne hb _⟩
  tokL := fun s hs => by
    have hst : s ≠ t := (Finset.mem_union.1 hs).elim
      (fun hs => Finset.ne_of_mem_erase (show s ∈ σ.pool.dom.erase t from hs))
      (fun hs e => hto (e ▸ (show s ∈ σ.out.dom from hs)))
    exact tokOne_val_of_ne hst _
  tokR := fun s hs => by
    obtain rfl : s = t := (Finset.mem_union.1 hs).elim
      (fun hs => Finset.mem_singleton.1 (show s ∈ ({t} : Finset 𝔸) from hs))
      (fun hs => absurd (show s ∈ (∅ : Finset 𝔸) from hs) (Finset.notMem_empty _))
    exact FMap.val_erase_self _ _
  out := (Mix.proof_empty_right σ.out).proof_symm
  rest := join_comm (join_emp σ.rest)

end Split

end Pool

end SSA
