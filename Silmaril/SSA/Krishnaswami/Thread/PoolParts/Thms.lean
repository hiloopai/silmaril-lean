module

public import Silmaril.SSA.Krishnaswami.Thread.PoolParts.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolParts

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolParts.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## Products over two slots -/

namespace BigJoin

variable {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L} {s : Finset ι}
  {i j : ι} {x : L}

/-- A slot with the unit can be left out. -/
theorem erase_emp (hi : i ∈ s) (he : f i = emp) (hx : BigJoin f s x) :
    BigJoin f (s.erase i) x :=
  proof_erase_emp hi he hx

/-- A slot taken out of a product, if it is there: a slot that is not there has the unit. -/
theorem take' (he : i ∉ s → f i = emp) (hx : BigJoin f s x) :
    ∃ r, BigJoin f (s.erase i) r ∧ Join (f i) r x :=
  proof_take' he hx

/-- Two slots taken out of a product. -/
theorem take2 (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hx : BigJoin f s x) :
    ∃ e E, BigJoin f ((s.erase i).erase j) e ∧ Join (f j) e E ∧ BigJoin f (s.erase i) E ∧
      Join (f i) E x := by
  obtain ⟨E, hE, hiE⟩ := hx.take hi
  obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩)
  exact ⟨e, E, he, hje, hE, hiE⟩

/-- New parts at two slots of `s`. -/
theorem keep2 {a b e E' z' : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (he : BigJoin f ((s.erase i).erase j) e) (hb : Join b e E') (ha : Join a E' z') :
    BigJoin (Function.update (Function.update f j b) i a) s z' :=
  replace hi (replace (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩) he hb) ha

/-- A new part at a slot of `s`, and a new slot. -/
theorem add2 {a b E E' z' : L} (hi : i ∈ s) (hj : j ∉ s) (hE : BigJoin f (s.erase i) E)
    (hb : Join b E E') (ha : Join a E' z') :
    BigJoin (Function.update (Function.update f j b) i a) (Insert.insert j s) z' :=
  proof_add2 hi hj hE hb ha

/-- A new part at a slot of `s`, and a slot left out. -/
theorem del2 {a e z' : L} (b : L) (hi : i ∈ s) (hij : i ≠ j)
    (he : BigJoin f ((s.erase i).erase j) e) (ha : Join a e z') :
    BigJoin (Function.update (Function.update f j b) i a) (s.erase j) z' :=
  proof_del2 b hi hij he ha

/-- The part of a slot goes to a new slot. -/
theorem move {k : ι} (hj : j ∈ s) (hk : k ∉ s) (hx : BigJoin f s x) :
    BigJoin (Function.update (Function.update f j emp) k (f j)) (Insert.insert k (s.erase j)) x :=
  proof_move hj hk hx

end BigJoin

/-- To put a cell twice at a name is to put the second. -/
theorem FMap.insert_insert {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] (m : FMap 𝔸 β) (a : 𝔸)
    (b b' : β) : (m.insert a b).insert a b' = m.insert a b' :=
  FMap.ext_val (funext fun x => by by_cases h : x = a <;> simp [h])

-- From Thread/PoolClosed.lean.
/-- Two cells at two names, in either order. -/
theorem FMap.insert_comm {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] (m : FMap 𝔸 β) {a a' : 𝔸}
    (h : a ≠ a') (b b' : β) : (m.insert a b).insert a' b' = (m.insert a' b').insert a b :=
  FMap.proof_insert_comm m h b b'

namespace Pool

section Defs

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X : Type u}

namespace Cfg

/-- Two distinct thread updates commute. Shared by `PoolClosed4` and `PoolFrameRun`. -/
theorem setThr_comm (σ : Cfg 𝔸 S W Fml X) {t a : 𝔸} (h : t ≠ a)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p p' : Part 𝔸 W Fml) :
    (σ.setThr t c p).setThr a c' p' = (σ.setThr a c' p').setThr t c p := by
  simp only [Cfg.setThr]
  rw [FMap.insert_comm _ h]

theorem putTok_none (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) : σ.putTok a none = σ.dropTok a := rfl

theorem putTok_some (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) (Q : Fml) :
    σ.putTok a (some Q) = σ.setTok a Q := rfl

theorem putTok_tok_self (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) (o : Option Fml) :
    (σ.putTok a o).tok.val a = o := by
  cases o <;> simp [putTok]

theorem putTok_tok_of_ne (σ : Cfg 𝔸 S W Fml X) {a b : 𝔸} (h : b ≠ a) (o : Option Fml) :
    (σ.putTok a o).tok.val b = σ.tok.val b := by
  cases o <;> simp [putTok, h]

variable {σ : Cfg 𝔸 S W Fml X}

@[simp] theorem thr_mem_slots {t : 𝔸} : Slot.thr t ∈ σ.slots ↔ t ∈ σ.pool.dom :=
  proof_thr_mem_slots

@[simp] theorem tok_mem_slots {t : 𝔸} : Slot.tok t ∈ σ.slots ↔ t ∈ σ.tok.dom :=
  proof_tok_mem_slots

@[simp] theorem lock_mem_slots {ℓ : 𝔸} : Slot.lock ℓ ∈ σ.slots ↔ ℓ ∈ σ.lk.dom :=
  proof_lock_mem_slots

@[simp] theorem ent_mem_slots {a : 𝔸} : Slot.ent a ∈ σ.slots ↔ a ∈ σ.th.dom :=
  proof_ent_mem_slots

@[simp] theorem out_mem_slots {t : 𝔸} : Slot.out t ∈ σ.slots ↔ t ∈ σ.out.dom :=
  proof_out_mem_slots

@[simp] theorem rest_mem_slots : Slot.rest ∈ σ.slots :=
  proof_rest_mem_slots

@[simp] theorem env_mem_slots : Slot.env ∈ σ.slots :=
  proof_env_mem_slots

theorem slots_setThr (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : (σ.setThr t c p).slots = insert (.thr t) σ.slots := by
  ext i
  cases i <;> simp [setThr]

theorem slots_dropThr (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    (σ.dropThr t).slots = σ.slots.erase (.thr t) := by
  ext i
  cases i <;> simp [dropThr]

theorem slots_setTok (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) (Q : Fml) :
    (σ.setTok a Q).slots = insert (.tok a) σ.slots := by
  ext i
  cases i <;> simp [setTok]

theorem slots_dropTok (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) :
    (σ.dropTok a).slots = σ.slots.erase (.tok a) := by
  ext i
  cases i <;> simp [dropTok]

theorem slots_putOut (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) :
    (σ.putOut t x p).slots = insert (.out t) σ.slots := by
  ext i
  cases i <;> simp [putOut]

theorem slots_dropOut (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    (σ.dropOut t).slots = σ.slots.erase (.out t) := by
  ext i
  cases i <;> simp [dropOut]

theorem slots_setRest (σ : Cfg 𝔸 S W Fml X) (r : Part 𝔸 W Fml) :
    (σ.setRest r).slots = σ.slots := by
  ext i
  cases i <;> simp [setRest]

theorem slots_thIns (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    (σ.withTbl (σ.toTbl.thIns a e)).slots = insert (.ent a) σ.slots := by
  ext i
  cases i <;> simp [withTbl, Tbl.thIns]

theorem slots_thDel (σ : Cfg 𝔸 S W Fml X) (a : 𝔸) :
    (σ.withTbl (σ.toTbl.thDel a)).slots = σ.slots.erase (.ent a) := by
  ext i
  cases i <;> simp [withTbl, Tbl.thDel]

theorem slots_lkIns (σ : Cfg 𝔸 S W Fml X) (ℓ : 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (σ.withTbl (σ.toTbl.lkIns ℓ e)).slots = insert (.lock ℓ) σ.slots := by
  ext i
  cases i <;> simp [withTbl, Tbl.lkIns]

theorem slots_lkDel (σ : Cfg 𝔸 S W Fml X) (ℓ : 𝔸) :
    (σ.withTbl (σ.toTbl.lkDel ℓ)).slots = σ.slots.erase (.lock ℓ) := by
  ext i
  cases i <;> simp [withTbl, Tbl.lkDel]

/-- To put a thread twice is to put the second. -/
theorem setThr_setThr (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p p' : Part 𝔸 W Fml) : (σ.setThr t c p).setThr t c' p' = σ.setThr t c' p' := by
  simp [setThr, FMap.insert_insert]

end Cfg

end Defs

section Parts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

@[simp] theorem optTok_some (t : 𝔸) (Q : Fml) : optTok W t (some Q) = runTok W t Q :=
  proof_optTok_some t Q

@[simp] theorem optTok_none (t : 𝔸) : optTok W t (none : Option Fml) = emp :=
  proof_optTok_none t

namespace Cfg

variable {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}

theorem part_thr_of {t : 𝔸} {e : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml}
    (h : σ.pool.val t = some e) : σ.part g (.thr t) = e.2 := by
  simp [part, h]

theorem tokPart_of {t : 𝔸} {Q : Fml} (h : σ.tok.val t = some Q) :
    σ.tokPart t = runTok W t Q := by
  simp [tokPart, h]

theorem tokPart_none {t : 𝔸} (h : σ.tok.val t = none) : σ.tokPart t = emp := by
  simp [tokPart, h]

theorem part_tok_of {t : 𝔸} {Q : Fml} (h : σ.tok.val t = some Q) :
    σ.part g (.tok t) = runTok W t Q := tokPart_of h

theorem part_tok_none {t : 𝔸} (h : σ.tok.val t = none) : σ.part g (.tok t) = emp :=
  tokPart_none h

theorem part_lock_of {ℓ : 𝔸} {e : Fml × LockE (Part 𝔸 W Fml)} (h : σ.lk.val ℓ = some e) :
    σ.part g (.lock ℓ) = e.2.part := by
  simp [part, h]

theorem part_ent_of {a : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)} (h : σ.th.val a = some e) :
    σ.part g (.ent a) = e.2.part := by
  simp [part, h]

theorem part_out_of {t : 𝔸} {e : X × Part 𝔸 W Fml} (h : σ.out.val t = some e) :
    σ.part g (.out t) = e.2 := by
  simp [part, h]

variable (σ g)

theorem part_setThr (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    (σ.setThr t c p).part g = Function.update (σ.part g) (.thr t) p :=
  proof_part_setThr σ g t c p

theorem part_dropThr (t : 𝔸) :
    (σ.dropThr t).part g = Function.update (σ.part g) (.thr t) emp :=
  proof_part_dropThr σ g t

theorem part_setTok (a : 𝔸) (Q : Fml) :
    (σ.setTok a Q).part g = Function.update (σ.part g) (.tok a) (runTok W a Q) :=
  proof_part_setTok σ g a Q

theorem part_dropTok (a : 𝔸) :
    (σ.dropTok a).part g = Function.update (σ.part g) (.tok a) emp :=
  proof_part_dropTok σ g a

theorem part_putOut (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) :
    (σ.putOut t x p).part g = Function.update (σ.part g) (.out t) p :=
  proof_part_putOut σ g t x p

theorem part_dropOut (t : 𝔸) :
    (σ.dropOut t).part g = Function.update (σ.part g) (.out t) emp :=
  proof_part_dropOut σ g t

theorem part_setRest (r : Part 𝔸 W Fml) :
    (σ.setRest r).part g = Function.update (σ.part g) .rest r :=
  proof_part_setRest σ g r

theorem part_env (g' : Part 𝔸 W Fml) : σ.part g' = Function.update (σ.part g) .env g' :=
  proof_part_env σ g g'

theorem part_thIns (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    (σ.withTbl (σ.toTbl.thIns a e)).part g = Function.update (σ.part g) (.ent a) e.2.part :=
  proof_part_thIns σ g a e

theorem part_thDel (a : 𝔸) :
    (σ.withTbl (σ.toTbl.thDel a)).part g = Function.update (σ.part g) (.ent a) emp :=
  proof_part_thDel σ g a

theorem part_lkIns (ℓ : 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (σ.withTbl (σ.toTbl.lkIns ℓ e)).part g = Function.update (σ.part g) (.lock ℓ) e.2.part :=
  proof_part_lkIns σ g ℓ e

theorem part_lkDel (ℓ : 𝔸) :
    (σ.withTbl (σ.toTbl.lkDel ℓ)).part g = Function.update (σ.part g) (.lock ℓ) emp :=
  proof_part_lkDel σ g ℓ

end Cfg

end Parts

end Pool

end SSA
