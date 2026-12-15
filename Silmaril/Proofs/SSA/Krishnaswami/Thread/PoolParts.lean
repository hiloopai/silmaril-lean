module

public import Silmaril.SSA.Krishnaswami.Thread.PoolParts.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolParts.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace BigJoin

variable {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L} {s : Finset ι}
  {i j : ι} {x : L}

theorem proof_erase_emp (hi : i ∈ s) (he : f i = emp) (hx : BigJoin f s x) :
    BigJoin f (s.erase i) x := by
  obtain ⟨r, hr, hj⟩ := hx.take hi
  rw [he] at hj
  obtain rfl : x = r := join_func hj (join_comm (join_emp r))
  exact hr

theorem proof_take' (he : i ∉ s → f i = emp) (hx : BigJoin f s x) :
    ∃ r, BigJoin f (s.erase i) r ∧ Join (f i) r x := by
  by_cases hi : i ∈ s
  · exact hx.take hi
  · rw [Finset.erase_eq_of_notMem hi, he hi]
    exact ⟨x, hx, join_comm (join_emp x)⟩

theorem proof_add2 {a b E E' z' : L} (hi : i ∈ s) (hj : j ∉ s) (hE : BigJoin f (s.erase i) E)
    (hb : Join b E E') (ha : Join a E' z') :
    BigJoin (Function.update (Function.update f j b) i a) (Insert.insert j s) z' := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have h1 := put (fun h => hj (Finset.mem_of_mem_erase h)) hE hb
  have h2 : (Insert.insert j s).erase i = Insert.insert j (s.erase i) :=
    Finset.erase_insert_of_ne (Ne.symm hij)
  exact replace (Finset.mem_insert_of_mem hi) (by rw [h2]; exact h1) ha

theorem proof_del2 {a e z' : L} (b : L) (hi : i ∈ s) (hij : i ≠ j)
    (he : BigJoin f ((s.erase i).erase j) e) (ha : Join a e z') :
    BigJoin (Function.update (Function.update f j b) i a) (s.erase j) z' := by
  have h1 : BigJoin (Function.update f j b) ((s.erase j).erase i) e := by
    rw [Finset.erase_right_comm]
    exact he.congr fun k hk => (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _).symm
  exact replace (Finset.mem_erase.2 ⟨hij, hi⟩) h1 ha

theorem proof_move {k : ι} (hj : j ∈ s) (hk : k ∉ s) (hx : BigJoin f s x) :
    BigJoin (Function.update (Function.update f j emp) k (f j)) (Insert.insert k (s.erase j)) x := by
  obtain ⟨r, hr, hjr⟩ := hx.take hj
  have hk' : k ∉ s.erase j := fun h => hk (Finset.mem_of_mem_erase h)
  exact put hk'
    (hr.congr fun i hi => (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm) hjr

end BigJoin

-- From Thread/PoolClosed.lean.
theorem FMap.proof_insert_comm {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] (m : FMap 𝔸 β) {a a' : 𝔸}
    (h : a ≠ a') (b b' : β) : (m.insert a b).insert a' b' = (m.insert a' b').insert a b := by
  refine FMap.ext_val (funext fun x => ?_)
  by_cases h1 : x = a
  · subst h1
    rw [FMap.val_insert_of_ne _ h, FMap.val_insert_self, FMap.val_insert_self]
  · by_cases h2 : x = a'
    · subst h2
      rw [FMap.val_insert_self, FMap.val_insert_of_ne _ h1, FMap.val_insert_self]
    · rw [FMap.val_insert_of_ne _ h2, FMap.val_insert_of_ne _ h1, FMap.val_insert_of_ne _ h1,
        FMap.val_insert_of_ne _ h2]

namespace Pool

section Defs

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X : Type u}

namespace Cfg

variable {σ : Cfg 𝔸 S W Fml X}

@[local simp] theorem proof_thr_mem_slots {t : 𝔸} : Slot.thr t ∈ σ.slots ↔ t ∈ σ.pool.dom := by
  simp [slots]

@[local simp] theorem proof_tok_mem_slots {t : 𝔸} : Slot.tok t ∈ σ.slots ↔ t ∈ σ.tok.dom := by
  simp [slots]

@[local simp] theorem proof_lock_mem_slots {ℓ : 𝔸} : Slot.lock ℓ ∈ σ.slots ↔ ℓ ∈ σ.lk.dom := by
  simp [slots]

@[local simp] theorem proof_ent_mem_slots {a : 𝔸} : Slot.ent a ∈ σ.slots ↔ a ∈ σ.th.dom := by
  simp [slots]

@[local simp] theorem proof_out_mem_slots {t : 𝔸} : Slot.out t ∈ σ.slots ↔ t ∈ σ.out.dom := by
  simp [slots]

@[local simp] theorem proof_rest_mem_slots : Slot.rest ∈ σ.slots := by simp [slots]

@[local simp] theorem proof_env_mem_slots : Slot.env ∈ σ.slots := by simp [slots]

end Cfg

end Defs

section Parts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

@[local simp] theorem proof_optTok_some (t : 𝔸) (Q : Fml) : optTok W t (some Q) = runTok W t Q := rfl

@[local simp] theorem proof_optTok_none (t : 𝔸) : optTok W t (none : Option Fml) = emp := rfl

namespace Cfg

variable {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}

variable (σ g)

theorem proof_part_setThr (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    (σ.setThr t c p).part g = Function.update (σ.part g) (.thr t) p := by
  funext i
  by_cases h : i = .thr t
  · subst h
    simp [part, setThr]
  · rw [Function.update_of_ne h]
    cases i with
    | thr t' =>
      have ht : t' ≠ t := fun e => h (by rw [e])
      simp [part, setThr, FMap.val_insert_of_ne _ ht]
    | _ => rfl

theorem proof_part_dropThr (t : 𝔸) :
    (σ.dropThr t).part g = Function.update (σ.part g) (.thr t) emp := by
  funext i
  by_cases h : i = .thr t
  · subst h
    simp [part, dropThr]
  · rw [Function.update_of_ne h]
    cases i with
    | thr t' =>
      have ht : t' ≠ t := fun e => h (by rw [e])
      simp [part, dropThr, FMap.val_erase_of_ne _ ht]
    | _ => rfl

theorem proof_part_setTok (a : 𝔸) (Q : Fml) :
    (σ.setTok a Q).part g = Function.update (σ.part g) (.tok a) (runTok W a Q) := by
  funext i
  by_cases h : i = .tok a
  · subst h
    simp [part, tokPart, setTok]
  · rw [Function.update_of_ne h]
    cases i with
    | tok t' =>
      have ht : t' ≠ a := fun e => h (by rw [e])
      simp [part, tokPart, setTok, FMap.val_insert_of_ne _ ht]
    | _ => rfl

theorem proof_part_dropTok (a : 𝔸) :
    (σ.dropTok a).part g = Function.update (σ.part g) (.tok a) emp := by
  funext i
  by_cases h : i = .tok a
  · subst h
    simp [part, tokPart, dropTok]
  · rw [Function.update_of_ne h]
    cases i with
    | tok t' =>
      have ht : t' ≠ a := fun e => h (by rw [e])
      simp [part, tokPart, dropTok, FMap.val_erase_of_ne _ ht]
    | _ => rfl

theorem proof_part_putOut (t : 𝔸) (x : X) (p : Part 𝔸 W Fml) :
    (σ.putOut t x p).part g = Function.update (σ.part g) (.out t) p := by
  funext i
  by_cases h : i = .out t
  · subst h
    simp [part, putOut]
  · rw [Function.update_of_ne h]
    cases i with
    | out t' =>
      have ht : t' ≠ t := fun e => h (by rw [e])
      simp [part, putOut, FMap.val_insert_of_ne _ ht]
    | _ => rfl

theorem proof_part_dropOut (t : 𝔸) :
    (σ.dropOut t).part g = Function.update (σ.part g) (.out t) emp := by
  funext i
  by_cases h : i = .out t
  · subst h
    simp [part, dropOut]
  · rw [Function.update_of_ne h]
    cases i with
    | out t' =>
      have ht : t' ≠ t := fun e => h (by rw [e])
      simp [part, dropOut, FMap.val_erase_of_ne _ ht]
    | _ => rfl

theorem proof_part_setRest (r : Part 𝔸 W Fml) :
    (σ.setRest r).part g = Function.update (σ.part g) .rest r := by
  funext i
  by_cases h : i = .rest
  · subst h
    simp [part, setRest]
  · rw [Function.update_of_ne h]
    cases i with
    | rest => exact (h rfl).elim
    | _ => rfl

theorem proof_part_env (g' : Part 𝔸 W Fml) : σ.part g' = Function.update (σ.part g) .env g' := by
  funext i
  by_cases h : i = .env
  · subst h
    simp [part]
  · rw [Function.update_of_ne h]
    cases i with
    | env => exact (h rfl).elim
    | _ => rfl

theorem proof_part_thIns (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    (σ.withTbl (σ.toTbl.thIns a e)).part g = Function.update (σ.part g) (.ent a) e.2.part := by
  funext i
  by_cases h : i = .ent a
  · subst h
    simp [part, withTbl, Tbl.thIns]
  · rw [Function.update_of_ne h]
    cases i with
    | ent a' =>
      have ha : a' ≠ a := fun e' => h (by rw [e'])
      simp [part, withTbl, Tbl.thIns, FMap.val_insert_of_ne _ ha]
    | _ => rfl

theorem proof_part_thDel (a : 𝔸) :
    (σ.withTbl (σ.toTbl.thDel a)).part g = Function.update (σ.part g) (.ent a) emp := by
  funext i
  by_cases h : i = .ent a
  · subst h
    simp [part, withTbl, Tbl.thDel]
  · rw [Function.update_of_ne h]
    cases i with
    | ent a' =>
      have ha : a' ≠ a := fun e' => h (by rw [e'])
      simp [part, withTbl, Tbl.thDel, FMap.val_erase_of_ne _ ha]
    | _ => rfl

theorem proof_part_lkIns (ℓ : 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (σ.withTbl (σ.toTbl.lkIns ℓ e)).part g = Function.update (σ.part g) (.lock ℓ) e.2.part := by
  funext i
  by_cases h : i = .lock ℓ
  · subst h
    simp [part, withTbl, Tbl.lkIns]
  · rw [Function.update_of_ne h]
    cases i with
    | lock ℓ' =>
      have hl : ℓ' ≠ ℓ := fun e' => h (by rw [e'])
      simp [part, withTbl, Tbl.lkIns, FMap.val_insert_of_ne _ hl]
    | _ => rfl

theorem proof_part_lkDel (ℓ : 𝔸) :
    (σ.withTbl (σ.toTbl.lkDel ℓ)).part g = Function.update (σ.part g) (.lock ℓ) emp := by
  funext i
  by_cases h : i = .lock ℓ
  · subst h
    simp [part, withTbl, Tbl.lkDel]
  · rw [Function.update_of_ne h]
    cases i with
    | lock ℓ' =>
      have hl : ℓ' ≠ ℓ := fun e' => h (by rw [e'])
      simp [part, withTbl, Tbl.lkDel, FMap.val_erase_of_ne _ hl]
    | _ => rfl

end Cfg

end Parts

end Pool

end SSA
