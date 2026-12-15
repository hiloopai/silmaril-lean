module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St St' : Type*}

namespace ISim

variable {U : Sys St} {V : Sys St'} {R : ℕ → St → St' → Prop}

theorem proof_reach (hS : ISim U V R) {n : ℕ} {u u' : St} {v : St'} (hR : R n u v)
    (h : U.Reach u u') : ∃ v' m, V.Reach v v' ∧ R m u' v' := by
  obtain ⟨v', hv', m, hR'⟩ := reach_of (R := fun u v => ∃ n, R n u v) (fun u v u' hR ht => by
    obtain ⟨n, hR⟩ := hR
    rcases ht with hs | ⟨b, hm⟩
    · rcases hS.step n u v u' hR hs with ⟨m, v₁, v', hv₁, hv', hR'⟩ | ⟨m, -, hR'⟩
      · exact ⟨v', (Reach.step hv₁).trans hv'.reach, m, hR'⟩
      · exact ⟨v, Reach.refl v, m, hR'⟩
    · obtain ⟨m, b', v', hv', -, hR'⟩ := hS.move n u v b u' hR hm
      exact ⟨v', Reach.move hv', m, hR'⟩) ⟨n, hR⟩ h
  exact ⟨v', m, hv', hR'⟩

theorem proof_div (hS : ISim U V R) {n : ℕ} {u : St} {v : St'} (hR : R n u v) (h : U.Div u) :
    V.Div v := by
  -- a state in `R` with a state that diverges is at `⊥`, or takes a step
  have key : ∀ n u v, R n u v → U.Div u →
      V.bot v ∨ ∃ v₁, V.step v v₁ ∧
        ((∃ v' u' m, V.SReach v₁ v' ∧ R m u' v' ∧ U.Div u') ∨ V.Div v₁) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u v hR hd
      rcases hd.unfold with hb | ⟨u', hs, hd'⟩
      · obtain ⟨v', hv', hb'⟩ := hS.bot n u v hR hb
        rcases Relation.ReflTransGen.cases_head hv' with rfl | ⟨v₁, hv₁, hr⟩
        · exact Or.inl hb'
        · exact Or.inr ⟨v₁, hv₁, Or.inr (Div.of_sreach hr (Div.of_bot hb'))⟩
      · rcases hS.step n u v u' hR hs with ⟨m, v₁, v', hv₁, hv', hR'⟩ | ⟨m, hlt, hR'⟩
        · exact Or.inr ⟨v₁, hv₁, Or.inl ⟨v', u', m, hv', hR', hd'⟩⟩
        · exact ih m hlt u' v hR' hd'
  refine ⟨fun v => (∃ v' u m, V.SReach v v' ∧ R m u v' ∧ U.Div u) ∨ V.Div v,
    Or.inl ⟨v, u, n, Relation.ReflTransGen.refl, hR, h⟩, ?_⟩
  rintro v (⟨v', u, m, hr, hR, hd⟩ | hd)
  · rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨v₁, hv₁, hr'⟩
    · exact key m u v hR hd
    · exact Or.inr ⟨v₁, hv₁, Or.inl ⟨v', u, m, hr', hR, hd⟩⟩
  · rcases hd.unfold with hb | ⟨v₁, hv₁, hd'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨v₁, hv₁, Or.inr hd'⟩

theorem proof_inf (hS : ISim U V R) {n : ℕ} {u : St} {v : St'} (hR : R n u v) (h : U.Inf u) :
    V.Inf v :=
  inf_of (R := fun u v => ∃ n, R n u v)
    (fun _ _ _ hR hr => by
      obtain ⟨n, hR⟩ := hR
      obtain ⟨v', m, hv', hR'⟩ := hS.proof_reach hR hr
      exact ⟨v', hv', m, hR'⟩)
    (fun u v u' hR hm => by
      obtain ⟨n, hR⟩ := hR
      obtain ⟨m, b', v', hv', hb, hR'⟩ := hS.move n u v true u' hR hm
      rw [hb rfl] at hv'
      exact ⟨v, v', Reach.refl v, hv', m, hR'⟩) ⟨n, hR⟩ h

end ISim

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {ℓ ℓ₁ : 𝔸}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lkSet_val_of_ne (hne : ℓ₁ ≠ ℓ) (o : Option (Fml × LockE (Part 𝔸 W Fml))) :
    (T.lkSet ℓ o).lk.val ℓ₁ = T.lk.val ℓ₁ := by
  cases o with
  | none => exact FMap.val_erase_of_ne _ hne
  | some e => exact FMap.val_insert_of_ne _ hne _

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lkSet_lkIns (hne : ℓ₁ ≠ ℓ) (o : Option (Fml × LockE (Part 𝔸 W Fml)))
    (e : Fml × LockE (Part 𝔸 W Fml)) :
    (T.lkIns ℓ₁ e).lkSet ℓ o = (T.lkSet ℓ o).lkIns ℓ₁ e := by
  cases o with
  | none =>
    show (⟨(T.lk.insert ℓ₁ e).erase ℓ, T.th⟩ : Tbl 𝔸 W Fml) = ⟨(T.lk.erase ℓ).insert ℓ₁ e, T.th⟩
    rw [fmap_erase_insert_comm T.lk hne e]
  | some e' =>
    show (⟨(T.lk.insert ℓ₁ e).insert ℓ e', T.th⟩ : Tbl 𝔸 W Fml) =
      ⟨(T.lk.insert ℓ e').insert ℓ₁ e, T.th⟩
    rw [fmap_insert_comm T.lk hne e e']

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lkSet_lkDel (hne : ℓ₁ ≠ ℓ) (o : Option (Fml × LockE (Part 𝔸 W Fml))) :
    (T.lkDel ℓ₁).lkSet ℓ o = (T.lkSet ℓ o).lkDel ℓ₁ := by
  cases o with
  | none =>
    show (⟨(T.lk.erase ℓ₁).erase ℓ, T.th⟩ : Tbl 𝔸 W Fml) = ⟨(T.lk.erase ℓ).erase ℓ₁, T.th⟩
    congr 1
    refine FMap.ext_val (funext fun k => ?_)
    simp only [FMap.val_erase]
    split_ifs <;> rfl
  | some e' =>
    show (⟨(T.lk.erase ℓ₁).insert ℓ e', T.th⟩ : Tbl 𝔸 W Fml) = ⟨(T.lk.insert ℓ e').erase ℓ₁, T.th⟩
    rw [fmap_erase_insert_comm T.lk hne.symm e']

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lkDel_lkIns (hl : T.lk.val ℓ = none) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (T.lkIns ℓ e).lkDel ℓ = T := by
  show (⟨(T.lk.insert ℓ e).erase ℓ, T.th⟩ : Tbl 𝔸 W Fml) = T
  have : (T.lk.insert ℓ e).erase ℓ = T.lk := FMap.ext_val (funext fun k => by
    by_cases hk : k = ℓ
    · subst hk
      rw [FMap.val_erase_self, hl]
    · rw [FMap.val_erase_of_ne _ hk, FMap.val_insert_of_ne _ hk])
  rw [this]

end Tbl

theorem TAct.proof_lkSet {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') {ℓ : 𝔸} (hl : l.lockOf ≠ some ℓ)
    (o : Option (Fml × LockE (Part 𝔸 W Fml))) :
    TAct sem (T.lkSet ℓ o) g l (T'.lkSet ℓ o) g' ∧ T'.lk.val ℓ = T.lk.val ℓ := by
  cases h with
  | fork a Q ha hj => exact ⟨by cases o <;> exact TAct.fork a Q ha hj, rfl⟩
  | stop a Q pq ha hpq hj => exact ⟨by cases o <;> exact TAct.stop a Q pq ha hpq hj, rfl⟩
  | join a Q pq hj ha hj' => exact ⟨by cases o <;> exact TAct.join a Q pq hj ha hj', rfl⟩
  | detach a Q e hj hQ ha he => exact ⟨by cases o <;> exact TAct.detach a Q e hj hQ ha he, rfl⟩
  | newlock ℓ₁ R pR hP hl₁ hpR hj hj' =>
    have hne : ℓ₁ ≠ ℓ := fun e => hl (congrArg some e)
    rw [Tbl.proof_lkSet_lkIns hne]
    exact ⟨TAct.newlock ℓ₁ R pR hP (by rw [Tbl.proof_lkSet_val_of_ne hne]; exact hl₁) hpR hj hj',
      FMap.val_insert_of_ne _ hne.symm _⟩
  | acquire ℓ₁ cl r hh hj hl₁ hj₁ hj' =>
    have hne : ℓ₁ ≠ ℓ := fun e => hl (congrArg some e)
    rw [Tbl.proof_lkSet_lkIns hne]
    exact ⟨TAct.acquire ℓ₁ cl r hh hj (by rw [Tbl.proof_lkSet_val_of_ne hne]; exact hl₁) hj₁ hj',
      FMap.val_insert_of_ne _ hne.symm _⟩
  | release ℓ₁ cl pR hh hj hl₁ hpR hj₀ hj' =>
    have hne : ℓ₁ ≠ ℓ := fun e => hl (congrArg some e)
    rw [Tbl.proof_lkSet_lkIns hne]
    exact ⟨TAct.release ℓ₁ cl pR hh hj (by rw [Tbl.proof_lkSet_val_of_ne hne]; exact hl₁) hpR hj₀ hj',
      FMap.val_insert_of_ne _ hne.symm _⟩
  | destroy ℓ₁ R r hj hl₁ hj' =>
    have hne : ℓ₁ ≠ ℓ := fun e => hl (congrArg some e)
    rw [Tbl.proof_lkSet_lkDel hne]
    exact ⟨TAct.destroy ℓ₁ R r hj (by rw [Tbl.proof_lkSet_val_of_ne hne]; exact hl₁) hj',
      FMap.val_erase_of_ne _ hne.symm⟩

theorem proof_cell_of_join {ℓ : 𝔸} {c : LCell Fml} {p₀ p : Part 𝔸 W Fml}
    (h : Join p₀ (cell W ℓ c) p) :
    ∃ cz, p.2.2.1.val ℓ = some cz ∧ c.q ≤ cz.q ∧ (c.held = true → cz.held = true) := by
  obtain ⟨cz, e, hc⟩ := cell_sub (⟨p₀, h⟩ : Sub (cell W ℓ c) p)
  refine ⟨cz, e, ?_, (cell_sub_fml ⟨p₀, h⟩ e).2⟩
  rcases hc with rfl | ⟨c₀, -, -, h3, -, -⟩
  · exact le_refl _
  · rw [h3]
    have := c₀.pos
    linarith

theorem proof_no_cell_of_full {ℓ : 𝔸} {b : Bool} {R : Fml} {cl : LCell Fml}
    {p₀ p g₀ g x : Part 𝔸 W Fml} (hp : Join p₀ (cell W ℓ (LCell.full b R)) p)
    (hg : Join g₀ (cell W ℓ cl) g) (hx : Join p g x) : False := by
  obtain ⟨c₁, e₁, h₁, -⟩ := proof_cell_of_join hp
  obtain ⟨c₂, e₂, h₂, -⟩ := proof_cell_of_join hg
  have h4 := hx.2.2.1 ℓ
  rw [e₁, e₂] at h4
  obtain ⟨c, ⟨-, -, k3, -, -⟩, -⟩ := OJoin.some_some_iff.1 h4
  have := c.le
  have := cl.pos
  rw [LCell.full_q] at h₁
  linarith

theorem proof_no_two_held {ℓ : 𝔸} {cl cl' : LCell Fml} {p₀ p g₀ g x : Part 𝔸 W Fml}
    (hp : Join p₀ (cell W ℓ cl) p) (hcl : cl.held = true) (hg : Join g₀ (cell W ℓ cl') g)
    (hcl' : cl'.held = true) (hx : Join p g x) : False := by
  obtain ⟨c₁, e₁, -, h₁⟩ := proof_cell_of_join hp
  obtain ⟨c₂, e₂, -, h₂⟩ := proof_cell_of_join hg
  have h4 := hx.2.2.1 ℓ
  rw [e₁, e₂] at h4
  obtain ⟨c, ⟨-, -, -, k4, -⟩, -⟩ := OJoin.some_some_iff.1 h4
  exact k4 ⟨h₁ hcl, h₂ hcl'⟩

theorem TAct.proof_lockOf_ne_of_full {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') {ℓ : 𝔸} {b : Bool} {R : Fml} {p₀ p x : Part 𝔸 W Fml}
    (hp : Join p₀ (cell W ℓ (LCell.full b R)) p) (hx : Join p g x) (hT : T.lk.val ℓ ≠ none) :
    l.lockOf ≠ some ℓ := by
  intro e
  cases h with
  | fork a Q ha hj => cases e
  | stop a Q pq ha hpq hj => cases e
  | join a Q pq hj ha hj' => cases e
  | detach a Q e₀ hj hQ ha he => cases e
  | newlock ℓ₁ R₁ pR hP hl₁ hpR hj hj' =>
    obtain rfl : ℓ₁ = ℓ := Option.some.inj e
    exact hT hl₁
  | acquire ℓ₁ cl r hh hj hl₁ hj₁ hj' =>
    obtain rfl : ℓ₁ = ℓ := Option.some.inj e
    exact proof_no_cell_of_full hp hj hx
  | release ℓ₁ cl pR hh hj hl₁ hpR hj₀ hj' =>
    obtain rfl : ℓ₁ = ℓ := Option.some.inj e
    exact proof_no_cell_of_full hp hj hx
  | destroy ℓ₁ R₁ r hj hl₁ hj' =>
    obtain rfl : ℓ₁ = ℓ := Option.some.inj e
    exact proof_no_cell_of_full hp hj hx

theorem TAct.proof_lockOf_ne_of_held {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') {ℓ : 𝔸} {cl : LCell Fml} {R : Fml} {p₀ p x : Part 𝔸 W Fml}
    (hp : Join p₀ (cell W ℓ cl) p) (hcl : cl.held = true) (hx : Join p g x)
    (hT : T.lk.val ℓ = some (R, .held)) : l.lockOf ≠ some ℓ := by
  intro e
  cases h with
  | fork a Q ha hj => cases e
  | stop a Q pq ha hpq hj => cases e
  | join a Q pq hj ha hj' => cases e
  | detach a Q e₀ hj hQ ha he => cases e
  | newlock ℓ₁ R₁ pR hP hl₁ hpR hj hj' =>
    obtain rfl : ℓ₁ = ℓ := Option.some.inj e
    rw [hT] at hl₁
    cases hl₁
  | acquire ℓ₁ cl₁ r hh hj hl₁ hj₁ hj' =>
    obtain rfl : ℓ₁ = ℓ := Option.some.inj e
    rw [hT] at hl₁
    cases hl₁
  | release ℓ₁ cl₁ pR hh hj hl₁ hpR hj₀ hj' =>
    obtain rfl : ℓ₁ = ℓ := Option.some.inj e
    exact proof_no_two_held hp hcl hj hh hx
  | destroy ℓ₁ R₁ r hj hl₁ hj' =>
    obtain rfl : ℓ₁ = ℓ := Option.some.inj e
    exact proof_no_cell_of_full hj hp (join_comm hx)

theorem TAct.proof_fitsAt_thr_lk {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : TAct sem σ.toTbl p l T' p') (hlk : l.IsLk) (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ z', FitsAt sem ((σ.withTbl T').setThr t c' p') g z' ∧ z'.1 = z.1 ∧
      z'.2.2.2 = z.2.2.2 := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hi : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  have hil : ∀ ℓ, Slot.thr t ≠ .lock ℓ := fun _ => by simp
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hi
  rw [Cfg.part_thr_of ht] at hpE
  have hgood := h.good hF.good
  have fin : ∀ z', BigJoin (Function.update ((σ.withTbl T').part g) (.thr t) p')
      (σ.withTbl T').slots z' → T'.Agree z' →
      FitsAt sem ((σ.withTbl T').setThr t c' p') g z' := by
    intro z' hz' hA
    have htm' : Slot.thr t ∈ (σ.withTbl T').slots := Cfg.thr_mem_slots.2 htm
    refine ⟨?_, hA, hgood, ?_⟩
    · rw [Cfg.part_setThr, Cfg.slots_setThr, Finset.insert_eq_of_mem htm']
      exact hz'
    · show Disjoint (σ.pool.insert t (c', p')).dom σ.out.dom
      rw [FMap.dom_insert, Finset.insert_eq_of_mem htm]
      exact hF.out
  cases h with
  | fork a Q ha hj => exact hlk.elim
  | stop a Q pq ha hpq hj => exact hlk.elim
  | join a Q pq hj ha hj' => exact hlk.elim
  | detach a Q e₀ hj hQ ha he => exact hlk.elim
  | newlock ℓ R pR hP hl hpR hj hj' => exact hlk.elim
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    have hz : z.2.2.1.val ℓ = some (LCell.full false cl.fml) := by
      rw [hF.agree.cells, hl]; rfl
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
    obtain ⟨y, hy, hyE⟩ := join_xchg hx (cell_flip hxc hz (Or.inr rfl) true)
    obtain rfl := join_func hj₁ hy
    obtain ⟨u, hu, hue⟩ := join_assoc' hyE hje
    obtain rfl := join_func hj' hu
    refine ⟨_, fin _ ?_ (hF.agree.lkIns ℓ cl.fml .held), rfl, rfl⟩
    rw [Cfg.part_lkIns, Cfg.slots_lkIns, Finset.insert_eq_of_mem hjs]
    exact BigJoin.keep2 hi hjs (hil ℓ) he (join_comm (join_emp e)) hue
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    obtain rfl : E = e := join_func hje (join_comm (join_emp e))
    have hz : z.2.2.1.val ℓ = some (LCell.full true cl.fml) := by
      rw [hF.agree.cells, hl]; rfl
    obtain ⟨x, hx, hxc⟩ := join_xchg hj hpE
    obtain ⟨E', hE', hp₁⟩ := join_assoc (join_comm hj₀) hx
    obtain ⟨y, hy, hyE⟩ := join_xchg hp₁ (cell_flip hxc hz (Or.inl hh) false)
    obtain rfl := join_func hj' hy
    refine ⟨_, fin _ ?_ (hF.agree.lkIns ℓ cl.fml (.free pR)), rfl, rfl⟩
    rw [Cfg.part_lkIns, Cfg.slots_lkIns, Finset.insert_eq_of_mem hjs]
    exact BigJoin.keep2 hi hjs (hil ℓ) he hE' hyE
  | destroy ℓ R r hj hl hj' =>
    have hjs : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl)
    obtain ⟨e, he, hje⟩ := hE.take (Finset.mem_erase.2 ⟨(hil ℓ).symm, hjs⟩)
    rw [Cfg.part_lock_of hl] at hje
    have hz : z.2.2.1.val ℓ = some (LCell.full false R) := by rw [hF.agree.cells, hl]; rfl
    obtain ⟨y, hy, hyc⟩ := join_xchg hj hpE
    obtain rfl : y = _ := join_cancel hyc (join_cell_erase hz)
    obtain ⟨x, hx, hxe⟩ := join_assoc' hy hje
    obtain rfl := join_func hj' hx
    refine ⟨_, fin _ ?_ (hF.agree.lkDel ℓ), rfl, rfl⟩
    rw [Cfg.part_lkDel, Cfg.slots_lkDel]
    exact BigJoin.del2 emp hi (hil ℓ) he hxe

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- The thread is at another node, or at a result: this is not its step. -/
local macro "not_at " ht:ident hs:ident : tactic =>
  `(tactic| first
    | exact (Tree.ret_ne_node _ _ _
        (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1).elim
    | cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_newlock_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {R : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .newlock, R⟩ κ, p)) :
    ∃ (ℓ : 𝔸) (r p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = {ℓ} ∧ N = {ℓ} ∧
      TAct sem σ.toTbl p (.newlock ℓ R r) T' p' ∧ σ₁ = (σ.withTbl T').setThr s (κ ℓ) p' := by
  cases h with
  | @newlock R₁ κ₁ p₁ r p' ℓ T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨ℓ, r, p', T', rfl, rfl, hact, rfl⟩
  | ret ht => not_at ht hs
  | base ht _ _ _ _ => not_at ht hs
  | fork ht _ _ _ _ _ _ _ _ => not_at ht hs
  | stop ht _ _ _ => not_at ht hs
  | stopRest ht _ _ _ _ => not_at ht hs
  | join ht _ => not_at ht hs
  | detach ht _ => not_at ht hs
  | acquire ht _ => not_at ht hs
  | release ht _ => not_at ht hs
  | destroy ht _ => not_at ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_destroy_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p)) :
    ∃ (r p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = supp r ∧
      TAct sem σ.toTbl p (.destroy ℓ r) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' := by
  cases h with
  | @destroy ℓ₁ κ₁ p₁ r p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨r, p', T', rfl, rfl, hact, rfl⟩
  | ret ht => not_at ht hs
  | base ht _ _ _ _ => not_at ht hs
  | fork ht _ _ _ _ _ _ _ _ => not_at ht hs
  | stop ht _ _ _ => not_at ht hs
  | stopRest ht _ _ _ _ => not_at ht hs
  | join ht _ => not_at ht hs
  | detach ht _ => not_at ht hs
  | newlock ht _ => not_at ht hs
  | acquire ht _ => not_at ht hs
  | release ht _ => not_at ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_acquire_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p)) :
    ∃ (r p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = supp r ∧
      TAct sem σ.toTbl p (.acquire ℓ r) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' := by
  cases h with
  | @acquire ℓ₁ κ₁ p₁ r p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨r, p', T', rfl, rfl, hact, rfl⟩
  | ret ht => not_at ht hs
  | base ht _ _ _ _ => not_at ht hs
  | fork ht _ _ _ _ _ _ _ _ => not_at ht hs
  | stop ht _ _ _ => not_at ht hs
  | stopRest ht _ _ _ _ => not_at ht hs
  | join ht _ => not_at ht hs
  | detach ht _ => not_at ht hs
  | newlock ht _ => not_at ht hs
  | release ht _ => not_at ht hs
  | destroy ht _ => not_at ht hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_release_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {ℓ : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p)) :
    ∃ (r p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = ∅ ∧
      TAct sem σ.toTbl p (.release ℓ r) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' := by
  cases h with
  | @release ℓ₁ κ₁ p₁ r p' T' ht hact =>
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hs))
    cases Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨r, p', T', rfl, rfl, hact, rfl⟩
  | ret ht => not_at ht hs
  | base ht _ _ _ _ => not_at ht hs
  | fork ht _ _ _ _ _ _ _ _ => not_at ht hs
  | stop ht _ _ _ => not_at ht hs
  | stopRest ht _ _ _ _ => not_at ht hs
  | join ht _ => not_at ht hs
  | detach ht _ => not_at ht hs
  | newlock ht _ => not_at ht hs
  | acquire ht _ => not_at ht hs
  | destroy ht _ => not_at ht hs

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_one_not_atBot {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} :
    ¬ (⟨T, FMap.single t (Tree.node a κ, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).AtBot := by
  rintro ⟨s, p₁, hs⟩
  by_cases hst : s = t
  · subst hst
    rw [show (FMap.single s _).val s = _ from FMap.val_single_self _ _] at hs
    exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj hs)).1.symm
  · rw [show (FMap.single t _).val s = none from FMap.val_single_of_ne hst _] at hs
    cases hs

section Moves

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem EMove.proof_one_tbl {f : Tbl 𝔸 W Fml → Tbl 𝔸 W Fml} {Inv : Tbl 𝔸 W Fml → Prop} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}
    (hth : ∀ T, (f T).th = T.th)
    (hact : ∀ (T : Tbl 𝔸 W Fml) g l T₁ g' x, Inv T → Join p g x → TAct sem T g l T₁ g' →
      Inv T₁ ∧ TAct sem (f T) g l (f T₁) g')
    (hfit : ∀ (T : Tbl 𝔸 W Fml) tk out rest g z, Inv T →
      FitsAt sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z →
      ∃ z', FitsAt sem (⟨f T, FMap.single t (c', p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z' ∧
        z'.1 = z.1)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q} (hD : D' ⊆ D) (hI : Inv T) {acc : Bool}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D, ⟨T, FMap.single t (c, p), tk, out, rest⟩, q) acc u') :
    ∃ (D₁ D₁' : Finset 𝔸) (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml)
      (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)) (q₁ : E.Q),
      u' = (D₁, ⟨T₁, FMap.single t (c, p), tk₁, out₁, rest⟩, q₁) ∧ D ⊆ D₁ ∧ D₁' ⊆ D₁ ∧ Inv T₁ ∧
      (sys M sem E).move (D', ⟨f T, FMap.single t (c', p'), tk, out, rest⟩, q) acc
        (D₁', ⟨f T₁, FMap.single t (c', p'), tk₁, out₁, rest⟩, q₁) := by
  cases hm with
  | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit' hd =>
    obtain ⟨z', hF', ez⟩ := hfit T tk out rest _ z hI hF
    obtain ⟨x, hx⟩ := hF.join_env (join_comm (join_emp (E.part q)))
      (show (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).pool.val t = some (c, p)
        from FMap.val_single_self _ _)
    have hd' : Disjoint B (D' ∪ supp z'.1) := by
      rw [ez]
      exact hd.mono_right (Finset.union_subset_union_left hD)
    have hsub : D' ∪ N ∪ supp z'.1 ⊆ D ∪ N ∪ supp z.1 := by
      rw [ez]
      exact Finset.union_subset_union_left (Finset.union_subset_union_left hD)
    -- the pool after the move, and the same move beside the second pool
    have key : ∀ (g g' x : Part 𝔸 W Fml), Join p g x →
        Move sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l σ₁ g' →
        ∃ (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml) (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)),
        σ₁ = ⟨T₁, FMap.single t (c, p), tk₁, out₁, rest⟩ ∧ Inv T₁ ∧
        Move sem (⟨f T, FMap.single t (c', p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l
          ⟨f T₁, FMap.single t (c', p'), tk₁, out₁, rest⟩ g' := by
      intro g g' x hx hmv
      cases hmv with
      | quiet h => exact ⟨T, tk, out, rfl, hI, .quiet h⟩
      | @node _ l₀ T' h hn =>
        have h0 : EAct sem T g l₀ T' g' := h
        have h2 : Inv T' ∧ EAct sem (f T) g l₀ (f T') g' := by
          cases h0 with
          | fork a Q ha hj =>
            obtain ⟨hI₁, h'⟩ := hact T _ _ _ _ x hI hx ha
            exact ⟨hI₁, .fork a Q h' hj⟩
          | stop a Q pq hj hth' ha =>
            obtain ⟨x', hx', -⟩ := join_assoc' hx hj
            obtain ⟨hI₁, h'⟩ := hact T _ _ _ _ x' hI hx' ha
            exact ⟨hI₁, .stop a Q pq hj (by rw [hth]; exact hth') h'⟩
          | gone a Q pq hj hth' hpq =>
            exact ⟨hI, .gone a Q pq hj (by rw [hth]; exact hth') hpq⟩
          | node hl ha =>
            obtain ⟨hI₁, h'⟩ := hact T _ _ _ _ x hI hx ha
            exact ⟨hI₁, .node hl h'⟩
        exact ⟨_, tk, out, rfl, h2.1, .node h2.2 hn⟩
      | cont ho hr hj => exact ⟨T, _, _, rfl, hI, .cont ho hr hj⟩
    obtain ⟨T₁, tk₁, out₁, rfl, hI₁, hmv'⟩ := key _ _ x hx hmv
    obtain ⟨z₂, hF₂⟩ := hfit'
    obtain ⟨z₂', hF₂', -⟩ := hfit T₁ tk₁ out₁ rest _ z₂ hI₁ hF₂
    exact ⟨_, _, T₁, tk₁, out₁, q', rfl, Finset.subset_union_left.trans Finset.subset_union_left,
      hsub, hI₁, EMove.mk hF' hmE hmv' ⟨z₂', hF₂'⟩ hd'⟩

end Moves

section Order

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem PoolLe.proof_of_isim
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).ISim (sys M sem E) R)
    (hq : ∀ n u v, R n u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    {n : ℕ} {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hR : R n (D, σ, q) (D, σ', q)) :
    PoolLe M sem E D σ σ' q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σf q' ⟨hemp, Df, hr⟩
    obtain ⟨⟨D₂, σ₂, q₂⟩, m, hv, hR'⟩ := h.proof_reach hR hr
    obtain ⟨e₁, e₂⟩ := hq _ _ _ hR'
    obtain rfl : q₂ = q' := e₁
    obtain rfl : σ₂ = σf := e₂ hemp
    exact ⟨hemp, D₂, hv⟩
  · rintro q' ⟨Df, σf, hr⟩
    obtain ⟨⟨D₂, σ₂, q₂⟩, m, hv, hR'⟩ := h.proof_reach hR hr
    obtain rfl : q₂ = q' := (hq _ _ _ hR').1
    exact ⟨D₂, σ₂, hv⟩
  · rintro q' ⟨Df, σf, hr, hd⟩
    obtain ⟨⟨D₂, σ₂, q₂⟩, m, hv, hR'⟩ := h.proof_reach hR hr
    obtain rfl : q₂ = q' := (hq _ _ _ hR').1
    exact ⟨D₂, σ₂, hv, h.proof_div hR' hd⟩
  · exact fun hi => h.proof_inf hR hi

variable [MulAction (FinPerm 𝔸) E.Q]

theorem PoolLe.proof_of_sreach (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₂ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hD : D ⊆ D₂)
    (hr : (sys M sem E).SReach (D, σ', q) (D₂, σ, q)) : PoolLe M sem E D σ σ' q := by
  have hR₀ : MoreRel E D D₂ (D, σ, q) (D₂, σ, q) := by
    refine ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩
    show (D₂, σ, q) = (D.map (1 : FinPerm 𝔸).toEmbedding ∪ D₂, (1 : FinPerm 𝔸) • σ,
      (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul, Finset.union_eq_right.2 hD]
  have hS := more_sim (M := M) hW hE hsem hK.env D₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σf q' ⟨he, Df, hr₁⟩
    obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := hS.reach hR₀ hr₁
    exact Ends.rename hE hsem hK' hπ
      ⟨by rw [Cfg.smul_pool, FMap.smul_dom, he, Finset.map_empty], _, hr.reach.trans hr'⟩
  · rintro q' ⟨Df, σf, hr₁⟩
    obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := hS.reach hR₀ hr₁
    exact Covers.rename hE hsem hK' hπ ⟨_, _, hr.reach.trans hr'⟩
  · rintro q' ⟨Df, σf, hr₁, hd⟩
    obtain ⟨v', hr', hR'⟩ := hS.reach hR₀ hr₁
    have hd' := hS.div hR' hd
    obtain ⟨-, -, π, hπ, rfl⟩ := hR'
    exact DivAt.rename hE hsem hK' hπ ⟨_, _, hr.reach.trans hr', hd'⟩
  · exact fun hi => Sys.Inf.of_reach hr.reach (hS.inf hR₀ hi)

end Order

end Pool

end SSA
