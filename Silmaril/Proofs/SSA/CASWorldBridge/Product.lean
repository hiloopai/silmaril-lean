module

public import Silmaril.SSA.CASWorldBridge.Defs

public section
namespace SSA.CASWorldBridge.Proofs

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D E : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {τ : Tok A F}

/-- Take the indicated factors once each, inserting units at missing indices. -/
private theorem gather {I J L : Type} [DecidableEq I] [DecidableEq J] [SepAlg L]
    (f : J → L) (e : I → J) (u : Finset I) (v : Finset J) {z : L}
    (he : Set.InjOn e ↑u) (hem : ∀ i ∈ u, e i ∉ v → f (e i) = emp)
    (h : BigJoin f v z) :
    ∃ y r, BigJoin (f ∘ e) u y ∧ BigJoin f (v \ u.image e) r ∧ Join y r z := by
  induction u using Finset.induction_on generalizing v z with
  | empty => exact ⟨emp, z, .empty, by simpa using h, join_comm (join_emp z)⟩
  | @insert i u hi ih =>
    obtain ⟨x, hx, hj⟩ := h.take' (hem i (by simp))
    have he' : Set.InjOn e ↑u := he.mono (Finset.coe_subset.mpr (Finset.subset_insert i u))
    have he0 : ∀ j ∈ u, e j ∉ v.erase (e i) → f (e j) = emp := by
      intro j hju hn
      have hji : e j ≠ e i := fun eq =>
        hi ((he (Finset.mem_insert_of_mem hju) (Finset.mem_insert_self ..) eq) ▸ hju)
      exact hem j (Finset.mem_insert_of_mem hju) (fun hjv => hn (Finset.mem_erase.mpr ⟨hji, hjv⟩))
    obtain ⟨y, r, hy, hr, hyj⟩ := ih _ he' he0 hx
    obtain ⟨w, hw, hjw⟩ := join_assoc' hj hyj
    have eq : v \ (insert i u).image e = v.erase (e i) \ u.image e := by
      ext j
      simp only [Finset.image_insert, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    exact ⟨w, r, .insert hi hy hw, eq.symm ▸ hr, hjw⟩

/-- Split an actual memory, rather than synthesizing unrelated histories with `liftP`. -/
theorem split_product {I : Type} [DecidableEq I] (R : Over M B)
    {u : Finset I} {f : I → Part A W F} {z : Part A B F}
    (h : BigJoin f u (R.eraseP z)) :
    ∃ p : I → Part A B F, BigJoin p u z ∧ ∀ i ∈ u, R.eraseP (p i) = f i := by
  generalize eq : R.eraseP z = y at h
  induction h generalizing z with
  | empty =>
    obtain rfl := R.eq_emp_of_eraseP eq
    exact ⟨fun _ => emp, .empty, by simp⟩
  | @insert i u r y hi _ hj ih =>
    obtain ⟨a, b, hab, ha, hb⟩ := R.eraseP_split (eq.symm ▸ hj)
    obtain ⟨p, hp, ep⟩ := ih hb
    refine ⟨_, BigJoin.put hi hp hab, ?_⟩
    intro j hju
    rcases Finset.mem_insert.mp hju with rfl | hju
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hju hi), ep j hju]

private def back (t : A) : Slot A → WSlot A
  | .thr a | .ent a => .thr (untid t a)
  | .lock l => .lock l
  | .env => .env
  | _ => .ext

omit [NomSepAlg A W] [Nominal A F] in
private theorem back_source (hc : Corr t D s σ) {j : WSlot A} (hj : j ∈ wslots s) :
    back t (source t σ j) = j := by
  cases j with
  | thr i =>
    have hu := untid_tid hc (thr_mem_wslots.mp hj)
    simp only [source]
    split <;> exact congrArg WSlot.thr hu
  | lock _ | ext | env => rfl

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem missing {j : Slot A} (h : j ∉ σ.slots) : σ.part g j = emp := by
  cases j <;> simp at h
  all_goals simp [Cfg.part, Cfg.tokPart, FMap.val_eq_none h]

theorem decompose (hc : Corr t D s σ) (hf : FitsAt sem σ g (R.erase m, τ)) :
    ∃ p, Decomposition R t g s σ (m, τ) p := by
  let u := (wslots s).erase .ext
  have he : Set.InjOn (source t σ) ↑u := by
    intro a ha b hb eq
    rw [← back_source hc (Finset.mem_of_mem_erase ha), eq, back_source hc (Finset.mem_of_mem_erase hb)]
  obtain ⟨y, r, hy, hr, hj⟩ := gather (σ.part g) (source t σ) u σ.slots he
    (fun _ _ hn => missing hn) hf.prod
  have hz := BigJoin.replace (ext_mem_wslots (σ := s)) hy (join_comm hj)
  obtain ⟨p, hp, ep⟩ := split_product R (z := (m, τ)) hz
  refine ⟨p, hp, ?_, ?_⟩
  · intro j hj hne
    rw [ep j hj, Function.update_of_ne hne]
    rfl
  · rw [ep .ext ext_mem_wslots, Function.update_self]
    exact hr

theorem frame_eq {p : WSlot A → Part A B F} (hp : Decomposition R t g s σ (m, τ) p)
    {G : Part A B F} (hs : Sub G.1 m) (he : R.eraseP G = g) : p .env = G := by
  have eq : R.eraseP (p .env) = R.eraseP G := (hp.slot _ env_mem_wslots (by simp)).trans he.symm
  obtain ⟨_, _, hj⟩ := hp.prod.take env_mem_wslots
  have et := congrArg Prod.snd eq
  exact Prod.ext (R.part_unique (Sub.of_join_left hj).fst hs (congrArg Prod.fst eq))
    et

end SSA.CASWorldBridge.Proofs
