module

public import Silmaril.SSA.RAVPool.Defs

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F]
  {M : Machine A S W}


/-- The memory calculation common to a thread and an environment node. -/
inductive Route : Flow A → (Slot A → W) → (Slot A → W) → Prop where
  | idle (u) : Route .idle u u
  | send {u i j x y} : i ≠ j → u j = emp → Join x y (u i) →
      Route (.send i j) u (Function.update (Function.update u j y) i x)
  | take {u i j x} : i ≠ j → Join (u i) (u j) x →
      Route (.take i j) u (Function.update (Function.update u j emp) i x)
  | quiet (u w) : Route .quiet u (Function.update u .env w)

variable {H : Over M U} {D D' : Finset A} {r : Store A U} {u v : Slot A → W} {a : Flow A}

theorem mono (h : Aligned H D u r) (hd : D ⊆ D') : Aligned H D' u r := fun i =>
  ⟨(h i).erase, (h i).cur, (h i).mem.trans hd, (h i).view.trans hd⟩

theorem put (h : Aligned H D u r) (i : Slot A) {w : W} {x : U × RA.View A}
    (hx : Current H D w x) : Aligned H D (Function.update u i w) (Function.update r i x) := by
  intro j
  by_cases e : j = i
  · subst j; simpa using hx
  · simpa [e] using h j

theorem freshLift (H : Over M U) {w : W} (hw : supp (𝔸 := A) w ⊆ D) :
    Current H D w (H.lift w, H.vlift w) :=
  ⟨H.erase_lift w, H.cur_lift w, (H.supp_lift w).subset.trans hw, (H.supp_vlift w).trans hw⟩

private theorem sup_support {V T : RA.View A} (hV : supp (𝔸 := A) V ⊆ D)
    (hT : supp (𝔸 := A) T ⊆ D) : supp (𝔸 := A) (V ⊔ T) ⊆ D :=
  (RA.View.supp_sup_subset V T).trans (Finset.union_subset hV hT)

theorem realize (hu : Aligned H D u r) (hf : Route a u v)
    (he : a = .quiet → supp (𝔸 := A) (v .env) ⊆ D) :
    ∃ r', Transfer a r r' ∧ Aligned H D v r' := by
  cases hf with
  | idle => exact ⟨_, .idle r, hu⟩
  | @send _ i j x y hn he0 hj =>
    rw [← (hu i).erase] at hj
    obtain ⟨p, q, hj, hp, hq⟩ := H.erase_split hj
    have hd := (hu i).mem
    rw [H.w1 _ _ _ hj, Finset.union_subset_iff] at hd
    obtain ⟨cp, cq⟩ := (H.cur_join hj).mp (hu i).cur
    exact ⟨_, .send hn (H.eq_emp_of_erase ((hu j).erase.trans he0)) hj,
      put (put hu j (x := (q, (r i).2)) ⟨hq, cq, hd.2, (hu i).view⟩)
        i (x := (p, (r i).2)) ⟨hp, cp, hd.1, (hu i).view⟩⟩
  | @take _ i j x hn hj =>
    rw [← (hu i).erase, ← (hu j).erase] at hj
    obtain ⟨p, hj, hp⟩ := H.join_of_erase hj
    have cm : H.Cur ((r i).2 ⊔ (r j).2) p := (H.cur_join hj).mpr
      ⟨H.cur_mono (hu i).cur (RA.View.le_sup_left _ _),
        H.cur_mono (hu j).cur (RA.View.le_sup_right _ _)⟩
    have hd := (H.w1 _ _ _ hj).subset.trans (Finset.union_subset (hu i).mem (hu j).mem)
    have h0 : Current H D emp (emp, RA.View.zero) :=
      ⟨H.erase_emp, H.cur_emp _, by simp [SSA.supp_emp], by simp [RA.View.supp_zero]⟩
    exact ⟨_, .take hn hj, put (put hu j h0) i (x := (p, (r i).2 ⊔ (r j).2))
      ⟨hp, cm, hd, sup_support (hu i).view (hu j).view⟩⟩
  | quiet _ w =>
    have hw := freshLift H (w := w) (by simpa using he rfl)
    exact ⟨_, .quiet (RA.View.le_sup_left (r .env).2 (H.vlift w)),
      put hu .env (x := (H.lift w, (r .env).2 ⊔ H.vlift w))
        ⟨hw.erase, H.cur_mono hw.cur (RA.View.le_sup_right _ _), hw.mem,
        sup_support (hu .env).view hw.view⟩⟩

/-- Not merely pairwise compatibility. The actual histories in any
finite subproduct have a product over the specified SC product. -/
theorem product {s : Cfg A S W F X} {g z : Part A W F} {J : Finset (Slot A)}
    (hr : Aligned H D (footprint s g) r) (hj : BigJoin (s.part g) J z) :
    ∃ m, BigJoin (fun i => (r i).1) J m ∧ H.erase m = z.1 := by
  induction hj with
  | empty => exact ⟨_, .empty, H.erase_emp⟩
  | @insert i _ _ _ hi _ hj ih =>
    obtain ⟨q, hq, he⟩ := ih
    have hj' := hj.1
    have hi' : H.erase (r i).1 = (s.part g i).1 := (hr i).erase
    rw [← hi', ← he] at hj'
    obtain ⟨p, hp, ep⟩ := H.join_of_erase hj'
    exact ⟨p, .insert hi hq hp, ep⟩

end SSA.RAV.OpenPool.Proofs
