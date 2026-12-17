module

public import Silmaril.SSA.SameToken.Zero.Defs
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.SameToken.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)} {ℓ : A} {R H : F} {p r v : Part A W F}

private theorem formula_sub {a : A} {x : LCell F} (sub : Sub p v) (hx : p.2.2.1.val a = some x) :
    ∃ y, v.2.2.1.val a = some y ∧ x.fml = y.fml := by
  have j := (Sub.of_join_right (join_cell_erase hx)).trans sub
  obtain ⟨y, hy, eq | ⟨_, jc⟩⟩ := cell_sub j
  · exact ⟨y, hy, congrArg LCell.fml eq.symm⟩
  · exact ⟨y, hy, jc.1.symm.trans jc.2.1.symm⟩

private theorem exposed_sub (h : Exposed sem ℓ R v) (sub : Sub p v) :
    Exposed sem ℓ R p := by
  intro a x hx
  obtain ⟨y, hy, he⟩ := formula_sub sub hx
  have nh : NoHeld v := fun b c hc => (h b c hc).1
  exact ⟨nh.of_heldLe (HeldLe.of_sub sub) a x hx, he ▸ (h a y hy).2⟩

private theorem exposed_join (j : Join p r v) (hp : Exposed sem ℓ R p) (hr : Exposed sem ℓ R r) :
    Exposed sem ℓ R v := by
  intro a y hy
  have nh := NoHeld.join j (fun b c hc => (hp b c hc).1) (fun b c hc => (hr b c hc).1)
  refine ⟨nh a y hy, ?_⟩
  cases hx : p.2.2.1.val a with
  | none => exact (hr _ _ ((FMap.join_val_left_none j.2.2.1 hx).symm.trans hy)).2
  | some x =>
    obtain ⟨_, hy', he⟩ := formula_sub (Sub.of_join_left j) hx
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    exact he ▸ (hp a x hx).2

omit [Infinite A] [Nominal A F] in
/-- An unheld share is exposed when its invariant hides no further share of ℓ. -/
theorem exposed_cell {a : A} {c : LCell F} (free : c.held = false)
    (ok : ¬ ContainsLock sem ℓ c.fml) (tag : a = ℓ → c.fml = R) :
    Exposed sem ℓ R (cell W a c) := by
  intro b x hx
  change (FMap.single a c).val b = some x at hx
  by_cases h : b = a
  · subst b
    rw [FMap.val_single_self] at hx
    obtain rfl := Option.some.inj hx
    exact ⟨free, ok, tag⟩
  · rw [FMap.val_single_of_ne h] at hx
    cases hx

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem no_nested {φ : F} (rigid : FixedLocks sem) (mem : p ∈ sem φ)
    (h : Exposed sem ℓ R p) (absent : p.2.2.1.val ℓ = none) : ¬ ContainsLock sem ℓ φ := by
  intro bad
  cases bad with
  | direct other hx =>
    rw [rigid other mem, absent] at hx
    cases hx
  | nested other hx deeper =>
    rw [rigid other mem] at hx
    exact (h _ _ hx).2.1 deeper

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem resource {φ : F} (ok : ¬ ContainsLock sem ℓ φ) (mem : p ∈ sem φ) (free : NoHeld p) :
    p.2.2.1.val ℓ = none ∧ Exposed sem ℓ R p := by
  have missing : p.2.2.1.val ℓ = none := by
    cases h : p.2.2.1.val ℓ with
    | none => rfl
    | some x => exact (ok (.direct mem h)).elim
  refine ⟨missing, fun a x hx => ⟨free a x hx, fun bad => ok (.nested mem hx bad), ?_⟩⟩
  rintro rfl
  rw [missing] at hx
  cases hx

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem retag_missing (h : p.2.2.1.val ℓ = none) : retag ℓ H p = p := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (FMap.ext_val (funext fun a => ?_)) rfl))
  by_cases ha : a = ℓ
  · subst a
    simp [retag, h]
  · simp [retag, ha]

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem retag_at {cl : LCell F} (hx : p.2.2.1.val ℓ = some cl) :
    (retag ℓ H p).2.2.1.val ℓ = some {cl with fml := H} := by simp [retag, hx]

omit [Infinite A] [Nominal A F] in
theorem retag_cell (ℓ : A) (H : F) (cl : LCell F) :
    retag ℓ H (cell W ℓ cl) = cell W ℓ {cl with fml := H} := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (FMap.ext_val (funext fun a => ?_)) rfl))
  change ((FMap.single ℓ cl).val a).map (fun c => if a = ℓ then {c with fml := H} else c) =
    (FMap.single ℓ {cl with fml := H}).val a
  by_cases ha : a = ℓ
  · subst a
    simp [FMap.val_single_self]
  · simp [FMap.val_single_of_ne ha]

private theorem retag_join (j : Join p r v) :
    Join (retag ℓ H p) (retag ℓ H r) (retag ℓ H v) := by
  refine ⟨j.1, j.2.1, fun a => ?_, j.2.2.2⟩
  refine OJoin.map (f := fun cl => if a = ℓ then {cl with fml := H} else cl) ?_ (j.2.2.1 a)
  intro x y z h
  by_cases ha : a = ℓ
  · simp only [ite_eq_left ha]
    exact ⟨rfl, rfl, h.2.2⟩
  · simpa only [ite_eq_right ha] using h

private theorem retag_add (j : Join p r v) (absent : r.2.2.1.val ℓ = none) :
    Join (retag ℓ H p) r (retag ℓ H v) := by
  simpa only [retag_missing absent] using retag_join (ℓ := ℓ) (H := H) j

-- When two alternative inputs fund the *same* formula, that formula
-- cannot take a share at the differently annotated key.
private theorem align {φ : F} {s t : Part A W F}
    (rigid : FixedLocks sem) (different : R ≠ H) (ok : Exposed sem ℓ R v)
    (prec : Precise sem φ) (hp : p ∈ sem φ) (hs : s ∈ sem φ)
    (j : Join p r v) (k : Join s t (retag ℓ H v)) :
    p.2.2.1.val ℓ = none ∧ retag ℓ H r = t := by
  have absent : p.2.2.1.val ℓ = none := by
    cases hx : p.2.2.1.val ℓ with
    | none => rfl
    | some x =>
      obtain ⟨y, hy, ey⟩ := formula_sub (Sub.of_join_left j) hx
      obtain ⟨z, hz, ez⟩ := formula_sub (Sub.of_join_left k) (by rw [rigid hs hp]; exact hx)
      obtain rfl := Option.some.inj (hz.symm.trans (retag_at hy))
      exact (different (((ok ℓ y hy).2.2 rfl).symm.trans (ey.symm.trans ez))).elim
  have m := retag_add (H := H) (join_comm j) absent
  obtain rfl := prec _ _ _ hp hs (Sub.of_join_right m) (Sub.of_join_left k)
  exact ⟨absent, join_cancel m (join_comm k)⟩

private theorem present_sub (j : Sub p v) (hp : p.2.2.1.val ℓ ≠ none) : v.2.2.1.val ℓ ≠ none :=
  fun h => hp ((j.choose_spec.2.2.1 ℓ).eq_none_iff.mp h).2

private theorem full_complement {φ : F} (j : Join p (cell W ℓ (LCell.full false φ)) v) :
    p.2.2.1.val ℓ = none := by
  obtain rfl := join_cancel j (join_cell_erase (cell_full_sub (Sub.of_join_right j)))
  exact FMap.val_erase_self ..

variable {X : Type u} {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {lvl : F → ℕ}
  {Q Q' : PostT A W F X} {Sp Sp' : PostP A W F} {D : Finset A}
  {c : Tree (thrSigF A F S).R X} {O : Finset ℕ}

/-- If the same tree is total at ceiling zero on two inputs differing only
in the formula of an exposed lock, any return retaining a share of that
lock also meets the other post with the same value and changed formula. -/
theorem zero_meet (rigid : FixedLocks sem) (free : ∀ φ r, r ∈ sem φ → NoHeld r)
    (ne : R ≠ H) (key : ℓ ∈ D) (exp : Exposed sem ℓ R p)
    (left : M.SafeDTotRev True sem lvl Q Sp D c p 0 O)
    (right : M.SafeDTotRev True sem lvl Q' Sp' D c (retag ℓ H p) 0 O) :
    M.SafeDTotRev True sem lvl (fun L K => {y | y ∈ Q L K ∧ ∀ cl, y.2.2.2.1.val ℓ = some cl →
      cl.fml = R ∧ (y.1, retag ℓ H y.2) ∈ Q' L K}) Sp D c p 0 O := by
  -- Once ℓ has been destroyed, no lock can reveal it and no new lock
  -- can reuse the reserved address. The right proof is then unnecessary.
  refine Machine.SafeDTotRev.induction (P := fun Q Sp D c p m O =>
    m = 0 → ℓ ∈ D → Exposed sem ℓ R p →
    (p.2.2.1.val ℓ ≠ none → M.SafeDTotRev True sem lvl Q' Sp' D c (retag ℓ H p) 0 O) →
    M.SafeDTotRev True sem lvl (fun L K => {y | y ∈ Q L K ∧ ∀ cl, y.2.2.2.1.val ℓ = some cl →
      cl.fml = R ∧ (y.1, retag ℓ H y.2) ∈ Q' L K}) Sp D c p 0 O) ?_ left rfl key exp (fun _ => right)
  intro Q Sp D c p m O h eq key exp other
  subst m
  apply Machine.SafeDTotRev.fold
  refine ⟨h.sup, h.bot, ?_, h.stop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x e
    refine ⟨h.ret x e, fun cl atKey => ⟨(exp ℓ cl atKey).2.2 rfl, ?_⟩⟩
    exact (other (atKey ▸ Option.some_ne_none _)).unfold.ret x e
  · intro k a κ e g w j
    obtain ⟨ok, nb, rest⟩ := h.base k a κ e g w j
    refine ⟨ok, nb, fun B b w' act fresh => ?_⟩
    obtain ⟨v, jv, _, ih⟩ := rest B b w' act fresh
    refine ⟨v, jv, ih rfl (Finset.mem_union_left _ (Finset.mem_union_left _ key)) exp ?_⟩
    intro inside
    obtain ⟨v', jv', next⟩ := ((other inside).unfold.base k a κ e g w j).2.2 B b w' act fresh
    obtain rfl := join_cancel jv jv'
    exact next
  · intro P Qf κ e
    obtain ⟨prec, pc, pp, mem, split, no, rest⟩ := h.fork P Qf κ e
    refine ⟨prec, pc, pp, mem, split, no, fun t fresh => ⟨(rest t fresh).1.1, fun v j => ?_⟩⟩
    have missing : (hdl W t Qf).2.2.1.val ℓ = none := rfl
    have hv := exposed_join j (exposed_sub exp (Sub.of_join_right split)) (fun _ _ h => nomatch h)
    refine ((rest t fresh).2 v j).2 rfl (Finset.mem_insert_of_mem key) hv ?_
    intro inside
    rw [FMap.join_val_right_none j.2.2.1 missing] at inside
    have bro := other (present_sub (Sub.of_join_right split) inside)
    obtain ⟨_, pc', pp', mem', split', _, next⟩ := bro.unfold.fork P Qf κ e
    obtain ⟨_, rfl⟩ := align rigid ne exp prec mem mem' split split'
    exact (next t fresh).2 _ (retag_add j missing)
  · intro a κ e
    obtain ⟨_, _, _, low, _⟩ := h.join a κ e
    exact (not_lt_of_ge bot_le (low trivial).1).elim
  · intro a κ e
    obtain ⟨q, u, j, ok, _, ih⟩ := h.detach a κ e
    refine ⟨q, u, j, ok, ih rfl key (exposed_sub exp (Sub.of_join_left j)) ?_⟩
    intro inside
    have bro := other (present_sub (Sub.of_join_left j) inside)
    obtain ⟨q', u', j', _, next⟩ := bro.unfold.detach a κ e
    have k := retag_add (ℓ := ℓ) (H := H) j rfl
    obtain rfl : q = q' := congrArg Excl.val (Option.some.inj
      ((hdl_sub (Sub.of_join_right k)).symm.trans (hdl_sub (Sub.of_join_right j'))))
    obtain rfl := join_cancel k j'
    exact next
  · intro φ κ e
    obtain ⟨prec, pc, pp, mem, split, no, rest⟩ := h.newlock φ κ e
    have absent : pc.2.2.1.val ℓ = none := by
      by_contra has
      have bro := other (present_sub (Sub.of_join_left split) has)
      obtain ⟨_, _, _, mem', split', _⟩ := bro.unfold.newlock φ κ e
      exact has (align rigid ne exp prec mem mem' split split').1
    have ok := no_nested (sem := sem) rigid mem (exposed_sub exp (Sub.of_join_left split)) absent
    refine ⟨prec, pc, pp, mem, split, no, fun a fresh v j => ?_⟩
    have diff : ℓ ≠ a := fun eq => fresh (eq ▸ key)
    have missing : (cell W a (LCell.full false φ)).2.2.1.val ℓ = none := FMap.val_single_of_ne diff _
    have hv := exposed_join j (exposed_sub exp (Sub.of_join_right split))
      (exposed_cell rfl ok (fun eq => (diff eq.symm).elim))
    refine (rest a fresh v j).2 rfl (Finset.mem_insert_of_mem key) hv ?_
    intro inside
    rw [FMap.join_val_right_none j.2.2.1 missing] at inside
    have bro := other (present_sub (Sub.of_join_right split) inside)
    obtain ⟨_, pc', pp', mem', split', _, next⟩ := bro.unfold.newlock φ κ e
    obtain ⟨_, rfl⟩ := align rigid ne exp prec mem mem' split split'
    exact next a fresh _ (retag_add j missing)
  · intro a κ e
    obtain ⟨_, _, _, _, low, _⟩ := h.acquire a κ e
    exact (not_lt_of_ge bot_le (low trivial).1).elim
  · intro a κ e
    obtain ⟨cl, _, _, _, held, _, j, _⟩ := h.release a κ e
    have hc := exposed_sub exp (Sub.of_join_right j)
    cases (hc a cl (FMap.val_single_self ..)).1.symm.trans held
  · intro a κ e
    obtain ⟨φ, u, j, rest⟩ := h.destroy a κ e
    have ok := (exp _ _ (cell_full_sub (Sub.of_join_right j))).2.1
    refine ⟨φ, u, j, fun r mem v jv => ?_⟩
    obtain ⟨missing, hr⟩ := resource (R := R) ok mem (free _ _ mem)
    have hv := exposed_join jv (exposed_sub exp (Sub.of_join_left j)) hr
    refine (rest r mem v jv).2 rfl (Finset.mem_union_left _ key) hv ?_
    intro inside
    rw [FMap.join_val_right_none jv.2.2.1 missing] at inside
    have diff : ℓ ≠ a := fun eq => inside (eq.symm ▸ full_complement j)
    have bro := other (present_sub (Sub.of_join_left j) inside)
    obtain ⟨φ', u', j', next⟩ := bro.unfold.destroy a κ e
    have k := retag_add (ℓ := ℓ) (H := H) j (FMap.val_single_of_ne diff _)
    obtain rfl : φ = φ' := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right k)).symm.trans (cell_full_sub (Sub.of_join_right j'))))
    obtain rfl := join_cancel k j'
    exact next r mem _ (retag_add jv missing)

end SSA.Pool.SameToken.Proofs
