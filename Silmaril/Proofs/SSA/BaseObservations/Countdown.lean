module

public import Silmaril.SSA.BaseObservations.Countdown.Defs

public section

namespace SSA.BaseObservations.Countdown.Proofs

open ExecutionComparison.Choice Nom Machine SepAlg
open scoped Pointwise

private theorem hs (D : Finset ℕ) : Supports (↑D : Set ℕ) stop := by
  apply Tree.supports_op
  intro π _
  have e : π • impossible = impossible := by
    ext x : 2
    rw [Fam.smul_sat]
    exact Set.smul_set_empty
  exact congrArg (fun F => (⟨.inr (.inhale .count), F⟩ : S.Act)) e

private theorem ds (D : Finset ℕ) : FunSupports (↑D : Set ℕ) drain := by
  rintro π h ⟨_|n⟩
  · change π • Tree.bind stop _ = Tree.bind stop _
    rw [Tree.smul_bind, hs D π h]
    congr 1
    funext x
    exact Tree.smul_ret π _
  · exact Tree.smul_ret π _

private theorem stop_step (w : W) :
    M.step ⟨.inr (.inhale .count), impossible⟩ w = some ∅ := by
  change some (inhaleSet impossible w) = some ∅
  congr 1
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, h, _⟩ => h

private theorem stalled {Y : Type} [Nominal ℕ Y] (d : Count → Tree S.R Y) (w : W) :
    M.OutIs (stop.bind d) w ∅ := by
  have H := outIs_op (stop_step w)
  have no : ∀ B x v, ¬ M.Exits stop w B x v :=
    fun _ _ _ h => (H.2.2 _).mp ⟨_, _, _, h, rfl⟩
  have e := (simulation w (supp w) (Finset.Subset.refl _)).hE
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases Halts.of_bind e e.fault (hs ∅) h ∅ with h | ⟨B, x, v, h, _⟩
    · exact H.1 h
    · exact no B x v h
  · intro h
    rcases h.of_bind e (hs ∅) ∅ with h | ⟨B, x, v, h, _⟩
    · exact H.2.1 h
    · exact no B x v h
  · rintro _; constructor
    · rintro ⟨B, y, v, h, _⟩
      obtain ⟨C, x, u, _, _, _, h, _⟩ := h.of_bind e (hs ∅) ∅
      exact no C x u h
    · exact False.elim

private theorem chosen (w v : W) (B : Finset ℕ) (n : Count) :
    M.Exits (choose ()) w B n v ↔ B = ∅ ∧ v = w := by
  have empty (x : Count) : supp (𝔸 := ℕ) (x, (emp : W)) = ∅ :=
    Finset.subset_empty.mp (supp_subset (fun π _ => Prod.ext rfl (NomSepAlg.smul_emp π)))
  constructor
  · intro h
    obtain ⟨O, he, ho, hB, _⟩ := exits_op_iff.mp h
    change some (inhaleSet (emptyFam .count) w) = some O at he
    cases Option.some.inj he
    obtain ⟨x, _, t, rfl, j, _, he⟩ := ho
    rw [empty, Finset.empty_sdiff, join_func j (join_emp w)] at he
    obtain ⟨e, ha⟩ := Res.eq_of_mk_eq_mk_empty he
    exact ⟨disjoint_self.mp (ha.mono_right hB), congrArg Prod.snd e⟩
  · rintro ⟨rfl, rfl⟩
    apply exits_op_iff.mpr
    refine ⟨_, rfl, ?_, Finset.empty_subset _, disjoint_bot_left, disjoint_bot_left⟩
    change Res.mk ∅ (n, v) ∈ inhaleSet (A := Count) (emptyFam .count) v
    exact ⟨n, emp, _, rfl, join_emp _, by simp [empty], by rw [empty, Finset.empty_sdiff]⟩

private theorem collect {Y : Type} [Nominal ℕ Y] (w : W) {d : Count → Tree S.R Y}
    (hd : FunSupports (↑(supp (𝔸 := ℕ) w) : Set ℕ) d)
    {O : Count → Set (Res ℕ (Y × W))} (h : ∀ n, M.OutIs (d n) w (O n)) :
    M.OutIs ((choose ()).bind d) w {o | ∃ n, o ∈ O n} := by
  have H := simulation w _ (Finset.Subset.refl _)
  have hm : Supports (↑(supp (𝔸 := ℕ) w) : Set ℕ) (choose ()) := fun π f => H.ms π f ()
  have ho : M.OutIs (choose ()) w (inhaleSet (emptyFam .count) w) := outIs_op rfl
  apply (OutIs.bind H.hE H.hI hm hd ho _ (Finset.Subset.refl _) (O' := fun _ x _ => O x)
    (fun B n v hv _ => ((chosen w v B n).mp hv).2.symm ▸ h n)).congr
  ext o
  constructor
  · rintro ⟨B, n, v, t, hv, _, ht, rfl⟩
    rw [((chosen w v B n).mp hv).1, Res.nu_empty]
    exact ⟨n, ht⟩
  · rintro ⟨n, hn⟩
    exact ⟨∅, n, w, o, (chosen w w ∅ n).mpr ⟨rfl, rfl⟩, disjoint_bot_left, hn,
      (Res.nu_empty _).symm⟩

theorem drain_square (w : W) :
    M.out ((repeatBody ()).bind (hat choose)) w = M.out ((choose ()).bind drain) w := by
  let O : Count → Set (Res ℕ ((Unit ⊕ Count) × W)) := fun n => {Res.mk ∅ (.inr n, w)}
  let R : Count → Set (Res ℕ ((Unit ⊕ Count) × W))
    | ⟨0⟩ => ∅
    | ⟨n+1⟩ => O ⟨n⟩
  have hr := collect w (ds _) (O := R) (by
    rintro ⟨_|n⟩
    · exact stalled _ w
    · exact outIs_ret _ w)
  rw [repeatBody, Tree.ret_bind]
  have hl := collect w (d := fun n => Tree.ret (Sum.inr n : Unit ⊕ Count))
    (fun π _ _ => Tree.smul_ret π _) (O := O) (fun n => outIs_ret _ w)
  apply hl.out_eq
  apply hr.congr
  ext o
  constructor
  · rintro ⟨⟨_|n⟩, h⟩
    · exact h.elim
    · exact ⟨⟨n⟩, h⟩
  · rintro ⟨⟨n⟩, h⟩
    exact ⟨⟨n+1⟩, h⟩

theorem drain_simulation (g : W) (D : Finset ℕ) (hg : supp g ⊆ D) :
    M.SimHyp repeatBody drain choose (emptyPart Unit) (emptyPart Unit) (emptyPart Count) g D := by
  have H := simulation g D hg
  refine ⟨H.hE, H.hI, fun π _ _ => Tree.smul_ret π _, ds D, H.ms, hg, H.QI, H.QJ,
    H.Is, H.Js, ?_, ?_, H.hm, fun _ _ _ _ w _ => drain_square w⟩
  · exact fun _ => Triple.ret H.QI (fun _ h => h)
  · rintro ⟨_|n⟩
    · intro _ _ _ w _
      have h : M.OutIs (drain ⟨0⟩) w ∅ := stalled _ w
      exact ⟨h.1, fun _ _ _ e => ((h.2.2 _).mp ⟨_, _, _, e, rfl⟩).elim⟩
    · exact H.hd ⟨n+1⟩

theorem repeat_bottom : Tree.dagger repeatBody () = ⊥ := by
  by_contra h
  obtain ⟨x, _, k, _⟩ := Tree.dagger_ne_bot h
  exact k () rfl

private theorem drains (n : Count) (w : W) : M.OutIs (Tree.dagger drain n) w ∅ := by
  obtain ⟨n⟩ := n
  induction n with
  | zero =>
    rw [Tree.dagger_fix, drain, Tree.bind_assoc]
    exact stalled _ w
  | succ n ih =>
    rw [Tree.dagger_of_silent_step (x₁ := ⟨n⟩) (by rfl)]
    exact ih

theorem progress_needed (w : W) :
    M.OneOut (repeatBody ()) w ∧ M.Blocked (drain ⟨0⟩) w ∧
      M.out (Tree.dagger repeatBody ()) w = some {none} ∧
      M.out ((choose ()).bind (Tree.dagger drain)) w = some ∅ := by
  have r := outIs_ret (M := M) (Sum.inr () : Bit) w
  have b : M.Blocked stop w := blocked_op_iff.mpr (stop_step w)
  have H := simulation w _ (Finset.Subset.refl _)
  have k := collect w (ds _).dagger (fun n => drains n w)
  refine ⟨⟨r.1, .inr ⟨_, (r.2.2 _).mpr rfl, r.2.1, fun o e => (r.2.2 o).mp e⟩⟩,
    ?_, by rw [repeat_bottom, out_bot], ?_⟩
  · exact Halts.bind_left H.hE H.hE.block (sd := ∅) (fun π _ _ => Tree.smul_ret π _) b
  · rw [out, ite_eq_right k.1]
    congr 1
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ (⟨_, _, _, he, _⟩ | ⟨hv, _⟩)
    · obtain ⟨_, h⟩ := (k.2.2 _).mp ⟨_, _, _, he, rfl⟩
      exact h
    · exact k.2.1 hv

theorem loaded (n : Count) : Tree.dagger load (.inr n) = Tree.ret () := by
  obtain ⟨n⟩ := n
  induction n with
  | zero => rw [Tree.dagger_fix, load, Tree.ret_bind]; rfl
  | succ n ih =>
    rw [Tree.dagger_of_silent_step (x₁ := .inr ⟨n⟩) (by rfl)]
    exact ih

theorem entry_total :
    M.TripleTotal (Tree.dagger load (.inl ())) {emp} (emptyPart Unit) := by
  rw [Tree.dagger_fix, load, Tree.bind_assoc]
  have H := simulation emp _ (Finset.Subset.refl _)
  apply TripleTotal.bind H.hE (fun π f => H.ms π f ()) H.Js H.Is (H.hm ())
  intro n
  rw [Tree.ret_bind]
  change M.TripleTotal (Tree.dagger load (.inr n)) _ _
  rw [loaded]
  refine ⟨Triple.ret H.Is (fun _ h => h), fun _ _ _ _ _ => ⟨M.not_diverges_ret, ?_⟩⟩
  rintro ⟨_, _, a, κ, hr, hc, _⟩
  obtain ⟨rfl, rfl⟩ := M.reaches_eq_of_no_step (fun _ _ _ => M.not_step_ret) hr
  exact Tree.ret_ne_node () a κ hc

private theorem entry_edges (w : W) (y : Phase) :
    Back w y (.inl ()) ↔ ∃ n, y = .inr n := by
  have h := collect w (d := fun n => Tree.ret (Sum.inr (.inr n) : Unit ⊕ Phase))
    (fun π _ _ => Tree.smul_ret π _) (fun n => outIs_ret _ w)
  constructor
  · intro e
    obtain ⟨n, hn⟩ := (h.2.2 _).mp e
    exact ⟨n, Sum.inr.inj (congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty hn).1)⟩
  · rintro ⟨n, rfl⟩
    exact (h.2.2 _).mpr ⟨n, rfl⟩

private theorem pure_edge (w : W) (y : Phase) (v : Unit ⊕ Phase) :
    M.ExitsTo (Tree.ret v) w (Res.mk ∅ (Sum.inr y, w)) ↔ Sum.inr y = v := by
  rw [(outIs_ret (M := M) v w).2.2]
  exact ⟨fun h => congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty h).1, fun e => by rw [e]; rfl⟩

theorem wellFounded_back (w : W) : WellFounded (Back w) := by
  have acc (n : ℕ) : Acc (Back w) (.inr ⟨n⟩) := by
    induction n with
    | zero =>
      constructor
      intro y h
      cases (pure_edge w y (.inl ())).mp h
    | succ n ih =>
      constructor
      intro y h
      rw [Sum.inr.inj ((pure_edge w y (.inr (.inr ⟨n⟩))).mp h)]
      exact ih
  constructor
  rintro (⟨⟩ | ⟨n⟩)
  · constructor
    intro y h
    obtain ⟨⟨n⟩, rfl⟩ := (entry_edges w y).mp h
    exact acc n
  · exact acc n.val

theorem no_natural_variant (w : W) :
    ¬ ∃ rank : Phase → ℕ, ∀ y x, Back w y x → rank y < rank x := by
  rintro ⟨rank, h⟩
  have lower (n : ℕ) : n ≤ rank (.inr ⟨n⟩) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
        (h _ _ ((pure_edge w _ (.inr (.inr ⟨n⟩))).mpr rfl)))
  let k := rank (.inl ())
  exact Nat.lt_irrefl k (lt_of_le_of_lt (lower k) (h _ _ ((entry_edges w _).mpr ⟨⟨k⟩, rfl⟩)))

theorem discarded_simulation (w : W) :
    let m : Unit → Tree S.R Count := fun _ => stop
    M.out ((repeatBody ()).bind (hat m)) w = M.out (stop.bind down) w ∧
      M.out (Tree.dagger repeatBody ()) w ≠ M.out (stop.bind (Tree.dagger down)) w := by
  constructor
  · rw [repeatBody, Tree.ret_bind]
    exact (stalled (fun n => Tree.ret (Sum.inr n : Unit ⊕ Count)) w).out_eq (stalled down w)
  · rw [repeat_bottom]
    intro h
    have k := stalled (Tree.dagger down) w
    exact k.2.1 (((out_eq_iff.mp h.symm).2 k.1).2.mpr M.diverges_bot)

theorem deterministic_variant {X : Type} (R : X → X → Prop) (hf : WellFounded R)
    (hu : ∀ x y z, R y x → R z x → y = z) :
    ∃ rank : X → ℕ, ∀ y x, R y x → rank y < rank x := by
  classical
  let step (x : X) (r : ∀ y, R y x → ℕ) :=
    if e : ∃ y, R y x then r e.choose e.choose_spec + 1 else 0
  refine ⟨hf.fix step, fun y x h => ?_⟩
  have e : ∃ y, R y x := ⟨y, h⟩
  rw [hf.fix_eq step x]
  simp only [step, dite_eq_left e]
  change hf.fix step y < hf.fix step e.choose + 1
  rw [hu x e.choose y e.choose_spec h]
  exact Nat.lt_succ_self _

end SSA.BaseObservations.Countdown.Proofs
