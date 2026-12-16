module

public import Silmaril.SSA.BaseStructure.Standard.Thms

/-! Factor a typing at all uses of a label. Implements the meet and existential
construction suggested by Neel Krishnaswami for S7, after effect erasure.
The structural cases adapt Silmaril's `BaseStructure.Standard.erase_reg`. -/

public section

namespace SSA.BasePreservation.Expansion.Proofs

open Ref Nom BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ Δ : Ctx S} {l k : S.LTy} {X : S.CTy}
  {E : EffAlg I} {T : Specs I} {m : Mode}

local macro "ok" : term => `(by unfold Regular; decide)

private theorem erased_le (a b : Fx) : (a.both .none).le (b.both .none) :=
  ⟨fun h => h.2.elim, fun h => h.2.elim, fun h => h.2.elim⟩

private theorem meet_left : {k : S.LTy} → (L M : LTyR I Γ k) → SubD ((L.meet M).seq .none) (L.seq .none)
  | _, .arr _ _ _, .arr _ _ _ => .arr (fun _ _ h => .inl h) (erased_le _ _)
  | _, .prod L K, .prod M Q => .prod (meet_left L M) (meet_left K Q)
  | _, .top, .top => .top

private theorem meet_right : {k : S.LTy} → (L M : LTyR I Γ k) → SubD ((L.meet M).seq .none) (M.seq .none)
  | _, .arr _ _ _, .arr _ _ _ => .arr (fun _ _ h => .inr h) (erased_le _ _)
  | _, .prod L K, .prod M Q => .prod (meet_right L M) (meet_right K Q)
  | _, .top, .top => .top

private theorem reopen {A : S.Ty} : {k : S.LTy} → (M : LTyR I (A :: Γ) k) → SubD M.ex.wk M
  | _, .arr _ _ _ => .arr (fun γ _ h => ⟨γ.1.2, h⟩) (Fx.le_refl _)
  | _, .prod L M => .prod (reopen L) (reopen M)
  | _, .top => .top

private theorem weakest (k : S.LTy) : ∃ M : LTyR I Γ k, ∀ L, SubD L M := by
  induction k with
  | top => exact ⟨.top, fun L => by cases L; exact .top⟩
  | arr A =>
    refine ⟨.arr A .bot .none, fun L => ?_⟩
    cases L
    exact .arr (fun _ _ h => h.elim) (Fx.le_none _)
  | prod _ _ i j =>
    obtain ⟨M, hm⟩ := i
    obtain ⟨P, hp⟩ := j
    refine ⟨.prod M P, fun L => ?_⟩
    cases L
    exact .prod (hm _) (hp _)

/-- There is one entry type valid under any ambient stoup. This supplies
an actual label typing even when the receiver never calls the label. -/
private def Unused (T : Specs I) (E : EffAlg I) : {X : S.CTy} → RTm I Γ l X → Prop
  | .lab k, t => ∃ M : LTyR I Γ k, ∀ L, On T E Regular (.lab .tot L t M)
  | .reg, _ => True

private theorem unused (t : RTm I Γ l X) (ρ : Subst Γ Δ) : Unused T E (t.subst ρ) := by
  induction t generalizing Δ <;> try exact trivial
  case stoup l =>
    obtain ⟨M, h⟩ := weakest (Γ := Δ) (I := I) l
    exact ⟨M, fun L => .subLab ok (.stoup ok) (h L)⟩
  case top => exact ⟨.top, fun _ => .top ok⟩
  case fst ih =>
    obtain ⟨M, h⟩ := ih ρ
    cases M
    exact ⟨_, fun L => .fst ok (h L)⟩
  case snd ih =>
    obtain ⟨M, h⟩ := ih ρ
    cases M
    exact ⟨_, fun L => .snd ok (h L)⟩
  case pair ih jh =>
    obtain ⟨M, h⟩ := ih ρ
    obtain ⟨P, p⟩ := jh ρ
    exact ⟨_, fun L => .pair ok (h L) (p L)⟩
  case lam => exact ⟨_, fun _ => .lam ok (.bot ok)⟩
  case slet x _ _ ih jh =>
    cases x <;> try exact trivial
    obtain ⟨M, h⟩ := ih ρ
    obtain ⟨P, p⟩ := jh ρ
    exact ⟨P, fun L => .sletLab ok (h L) (p M)⟩
  case fix s t ih jh =>
    obtain ⟨K, h⟩ := ih ρ
    obtain ⟨M, p⟩ := jh (ρ.comp (Subst.ofRen (Ren.wk (A := .unit))))
    let less : I.ty .unit → I.ty .unit → Prop := fun _ _ => False
    have wf : WellFounded less := ⟨fun _ => .intro _ (fun _ e => e.elim)⟩
    refine ⟨M.ex, fun L => .fixTotal ok less (fun _ _ _ e => e) wf (h L) ?_⟩
    rw [wk_eq_subst, subst_subst]
    exact p _


private theorem unused_label (t : RTm I Γ l (.lab k)) (L : LTyR I Γ l) :
    ∃ K, On T E Regular (.lab m L t K) := by
  have d := unused (T := T) (E := E) t (Subst.ofRen (Ren.wk (A := .unit)))
  rw [← wk_eq_subst] at d
  obtain ⟨M, h⟩ := d
  have q : On T E Regular (.lab .tot L t M.ex) := .exLab ok (h L.wk)
  cases m
  · exact ⟨_, .forgetLab ok q⟩
  · exact ⟨_, q⟩

open SSA.Std BaseStructure.Standard

section Heap
variable {G : Specs (model N)} {C : Ctx sig} {u v : sig.LTy}
  {L : LTyR (model N) C u} {A : sig.Ty}

private abbrev R (G : Specs (model N)) := On G (HeapTypicality.effects N) Regular

private theorem both_none (e : Fx) : e.both .none = .none := by
  simp only [Fx.both, Fx.none, and_false]

private theorem drop {P : Assn (model N) C} {r : RTm (model N) C u .reg} {ε : Fx}
    (d : R G (.reg m L r P ε)) : R G (.reg m L r P Fx.none) :=
  .subEffectReg ok d (Fx.le_none _)

private theorem join_entries {t : RTm (model N) C u (.lab v)} {K M : LTyR (model N) C v}
    (h : R G (.lab m L t (K.seq .none))) (g : R G (.lab m L t (M.seq .none))) :
    R G (.lab m L t ((K.meet M).seq .none)) := by
  rw [LTyR.meet_seq]
  exact .meet ok h g

private theorem hide {t : RTm (model N) C u (.lab v)} {K : LTyR (model N) (A :: C) v}
    (h : R G (.lab m (L.wk.seq .none) t.wk (K.seq .none))) :
    R G (.lab m (L.seq .none) t (K.ex.seq .none)) := by
  rw [LTyR.ex_seq]
  rw [← LTyR.seq_wk] at h
  exact .exLab ok h

private theorem open_entry (K : LTyR (model N) (A :: C) v) :
    SubD (K.ex.seq .none).wk (K.seq .none) := by
  rw [LTyR.ex_seq]
  exact reopen _

/-- In the induction both the input and the intermediate stoup have
unconstrained effects. This makes meet projections admissible. -/
private def Factor (G : Specs (model N)) : Judg (model N) (HeapTypicality.effects N) → Prop
  | .reg (Γ := Γ) (l := l) m L r P _ =>
      ∀ {k} (t : RTm (model N) Γ l (.lab k)) (b : RTm (model N) Γ k .reg), b.ssubst t = r →
      ∃ K : LTyR (model N) Γ k, R G (.lab m (L.seq .none) t (K.seq .none)) ∧
        R G (.reg m (K.seq .none) b P Fx.none)
  | .lab (Γ := Γ) (l := l) (k := j) m L s M =>
      ∀ {k} (t : RTm (model N) Γ l (.lab k)) (b : RTm (model N) Γ k (.lab j)), b.ssubst t = s →
      ∃ K : LTyR (model N) Γ k, R G (.lab m (L.seq .none) t (K.seq .none)) ∧
        R G (.lab m (K.seq .none) b (M.seq .none))
  | _ => True

private theorem factor {j : Judg (model N) (HeapTypicality.effects N)}
    (d : On G (HeapTypicality.effects N) NoInv j) : Factor G j := by
  have orig := d
  induction d
  all_goals try exact trivial
  case roInv => exact ((show NoInv .roInv by assumption) rfl).elim
  all_goals intro k t b e
  case eqEffectReg d _ _ ih _ _ => exact ih d t b e
  case eqEffectLab d he _ _ ih _ _ =>
    simpa only [seq_none, he] using ih d t b e
  case thenReg d _ ih | thenLab d _ ih =>
    simpa only [LTyR.seq_seq, both_none] using ih d t b e
  case subEffectReg d _ ih => exact ih d t b e
  case subLab d h ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b e
    exact ⟨K, ht, .subLab ok hb (h.seq_mono .none)⟩
  case narrowLab d h ih | narrowReg d h ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b e
    exact ⟨K, .narrowLab ok ht (h.seq_mono .none), hb⟩
  case conseq d h ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b e
    exact ⟨K, ht, .conseq ok hb h⟩
  case frameLab d F ih | frameReg d F ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b e
    refine ⟨K.star F, ?_, ?_⟩ <;> rw [← LTyR.seq_star]
    · rw [← LTyR.seq_star]
      exact .frameLab ok ht F
    · first | exact .frameReg ok hb F | rw [← LTyR.seq_star]; exact .frameLab ok hb F
  case forgetReg d ih | forgetLab d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b e
    refine ⟨K, .forgetLab ok ht, ?_⟩
    first | exact .forgetReg ok hb | exact .forgetLab ok hb
  case or d g i j =>
    obtain ⟨K, h, p⟩ := i d t b e
    obtain ⟨M, q, r⟩ := j g t b e
    exact ⟨_, join_entries h q, .or ok (.narrowReg ok p (meet_left K M)) (.narrowReg ok r (meet_right K M))⟩
  case meet U V _ d g i j =>
    obtain ⟨K, h, p⟩ := i d t b e
    obtain ⟨M, q, r⟩ := j g t b e
    refine ⟨_, join_entries h q, ?_⟩
    rw [LTyR.meet_seq .none U V]
    exact .meet ok (.narrowLab ok p (meet_left K M)) (.narrowLab ok r (meet_right K M))
  case exReg d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b.wk (by rw [← ssubst_wk, e])
    exact ⟨_, hide ht, .exReg ok (.narrowReg ok hb (open_entry K))⟩
  case exLab d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b.wk (by rw [← ssubst_wk, e])
    refine ⟨_, hide ht, ?_⟩
    simpa only [← LTyR.ex_seq] using On.exLab ok (On.narrowLab ok hb (open_entry K))
  case bot =>
    obtain ⟨K, ht⟩ := unused_label (T := G) (E := HeapTypicality.effects N) t _
    exact ⟨K, .subLab ok ht (SubD.seq _ _), drop (.bot ok)⟩
  -- At an actual occurrence of the substituted stoup, retain its whole erased typing.
  all_goals cases b <;> simp only [RTm.ssubst] at e <;> try cases e
  all_goals try exact ⟨_, erase_lab orig, .stoup ok⟩
  case fst.fst b d ih | snd.snd b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b rfl
    refine ⟨K, ht, ?_⟩
    first | exact .fst ok hb | exact .snd ok hb
  case top.top =>
    obtain ⟨K, ht⟩ := unused_label (T := G) (E := HeapTypicality.effects N) t _
    exact ⟨K, .subLab ok ht (SubD.seq _ _), .top ok⟩
  case pair.pair b c d i g j =>
    obtain ⟨K, h, p⟩ := i d t b rfl
    obtain ⟨M, q, r⟩ := j g t c rfl
    exact ⟨_, join_entries h q, .pair ok (.narrowLab ok p (meet_left K M)) (.narrowLab ok r (meet_right K M))⟩
  case fix.fix g _ b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b rfl
    exact ⟨K, ht, .fix ok hb (erase_lab g)⟩
  case fixTotal.fix ρ hρ wf g _ b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b rfl
    have hc := erase_lab g
    simp only [LTyR.seq_prod, ← LTyR.seq_wk, LTyR.lower_seq] at hc
    refine ⟨K, ht, ?_⟩
    rw [LTyR.ex_seq]
    exact .fixTotal ok ρ hρ wf hb hc
  case sletLab.slet g _ b d ih | sletReg.slet g _ b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b rfl
    refine ⟨K, ht, ?_⟩
    first | exact .sletLab ok hb (erase_lab g) | exact .sletReg ok hb (erase_reg g)
  case app.app b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t b rfl
    exact ⟨K, ht, .app ok hb _ (Fx.le_none _)⟩
  case abort.abort =>
    obtain ⟨K, ht⟩ := unused_label (T := G) (E := HeapTypicality.effects N) t _
    exact ⟨K, .subLab ok ht (SubD.seq _ _), drop (.abort ok _)⟩
  case lam.lam b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b rfl
    refine ⟨_, hide ht, ?_⟩
    simp only [LTyR.seq, both_none]
    exact .lam ok (.narrowReg ok hb (open_entry K))
  case let_.let_ b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b rfl
    exact ⟨_, hide ht, .let_ ok (.narrowReg ok hb (open_entry K))⟩
  case case.case b c d i g j =>
    obtain ⟨K, h, p⟩ := i d t.wk b rfl
    obtain ⟨M, q, r⟩ := j g t.wk c rfl
    refine ⟨_, join_entries (hide h) (hide q), drop (.case (𝓔 := HeapTypicality.effects N)
      (ε := Fx.none) (ε' := Fx.none) ok ?_ ?_)⟩
    · exact .narrowReg ok (.narrowReg ok p (open_entry K)) (meet_left K.ex M.ex).wk
    · exact .narrowReg ok (.narrowReg ok r (open_entry M)) (meet_right K.ex M.ex).wk
  case letpair.letpair b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk.wk b rfl
    exact ⟨_, hide (hide ht), .letpair ok (.narrowReg ok (.narrowReg ok hb (open_entry K)) (open_entry K.ex).wk)⟩
  case par.par h g ha hc _ _ b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk.wk b rfl
    exact ⟨_, hide (hide ht), drop (.par ok (.narrowReg ok (erase_reg h) (SubD.seq _ _))
      (.narrowReg ok (erase_reg g) (SubD.seq _ _)) ha hc
      (.narrowReg ok (.narrowReg ok hb (open_entry K)) (open_entry K.ex).wk))⟩
  case op.op b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b rfl
    exact ⟨_, hide ht, drop (.op (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
      ok _ _ (.narrowReg ok hb (open_entry K)))⟩
  case opFresh.op hf b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b rfl
    exact ⟨_, hide ht, drop (.opFresh (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
      ok _ _ hf (.narrowReg ok hb (open_entry K)))⟩
  case new.new b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b rfl
    exact ⟨_, hide ht, drop (.new (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
      ok (.narrowReg ok hb (open_entry K)))⟩
  case inhale.inhale b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b rfl
    exact ⟨_, hide ht, drop (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
      ok (.narrowReg ok hb (open_entry K)))⟩
  case inhaleTotal.inhale ha b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b rfl
    exact ⟨_, hide ht, drop (.inhaleTotal (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
      ok ha (.narrowReg ok hb (open_entry K)))⟩
  case exhale.exhale e hd b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b rfl
    exact ⟨_, hide ht, drop (.exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
      ok e hd (.narrowReg ok hb (open_entry K)))⟩
  case observe.observe e hd b d ih =>
    obtain ⟨K, ht, hb⟩ := ih d t.wk b rfl
    exact ⟨_, hide ht, drop (.observe (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
      ok e hd (.narrowReg ok hb (open_entry K)))⟩
  case newInhaleTotal.new b =>
    cases b <;> simp only [RTm.ssubst] at e <;> cases e
    rename_i ha r d ih
    obtain ⟨K, ht, hb⟩ := ih d t.wk.wk r rfl
    exact ⟨_, hide (hide ht), drop (.newInhaleTotal (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
      ok ha (.narrowReg ok (.narrowReg ok hb (open_entry K)) (open_entry K.ex).wk))⟩
  case refillTotal.exhale b =>
    cases b <;> simp only [RTm.ssubst] at e <;> cases e
    rename_i ghost hd ha r d ih
    obtain ⟨K, ht, hb⟩ := ih d t.wk.wk r rfl
    exact ⟨_, hide (hide ht), drop (.refillTotal (𝓔 := HeapTypicality.effects N) (ε := Fx.none)
      ok ghost hd ha (.narrowReg ok (.narrowReg ok hb (open_entry K)) (open_entry K.ex).wk))⟩

variable {t : RTm (model N) C u (.lab v)} {r : RTm (model N) C v .reg}
  {P : Assn (model N) C} {ε : Fx}
  {z : sig.LTy} {s : RTm (model N) C v (.lab z)} {M : LTyR (model N) C z}

theorem factor_reg (d : On G (HeapTypicality.effects N) NoInv (.reg m L (r.ssubst t) P ε)) :
    ∃ K, On G (HeapTypicality.effects N) Regular (.lab m L t K) ∧
      On G (HeapTypicality.effects N) Regular (.reg m K r P Fx.none) := by
  obtain ⟨K, ht, hb⟩ := factor d t r rfl
  exact ⟨K.seq .none, .narrowLab ok ht (SubD.seq _ _), hb⟩

theorem factor_lab (d : On G (HeapTypicality.effects N) NoInv (.lab m L (s.ssubst t) M)) :
    ∃ K, On G (HeapTypicality.effects N) Regular (.lab m L t K) ∧
      On G (HeapTypicality.effects N) Regular (.lab m K s (M.set .none)) := by
  obtain ⟨K, ht, hb⟩ := factor d t s rfl
  exact ⟨K.seq .none, .narrowLab ok ht (SubD.seq _ _), by rwa [← seq_none]⟩

theorem expand_reg (d : On G (HeapTypicality.effects N) NoInv (.reg m L (r.ssubst t) P ε)) :
    Der G (HeapTypicality.effects N) (.reg m L (.slet t r) P ε) ∧
    Der G (HeapTypicality.effects N) (.eqReg L (.slet t r) (r.ssubst t) P) := by
  obtain ⟨_, ht, hr⟩ := factor_reg d
  have h := Der.sletReg (toDer ht) (toDer hr)
  have p := toMode_reg (toDer d) (Mode.Below.part _)
  have eq := Der.stoupBetaReg (toMode_reg h (Mode.Below.part _)) p
  exact ⟨.eqEffectReg h eq p, eq⟩

theorem expand_lab (d : On G (HeapTypicality.effects N) NoInv (.lab m L (s.ssubst t) M)) :
    Der G (HeapTypicality.effects N) (.lab m L (.slet t s) M) ∧
    Der G (HeapTypicality.effects N) (.eqLab L (.slet t s) (s.ssubst t) M) := by
  obtain ⟨_, ht, hs⟩ := factor_lab d
  have h := Der.sletLab (toDer ht) (toDer hs)
  have p := toMode_lab (toDer d) (Mode.Below.part _)
  have eq := Der.stoupBetaLab (toMode_lab h (Mode.Below.part _)) (.subLab p (SubD.set_none M))
  have eq' := Der.effEqLab (M' := M) eq rfl (LTyR.set_set _ _ _)
  exact ⟨.eqEffectLab h (LTyR.set_set _ _ _) eq' p, eq'⟩

end Heap

end SSA.BasePreservation.Expansion.Proofs
