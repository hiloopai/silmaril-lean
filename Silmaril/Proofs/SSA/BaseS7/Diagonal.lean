module

public import Silmaril.SSA.BaseS7.Defs
import Silmaril.Proofs.SSA.BaseS7.Projection

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseS7.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard RuleCorrespondence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

local notation "E" => HeapTypicality.effects N
local notation "G" => baseSpecs N
local macro "ok" : term => `(by unfold Regular; decide)

variable {T : Specs (model N)} {i : sig.LTy} {M : LTyR (model N) Γ k}

private theorem meet_sub {U V X Y : LTyR (model N) Γ k} (a : SubD U X) (b : SubD V Y) :
    SubD (U.meet V) (X.meet Y) := by
  induction a with
  | top => cases b; exact .top
  | prod _ _ h g => cases b with | prod c d => exact .prod (h c) (g d)
  | arr ha ea =>
    cases b with
    | arr hb eb =>
      exact .arr (fun γ _ h => h.imp (ha γ ·) (hb γ ·))
        ⟨fun h => ⟨ea.1 h.1, eb.1 h.2⟩, fun h => ⟨ea.2.1 h.1, eb.2.1 h.2⟩,
          fun h => ⟨ea.2.2 h.1, eb.2.2 h.2⟩⟩

private theorem ex_sub {A : sig.Ty} : {k : sig.LTy} → {U V : LTyR (model N) (A :: Γ) k} →
    SubD U V → SubD U.ex V.ex
  | _, _, _, .top => .top
  | _, _, _, .prod h g => .prod (ex_sub h) (ex_sub g)
  | _, _, _, .arr h g => .arr (fun γ _ ⟨x, hx⟩ => ⟨x, h ((γ.1, x), γ.2) hx⟩) g

/-- Erasure makes the projections admissible, as in Expansion.factor_lab. -/
private theorem projections : {k : sig.LTy} → (U V : LTyR (model N) Γ k) →
    SubD ((U.meet V).seq .none) (U.seq .none) ∧ SubD ((U.meet V).seq .none) (V.seq .none)
  | _, .top, .top => ⟨.top, .top⟩
  | _, .prod a b, .prod c d =>
    ⟨.prod (projections a c).1 (projections b d).1, .prod (projections a c).2 (projections b d).2⟩
  | _, .arr .., .arr .. => by
    simp only [seq_none, LTyR.meet, LTyR.set]
    exact ⟨.arr (fun _ _ h => .inl h) (Fx.le_refl _), .arr (fun _ _ h => .inr h) (Fx.le_refl _)⟩

private theorem reopen {A : sig.Ty} : {k : sig.LTy} → (M : LTyR (model N) (A :: Γ) k) → SubD M.ex.wk M
  | _, .arr _ _ _ => .arr (fun γ _ h => ⟨γ.1.2, h⟩) (Fx.le_refl _)
  | _, .prod U V => .prod (reopen U) (reopen V)
  | _, .top => .top

private theorem both : {k : sig.LTy} → (U : LTyR (model N) Γ k) → SubD U (U.meet U)
  | _, .top => .top
  | _, .prod U V => .prod (both U) (both V)
  | _, .arr .. => .arr (fun _ _ h => h.elim id id) ⟨And.left, And.left, And.left⟩

private theorem hide {A : sig.Ty} : {k : sig.LTy} → (U : LTyR (model N) Γ k) → SubD U (U.wk (A := A)).ex
  | _, .top => .top
  | _, .prod U V => .prod (hide U) (hide V)
  | _, .arr .. => .arr (fun _ _ ⟨_, h⟩ => h) (Fx.le_refl _)

private def Stoup : {k : sig.LTy} → RTm (model N) Γ l (.lab k) →
    LTyR (model N) Γ l → LTyR (model N) Γ k → Prop
  | _, .stoup, U, V => SubD U V
  | _, _, _, _ => True

private theorem stoup_gen {b : RTm (model N) Γ l (.lab k)}
    (h : GenLab T Regular (On T E Regular) m L b M) : Stoup b L M := by
  induction h with
  | @rule Γ l k m m₀ L L₀ b M M₀ c hr hc hs hm hl hM =>
    cases b <;> try exact trivial
    rw [stoup_inv hc hs] at hM
    exact hl.trans hM
  | @meet Γ l k m L b M M₁ M₂ _ _ hM ih ik =>
    cases b <;> try exact trivial
    exact ((both L).trans (meet_sub ih ik)).trans hM
  | @ex Γ l k m L b A M M₀ _ hM ih =>
    cases b <;> try exact trivial
    exact ((hide L).trans (ex_sub ih)).trans hM

private theorem part_fix {c : Rule} (hc : c.isStr = false) {x : RTm (model N) Γ l (.lab i)}
    {t : RTm (model N) Γ (.prod i k) (.lab k)}
    (h : Step T E (On T E Regular) c (.lab m L (.fix x t) M)) :
    ∃ K, On T E Regular (.lab .part L x K) ∧ On T E Regular (.lab .part (.prod K M) t M) := by
  rcases fix_inv hc h with ⟨_, K, ha, hb⟩ | ⟨_, O, K, R, ρ, hρ, _, rfl, ha, hb⟩
  · exact ⟨K, ha, hb⟩
  · exact ⟨K, .forgetLab ok ha, .exLab ok (.narrowLab ok (.forgetLab ok hb)
      (.prod (SubD.refl _) (SubD.ex_wk_lower ρ hρ R)))⟩

private theorem erased {x : RTm (model N) Γ l (.lab k)} (h : On T E Regular (.lab m L x M)) :
    On T E Regular (.lab m (L.seq .none) x (M.seq .none)) :=
  erase_lab (mono h (fun _ c => c.1))

/-- Collect a single invariant beneath structural joins and hidden binders.
The incoming stoup can itself be narrowed at each use. -/
private theorem collect (s : Structural E) {b : RTm (model N) Γ l (.lab k)}
    (h : GenLab T Regular (On T E Regular) m L b M)
    (t : RTm (model N) Γ (.prod l k) (.lab k)) (hb : b = .fix .stoup t) :
    ∃ R, SubD R M ∧ ∀ {j} (X : LTyR (model N) Γ j)
      (a : RTm (model N) Γ j (.lab l)) (v : RTm (model N) Γ j (.lab k)),
      On T E Regular (.lab .part X a (L.seq .none)) →
      On T E Regular (.lab .part X v (R.seq .none)) →
      Der T E (.lab .part X (t.ssubst (.pair a v)) (R.seq .none)) := by
  induction h with
  | rule _ _ hc hs _ hl hM =>
    subst_vars
    obtain ⟨K, ha, ht⟩ := part_fix hc hs
    refine ⟨_, hM, ?_⟩
    intro j X a v da dv
    have da' := On.subLab (rules := Regular) ok da (hl.seq_mono .none)
    have dk := On.subLab (rules := Regular) ok da' (stoup_gen (regular_gen s (erased ha)))
    exact BaseStructure.ssubst_lab s.values s.frame s.sequencing s.represents
      (regular_scoped (erased ht)) (Mode.Below.refl _) (regular_insert (.pair ok dk dv) trivial)
  | meet _ _ hM ih ik =>
    obtain ⟨U, hu, du⟩ := ih t hb
    obtain ⟨V, hv, dv⟩ := ik t hb
    refine ⟨U.meet V, (meet_sub hu hv).trans hM, ?_⟩
    intro j X a v da d
    rw [LTyR.meet_seq]
    exact .meet (du X a v da (.subLab ok d (projections U V).1))
      (dv X a v da (.subLab ok d (projections U V).2))
  | ex _ hM ih =>
    subst_vars
    obtain ⟨U, hu, du⟩ := ih t.wk rfl
    refine ⟨U.ex, (ex_sub hu).trans hM, ?_⟩
    intro j X a v da dv
    rw [LTyR.ex_seq]
    refine .exLab ?_
    rw [ssubst_wk]
    apply du X.wk a.wk v.wk
    · rw [← LTyR.seq_wk]; exact regular_wk s da trivial _
    · rw [LTyR.ex_seq] at dv
      exact .subLab ok (regular_wk s dv trivial _) (reopen _)

variable (x : RTm (model N) Γ l (.lab i)) (t : RTm (model N) Γ (.prod (.prod i k) k) (.lab k))

private theorem diag_gen (s : Structural E) {b : RTm (model N) Γ l (.lab k)}
    (h : GenLab T Regular (On T E Regular) m L b M) (hb : b = .fix x (.fix .stoup t)) :
    Der T E (.lab .part L (.fix x (t.ssubst (.pair .stoup (.snd .stoup)))) (M.seq .none)) := by
  induction h with
  | rule _ _ hc hs _ hl hM =>
    subst_vars
    obtain ⟨K, hx, ht⟩ := part_fix hc hs
    obtain ⟨R, hR, d⟩ := collect s (regular_gen s ht) t rfl
    have y := d (.prod (K.seq .none) (R.seq .none)) .stoup (.snd .stoup)
      (.subLab ok (.stoup ok) (.prod (SubD.refl _) (hR.seq_mono .none))) (.snd ok (.stoup ok))
    exact .subLab (.narrowLab (.fix (.subLab (toDer hx) (SubD.seq K .none)) y) hl)
      ((hR.trans hM).seq_mono .none)
  | meet _ _ hM ih ik =>
    have d := Der.meet (ih x t hb) (ik x t hb)
    rw [← LTyR.meet_seq] at d
    exact .subLab d (hM.seq_mono .none)
  | ex _ hM ih =>
    subst_vars
    have d := ih x.wk t.wk rfl
    have sub := hM.seq_mono .none
    rw [LTyR.ex_seq] at sub
    refine .subLab (.exLab ?_) sub
    change Der T E (.lab _ _ (.fix x.wk (t.ssubst _).wk) _)
    rw [ssubst_wk]
    exact d

theorem diagonal (h : On T E NoInv (.lab m L (.fix x (.fix .stoup t)) M)) :
    Der T E (.lab .part L (.fix x (t.ssubst (.pair .stoup (.snd .stoup)))) M) ∧
    Der T E (.eqLab L (.fix x (.fix .stoup t)) (.fix x (t.ssubst (.pair .stoup (.snd .stoup)))) M) := by
  obtain ⟨s⟩ := heap_structural N
  have a := On.narrowLab (rules := Regular) ok (erase_lab h) (SubD.seq L .none)
  have d := diag_gen x t s (regular_gen s a) rfl
  have b := toMode_lab (toDer h) (Mode.Below.part _)
  have eq := Der.fixDiag (.subLab (.subLab b (SubD.seq M .none)) (SubD.seq _ .none)) d
  have hs : ((M.seq .none).seq .none).set .none = M.set .none := by simp only [seq_none, LTyR.set_set]
  have e := Der.effEqLab eq rfl hs
  exact ⟨.eqEffectLab d hs (.symmLab e) b, e⟩

end SSA.BaseS7.Proofs
