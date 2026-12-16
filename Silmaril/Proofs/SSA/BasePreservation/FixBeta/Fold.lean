module

public import Silmaril.SSA.BasePreservation.FixBeta.Defs
import Silmaril.Proofs.SSA.BasePreservation.Invariant.Failure

/-! For a loop that always takes its exit, transport the necessary
observation test of `BasePreservation.Invariant` to the corresponding
stoup binding. A total variant can hide names, so use a run avoiding
the support of that variant too. -/

public section

namespace SSA.BasePreservation.FixBeta.Proofs

open Nom Ref SSA.Std SepAlg BaseStructure
open Invariant.Proofs (LabTest More Drains Probe reached sound no_frame necessary probe_wk)
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {j k l : sig.LTy}
  {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ j} {M : LTyR (model N) Γ k}
  {s : RTm (model N) Γ l (.lab j)} {u : RTm (model N) Γ j (.lab k)} {E : EffAlg (model N)}

private noncomputable abbrev liftRound (u : RTm (model N) Γ j (.lab k)) : RTm (model N) Γ (.prod j k) (.lab k) :=
  u.ssubst (.fst .stoup)

theorem bind_tree (s : RTm (model N) Γ l (.lab j)) (u : RTm (model N) Γ j (.lab k)) (γ : (model N).env Γ) :
    (RTm.fix s (u.ssubst (.fst .stoup))).den γ = (RTm.slet s u).den γ := by
  rw [RTm.den_fix_beta, RTm.den_ssubst]
  funext a
  change Tree.bind ((liftRound u).den γ a) _ = _
  rw [liftRound, RTm.den_ssubst]
  simp only [RTm.den, Tree.bind_assoc, Tree.ret_bind]

private theorem inject_run {γ : (model N).env Γ} {a : (model N).lab k} {x : (model N).lab j}
    {w v : Heap N} {B : Finset N} (h : (model N).M.Exits (u.den γ a) w B x v) :
    (model N).M.Exits ((liftRound u).den γ a) w B (.inl x) v := by
  rw [liftRound, RTm.den_ssubst]
  let f : (model N).lab j → (model N).T ((model N).lab (.prod j k)) := fun x => .ret (.inl x)
  have hf : FunSupports (↑(∅ : Finset N) : Set N) f :=
    fun π _ y => Tree.smul_ret π (.inl y : (model N).lab (.prod j k))
  have hr := Machine.Exits.bind hf h (Finset.disjoint_empty_right B) (.ret (.inl x : (model N).lab (.prod j k)) v)
  rw [Finset.union_empty] at hr
  exact hr

private def Forced : {k : sig.LTy} → RTm (model N) Γ l (.lab k) →
    (model N).env Γ → (model N).lab k → Heap N → Prop
  | _, .fix s t, γ, a, w => ∃ u, t = liftRound u ∧ Probe (.slet s u) γ a w
  | _, _, _, _, _ => False

private def Call : RTm (model N) Γ l .reg → (model N).env Γ → Heap N → Prop
  | .app t v, γ, w => Forced t γ ((model N).val v γ) w
  | _, _, _ => False

private theorem forced_wk {t : RTm (model N) Γ l (.lab k)} {γ : (model N).env Γ} {a : (model N).lab k}
    {w : Heap N} (h : Forced t γ a w) {A : sig.Ty} (b : (model N).ty A) :
    Forced (t.wk (A := A)) (γ, b) a w := by
  cases t <;> try exact h.elim
  obtain ⟨u, rfl, hg⟩ := h
  exact ⟨u.wk, ssubst_wk u (.fst .stoup), (probe_wk _ _ b _ _).mpr hg⟩

private theorem call_wk {r : RTm (model N) Γ l .reg} {γ : (model N).env Γ}
    {w : Heap N} (h : Call r γ w) {A : sig.Ty} (b : (model N).ty A) : Call r.wk (γ, b) w := by
  cases r <;> try exact h.elim
  simp only [Call, RTm.wk, RTm.ren, Model.val_ren, (model N).renEnv_wk (A := A)]
  exact forced_wk h b

private def Test : Judg (model N) E → Prop
  | .lab _ L t M => ∀ γ a w, w ∈ M.at γ a → Drains (t.den γ a) w → Forced t γ a w → More L γ
  | .reg _ L r P _ => ∀ γ w, w ∈ P.sat γ → Drains (r.den γ) w → Call r γ w → More L γ
  | _ => True

private theorem add_frame {F : Assn (model N) Γ} {γ : (model N).env Γ} (hf : emp ∈ F.sat γ) (g : More L γ) :
    More (L.star F) γ := by
  obtain ⟨x, v, hv, hn⟩ := g
  refine ⟨x, v, ?_, hn⟩
  rw [LTyR.at_star]
  exact ⟨v, emp, hv, hf, join_emp v⟩

private theorem narrow {L' : LTyR (model N) Γ l} {γ : (model N).env Γ} (h : SubD L' L) (g : More L γ) :
    More L' γ := by
  obtain ⟨x, v, hx, hn⟩ := g
  exact ⟨x, v, h.sound.1 γ x hx, hn⟩

private theorem check {z : Judg (model N) E} (d : Der (specs N) E z) : Test z := by
  induction d <;> try exact trivial
  all_goals try assumption
  case app v _ ih => exact fun γ w hw => ih γ ((model N).val v γ) w hw
  case fix ds dt _ _ =>
    rintro γ a w hw _ ⟨u, rfl, hg⟩
    obtain ⟨B, x, v, hx, hd, drain, probe⟩ := hg (supp γ)
    have hv := reached ((sound dt γ a).triple) hw (inject_run hx) hd
    exact necessary ds γ x v hv drain probe
  case fixTotal ds dt _ _ =>
    rintro γ a w hw _ ⟨u, rfl, hg⟩
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    obtain ⟨B, x, v, hx, hd, drain, probe⟩ := hg (supp (γ, b))
    have ht := (sound dt (γ, b) a).triple
    rw [RTm.den_wk] at ht
    have hv := reached ht hb (inject_run hx) hd
    simp only [LTyR.at, LTyR.at_wk] at hv
    exact necessary ds γ x v hv drain probe
  case subLab h ih => exact fun γ a w hw => ih γ a w (h.sound.1 γ a hw)
  case narrowLab h ih => exact fun γ a w hw dr g => narrow h (ih γ a w hw dr g)
  case narrowReg h ih => exact fun γ w hw dr g => narrow h (ih γ w hw dr g)
  case meet ih ik =>
    intro γ a w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (ih γ a w) (ik γ a w)
  case conseq h ih => exact fun γ w hw => ih γ w (h γ hw)
  case bot => exact fun _ _ hw => hw.elim
  case or ih ik => exact fun γ w hw => hw.elim (ih γ w) (ik γ w)
  case thenLab ih | thenReg ih => simpa only [Test, More, LTyR.at_seq] using ih
  case eqEffectLab he _ _ ih _ _ => simpa only [Test, LTyR.at_eq_of_set_eq he] using ih
  case frameLab d _ ih =>
    intro γ a w hw dr g
    rw [LTyR.at_star] at hw
    obtain ⟨p, q, hp, hq, hj⟩ := hw
    obtain rfl := no_frame (sound d γ a).triple hp hj dr
    obtain rfl := join_func hj (join_emp p)
    exact add_frame hq (ih γ a _ hp dr g)
  case frameReg d _ ih =>
    rintro γ w ⟨p, q, hp, hq, hj⟩ dr g
    obtain rfl := no_frame (sound d γ).triple hp hj dr
    obtain rfl := join_func hj (join_emp p)
    exact add_frame hq (ih γ _ hp dr g)
  case roInv d ro _ _ _ _ =>
    rintro γ w ⟨p, q, ⟨hp, _⟩, _, hj⟩ dr _
    exact (Invariant.Proofs.not_ro dr (((sound d γ).2 .ro ro).1 p hp q w hj)).elim
  case exLab ih =>
    intro γ a w hw dr g
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    have ht := ih (γ, b) a w hb
    rw [RTm.den_wk] at ht
    simpa only [More, LTyR.at_wk] using ht dr (forced_wk g b)
  case exReg ih =>
    rintro γ w ⟨b, hb⟩ dr g
    have ht := ih (γ, b) w hb
    rw [RTm.den_wk] at ht
    simpa only [More, LTyR.at_wk] using ht dr (call_wk g b)
  all_goals first | exact fun _ _ _ _ g => False.elim g | exact fun _ _ _ _ _ g => False.elim g

theorem no_fold (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ Der (specs N) E (.lab m (Invariant.emptyExit N)
      (.fix (Invariant.dispose N) (Release.body N (Γ := Γ))) (.arr Invariant.loc (Invariant.cell N) φ)) := by
  intro d
  apply Invariant.Proofs.reject_lab γ φ
  intro δ a w hw dr g
  rw [← bind_tree] at dr
  exact check d δ a w hw dr ⟨Invariant.entry N, rfl, g⟩

theorem no_fold_call (γ : (model N).env Γ) (m : Mode) (ε : E.E (Invariant.loc :: Γ)) :
    ¬ Der (specs N) E (.reg m (Invariant.emptyExit N)
      (.app (RTm.fix (Invariant.dispose N) (Release.body N (Γ := Γ))).wk (.var .z)) (Invariant.cell N) ε) := by
  intro d
  apply Invariant.Proofs.reject_lab γ .none
  intro δ a w hw dr g
  rw [← bind_tree] at dr
  let t := RTm.fix (Invariant.dispose N) (Release.body N (Γ := Γ))
  have f : Forced t δ a w := ⟨Invariant.entry N, rfl, g⟩
  have h := check d (δ, a) w hw
  change Drains ((RTm.app (t.wk (A := Invariant.loc)) (.var .z)).den (δ, a)) w →
    Call (.app (t.wk (A := Invariant.loc)) (.var .z)) (δ, a) w → _ at h
  simp only [RTm.den, Call, Model.val, Model.var] at h
  change Drains ((t.wk (A := Invariant.loc)).den (δ, a) a) w →
    Forced (t.wk (A := Invariant.loc)) (δ, a) a w →
      More (Invariant.emptyExit N (Γ := Invariant.loc :: Γ)) (δ, a) at h
  rw [RTm.den_wk] at h
  exact h dr (forced_wk (A := Invariant.loc) f a)

end SSA.BasePreservation.FixBeta.Proofs
