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

private def TestLab (L : LTyR (model N) Γ l) :
    {k : sig.LTy} → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | _, .fix s t, M => ∀ u, t = liftRound u → LabTest L (.slet s u) M
  | _, _, _ => True

private def Test : Judg (model N) E → Prop
  | .lab _ L t M => TestLab L t M
  | _ => True

private theorem check {z : Judg (model N) E} (d : Der (specs N) E z) : Test z := by
  induction d <;> try exact trivial
  case fix ds dt _ _ =>
    rintro u rfl γ a w hw _ hg
    obtain ⟨B, x, v, hx, hd, drain, probe⟩ := hg (supp γ)
    have hv := reached ((sound dt γ a).triple) hw (inject_run hx) hd
    exact necessary ds γ x v hv drain probe
  case fixTotal ds dt _ _ =>
    rintro u rfl γ a w hw _ hg
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    obtain ⟨B, x, v, hx, hd, drain, probe⟩ := hg (supp (γ, b))
    have ht := (sound dt (γ, b) a).triple
    rw [RTm.den_wk] at ht
    have hv := reached ht hb (inject_run hx) hd
    simp only [LTyR.at, LTyR.at_wk] at hv
    exact necessary ds γ x v hv drain probe
  case subLab t _ h ih =>
    cases t <;> try exact trivial
    exact fun u eq γ a w hw => ih u eq γ a w (h.sound.1 γ a hw)
  case narrowLab t _ h ih =>
    cases t <;> try exact trivial
    intro u eq γ a w hw dr g
    obtain ⟨x, v, hx, hn⟩ := ih u eq γ a w hw dr g
    exact ⟨x, v, h.sound.1 γ x hx, hn⟩
  case meet t _ _ ih ik =>
    cases t <;> try exact trivial
    intro u eq γ a w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (ih u eq γ a w) (ik u eq γ a w)
  case thenLab t _ _ ih =>
    cases t <;> try exact trivial
    simpa only [Test, TestLab, LabTest, More, LTyR.at_seq] using ih
  case eqEffectLab t _ _ he _ _ ih _ _ =>
    cases t <;> try exact trivial
    simpa only [Test, TestLab, LabTest, LTyR.at_eq_of_set_eq he] using ih
  case forgetLab ih => exact ih
  case frameLab t d F ih =>
    cases t <;> try exact trivial
    rintro u rfl γ a w hw dr g
    rw [LTyR.at_star] at hw
    obtain ⟨p, q, hp, hq, hj⟩ := hw
    have ht := (sound d γ a).triple
    rw [bind_tree] at ht
    obtain rfl := no_frame ht hp hj dr
    obtain rfl := join_func hj (join_emp p)
    obtain ⟨x, v, hv, hn⟩ := ih u rfl γ a _ hp dr g
    refine ⟨x, v, ?_, hn⟩
    rw [LTyR.at_star]
    exact ⟨v, emp, hv, hq, join_emp v⟩
  case exLab t _ ih =>
    cases t <;> try exact trivial
    case fix s t ih =>
      rintro u rfl γ a w hw dr g
      rw [LTyR.at_ex] at hw
      obtain ⟨b, hb⟩ := hw
      have ht := ih u.wk (ssubst_wk u (.fst .stoup)) (γ, b) a w hb
      change Drains ((RTm.slet s u).wk.den (γ, b) a) w →
        Probe (RTm.slet s u).wk (γ, b) a w → _ at ht
      rw [RTm.den_wk, probe_wk] at ht
      simpa only [More, LTyR.at_wk] using ht dr g

theorem no_fold (γ : (model N).env Γ) (m : Mode) (φ : Fx) :
    ¬ Der (specs N) E (.lab m (Invariant.emptyExit N)
      (.fix (Invariant.dispose N) (Release.body N (Γ := Γ))) (.arr Invariant.loc (Invariant.cell N) φ)) :=
  fun d => Invariant.Proofs.reject_lab γ φ (check d (Invariant.entry N) rfl)

end SSA.BasePreservation.FixBeta.Proofs
