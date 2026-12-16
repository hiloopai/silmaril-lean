module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Rules
public import Silmaril.SSA.RestrictiveExits.Uniform.Thms

/-! The reachable scheduler feedback marks the singleton entry, but cannot mark its padding. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open Silmaril.SSA.RestrictiveExits.Uniform

private noncomputable abbrev live := test (Scheduler.body.emb T) ()
private noncomputable abbrev padded :=
  test ((LTm.pair (LTm.dropR (N := .arr .unit) Scheduler.body) (.snd (.snd .stoup))).emb T) ()

private theorem event (s : State 𝔸) : ∃ t, (live (𝔸 := 𝔸) () s).out true (.inr (), t) := by
  obtain ⟨D, i⟩ := s.1.next
  obtain ⟨E, j⟩ := D.next
  simp only [live, Scheduler.body, LTm.emb, test, Model.val]
  exact ⟨(E, s.2), true, false, (Sum.inl (), D, s.2), ⟨rfl, i, ∅, World.empty, rfl, rfl, rfl⟩,
    pure_out.mpr ⟨rfl, j, rfl, rfl⟩, rfl⟩

theorem marked (s : State 𝔸) : (test (Scheduler.one.emb T) () () s).mark := by
  simp only [Scheduler.one, LTm.emb, test, Model.val]
  refine .inl (.inl ⟨inferInstanceAs (Subsingleton Unit), fun _ => True, trivial, ?_⟩)
  rintro ⟨_, w⟩ _
  obtain ⟨t, p⟩ := event w
  exact ⟨((), t), .single (round_back.mpr p), trivial⟩

private theorem silent (x : Unit ⊕ Unit) (s : State 𝔸) : ¬ (padded (𝔸 := 𝔸) x s).mark := by
  cases x <;> simp [padded, LTm.dropR, Scheduler.body, LTm.ssubst, LTm.emb, test, LTm.wk, LTm.ren, seq, Ans.bind, run, pureC]

theorem unmarked (s : State 𝔸) : ¬ (test (Scheduler.two.emb T) () () s).mark := by
  simp only [Scheduler.two, LTm.emb, test, Model.val]
  rintro ((⟨h, _⟩|⟨_, ⟨x, w⟩, _, m⟩)|⟨_, ⟨z, _⟩, _⟩)
  · have e := @Subsingleton.elim (Unit ⊕ Unit) h (.inl ()) (.inr ())
    cases e
  · exact silent x w (Ans.map_mark.mp m)
  · exact z.elim

private theorem init {P : CAssn T []} (h : (P.sat ()).Nonempty) :
    ∃ z s, Here (Γ := []) () z (P.sat ()) s := by
  obtain ⟨v, p⟩ := h
  obtain ⟨D⟩ := World.initial (𝔸 := 𝔸)
  let E : World 𝔸 := ⟨D.names ∪ ↑(supp (𝔸 := 𝔸) v), D.within.mono Set.subset_union_left,
    (D.outside.sdiff (supp (𝔸 := 𝔸) v).finite_toSet).mono (by intro x t j; exact j.elim t.1 t.2)⟩
  let s : State 𝔸 := (E, v.1.1)
  let z : Box 𝔸 := ⟨v.1.2, v.2, emp⟩
  have a : Here (Γ := []) () z (P.sat ()) s :=
    ⟨knows_unit (), Set.subset_union_right, v, p, join_emp v⟩
  exact ⟨z, s, a⟩

theorem excludes {P : CAssn T []} (h : (P.sat ()).Nonempty) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false .top (Scheduler.one.emb T)
      (Scheduler.two.emb T) P) := by
  intro d
  obtain ⟨z, s, a⟩ := init h
  exact unmarked s ((rules d rfl () z s a).2 ▸ marked s)

theorem no_total {P : CAssn T []} {ε : Fx} (h : (P.sat ()).Nonempty) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot .top (Scheduler.two.emb T) P ε) := by
  intro d
  obtain ⟨z, s, a⟩ := init h
  rcases (rules d () z s a).has trivial with m | ⟨_, ⟨x, _⟩, _⟩
  · exact unmarked s m
  · exact x.elim

theorem iff_empty (P : CAssn T []) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg false .top (Scheduler.one.emb T) (Scheduler.two.emb T) P) ↔ P.sat () = ∅ := by
  constructor
  · exact fun d => Set.not_nonempty_iff_eq_empty.mp (fun h => excludes h d)
  · intro h
    apply CDer.eqConseq CDer.eqBot
    intro γ
    cases γ
    rw [h]
    exact Set.empty_subset _

theorem lock_iff (R : FmlIn T []) (F : CAssn T []) (h : ((R.assn.star F).sat ()).Nonempty)
    (b : Bool) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg b .top (.newlock R (.destroy (.var .z) (Scheduler.two.emb T).wk))
        (Scheduler.two.emb T) (R.assn.star F)) ↔ b = true := by
  constructor
  · intro d
    cases b with
    | true => rfl
    | false =>
      obtain ⟨z, s, a⟩ := init h
      have e := (rules d rfl () z s a).2
      exact (unmarked s (e ▸ (show (signal (X := (I).lab .top) s).mark from trivial))).elim
  · rintro rfl
    have d := (Scheduler.both (R.assn.star F)).2
    have w := d.wk' ax_substClosed (.base .lck)
    have v := CDer.destroy .part (R := R.wk) (F := F.wk) (v := .var .z) w
    have u := CDer.newlock (𝓔 := eff 𝔸) .part (R := R) (F := F) (L := .top) (ε := Fx.nbOnly.both Fx.none)
      (fun γ => thr_precise (R.at γ)) (by intro e; cases e) v
    exact CDer.law (.newlockDestroy R _) (fun _ j => j) u d

end SSA.HeapTest
