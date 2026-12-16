module

public import Silmaril.Proofs.SSA.BasePreservation.Live.Derivations

/-! A read-only producer needing effect transfer. The postcondition
admits an escaping name only when the flag disables the input. -/

public section
noncomputable section

namespace SSA.BasePreservation.Live.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg Live.Test
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev exit (N : Type) [DecidableEq N] [Infinite N] :=
  LTyR.arr Addr (freshExit (post N)) Fx.one
private abbrev D := On (specs N) (HeapTypicality.effects N) NoReplace
local macro "ok" : term => `(by unfold NoReplace; decide)

private theorem keep_type : D (.reg .tot (exit N) (keep N) (input N) Fx.one) := by
  refine .conseq ok (.app ok (.stoup ok) (.var (.s .z)) (Fx.one_le _)) ?_
  rintro ⟨⟨u, a⟩, b⟩ w ⟨hb, rfl⟩
  change b = (model N).val (Γ := [Addr]) (.inl .unit) (u, a) at hb
  simp only [Model.val] at hb
  subst b
  let γ : (model N).env params := ((u, a), .inl ())
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  change emp ∈ (freshExit (post N)).sat (γ, (model N).val (Γ := params) (.var (.s .z)) γ)
  refine (freshExit_iff γ _ _).mpr ⟨y, hy, ?_, rfl⟩
  change _ = (model N).val choose (γ, y)
  simp only [Model.val, Model.var, γ, choose]

private theorem produce : D (site N).produce := by
  have k := keep_type (N := N)
  have b := on_wk (heapSubst N) ok (fun _ => ok) (fun e => e rfl) k Addr
  rw [wk_subst] at b
  have c := On.new (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ok (.conseq ok b (fun _ _ h => h.1))
  have h : D (.reg .tot (exit N) (.inhale Addr .emp (keep N).wk) (input N) (Fx.none.both .one)) := by
    refine .inhaleTotal (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ok ?_ (.conseq ok b ?_)
    · obtain ⟨x⟩ := Infinite.nonempty N
      exact fun _ w => ⟨x, emp, rfl, w, join_emp w⟩
    · rintro _ w ⟨_, q, rfl, hq, hj⟩
      rwa [join_func (join_comm hj) (join_emp q)]
  have e := On.newInhale ok (keep N).wk (fun x => ⟨x, rfl⟩)
    (.forgetReg ok c) (.forgetReg ok h)
  have f := On.newDiscard ok (keep N) (.forgetReg ok c) (.forgetReg ok k)
  exact .eqEffectReg ok h (.transReg ok (.symmReg ok e) f) (.forgetReg ok k)

private theorem left : D (site N).left := by
  have l : D (.lab .part (site N).L (.lam (site N).r) (exit N)) :=
    .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ok
      (.conseq ok (.app ok (.stoup ok) (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial))
  have e := On.sletReg ok l (.forgetReg ok (produce (N := N)))
  unfold Site.left
  rw [show (site N).F = .emp from rfl, SSA.Std.star_emp]
  exact e

private theorem right : D (site N).right := by
  refine .subEffectReg (𝓔 := HeapTypicality.effects N)
    (ε := Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one))) ok ?_ (Fx.le_none _)
  refine .exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.none.both Fx.one)) ok .unit ?_ ?_
  · intro γ w p u q v x y hj hk hu hv
    have e : u = v := (site N).exactPre γ hu hv
    cases e
    exact ⟨rfl, join_cancel hj hk⟩
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both Fx.one) ok
    (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ok ?_)
  exact .conseq ok (.app ok (.stoup ok) (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial)

theorem test : Tracked (site N).equation :=
  .safe _ (read_only _ (valid (toDer produce)) trivial)
    (covered (covered_of_noReplace produce)) (covered (covered_of_noReplace left))
    (covered (covered_of_noReplace right))

theorem clash : Collision (site N).Q (Subst.ofRen (Ren.wk (A := Addr))) := by
  by_contra h
  have hs := hidden_iff.mpr h
  obtain ⟨a⟩ := Infinite.nonempty N
  let γ : (model N).env params := (((), a), .inr ())
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  have hq : emp ∈ (post N).sat ((γ, y), y) := by
    refine ⟨?_, rfl⟩
    change y = (model N).val choose (γ, y)
    simp only [Model.val, Model.var, γ, choose]
  apply hy
  apply hs γ y emp ((freshExit_iff (Q := post N) γ y emp).mpr ⟨y, hy, hq⟩)
  change y ∈ supp (𝔸 := N) (y, (emp : Heap N))
  rw [supp_prod, supp_name]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

private def first {Γ : Ctx sig} {l : sig.LTy} : RTm (model N) Γ l .reg → Prop
  | .inhale .. => True
  | _ => False

private theorem first_wk {Γ : Ctx sig} {l : sig.LTy} (r : RTm (model N) Γ l .reg)
    (A : sig.Ty) (h : first r) : first (r.wk (A := A)) := by
  cases r <;> exact h

private def Bound : Site.J N → Prop
  | .reg _ _ r P ε => ∀ γ w, w ∈ P.sat γ → first r → ¬ ε.nb
  | _ => True

/-- Specialize the syntactic argument of `Escape.Test.needs_transfer` to a head inhale. -/
private theorem bound {j : Site.J N}
    (h : On (specs N) (HeapTypicality.effects N) (· ≠ .eqEffectReg) j) : Bound j := by
  induction h
  all_goals try exact trivial
  all_goals try assumption
  case eqEffectReg => exact ((show Rule.eqEffectReg ≠ .eqEffectReg by assumption) rfl).elim
  all_goals intro γ w hw g hb
  all_goals try exact g
  case bot => exact hw
  case conseq hp h => exact h γ w (hp γ hw) g hb
  case or h k => exact hw.elim (fun a => h γ w a g hb) (fun b => k γ w b g hb)
  case exReg h =>
    obtain ⟨x, hx⟩ := hw
    exact h (γ, x) w hx (first_wk _ _ g) hb
  case frameReg h =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact h γ p hp g hb
  case roInv h =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact h γ p hp.1 g hb.1
  case subEffectReg le h => exact h γ w hw g (le.2.2 hb)
  case thenReg h => exact h γ w hw g hb.1
  case inhale | inhaleTotal => exact hb.1

theorem needs_transfer {L : LTyR (model N) params (.arr Addr)} {m : Mode} {ε : Fx} (h : ε.nb) :
    ¬ On (specs N) (HeapTypicality.effects N) (· ≠ .eqEffectReg) (.reg m L (site N).c (input N) ε) := by
  intro d
  obtain ⟨a⟩ := Infinite.nonempty N
  refine bound d (((), a), .inl ()) emp ⟨?_, rfl⟩ trivial h
  change Sum.inl () = (model N).val (Γ := [Addr]) (A := flag) (.inl .unit) ((), a)
  simp only [Model.val]

theorem no_certificate : ¬ Producer (site N).Q (site N).c (site N).P := by
  intro d
  cases d with
  | block b _ _ => cases b
  | heap h hn => exact needs_transfer hn (mono h (fun _ ha he => by cases he; exact ha))

theorem tested : Tracked (site N).produce ∧ ReturnsUnbound (site N) :=
  ⟨covered (covered_of_noReplace produce), read_only _ (valid (toDer produce)) trivial⟩

end SSA.BasePreservation.Live.Proofs
