module

public import Silmaril.SSA.TotalRunRules.Regions.Thms
public import Silmaril.SSA.TotalRunRules.Local.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork.Thms

/-!
The two scheduling equations in Neel Krishnaswami's total-runs.md §3.1, §6 (P3).
The conclusion includes validity at the original typed post on both sides.
-/

public section

namespace SSA.TotalRunRules.Proofs

open Nom SepAlg Pool
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
/-- Put the other part in the quiet observer. The reservation in HasStart
may grow to name that observer. -/
theorem start_of_join {sem : F → Set (Part A W F)} {D : Finset A} {p f pf : Part A W F}
    (st : HasStart S X sem D pf) (j : Join p f pf) : HasStart S X sem D p := by
  obtain ⟨K, g, t, T, o, sub, start, fit⟩ := st.quiet
  let c : Tree (thrSigF A F S).R X := ⊥
  obtain ⟨z, h⟩ := fit c
  rw [← Cfg.one_setThr' T t c c p pf o] at h
  obtain ⟨gf, _, fits⟩ := h.unframe (FMap.val_single_self _ _) j
  let H := K ∪ (supp p ∪ supp gf)
  have newStart : Start (Env.quiet A W F X) H T t p o gf :=
    { start.mono (Finset.subset_union_left : K ⊆ H) with
      part := Finset.subset_union_left.trans Finset.subset_union_right
      state := (supports_iff_supp.mpr (Finset.subset_union_right.trans Finset.subset_union_right) :
        Supports (↑H : Set A) gf) }
  exact HasStart.of_start (sub.trans Finset.subset_union_left) newStart ⟨z, fits⟩

end SSA.TotalRunRules.Proofs

namespace SSA.TotalRunRules.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {r d : CTm T Γ ξ l .reg}
  {U : S.Ty} {F Φ : CAssn T Γ}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)

include he hi hw hl h0

/-- Serialize a local child. Its own partial contract can have any post.
Keep the original pure assertion and entailment at the child entry. -/
theorem forkFirst (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg}
    {Lc : LTyR T.parts Γ (.arr .unit)} (d : CTm T Γ ξ (.arr U) .reg)
    (r : CTm T (U :: Γ) ξ.c l .reg) (hc : c.Local) (hp : Φ.IsPure) (hf : F.Entails Φ)
    (vc : (scRuns T).ValidReg Lc c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (nd : RegQuiet c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (v : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) F)
    (v' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F) :
    PoolRelRuns.Reg L (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F := by
  intro γ q hq D hg hn
  have a := v γ q hq D hg hn
  have b := v' γ q hq D hg hn
  refine ⟨Pool.ValidRuns.names hw a, Pool.ValidRuns.names hw b, ?_⟩
  by_cases st : Pool.HasStart I.sig (I.lab l) T.sem D q.1
  swap
  · exact ⟨Pool.LeR.of_not_hasStart st a.sup b.sup, Pool.LeR.of_not_hasStart st b.sup a.sup⟩
  rw [den_forkFirst] at a ⊢
  rw [den_firstFork] at b ⊢
  have loc := CTm.den_local_reg hl hw c hc γ
  refine V4b3f8f5b.SC.Pool.EquivR.fork_first_runs hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_persAct hl hw) T.sem_smul (Model.mt_not_blocked h0) (CTm.den_childStops d γ)
    loc ?_ (SSA.Ref.validRuns_any a) (SSA.Ref.validRuns_any b)
  intro pc pp hm hj
  rw [part_W1 hw pc pp q.1 hj] at hn
  have names := Finset.subset_union_left.trans hn
  have mem : (pc, Obs.obs Q.lv ∅) ∈ (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ).sat γ :=
    ⟨⟨(emp, Obs.obs Q.lv ∅), (pc, Obs.none), ⟨rfl, rfl⟩, ⟨hm, rfl⟩,
      join_comm (join_emp pc), Obs.join_none_right _⟩, hp γ q _ (hf γ hq)⟩
  exact ⟨_, _, _, _, _, local_total hw (Model.mt_not_blocked h0) (Model.mt_equivariant he) T.sem_smul
    loc names (start_of_join st hj).cast (vc γ _ mem D hg names) (nd γ _ mem D hg names)⟩

/-- Move the fork past a local parent prefix at any partial post. Fork
validity supplies precision wherever the combined part has a start. -/
theorem forkPast (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    {d : CTm T Γ ξ (.arr U) .reg} {Ld : LTyR T.parts Γ (.arr U)}
    (r : CTm T (U :: .base T.tid :: Γ) ξ.c.c l .reg) (hd : d.Local)
    (vd : (scRuns T).ValidReg Ld d F) (nd : RegQuiet d F)
    (v : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (v' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolRelRuns.Reg L (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) := by
  intro γ q hq D hg hn
  have a := v γ q hq D hg hn
  have b := v' γ q hq D hg hn
  refine ⟨Pool.ValidRuns.names hw a, Pool.ValidRuns.names hw b, ?_⟩
  by_cases st : Pool.HasStart I.sig (I.lab l) T.sem D q.1
  swap
  · exact ⟨Pool.LeR.of_not_hasStart st a.sup b.sup, Pool.LeR.of_not_hasStart st b.sup a.sup⟩
  rw [den_forkPast] at a ⊢
  rw [den_pastFork] at b ⊢
  have loc := CTm.den_local_reg hl hw d hd γ
  have prec := V4b3f8f5b.Ref.precise_of_validRuns_fork hw st (SSA.Ref.validRuns_any a)
  refine V4b3f8f5b.SC.Pool.EquivR.fork_past_runs hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_persAct hl hw) T.sem_smul (Model.mt_not_blocked h0)
    loc ?_ (SSA.Ref.validRuns_any a) (SSA.Ref.validRuns_any b)
  intro pc pp hm hj
  obtain ⟨x, y, hx, hy, hxy⟩ := hq
  obtain rfl : pc = x.1 := prec _ _ _ hm hx.1 (Sub.of_join_left hj) (Sub.of_join_left hxy.1)
  obtain rfl : pp = y.1 := join_cancel (join_comm hj) (join_comm hxy.1)
  rw [part_W1 hw x.1 y.1 q.1 hxy.1] at hn
  have names := Finset.subset_union_right.trans hn
  exact ⟨_, _, _, _, _, local_total hw (Model.mt_not_blocked h0) (Model.mt_equivariant he) T.sem_smul
    loc names (start_of_join st (join_comm hxy.1)).cast (vd γ y hy D hg names) (nd γ y hy D hg names)⟩

end SSA.TotalRunRules.Proofs
