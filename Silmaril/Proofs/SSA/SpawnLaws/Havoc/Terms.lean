module

public import Silmaril.SSA.SpawnLaws.Havoc.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Havoc.Proofs

open _root_.SSA Nom Ref Std Heap InhalePar SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {k l : 𝔸}

theorem family_eq (ne : k ≠ l) :
    ((alternatives 𝔸).wk (A := .unit)).fam (env 𝔸 k l) = havocFam k l := by
  have j : Join (single k (.num 1)) (single l (.num 0)) (hTwo k l) :=
    join_single (by rw [single_dom, Finset.mem_singleton]; exact ne.symm) _
  apply Fam.ext
  funext x
  ext h
  simp only [Assn.fam, Assn.wk, alternatives, first, Assn.or, Assn.star, pt, env, Model.val, Model.var]
  constructor
  · rintro (a | ⟨_, _, rfl, rfl, hj⟩)
    · exact Or.inl a
    · exact Or.inr (join_func hj j)
  · rintro (a | rfl)
    · exact Or.inl a
    · exact Or.inr ⟨_, _, rfl, rfl, j⟩

private theorem family_same (k : 𝔸) :
    ((alternatives 𝔸).wk (A := .unit)).fam (env 𝔸 k k) = ptFam k 0 := by
  apply Fam.ext
  funext x
  ext h
  simp only [Assn.fam, Assn.wk, alternatives, first, Assn.or, Assn.star, pt, env, Model.val, Model.var]
  constructor
  · rintro (a | ⟨_, _, rfl, rfl, hj⟩)
    · exact a
    · exact (Finset.disjoint_left.mp hj.1 (Finset.mem_singleton_self k) (Finset.mem_singleton_self k)).elim
  · exact Or.inl

theorem determinate (γ : (model 𝔸).env context) :
    (((alternatives 𝔸).wk (A := .unit)).fam γ).Determinate := by
  obtain ⟨⟨⟨⟩, k⟩, l⟩ := γ
  change (((alternatives 𝔸).wk (A := .unit)).fam (env 𝔸 k l)).Determinate
  by_cases e : k = l
  · subst l
    rw [family_same]
    exact GhostHeap.ptFam_determinate (𝔸 := 𝔸) k 0
  · rw [family_eq e]
    exact havocFam_determinate e

theorem start_mem (ne : k ≠ l) : hStart k l ∈ (pre 𝔸).sat (env 𝔸 k l) := by
  simp only [pre, first, Assn.star, ptAny, pt, env, Model.val, Model.var]
  exact ⟨_, _, rfl, ⟨_, rfl⟩, join_comm (join_start ne)⟩

theorem reset_thr : (reset 𝔸).Thr :=
  RTm.Wf.thr Std.localAct ⟨determinate, trivial⟩

theorem release_thr : (release 𝔸).Thr :=
  RTm.Wf.thr Std.localAct trivial

theorem reset_typed : ∃ ε, Der (specs 𝔸) (observationEffects (model 𝔸))
    (.reg .part (.arr .unit (alternatives 𝔸).wk Fx.one) (reset 𝔸) (first 𝔸) ε) := by
  let sg := specs 𝔸
  let E := observationEffects (model 𝔸)
  let L := LTyR.arr .unit (alternatives 𝔸).wk Fx.one
  let F := (Assn.emp : Assn (model 𝔸) context)
  have inhale : Der sg E (.reg .part L.wk (.inhale .unit (alternatives 𝔸).wk.wk (.exit .unit))
      (F.wk.and (Assn.eqTop (.unit : Tm sig .pure context .unit))) (E.wk (E.seq E.inhale E.one))) := by
    apply Der.inhale (ε := E.one)
    apply Der.conseq (Der.app (Der.stoup (L := L.wk.wk)) .unit (Fx.one_le _))
    rintro γ h ⟨p, _, hp, ⟨rfl, _⟩, hj⟩
    exact join_func (join_emp p) hj ▸ hp
  refine ⟨E.seq E.exhale (E.seq E.inhale E.one), ?_⟩
  apply Der.conseq (Der.exhale .unit determinate inhale)
  exact fun _ h hh => ⟨h, emp, Or.inl hh, rfl, join_emp h⟩

theorem release_typed : ∃ ε, Der (specs 𝔸) (observationEffects (model 𝔸))
    (.reg .part (.arr .unit .emp Fx.one) (release 𝔸) (ptAny (.var .z)) ε) := by
  let E := observationEffects (model 𝔸)
  let L : LTyR (model 𝔸) context (.arr .unit) := .arr .unit .emp Fx.one
  refine ⟨E.seq (E.act .free (.var .z)) E.one, ?_⟩
  apply Der.conseq (Der.op (Sg := specs 𝔸) (f := SEOp.free) (ε := E.one) (F := .emp) (.var .z) .unit ?_)
  · exact fun _ h hh => ⟨h, emp, hh, rfl, join_emp h⟩
  · apply Der.conseq (Der.app (Der.stoup (L := L.wk)) .unit (Fx.one_le _))
    rintro _ _ ⟨_, _, rfl, rfl, j⟩
    exact join_func j (join_emp _)

theorem typed : ∃ ε, Der (specs 𝔸) (observationEffects (model 𝔸))
    (.reg .part (.arr .unit (alternatives 𝔸).wk Fx.one) (program 𝔸) (pre 𝔸) ε) := by
  let E := observationEffects (model 𝔸)
  let L := LTyR.arr .unit (alternatives 𝔸).wk Fx.one
  obtain ⟨a, ha⟩ := reset_typed (𝔸 := 𝔸)
  obtain ⟨b, hb⟩ := release_typed (𝔸 := 𝔸)
  refine ⟨E.seq E.par (E.seq (E.seq a b) E.one), ?_⟩
  apply Der.conseq (Der.par (ε := E.one) (F := .emp) ha hb reset_thr release_thr ?_)
  · exact fun _ h hh => ⟨h, emp, hh, rfl, join_emp h⟩
  · apply Der.conseq (Der.app (Der.stoup (L := L.wk.wk)) .unit (Fx.one_le _))
    rintro γ h ⟨p, _, ⟨x, _, hx, rfl, jp⟩, rfl, jh⟩
    exact join_func (join_emp p) jh ▸ join_func (join_emp x) jp ▸ hx

end Silmaril.SSA.SpawnLaws.Havoc.Proofs
