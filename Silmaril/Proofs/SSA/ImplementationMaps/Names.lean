module

public import Silmaril.SSA.ImplementationMaps.Names.Defs

/-! Name restrictions on outcomes and on the primitive steps composing a run. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] {M : Machine 𝔸 T W} {C : Code S T} {a : S.Act}

theorem unbound_iff : Unbound (pull M C) a ↔
    ∀ w, Accepts M (C a) w → ∀ B x v, M.Exits (C a) w B x v → Disjoint B (supp (x, v)) := by
  constructor
  · intro k w h B x v e
    obtain ⟨_, _, eq⟩ := k w _ (collapse_some.mpr ⟨h, rfl⟩) _ ⟨B, x, v, e, rfl⟩
    exact (Res.eq_of_mk_eq_mk_empty eq).2
  · intro k w O h o ho
    obtain ⟨accept, rfl⟩ := collapse_some.mp h
    obtain ⟨B, x, v, e, rfl⟩ := ho
    refine ⟨x, v, ?_⟩
    rw [← Res.mk_inter_supp, Finset.disjoint_iff_inter_eq_empty.mp (k w accept B x v e)]

private theorem unbound_run {c : Tree T.R X} {w B x v} (e : M.Exits c w B x v) :
    Acts (Unbound M) c → B = ∅ := by
  induction e with
  | ret => exact fun _ => rfl
  | @step c d w u v B A x st _ ih =>
    intro h
    obtain ⟨f, k, O, b, rfl, step, hb, sub, _, _, rfl⟩ := st
    obtain ⟨l, r⟩ := h.node
    obtain ⟨_, _, eq⟩ := l w O step _ hb
    have dis := (Res.eq_of_mk_eq_mk_empty eq).2
    have emp : B = ∅ := disjoint_self.mp (dis.mono_right sub)
    rw [emp, ih (r b), Finset.union_empty]

theorem unbound_of_acts (h : Acts (Unbound M) (C a)) : Unbound (pull M C) a := by
  refine unbound_iff.mpr fun _ _ _ _ _ e => ?_
  rw [unbound_run e h]
  exact Finset.disjoint_empty_left _

variable {Sg : Sig} {I : Model 𝔸 Sg W} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)

theorem retained_eq {a : (actSigOf Sg I.base).Act} (ha : F.body a.kind = none)
    (w : W) (h0 : I.mach.step a w ≠ some ∅) :
    (reduct F keep).mach.step a w = I.mach.step a w := by
  cases hs : I.mach.step a w with
  | some O => exact kept_step F ha hs (Set.nonempty_iff_ne_empty.mpr (fun e => h0 (e ▸ hs)))
  | none =>
    rcases a with ⟨f, x⟩
    change collapse I.M (F.code ⟨f, x⟩) w = none
    simp only [Syntax.code, ha]
    exact collapse_none.mpr (.inl (faults_op_iff.mpr hs))

theorem retained_some {a : (actSigOf Sg I.base).Act} (ha : F.body a.kind = none)
    {w O} : (reduct F keep).mach.step a w = some O ↔ I.mach.step a w = some O ∧ O.Nonempty := by
  constructor
  · intro h
    obtain ⟨⟨_, _, o, e⟩, _⟩ := collapse_some.mp h
    rcases a with ⟨f, x⟩
    simp only [Syntax.code, ha] at e
    obtain ⟨D, st, mem⟩ := exitsTo_op_iff.mp e
    change I.mach.step ⟨f, x⟩ w = some D at st
    have hs : (reduct F keep).mach.step ⟨f, x⟩ w = some D := kept_step F ha st ⟨o, mem⟩
    cases Option.some.inj (hs.symm.trans h)
    exact ⟨st, o, mem⟩
  · exact fun ⟨hs, ne⟩ => kept_step F ha hs ne

end SSA.Ref.ImplementationMaps.Proofs
