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

variable {T : Specs (model N)} {i j : sig.LTy} {M : LTyR (model N) Γ k}
  {b : RTm (model N) Γ l (.lab k)}

private theorem invFree {x : Judg (model N) E} (h : On T E Regular x) : On T E NoInv x :=
  mono h (fun _ a => a.1)

private theorem compose (s : Structural E) {J : LTyR (model N) Γ j}
    {K : LTyR (model N) Γ i} {R : LTyR (model N) Γ k}
    {u : RTm (model N) Γ j (.lab i)} {t : RTm (model N) Γ (.prod i k) (.lab k)}
    (hu : On T E Regular (.lab m J u K)) (ht : On T E Regular (.lab m (.prod K R) t M)) :
    Der T E (.lab m (.prod J R) (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup))) M) := by
  have h := On.pair (rules := Regular) ok (project s R hu) (.snd ok (.stoup ok))
  exact BaseStructure.ssubst_lab s.values s.frame s.sequencing s.represents
    (regular_scoped ht) (Mode.Below.refl _) (regular_insert h trivial)

variable (x : RTm (model N) Γ l (.lab j)) (u : RTm (model N) Γ j (.lab i))
  (t : RTm (model N) Γ (.prod i k) (.lab k))

private theorem nat_step (s : Structural E) {c : Rule} (hc : c.isStr = false)
    (h : Step T E (On T E Regular) c (.lab m L (.fix (u.ssubst x) t) M)) :
    Der T E (.lab m L (.fix x (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) (M.seq .none)) := by
  rcases fix_inv hc h with ⟨rfl, K, ha, hb⟩ | ⟨rfl, O, K, R, ρ, hρ, hwf, rfl, ha, hb⟩
  · obtain ⟨J, hx, hu⟩ := BasePreservation.Expansion.factor_lab (invFree ha)
    rw [← seq_none] at hu
    exact .fix (toDer hx) (compose s hu (erase_lab (invFree hb)))
  · obtain ⟨J, hx, hu⟩ := BasePreservation.Expansion.factor_lab (invFree ha)
    rw [← seq_none] at hu
    have hv := regular_wk s hu trivial O
    have ht := erase_lab (invFree hb)
    simp only [LTyR.seq_prod, ← LTyR.seq_wk, LTyR.lower_seq] at ht
    rw [LTyR.ex_seq]
    refine .fixTotal ρ hρ hwf (toDer hx) ?_
    rw [ssubst_wk]
    change Der T E (.lab .tot _ (t.wk.ssubst (.pair (u.ssubst (.fst .stoup)).wk (.snd .stoup))) _)
    rw [ssubst_wk]
    exact compose s hv ht

private theorem nat_gen (s : Structural E) (h : GenLab T Regular (On T E Regular) m L b M)
    (hb : b = .fix (u.ssubst x) t) :
    Der T E (.lab m L (.fix x (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) (M.seq .none)) := by
  induction h with
  | rule _ _ hc hs hm hl hM =>
    subst_vars
    exact .subLab (.narrowLab (toMode_lab (nat_step x u t s hc hs) hm) hl) (hM.seq_mono .none)
  | meet _ _ hM ih ik =>
    have d := Der.meet (ih x u t hb) (ik x u t hb)
    rw [← LTyR.meet_seq] at d
    exact .subLab d (hM.seq_mono .none)
  | ex _ hM ih =>
    subst_vars
    have d := ih x.wk u.wk t.wk (congrArg (fun a => RTm.fix a t.wk) (ssubst_wk u x))
    have sub := hM.seq_mono .none
    rw [LTyR.ex_seq] at sub
    refine .subLab (.exLab ?_) sub
    change Der T E (.lab _ _ (.fix x.wk (t.ssubst _).wk) _)
    rw [ssubst_wk]
    change Der T E (.lab _ _ (.fix x.wk (t.wk.ssubst (.pair (u.ssubst _).wk (.snd .stoup)))) _)
    rw [ssubst_wk]
    exact d

theorem naturality (h : On T E NoInv (.lab m L (.fix (u.ssubst x) t) M)) :
    Der T E (.lab m L (.fix x (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) ∧
    Der T E (.eqLab L (.fix (u.ssubst x) t) (.fix x (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) := by
  obtain ⟨s⟩ := heap_structural N
  have a := On.narrowLab (rules := Regular) ok (erase_lab h) (SubD.seq L .none)
  have d := nat_gen x u t s (regular_gen s a) rfl
  have b := toMode_lab (toDer h) (Mode.Below.part _)
  have eq := Der.fixNat (.subLab (.subLab b (SubD.seq M .none)) (SubD.seq _ .none))
    (toMode_lab d (Mode.Below.part _))
  have hs : ((M.seq .none).seq .none).set .none = M.set .none := by simp only [seq_none, LTyR.set_set]
  have e := Der.effEqLab eq rfl hs
  exact ⟨.eqEffectLab d hs (.symmLab e) b, e⟩

end SSA.BaseS7.Proofs
