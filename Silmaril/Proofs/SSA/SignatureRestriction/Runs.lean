module

public import Silmaril.SSA.SignatureRestriction.Order.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/-! Local faults, joint deadlock and the order on runs. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {E : Pool.Env 𝔸 W F X} {D : Finset 𝔸} {σ δ : Cfg 𝔸 S W F X}
  {τ : Cfg 𝔸 U W F X} {q r : E.Q}
variable {c d : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F} {o : Option F}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {Sp : Finset 𝔸 → Set (Part 𝔸 W F)}

theorem thrFault_iff : ThrFault M sem D (Tree.relabel f hf c) p o ↔
    ThrFault (M.restrict f) sem D c p o := by
  constructor <;> intro h
  · cases h with
    | act he hj ha =>
      obtain ⟨l, a, η, rfl⟩ := base_back hf he
      rw [Tree.relabel_act] at he
      obtain rfl := Sum.inl.inj (congrArg ActSig.Act.kind (Tree.node_act_inj he))
      obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj he)).2
      exact .act rfl hj ((M.restrict_step_eq_none f _ _).mpr ha)
    | frame he hj ha hd hn =>
      obtain ⟨l, a, η, rfl⟩ := base_back hf he
      rw [Tree.relabel_act] at he
      obtain rfl := Sum.inl.inj (congrArg ActSig.Act.kind (Tree.node_act_inj he))
      obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj he)).2
      exact .frame rfl hj ((Machine.restrict_actStep hf).mpr ha) hd hn
    | fork he ha | stop he ha | join he ha | detach he ha | newlock he ha
    | acquire he ha | release he ha | destroy he ha =>
      obtain ⟨κ, hh, _⟩ := Tree.relabel_eq_thr he
      first
      | exact .fork hh ha | exact .stop hh ha | exact .join hh ha | exact .detach hh ha
      | exact .newlock hh ha | exact .acquire hh ha | exact .release hh ha | exact .destroy hh ha
  · cases h with
    | act he hj ha =>
      erw [he, Tree.relabel_act f hf]
      exact .act rfl hj ((M.restrict_step_eq_none f _ _).mp ha)
    | @frame k v κ g w B b w' he hj ha hd hn =>
      obtain ⟨r, rfl⟩ := (hf k).2 b
      erw [he, Tree.relabel_act f hf]
      exact .frame rfl hj ((Machine.restrict_actStep hf).mp ha) hd hn
    | fork he ha | stop he ha | join he ha | detach he ha | newlock he ha
    | acquire he ha | release he ha | destroy he ha =>
      erw [he, Tree.relabel_thr f hf]
      first
      | exact .fork rfl ha | exact .stop rfl ha | exact .join rfl ha | exact .detach rfl ha
      | exact .newlock rfl ha | exact .acquire rfl ha | exact .release rfl ha | exact .destroy rfl ha

theorem localFault_iff : LFault M sem D (pool hf σ) ↔ LFault (M.restrict f) sem D σ := by
  constructor
  · rintro ⟨t, d, p, he, h⟩
    obtain ⟨c, hc, rfl⟩ := lookup_back hf he
    exact ⟨t, c, p, hc, (thrFault_iff hf).mp h⟩
  · rintro ⟨t, c, p, he, h⟩
    exact ⟨t, _, p, lookup hf he, (thrFault_iff hf).mpr h⟩

theorem okAt_iff {t : 𝔸} :
    OkAt M sem Q Sp t D (pool hf σ) ↔ OkAt (M.restrict f) sem Q Sp t D σ := by
  constructor
  · rintro ⟨hn, ho, hs⟩
    refine ⟨mt (localFault_iff hf).mpr hn, ho, ?_⟩
    intro κ p hp
    have ht := lookup hf hp
    erw [Tree.relabel_thr f hf] at ht
    exact hs _ _ ht
  · rintro ⟨hn, ho, hs⟩
    refine ⟨mt (localFault_iff hf).mp hn, ho, ?_⟩
    intro κ p hp
    obtain ⟨c, hc, he⟩ := lookup_back hf hp
    obtain ⟨η, rfl, _⟩ := Tree.relabel_eq_thr he
    exact hs _ _ hc

/-- Deadlock of the entire system, including possible observer moves. -/
theorem stuckAt_iff : StuckAt M sem E D (pool hf σ) q r ↔ StuckAt (M.restrict f) sem E D σ q r := by
  constructor
  · rintro ⟨A, τ, h, hn, hd⟩
    obtain ⟨δ, hr, rfl⟩ := (reach_iff hf).mp h
    exact ⟨A, δ, hr, hn, (sim hf).dead rfl hd⟩
  · rintro ⟨A, δ, h, hn, hd⟩
    exact ⟨A, pool hf δ, (reach_iff hf).mpr ⟨δ, h, rfl⟩, hn, (sim_back hf).dead rfl hd⟩

variable [Nominal 𝔸 X]

theorem showsStuck_iff :
    ShowsStuckS M sem Sp D (Tree.relabel f hf c) (Tree.relabel f hf d) p ↔
      ShowsStuckS (M.restrict f) sem Sp D c d p := by
  simp only [ShowsStuckS, ← pool_one hf, fits_iff, stuckAt_iff]

theorem validRuns_iff : ValidRuns (M.restrict f) sem Q Sp D c p ↔
    Supports (↑D : Set 𝔸) c ∧ ValidRuns M sem Q Sp D (Tree.relabel f hf c) p := by
  constructor
  · intro h
    refine ⟨h.sup, Tree.relabel_supports h.sup, ?_⟩
    intro E _ A q t T o hd ha ho hfit A' τ r hr
    rw [← pool_one hf, fits_iff] at hfit
    rw [← pool_one hf] at hr
    obtain ⟨δ, hr', rfl⟩ := (reach_iff hf).mp hr
    exact (okAt_iff hf).mpr (h.runs E A q t T o hd ha ho hfit A' δ r hr')
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    intro E _ A q t T o hd ha ho hfit A' δ r hr
    have hh := h.runs E A q t T o hd ha ho
    rw [← pool_one hf, fits_iff] at hh
    exact (okAt_iff hf).mp (hh hfit A' _ r ((reach_iff hf).mpr ⟨δ, hr, rfl⟩))

/-- The run order includes joint deadlock and does not assume coinductive safety. -/
theorem leR_iff : LeR (M.restrict f) sem Sp D c d p ↔
    Supports (↑D : Set 𝔸) c ∧ Supports (↑D : Set 𝔸) d ∧
    LeR M sem Sp D (Tree.relabel f hf c) (Tree.relabel f hf d) p := by
  constructor
  · rintro ⟨v, w, h, b⟩
    exact ⟨v.sup, w.sup, ((validRuns_iff hf).mp v).2, ((validRuns_iff hf).mp w).2,
      (showsLe_iff hf).mpr h, (showsStuck_iff hf).mpr b⟩
  · rintro ⟨hc, hd, v, w, h, b⟩
    exact ⟨(validRuns_iff hf).mpr ⟨hc, v⟩, (validRuns_iff hf).mpr ⟨hd, w⟩,
      (showsLe_iff hf).mp h, (showsStuck_iff hf).mp b⟩

end SSA.SignatureRestriction.Proofs
