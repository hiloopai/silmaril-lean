module

public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Descent
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms

/-! Initialize the open or still pool from the live trees.
For **Neel Krishnaswami**’s SC semantics, *ssa-v2*, concurrent total runs §10.4. -/

@[expose] public section
universe u
namespace SSA.TotalRuns.Hereditary.Proofs

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable {cl : Prop} {D U : Finset A} {σ τ : Cfg A S W F X} {i : A}
  {p g : Part A W F} {o : Option F} {c : Tree (thrSigF A F S).R X} {rk : A → Ordinal.{u}}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) f, ∀ p ∈ sem f, π • p ∈ sem (π • f))
variable {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q} {T : Tbl A W F}
  {Q : PostT A W F X} {Sp : PostP A W F} {m : WithTop ℕ} {O : Finset ℕ}

private theorem singleton (sub : D ⊆ U) (ct : Contract sem lvl cl o Q Sp m) (inv : cl → HeldInv lvl p O)
    {α : Ordinal.{u}} (h : TotClO M sem lvl α Q Sp D c p m O) :
    Ranked M sem lvl cl U (Cfg.one T i c p o) (fun _ => α) := by
  intro j d r ht
  obtain rfl : j = i := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some ht)
  change (FMap.single j (c, p)).val j = _ at ht
  rw [FMap.val_single_self] at ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
  rw [show (Cfg.one T j c p o).tok.val j = o from by cases o; rfl; exact FMap.val_single_self ..]
  exact ⟨Q, Sp, m, O, D, sub, ct, inv, h⟩

include hw hp he hi hs in
theorem pool_not_divAt (kn : Known E D σ q) (fit : Fits sem σ (E.part q)) (all : EachTotCl M sem lvl D σ)
    (q' : E.Q) : ¬ DivAt M sem E D σ q q' := by
  have each (i : A) : ∃ α, ∀ c p, σ.pool.val i = some (c, p) →
      At M sem lvl False D (σ.tok.val i) α c p := by
    cases ht : σ.pool.val i with
    | none => exact ⟨0, fun _ _ e => by cases e⟩
    | some entry =>
      obtain ⟨c, p⟩ := entry
      obtain ⟨V, Q, Sp, m, O, sub, ⟨α, layer⟩, stop⟩ := all i c p ht
      refine ⟨α, fun _ _ eq => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨Q, Sp, m, O, V, sub, ⟨stop, False.elim, False.elim, False.elim⟩, False.elim, layer⟩
  have cv : Covered M sem lvl False E (D, σ, q) (fun i => (each i).choose) :=
    ⟨kn, fit, fun i => (each i).choose_spec, False.elim⟩
  exact fun div => exclude hw hp he hi hs False.elim False.elim False.elim cv ⟨q', .inl div⟩

include hw hp he hi hs in
theorem not_divAt (h : TotCl M sem lvl Q Sp D c p m O) (sub : D ⊆ U)
    (st : Start E U T i p o q) (stop : StopOk sem (fun V => {r | ∃ O', r ∈ Sp O' V}) o)
    (fit : Fits sem (Cfg.one T i c p o) (E.part q)) (q' : E.Q) :
    ¬ DivAt M sem E U (Cfg.one T i c p o) q q' := by
  have kn := st.known (h.validRuns.mono sub).sup
  obtain ⟨α, layer⟩ := h
  have ct : Contract sem lvl False o Q Sp m := ⟨stop, False.elim, False.elim, False.elim⟩
  have cv : Covered M sem lvl False E (U, Cfg.one T i c p o, q) (fun _ => α) :=
    ⟨kn, fit, singleton sub ct False.elim layer, False.elim⟩
  intro div
  exact exclude hw hp he hi hs False.elim False.elim False.elim cv ⟨q', .inl div⟩

include hw hp he hi hs in
theorem not_le_bot (start : HasStart S X sem D p) (h : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) :
    ¬ LeRet M sem D c ⊥ p := by
  intro bot
  obtain ⟨E, _, V, q, t, T, o, sub, st, fit⟩ := start
  have stop : StopOk sem (fun _ => {r : Part A W F | ∃ _ : Finset ℕ, r ∈ (∅ : Set (Part A W F))}) o := by
    cases o with
    | none => exact fun _ => Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, e⟩ => e
    | some _ => exact fun _ _ ⟨_, e⟩ => e.elim
  have div := LeRet.div_of_le_bot bot sub st (fits_one_iff.mp fit)
  exact not_divAt hw hp he hi hs h sub st stop (fits_one_iff.mp fit) q ⟨V, _, .refl _, div⟩

include hw hp he hi hs in
theorem idle (nb : ∀ a w, M.step a w ≠ some ∅)
    (h : TotCl M sem lvl Q (fun _ _ => ∅) D c p ⊤ ∅) (sub : D ⊆ U)
    (endPost : ∀ O V y, y ∈ Q O V → O = ∅) (free : NoHeld p) (frame : NoHeld g)
    (st : Start (Pool.Env.still X g) U Tbl.nil i p none .unit)
    (fit : Fits sem (Cfg.one Tbl.nil i c p none) g) :
    ¬ Bad M sem (Pool.Env.still X g) True U (Cfg.one Tbl.nil i c p none) .unit := by
  have kn := st.known (h.validRuns.mono sub).sup
  obtain ⟨α, layer⟩ := h
  have ct : Contract sem lvl True none Q (fun _ _ => ∅) ⊤ := by
    refine ⟨?_, fun _ O V y hy => ⟨endPost O V y hy, rfl⟩, fun _ _ _ _ e => e.elim, fun _ _ e => by cases e⟩
    intro V
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, e⟩ => e
  have own : Owners (Cfg.one Tbl.nil i c p none) :=
    ⟨⟨fun _ _ e => (nomatch e), fun _ _ _ e => (nomatch e), fun _ _ _ e => by cases e⟩,
      fun _ _ _ e => (nomatch e), noHeld_emp⟩
  have cv : Covered M sem lvl True (Pool.Env.still X g) (U, Cfg.one Tbl.nil i c p none, .unit) (fun _ => α) :=
    ⟨kn, fit, singleton sub ct (fun _ => free.heldInv) layer, fun _ => own⟩
  apply exclude hw hp he hi hs (fun _ => nb) (fun _ _ => frame) _ cv
  intro _ _ _ _ mv
  cases mv with
  | mk _ edge _ _ _ => exact edge

end SSA.TotalRuns.Hereditary.Proofs
