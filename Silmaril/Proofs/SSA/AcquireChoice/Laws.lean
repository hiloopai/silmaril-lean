module

public import Silmaril.Proofs.SSA.AcquireChoice.Worlds
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Fml.Thms

/-!
# Failure of the pointwise acquire and sequencing laws on holdings

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

@[expose] public section

namespace SSA.Pool.AcquireChoice.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

local instance : SepAlg (Part ℕ World threads.Fml) := NomSepAlg.toSepAlg ℕ
open Designated.Ref Designated.SC

variable {D : Finset ℕ} {k i : ℕ} {p : Resource} {c : Code} {O : Finset ℕ}

theorem post_eq (O : Finset ℕ) : (fun L (_ : Finset ℕ) => postPT (returns k i) (.obs 2 O) O L)
    = post k i := by
  funext L U; ext y
  change ((y.2, Obs.obs 2 L) = (start k i, Obs.obs 2 ∅) ∧ (Obs.obs 2 O = Obs.none → L = O)) ↔
    L = ∅ ∧ y.2 = start k i
  constructor
  · rintro ⟨he, _⟩
    obtain ⟨hp, hl⟩ := Prod.mk.inj he
    exact ⟨(Obs.obs.inj hl).2, hp⟩
  · rintro ⟨rfl, hp⟩
    exact ⟨Prod.ext hp rfl, fun he => nomatch he⟩

theorem valid_of {tot : Prop} (h : safe tot k i D c p 2 O) :
    ValidP (returns k i) D c (p, .obs 2 O) := by
  have v := h.validRuns (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl)
  refine v.conseq ?_ (fun _ _ h => h.choose_spec)
  rintro U y ⟨L, he, hp⟩
  exact ⟨∅, Prod.ext hp rfl⟩

theorem lift_below (h : below k i D c p 2 O) (v : ValidP (returns k i) D c (p, .obs 2 O)) :
    pointwise.safe (returns k i) D c (p, .obs 2 O) := by
  obtain ⟨U, w, sub, le, hs⟩ := h
  refine ⟨v, U, w, sub, le, fun m J allow => ?_⟩
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp allow
  unfold SafePT
  rw [post_eq]
  exact hs

theorem rest_lifted (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) (b : Bool) :
    pointwise.safe (returns k i) D (rest k i) (middle k i b) :=
  lift_below (rest_below ne hk hi' b) (valid_of (rest_safe (tot := False) ne hk hi' b False.elim))

theorem subject_excluded (ne : k ≠ i) (D : Finset ℕ) :
    ¬ pointwise.safe (returns k i) D (subject k i) (initial k i) := by
  intro hs
  have h := Ref.scTotBelow_safe_totBelow hs (Obs.allows_self 2 ∅)
  rw [post_eq] at h
  exact not_below ne D 2 h

theorem first_total (ne : k ≠ i) (hk : k ∈ D) :
    SafePT (mid k i) D (first k) (initial k i) 2 ∅ := by
  refine Machine.safeDTot_acquireRev (supports_acquireN hk supports_ret)
    (cl := outer i false) rfl (join_comm (join_emp _))
    (fun _ => by change Below 1 2 ∅; simp [Below]) ?_
  rintro r ⟨b, rfl⟩ a u ja ju
  obtain rfl := join_func ja (join_comm (join_emp _))
  obtain rfl := join_func ju (join_comm (join_cell_cell2 ne _ _))
  exact Machine.safeDTot_retRev supports_ret ⟨⟨b, rfl⟩, fun h => nomatch h⟩

theorem first_lifted (ne : k ≠ i) (hk : k ∈ D) (kn : supp (𝔸 := ℕ) (start k i) ⊆ D) :
    pointwise.safe (mid k i) D (first k) (initial k i) := by
  have h : (Designated.Ref.scTot threads).ValidAt (mid k i) D (first k) {initial k i} := by
    rintro q hq U hU _ m O ha
    obtain rfl : q = initial k i := hq
    obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp ha
    exact first_total ne (hU hk)
  exact Ref.scTot_validAt_below h (initial k i) rfl D subset_rfl kn

theorem bind_subject (k i : ℕ) : (first k).bind (fun _ => rest k i) = subject k i := by
  unfold first subject acquireN
  rw [Tree.bind_node]
  simp only [Tree.ret_bind]

theorem supp_start (k i : ℕ) : supp (𝔸 := ℕ) (start k i) = {k, i} := by
  rw [start, supp_cell]
  change insert k (supp (𝔸 := ℕ) (some (some i))) = _
  rw [supp_some, supp_some, supp_name]

theorem mid_supported (hk : k ∈ D) (hi' : i ∈ D) : PostSupp D (mid k i) := by
  rintro π hf _ _ ⟨b, rfl⟩
  have hg : supp (𝔸 := ℕ) (outer i true).fml ⊆ D := by
    change supp (𝔸 := ℕ) (some (some i)) ⊆ D
    rw [supp_some, supp_some, supp_name]; exact Finset.singleton_subset_iff.mpr hi'
  have hu : supp (𝔸 := ℕ) (inner b).fml ⊆ D := by
    have h := supp_parcel i b
    rw [parcel, supp_cell] at h
    exact (Finset.subset_insert ..).trans (h.subset.trans (Finset.singleton_subset_iff.mpr hi'))
  have he : Supports (↑D : Set ℕ) (held k i b) := supports_cell2 hk hi' hg hu
  exact ⟨b, Prod.ext (he π hf) rfl⟩

theorem not_seq : ¬ pointwise.Seq := by
  intro law
  let D : Finset ℕ := {1, 0}
  have ne : 1 ≠ 0 := by decide
  have hk : 1 ∈ D := by simp [D]
  have hi' : 0 ∈ D := by simp [D]
  have kn : supp (𝔸 := ℕ) (start 1 0) ⊆ D := (supp_start 1 0).subset
  have hs : FunSupports (↑D : Set ℕ) (fun _ : Unit => rest 1 0) :=
    fun π hf _ => supports_rest hk hi' π hf
  have h : pointwise.safe (returns 1 0) D ((first 1).bind (fun _ => rest 1 0)) (initial 1 0) := by
    refine law (k := replyTy) (l := replyTy) hs (mid_supported hk hi') subset_rfl kn (first_lifted ne hk kn) ?_
    rintro _ _ V sub _ _ ⟨b, rfl⟩
    exact rest_lifted ne (sub hk) (sub hi') b
  rw [bind_subject] at h
  exact subject_excluded ne D h

section GateLaw

open Designated.Ref Designated.SC
open Designated.SC.Std (model)
local instance : SepAlg (LPart ℕ World threads.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg Holding := NomSepAlg.toSepAlg ℕ

variable {k i : ℕ}

theorem var_eq (k i : ℕ) : threads.lckN.nm ((model ℕ).val outerVar (env k i)) = k := by
  rw [outerVar, Designated.SC.Std.val_var_z]
  rfl

theorem env_supp (k i : ℕ) : supp (𝔸 := ℕ) (env k i) = {k, i} := by
  change supp (𝔸 := ℕ) (((), i), k) = {k, i}
  simp [supp_prod, supp_name, SSA.supp_unit, Finset.pair_comm]

theorem cell_eq (b : Bool) (k i : ℕ) :
    cellAt _ half_pos half_le b outerVar formula (env k i) = cell World k (outer i b) := by
  unfold cellAt
  rw [var_eq]
  rfl

theorem initial_mem (k i : ℕ) : initial k i ∈ pre.sat (env k i) := by
  refine ⟨initial k i, emp, ?_, rfl, join_emp _⟩
  exact ⟨(emp, .obs 2 ∅), (start k i, .none), ⟨rfl, rfl⟩, ⟨(cell_eq false k i).symm, rfl, precise _⟩,
    join_comm (join_emp _), Obs.join_none_right _⟩

theorem pre_iff (k i : ℕ) (q : Holding) : q ∈ pre.sat (env k i) ↔ q = initial k i := by
  refine ⟨?_, fun e => e.symm ▸ initial_mem k i⟩
  rintro ⟨v, f, ⟨o, r, ⟨oe, oo⟩, ⟨hr, ro, _⟩, j₁⟩, he, j₂⟩
  obtain rfl : f = emp := he
  refine (join_func j₂ (join_emp _)).trans (Prod.ext ?_ ?_)
  · have h := j₁.1
    rw [oe, hr, cell_eq] at h
    exact join_func h (join_comm (join_emp _))
  · have h := j₁.2
    rw [oo, ro] at h
    exact join_func h (Obs.join_none_right _)

theorem after_mem (ne : k ≠ i) {q : Holding} (h : q ∈ after.sat (env k i)) :
    ∃ b, q = middle k i b := by
  obtain ⟨v, f, ⟨a, l, ⟨o, r, ⟨oe, oo⟩, ⟨hr, ro⟩, j₁⟩, ⟨hl, lo', _⟩, j₂⟩, he, j₃⟩ := h
  obtain rfl : f = emp := he
  have eq := join_func j₃ (join_emp _)
  obtain ⟨b, hb⟩ := hr
  refine ⟨b, eq.trans (Prod.ext ?_ ?_)⟩
  · have ha := j₁.1
    rw [oe, hb] at ha
    have h₁ := join_func ha (join_comm (join_emp _))
    have hv := j₂.1
    rw [h₁, hl, cell_eq] at hv
    exact join_func hv (join_cell_cell2 ne _ _)
  · have ha := j₁.2
    rw [oo, ro] at ha
    have h₁ := join_func ha (Obs.join_none_right _)
    have hv := j₂.2
    rw [h₁, lo'] at hv
    exact join_func hv (Obs.join_none_right _)

theorem not_acquire : ¬ pointwise.Acquire True := by
  intro law
  let D : Finset ℕ := {1, 0}
  have ne : 1 ≠ 0 := by decide
  have hk : 1 ∈ D := by simp [D]
  have hi' : 0 ∈ D := by simp [D]
  have hv : pointwise.ValidAt (returns 1 0) (supp (env 1 0)) (rest 1 0) (after.sat (env 1 0)) := by
    intro q hq V sub _
    obtain ⟨b, rfl⟩ := after_mem ne hq
    rw [env_supp] at sub
    exact rest_lifted ne (sub hk) (sub hi') b
  have h := law (l := replyTy) (F := .emp) (Rf := formula) (v := outerVar) (m := 2)
    (O := ∅) (hx := half_pos) (hx' := half_le) (γ := env 1 0) (Post := returns 1 0)
    (c := rest 1 0) (fun _ => by change Below 1 2 ∅; simp [Below]) hv
  rw [var_eq] at h
  exact subject_excluded ne D (h (initial 1 0) (initial_mem 1 0) D (env_supp 1 0).subset
    (supports_acquireN hk (supports_rest hk hi')) (supp_start 1 0).subset)

theorem middle_mem (ne : k ≠ i) (b : Bool) : middle k i b ∈ after.sat (env k i) := by
  refine ⟨middle k i b, emp, ?_, rfl, join_emp _⟩
  refine ⟨(parcel i b, .obs 2 {1}), (cell World k (outer i true), .none), ?_,
    ⟨(cell_eq true k i).symm, rfl, precise _⟩, join_cell_cell2 ne _ _, Obs.join_none_right _⟩
  exact ⟨(emp, .obs 2 {1}), (parcel i b, .none), ⟨rfl, rfl⟩, ⟨⟨b, rfl⟩, rfl⟩,
    join_comm (join_emp _), Obs.join_none_right _⟩

theorem den_program (k i : ℕ) : program.den (env k i) = subject k i := by
  unfold program
  rw [CTm.den_acquire, CTm.den_acquire, CTm.den_release, CTm.den_release]
  rw [Interpretation.val_lg, Interpretation.val_lg, Designated.SC.Std.val_var_s,
    Designated.SC.Std.val_var_z, Designated.SC.Std.val_var_z]
  rfl

theorem subject_hereditary (ne : k ≠ i) {D : Finset ℕ} (hk : k ∈ D) (hi' : i ∈ D) :
    SSA.SC.Pool.TotCl machine sem lvl (post k i) (fun _ _ => ∅)
      D (subject k i) (start k i) 2 ∅ := by
  have valid := (subject_partial ne hk hi').validRuns (fun _ _ _ _ => subset_rfl)
    (fun _ _ _ _ => subset_rfl)
  refine SSA.SC.Pool.TotCl.step valid ?_
  refine Machine.safeDTF_acquireRev (supports_acquireN hk (supports_rest hk hi'))
    (cl := outer i false) rfl (join_comm (join_emp _))
    (fun _ => by change Below 1 2 ∅; simp [Below]) ?_
  rintro r ⟨b, rfl⟩ a u ja ju
  obtain rfl := join_func ja (join_comm (join_emp _))
  obtain rfl := join_func ju (join_comm (join_cell_cell2 ne _ _))
  have k' := Finset.mem_union_left (supp (𝔸 := ℕ) (parcel i b)) hk
  have i' := Finset.mem_union_left (supp (𝔸 := ℕ) (parcel i b)) hi'
  have hv := (rest_safe (tot := False) ne k' i' b False.elim).validRuns
    (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl)
  exact SSA.SC.Pool.TotBelow.totCl (fun _ _ _ _ => subset_rfl)
    (hv.conseq (fun _ => subset_rfl) (fun _ _ h => h.choose_spec)) (rest_below ne k' i' b)

theorem separation (ne : k ≠ i) {D : Finset ℕ} (hk : k ∈ D) (hi' : i ∈ D) :
    (Ref.scTotCl threads).safe (returns k i) D (program.den (env k i)) (initial k i) ∧
    ¬ (Ref.scTotBelow threads).safe (returns k i) D (program.den (env k i)) (initial k i) := by
  rw [den_program]
  refine ⟨?_, subject_excluded ne D⟩
  intro m O allow
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp allow
  rw [post_eq]
  exact subject_hereditary ne hk hi'

end GateLaw

end
end SSA.Pool.AcquireChoice.Proofs
