module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Exec.Defs
public import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Ptso
public import Silmaril.X86.MemoryModel.SparcTsoFifoFootprint.Thms
public import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint.Exec

/-!
# SC runs as footprint executions `Exec(c)`: proofs
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC.Proofs

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoSC
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint (isLinear_seq isLinear_single)

universe u

variable {Tid Addr Val : Type u}

local notation "Ev" => Silmaril.Memory.Event Tid Addr Val

/-! ## Every `P_T` pomset of the fragment is linear -/

theorem isLinear_bufPomset (L : Buf Addr Val) : (Buf.pomset L).IsLinear := by
  unfold Buf.pomset; exact Pomset.isLinear_ofList _

theorem isLinear_flushAround {A : Type*}
    {pb : Buf Addr Val → Set (TPomset Addr Val × A × Buf Addr Val)}
    (h : ∀ L P a L', (P, a, L') ∈ pb L → P.IsLinear) {L : Buf Addr Val} {P : TPomset Addr Val}
    {a : A} {L' : Buf Addr Val} (hm : (P, a, L') ∈ flushAround pb L) : P.IsLinear := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, -, hQ, -, rfl⟩ := mem_flushAround.mp hm
  exact isLinear_seq (isLinear_seq (isLinear_bufPomset _) (h _ _ _ _ hQ)) (isLinear_bufPomset _)

theorem isLinear_flushAroundCmd {pb : Buf Addr Val → Set (TPomset Addr Val × Buf Addr Val)}
    (h : ∀ L P L', (P, L') ∈ pb L → P.IsLinear) {L : Buf Addr Val} {P : TPomset Addr Val}
    {L' : Buf Addr Val} (hm : (P, L') ∈ flushAroundCmd pb L) : P.IsLinear := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, -, hQ, -, rfl⟩ := mem_flushAroundCmd.mp hm
  exact isLinear_seq (isLinear_seq (isLinear_bufPomset _) (h _ _ _ hQ)) (isLinear_bufPomset _)

variable [DecidableEq Addr]

theorem vexp_pb_isLinear {e : VExp Addr Val} (he : VExp.Atomic e) :
    ∀ L P v L', (P, v, L') ∈ e.pb L → P.IsLinear := by
  cases e with
  | val u =>
    intro L P v L' h
    simp only [VExp.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact isLinear_single _
  | var x =>
    rintro L P v L' ⟨u, -, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact isLinear_single _
  | bin => exact he.elim

theorem bexp_pb_isLinear : ∀ {b : BExp Addr Val}, BExp.Atomic b →
    ∀ L P t L', (P, t, L') ∈ b.pb L → P.IsLinear
  | .lit u, _, L, P, t, L', h => by
    simp only [BExp.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact isLinear_single _
  | .not b, hb, L, P, t, L', ⟨P', t', L'', h, he⟩ => by
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact bexp_pb_isLinear (b := b) hb _ _ _ _ h
  | .rel _ _ _, hb, _, _, _, _, _ => hb.elim
  | .conn _ _ _, hb, _, _, _, _, _ => hb.elim

theorem cmd_pb_isLinear : ∀ {c : Cmd Addr Val}, SeqChain c →
    ∀ L P L', (P, L') ∈ c.pb L → P.IsLinear
  | .skip, _, L, P, L', h => by
    simp only [Cmd.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact isLinear_single _
  | .assign x e, he, L, P, L', ⟨Pe, v, L'', hPe, hq⟩ => by
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, -⟩ := hq
    exact isLinear_seq (isLinear_flushAround (vexp_pb_isLinear he) hPe) (isLinear_single _)
  | .seq c₁ c₂, ⟨h₁, h₂⟩, L, P, L', ⟨P₁, a, P₂, b, hP₁, hP₂, hq⟩ => by
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, -⟩ := hq
    exact isLinear_seq (isLinear_flushAroundCmd (cmd_pb_isLinear h₁) hP₁)
      (isLinear_flushAroundCmd (cmd_pb_isLinear h₂) hP₂)
  | .ite b c₁ c₂, ⟨hb, h₁, h₂⟩, L, P, L', h => by
    rcases h with ⟨P₁, a, P₂, b', hP₁, hP₂, hq⟩ | ⟨P₁, a, P₂, b', hP₁, hP₂, hq⟩ <;>
      simp only [Prod.mk.injEq] at hq <;> obtain ⟨rfl, -⟩ := hq
    · exact isLinear_seq (isLinear_flushAround (bexp_pb_isLinear hb) hP₁)
        (isLinear_flushAroundCmd (cmd_pb_isLinear h₁) hP₂)
    · exact isLinear_seq (isLinear_flushAround (bexp_pb_isLinear hb) hP₁)
        (isLinear_flushAroundCmd (cmd_pb_isLinear h₂) hP₂)
  | .par _ _, h, _, _, _, _ => h.elim
  | .whileDo _ _, h, _, _, _, _ => h.elim

theorem ptso_isLinear {c : Cmd Addr Val} (hc : SeqChain c) {P : TPomset Addr Val}
    (hP : P ∈ c.ptso) : P.IsLinear :=
  isLinear_flushAroundCmd (cmd_pb_isLinear hc) hP

/-! ## Fragment facts -/

omit [DecidableEq Addr] in
theorem singleThread_of_seqChain : ∀ {c : Cmd Addr Val}, SeqChain c → SingleThread c
  | .skip, _ | .assign _ _, _ => trivial
  | .seq _ _, ⟨h₁, h₂⟩ => ⟨singleThread_of_seqChain h₁, singleThread_of_seqChain h₂⟩
  | .ite _ _ _, ⟨_, h₁, h₂⟩ => ⟨singleThread_of_seqChain h₁, singleThread_of_seqChain h₂⟩
  | .par _ _, h | .whileDo _ _, h => h.elim

omit [DecidableEq Addr] in
/-- SC traces of the fragment are nonempty. -/
theorem ne_nil_of_mem_scTraces : ∀ {c : Cmd Addr Val}, SeqChain c → ∀ {es : List Ev},
    es ∈ scTraces c.ppo → es ≠ []
  | .skip, _, es, h => by
    obtain ⟨t, rfl⟩ := mem_scTraces_skip.mp h; simp
  | .assign x e, _, es, h => by
    obtain ⟨_, _, _, l, _, t, rfl⟩ := mem_scTraces_assign.mp h; simp
  | .seq c₁ c₂, ⟨_, h₂⟩, es, h => by
    obtain ⟨l, -, r, hr, rfl⟩ := mem_scTraces_seqSet.mp h
    exact fun e => ne_nil_of_mem_scTraces h₂ hr (List.append_eq_nil_iff.mp e).2
  | .ite b c₁ c₂, ⟨_, h₁, h₂⟩, es, h => by
    have h' : es ∈ scTraces (seqSet (b.ppoAt true) c₁.ppo) ∪
        scTraces (seqSet (b.ppoAt false) c₂.ppo) := by
      rw [← scTraces_union]; exact h
    rcases h' with h' | h'
    · obtain ⟨l, -, r, hr, rfl⟩ := mem_scTraces_seqSet.mp h'
      exact fun e => ne_nil_of_mem_scTraces h₁ hr (List.append_eq_nil_iff.mp e).2
    · obtain ⟨l, -, r, hr, rfl⟩ := mem_scTraces_seqSet.mp h'
      exact fun e => ne_nil_of_mem_scTraces h₂ hr (List.append_eq_nil_iff.mp e).2
  | .par _ _, h, _, _ | .whileDo _ _, h, _, _ => h.elim

/-! ## Retagging to one thread -/

omit [DecidableEq Addr] in
theorem eventAct_retag (e : Ev) : eventAct (retag e) = eventAct e := by cases e <;> rfl

omit [DecidableEq Addr] in
theorem immActs_retag (es : List Ev) : immActs (es.map retag) = immActs es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, immActs, List.flatMap_cons] at ih ⊢
    rw [ih]; cases e <;> rfl

omit [DecidableEq Addr] in
theorem flatMap_flushImm_unit (es : List (Silmaril.Memory.Event PUnit.{u + 1} Addr Val)) :
    es.flatMap flushImm = tag ⟨⟩ (immActs es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, immActs, tag, List.map_append] at ih ⊢
    rw [ih]; cases e <;> rfl

omit [DecidableEq Addr] in
theorem loc_of_mem_immActs {es : List Ev} {a : Act Addr Val} (ha : a ∈ immActs es) {x : Addr}
    (hx : a.loc = some x) : ∃ e ∈ es, eventLoc e = some x := by
  simp only [immActs, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨e, he, p, hp, rfl⟩ := ha
  refine ⟨e, he, ?_⟩
  cases e <;> simp [flushImm] at hp <;> rcases hp with rfl | rfl <;> simp_all [Act.loc, eventLoc]

theorem exec_retag {h h' : Addr → Val} {es : List Ev}
    (hx : Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') :
    Silmaril.Memory.Execution Silmaril.Memory.SC.Step h (es.map retag) h' := by
  induction hx with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by cases hs <;> constructor) ih

omit [DecidableEq Addr] in
theorem immActs_ne_nil {es : List Ev} (h : es ≠ []) : immActs es ≠ [] := by
  cases es with
  | nil => exact absurd rfl h
  | cons e es => cases e <;> simp [immActs, flushImm]

/-! ## The bridge -/

/-- An SC run of the fragment is a footprint execution, on any finite set of locations
containing those of the run. -/
theorem scRun_mem_exec {c : Cmd Addr Val} (hc : SeqChain c) {h h' : Addr → Val} {es : List Ev}
    (hes : es ∈ scTraces c.ppo)
    (hx : Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') (D : Finset Addr)
    (hD : ∀ e ∈ es, ∀ x, eventLoc e = some x → x ∈ D) :
    (encodeOn D h [], encodeOn D h' []) ∈ c.exec := by
  have hne := ne_nil_of_mem_scTraces hc hes
  obtain ⟨Q, hQ, ⟨L⟩⟩ := hes
  obtain ⟨P, hP, hΛ⟩ := cmd_pt c hQ L
  have hm := (exec_flatMap_flushImm_iff (Tid := PUnit.{u + 1})).mpr ⟨h', exec_retag hx, rfl⟩
  rw [flatMap_flushImm_unit, immActs_retag] at hm
  obtain ⟨-, hr, hmem⟩ := exec_iff.mp hm
  have happly : h' = applyWrites h (immActs es) := by
    simpa [tag, Silmaril.Memory.TSO.embed] using hmem
  have hD' : ∀ e x, (P.label e).loc = some x → x ∈ D := by
    intro e x hx'
    obtain ⟨f, hl, -⟩ := hΛ
    have hle : P.label e = (immActs es).get (f.symm e) := by
      simpa using hl (f.symm e)
    rw [hle] at hx'
    obtain ⟨ev, hev, hloc⟩ := loc_of_mem_immActs (List.get_mem _ _) hx'
    exact hD ev hev x hloc
  have := mem_exec_of_ptso (singleThread_of_seqChain hc) hP (ptso_isLinear hc hP) hΛ
    (immActs_ne_nil hne) h hr D hD'
  rw [happly]
  exact ⟨P, hP, this⟩

theorem scRuns_mem_exec {c : Cmd Addr Val} (hc : SeqChain c) {h : Addr → Val} {es : List Ev}
    (hes : es ∈ scRuns c h) (D : Finset Addr)
    (hD : ∀ e ∈ es, ∀ x, eventLoc e = some x → x ∈ D) :
    ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h' ∧
      (encodeOn D h [], encodeOn D h' []) ∈ c.exec := by
  obtain ⟨hes, h', hx⟩ := hes
  exact ⟨h', hx, scRun_mem_exec hc hes hx D hD⟩

/-- Example: `x := v; y := x` executes, reading the flushed `v`. -/
theorem copy_mem_exec (x y : Addr) (v : Val) (h : Addr → Val) (D : Finset Addr) (hx : x ∈ D)
    (hy : y ∈ D) :
    (encodeOn D h [], encodeOn D (Function.update (Function.update h x v) y v) []) ∈
      (Cmd.seq (.assign x (.val v)) (.assign y (.var x))).exec := by
  let es : List (Silmaril.Memory.Event PUnit.{u + 1} Addr Val) :=
    [.fence PUnit.unit, .store PUnit.unit x v, .load PUnit.unit x v, .store PUnit.unit y v]
  have hl : [.fence PUnit.unit, .store PUnit.unit x v] ∈
      scTraces (Tid := PUnit.{u + 1}) (Cmd.assign x (.val v) : Cmd Addr Val).ppo :=
    ((mem_scRuns_assign_val (Tid := PUnit.{u + 1}) (x := x) (v := v) (h := h)).mpr
      ⟨PUnit.unit, PUnit.unit, rfl⟩).1
  have hr : [.load PUnit.unit x v, .store PUnit.unit y v] ∈
      scTraces (Tid := PUnit.{u + 1}) (Cmd.assign y (.var x) : Cmd Addr Val).ppo :=
    mem_scTraces_assign.mpr ⟨_, v, ⟨v, rfl⟩, [.load PUnit.unit x v],
      mem_scTraces_single.mpr ⟨.load PUnit.unit x v, rfl, rfl⟩, PUnit.unit, rfl⟩
  have hes : es ∈ scTraces (Cmd.seq (.assign x (.val v)) (.assign y (.var x)) : Cmd Addr Val).ppo :=
    mem_scTraces_seqSet.mpr ⟨_, hl, _, hr, rfl⟩
  have hrun : Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es
      (Function.update (Function.update h x v) y v) := by
    refine .cons (.fence h PUnit.unit) (.cons (.store h PUnit.unit x v) ?_)
    have := Silmaril.Memory.SC.Step.load (Function.update h x v) PUnit.unit.{u + 1} x
    simp only [Function.update_self] at this
    exact .cons this (.cons (.store _ PUnit.unit y v) (.nil _))
  refine scRun_mem_exec (c := Cmd.seq (.assign x (.val v)) (.assign y (.var x)))
    ⟨trivial, trivial⟩ hes hrun D ?_
  intro e he z hz
  simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [eventLoc] at hz <;> subst hz <;> assumption

end Silmaril.X86.MemoryModel.SparcTsoSC.Proofs
