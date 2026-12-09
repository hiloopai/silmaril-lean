module

public import Silmaril.X86.MemoryModel.SparcTsoSC.ExecPar.Defs
public import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Exec
public import Silmaril.Semantics.SparcTso.Execution.Thms

/-!
# Two-thread SC runs as footprint executions: proofs

An SC run of `c₁ ∥ c₂` (both in the sequential chain fragment) is fed, with each store
flushed immediately, to `SparcTsoFifo.mem_exec_par_of_run`, which is used unchanged.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC.Proofs

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoSC
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.Memory (shuffles)

universe u

/-! ## Shuffles: permutation and order -/

section Lists

variable {α : Type*}

theorem perm_of_mem_shuffles {t : List α} :
    ∀ {xs ys : List α}, t ∈ shuffles xs ys → t.Perm (xs ++ ys) := by
  induction t with
  | nil =>
    intro xs ys h
    rcases mem_shuffles_cases h with ⟨-, rfl, rfl⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩
    · exact .nil
    · cases h
    · cases h
  | cons a t ih =>
    intro xs ys h
    rcases mem_shuffles_cases h with ⟨h, -⟩ | ⟨x, xs, t', rfl, h, ht⟩ | ⟨y, ys, t', rfl, h, ht⟩
    · cases h
    · cases h; exact (ih ht).cons a
    · cases h; exact ((ih ht).cons a).trans List.perm_middle.symm

theorem pairwise_of_mem_shuffles (R : α → α → Prop) {t : List α} :
    ∀ {xs ys : List α}, xs.Pairwise R → ys.Pairwise R → (∀ a ∈ xs, ∀ b ∈ ys, R a b ∧ R b a) →
      t ∈ shuffles xs ys → t.Pairwise R := by
  induction t with
  | nil => intros; exact .nil
  | cons a t ih =>
    intro xs ys hx hy hc h
    rcases mem_shuffles_cases h with ⟨h, -⟩ | ⟨x, xs, t', rfl, h, ht⟩ | ⟨y, ys, t', rfl, h, ht⟩
    · cases h
    · cases h
      obtain ⟨hx₀, hx⟩ := List.pairwise_cons.mp hx
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_,
        ih hx hy (fun a ha b hb => hc a (.tail _ ha) b hb) ht⟩
      rcases List.mem_append.mp ((perm_of_mem_shuffles ht).mem_iff.mp hb) with hb | hb
      · exact hx₀ b hb
      · exact (hc _ (.head _) b hb).1
    · cases h
      obtain ⟨hy₀, hy⟩ := List.pairwise_cons.mp hy
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_,
        ih hx hy (fun a ha b hb => hc a ha b (.tail _ hb)) ht⟩
      rcases List.mem_append.mp ((perm_of_mem_shuffles ht).mem_iff.mp hb) with hb | hb
      · exact (hc b hb _ (.head _)).2
      · exact hy₀ b hb

end Lists

variable {Tid Addr Val : Type u}

local notation "Ev" => Silmaril.Memory.Event Tid Addr Val

/-! ## Same final heap under thread reassignment -/

theorem eventAct_setTid {T : Type u} (t : T) (e : Ev) : eventAct (setTid t e) = eventAct e := by
  cases e <;> rfl

theorem flushImm_setTid {T : Type u} (t : T) (e : Ev) :
    flushImm (setTid t e) = ((flushImm e).map Prod.snd).map (t, ·) := by
  cases e <;> rfl

theorem immActs_cons (e : Ev) (es : List Ev) :
    immActs (e :: es) = (flushImm e).map Prod.snd ++ immActs es := by
  simp [immActs]

variable [DecidableEq Addr]

theorem execution_congr_eq {T : Type u} {h h' : Addr → Val} {es : List Ev}
    (hx : Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') :
    ∀ {es' : List (Silmaril.Memory.Event T Addr Val)}, es.map eventAct = es'.map eventAct →
      Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es' h' := by
  induction hx with
  | nil => intro es' hm; cases es' with
    | nil => exact .nil _
    | cons => simp at hm
  | cons s _ ih =>
    intro es' hm
    cases es' with
    | nil => simp at hm
    | cons e' es' =>
      simp only [List.map_cons, List.cons.injEq] at hm
      exact .cons (step_congr hm.1 s) (ih hm.2)

/-! ## The event order of the two components -/

omit [DecidableEq Addr] in
/-- From an SC shuffle, an event order `τ` of the two component pomsets and the two-thread
SC trace whose immediately flushed actions are `τ`'s tagged labels. -/
theorem exists_order {T : Type u} {E₁ E₂ : Type*} (lab₁ : E₁ → Act Addr Val) (lab₂ : E₂ → Act Addr Val)
    (t₁ t₂ : T) {es : List Ev} :
    ∀ {l r : List Ev} {u : List E₁} {v : List E₂}, es ∈ shuffles l r →
      u.map lab₁ = immActs l → v.map lab₂ = immActs r →
      ∃ τ ∈ shuffles (u.map Sum.inl) (v.map Sum.inr),
        ∃ es' : List (Silmaril.Memory.Event T Addr Val), es'.map eventAct = es.map eventAct ∧
          es'.flatMap flushImm = τ.map (Sum.elim (fun a => (t₁, lab₁ a)) fun b => (t₂, lab₂ b)) := by
  induction es with
  | nil =>
    intro l r u v h hu hv
    rcases mem_shuffles_cases h with ⟨-, rfl, rfl⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩
    · have hu' : u = [] := List.map_eq_nil_iff.mp hu
      have hv' : v = [] := List.map_eq_nil_iff.mp hv
      subst hu' hv'
      exact ⟨[], by simp [shuffles], [], rfl, rfl⟩
    · cases h
    · cases h
  | cons a es ih =>
    intro l r u v h hu hv
    rcases mem_shuffles_cases h with ⟨h, -⟩ | ⟨x, xs, t', rfl, h, ht⟩ | ⟨y, ys, t', rfl, h, ht⟩
    · cases h
    · cases h
      rw [immActs_cons] at hu
      obtain ⟨u₀, u₁, rfl, hu₀, hu₁⟩ := List.map_eq_append_iff.mp hu
      obtain ⟨τ, hτ, es', he, hf⟩ := ih ht hu₁ hv
      refine ⟨u₀.map Sum.inl ++ τ, by
          rw [List.map_append]; exact append_mem_shuffles_left hτ,
        setTid t₁ a :: es', by simp [eventAct_setTid, he], ?_⟩
      rw [List.flatMap_cons, hf, flushImm_setTid, ← hu₀, List.map_append]
      simp
    · cases h
      rw [immActs_cons] at hv
      obtain ⟨v₀, v₁, rfl, hv₀, hv₁⟩ := List.map_eq_append_iff.mp hv
      obtain ⟨τ, hτ, es', he, hf⟩ := ih ht hu hv₁
      refine ⟨v₀.map Sum.inr ++ τ, by
          rw [List.map_append]; exact append_mem_shuffles_right hτ,
        setTid t₂ a :: es', by simp [eventAct_setTid, he], ?_⟩
      rw [List.flatMap_cons, hf, flushImm_setTid, ← hv₀, List.map_append]
      simp

/-! ## The bridge -/

/-- `seq [] X ≅ X`. -/
noncomputable def emptySeq (X : TPomset Addr Val) : Pomset.Iso (Pomset.seq (Buf.pomset []) X) X :=
  (Pomset.seqOfFinite _ X (Pomset.IsLinearization.finite
      (Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.lin_bufPomset_self []))).trans
    ((Pomset.concatCongr Buf.pomsetNil (Pomset.Iso.refl X)).trans (Pomset.emptyConcat X))

theorem ofFn_map_label {α : Type*} {P : Pomset.{0} α} {Λ : List α}
    (f : Fin Λ.length ≃ P.E) (hl : ∀ i, P.label (f i) = Λ.get i) :
    (List.ofFn f).map P.label = Λ := by
  apply List.ext_get (by simp)
  intro n h₁ h₂
  simp [hl]

/-- **Two-thread SC runs are executions.** -/
theorem scRun_par_mem_exec {c₁ c₂ : Cmd Addr Val} (hc₁ : SeqChain c₁) (hc₂ : SeqChain c₂)
    {es : List Ev} (hes : es ∈ scTraces (Cmd.par c₁ c₂).ppo) {h h' : Addr → Val}
    (hx : Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') (D : Finset Addr)
    (hD : ∀ e ∈ es, ∀ x, eventLoc e = some x → x ∈ D) :
    (encodeOn D h [], encodeOn D h' []) ∈ (Cmd.par c₁ c₂).exec := by
  obtain ⟨l, hl, r, hr, hsh⟩ := mem_scTraces_parSet.mp hes
  have hl' := hl
  have hr' := hr
  obtain ⟨Q₁, hQ₁, ⟨L₁⟩⟩ := hl
  obtain ⟨Q₂, hQ₂, ⟨L₂⟩⟩ := hr
  obtain ⟨P₁, hP₁, hΛ₁⟩ := cmd_pt c₁ hQ₁ L₁
  obtain ⟨P₂, hP₂, hΛ₂⟩ := cmd_pt c₂ hQ₂ L₂
  have lin₁ := ptso_isLinear hc₁ hP₁
  have lin₂ := ptso_isLinear hc₂ hP₂
  obtain ⟨f₁, hl₁, ho₁⟩ := hΛ₁
  obtain ⟨f₂, hl₂, ho₂⟩ := hΛ₂
  have ne₁ : 0 < (immActs l).length :=
    List.length_pos_iff.mpr (immActs_ne_nil (ne_nil_of_mem_scTraces hc₁ hl'))
  have ne₂ : 0 < (immActs r).length :=
    List.length_pos_iff.mpr (immActs_ne_nil (ne_nil_of_mem_scTraces hc₂ hr'))
  have : Nonempty P₁.E := ⟨f₁ ⟨0, ne₁⟩⟩
  have : Nonempty P₂.E := ⟨f₂ ⟨0, ne₂⟩⟩
  -- The event order and the two-thread trace.
  obtain ⟨τ, hτ, es', he', hf⟩ := exists_order P₁.label P₂.label (ULift.up.{u} false)
    (ULift.up.{u} true) hsh (ofFn_map_label f₁ hl₁) (ofFn_map_label f₂ hl₂)
  have hx' := execution_congr_eq hx he'.symm
  have hm := (exec_flatMap_flushImm_iff (Tid := ULift.{u} Bool)).mpr ⟨h', hx', rfl⟩
  rw [hf] at hm
  have hperm := perm_of_mem_shuffles hτ
  have hnd : τ.Nodup := by
    refine hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨?_, ?_, ?_⟩)
    · exact (List.nodup_ofFn.mpr f₁.injective).map Sum.inl_injective
    · exact (List.nodup_ofFn.mpr f₂.injective).map Sum.inr_injective
    · intro a ha b hb
      simp only [List.mem_map] at ha hb
      obtain ⟨_, -, rfl⟩ := ha
      obtain ⟨_, -, rfl⟩ := hb
      exact Sum.inl_ne_inr
  have hall : ∀ e, e ∈ τ := by
    intro e
    refine hperm.mem_iff.mpr (List.mem_append.mpr ?_)
    rcases e with a | b
    · exact .inl (List.mem_map.mpr ⟨a, List.mem_ofFn.mpr ⟨f₁.symm a, by simp⟩, rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨b, List.mem_ofFn.mpr ⟨f₂.symm b, by simp⟩, rfl⟩)
  have hpw : τ.Pairwise fun a b => ¬ (Pomset.par P₁ P₂).lt b a := by
    refine pairwise_of_mem_shuffles _ ?_ ?_ ?_ hτ
    · refine List.pairwise_map.mpr (List.pairwise_ofFn.mpr fun i j hij hlt => ?_)
      exact absurd (ho₁ j i hlt) (not_lt.mpr hij.le)
    · refine List.pairwise_map.mpr (List.pairwise_ofFn.mpr fun i j hij hlt => ?_)
      exact absurd (ho₂ j i hlt) (not_lt.mpr hij.le)
    · intro a ha b hb
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
      exact ⟨id, id⟩
  have hDP : ∀ e x, ((Pomset.par P₁ P₂).label e).loc = some x → x ∈ D := by
    have hmem : ∀ ev, ev ∈ l ∨ ev ∈ r → ev ∈ es := fun ev hev =>
      (perm_of_mem_shuffles hsh).mem_iff.mpr (List.mem_append.mpr hev)
    rintro (a | b) x hx
    · have hla : P₁.label a = (immActs l).get (f₁.symm a) := by simpa using hl₁ (f₁.symm a)
      change (P₁.label a).loc = some x at hx
      rw [hla] at hx
      obtain ⟨ev, hev, hloc⟩ := loc_of_mem_immActs (List.get_mem _ _) hx
      exact hD ev (hmem ev (.inl hev)) x hloc
    · have hlb : P₂.label b = (immActs r).get (f₂.symm b) := by simpa using hl₂ (f₂.symm b)
      change (P₂.label b).loc = some x at hx
      rw [hlb] at hx
      obtain ⟨ev, hev, hloc⟩ := loc_of_mem_immActs (List.get_mem _ _) hx
      exact hD ev (hmem ev (.inr hev)) x hloc
  have hex := mem_exec_par_of_run lin₁ lin₂ τ hnd hall hpw (by decide : ULift.up.{u} false ≠ ULift.up true)
    (s := Silmaril.Memory.TSO.embed h) (s' := Silmaril.Memory.TSO.embed h') rfl rfl rfl rfl hm D hDP
  obtain ⟨S, hS, ⟨i⟩⟩ := exists_flushAroundCmd_of_pb (Cmd.par c₁ c₂).pb
    (show (Pomset.seq (Buf.pomset []) (Pomset.par P₁ P₂), ([] : Buf Addr Val)) ∈
      (Cmd.par c₁ c₂).pb [] from ⟨P₁, P₂, hP₁, hP₂, rfl⟩)
  refine ⟨S, hS, ?_⟩
  rw [Exec.iso (i.trans (emptySeq _))]
  exact hex

/-- Example: `(x := v) ∥ skip` executes from any heap to `h[x ↦ v]`. -/
theorem assign_par_skip_mem_exec (x : Addr) (v : Val) (h : Addr → Val) (D : Finset Addr)
    (hx : x ∈ D) :
    (encodeOn D h [], encodeOn D (Function.update h x v) []) ∈
      (Cmd.par (.assign x (.val v)) .skip : Cmd Addr Val).exec := by
  let t : PUnit.{u + 1} := PUnit.unit
  have hl : [.fence t, .store t x v] ∈
      scTraces (Tid := PUnit.{u + 1}) (Cmd.assign x (.val v) : Cmd Addr Val).ppo :=
    ((mem_scRuns_assign_val (Tid := PUnit.{u + 1}) (x := x) (v := v) (h := h)).mpr
      ⟨t, t, rfl⟩).1
  have hr : [.fence t] ∈ scTraces (Tid := PUnit.{u + 1}) (Cmd.skip : Cmd Addr Val).ppo :=
    mem_scTraces_skip.mpr ⟨t, rfl⟩
  have hsh : [.fence t, .store t x v, .fence t] ∈
      shuffles [Silmaril.Memory.Event.fence t, .store t x v] [.fence t] :=
    cons_mem_shuffles_left (cons_mem_shuffles_left (self_mem_shuffles_nil_left _))
  have hes := mem_scTraces_parSet.mpr ⟨_, hl, _, hr, hsh⟩
  refine scRun_par_mem_exec (c₁ := .assign x (.val v)) (c₂ := .skip) trivial trivial hes
    (.cons (.fence h t) (.cons (.store h t x v) (.cons (.fence _ t) (.nil _)))) D ?_
  intro e he z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [eventLoc] at hz
  subst hz; exact hx

end Silmaril.X86.MemoryModel.SparcTsoSC.Proofs
