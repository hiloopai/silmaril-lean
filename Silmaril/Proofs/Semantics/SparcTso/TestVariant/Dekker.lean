module

public import Silmaril.Semantics.SparcTso.TestVariant.Defs
public import Silmaril.Semantics.SparcTso.Buffered.Thms
public import Silmaril.Semantics.SparcTso.Litmus.Defs
public import Silmaril.Proofs.Semantics.SparcTso.TestVariant.Iso
public import Silmaril.Proofs.Semantics.SparcTso.Execution.Examples
public import Silmaril.Proofs.Semantics.SparcTso.Execution.Compose

/-!
# Proofs: the paper's Dekker witness under non-flushing tests

Under the variant `Cmd.ptsoNF`, each Dekker thread `a := 1; if b = 0 then c := 1`
has the TSO pomset `δ → ā:=1 → b=0 → δ → a:=1 → δ → c̄:=1 → c:=1`, which reads `b`
before flushing `a := 1`. This is the paper's second Dekker family, padded with `δ`.
The parallel composition executes from the all-zero state to the state with every
location `1`, so `z = w = 1`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.TestVariant

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Execution Silmaril.Proofs.Semantics.SparcTso.Footprint
open Silmaril.Proofs.Semantics.SparcTso.Execution.Dekker ExecutionExamples

/-- The labels of a Dekker thread's witness pomset. -/
abbrev threadLabels (a b c : L4) : List (Act L4 ℕ) :=
  [.skip, .bufWrite a 1, .read b 0, .skip, .write a 1, .skip, .bufWrite c 1, .write c 1]

/-- Flatten a composite pomset into `ofList` of its labels. -/
local macro "iso_tac" : tactic => `(tactic|
  repeat'
    first
    | apply isoSeq
    | exact isoSingle _
    | exact Iso.refl _)

theorem thread_mem (a b c : L4) (hl : Buf.lookup [(a, 1)] b = none) :
    ∃ P, (P, []) ∈ (dekkerThread a b c).ptNF [] ∧
      Nonempty (Iso P (ofList (threadLabels a b c))) := by
  unfold dekkerThread
  refine ⟨_, mem_flushAroundCmd.2 ⟨[], [], _, [], [], rfl,
    ⟨_, [(a, 1)], _, [],
      mem_flushAroundCmd.2 ⟨[], [], _, [(a, 1)], [], rfl,
        ⟨_, 1, [], mem_flushAround.2 ⟨[], [], _, [], [], rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩,
      mem_flushAroundCmd.2 ⟨[], [(a, 1)], _, [], [], rfl,
        Or.inl ⟨_, [], _, [],
          mem_flushAround.2 ⟨[], [(a, 1)], _, [(a, 1)], [(a, 1)], rfl,
            ⟨_, 0, [(a, 1)], _, 0, [(a, 1)],
              mem_flushAround.2 ⟨[], [(a, 1)], _, [(a, 1)], [], rfl, ⟨0, Or.inr hl, rfl⟩,
                rfl, rfl⟩,
              mem_flushAround.2 ⟨[], [(a, 1)], _, [(a, 1)], [], rfl, rfl, rfl, rfl⟩, rfl⟩,
            rfl, rfl⟩,
          mem_flushAroundCmd.2 ⟨[], [], _, [(c, 1)], [(c, 1)], rfl,
            ⟨_, 1, [], mem_flushAround.2 ⟨[], [], _, [], [], rfl, rfl, rfl, rfl⟩, rfl⟩,
            rfl, rfl⟩, rfl⟩, rfl, rfl⟩, rfl⟩, rfl, rfl⟩, ?iso⟩
  case iso =>
    refine ⟨isoCast ?_ (by iso_tac)⟩
    rfl

/-- The two flattened threads in parallel. -/
abbrev flat : TPomset L4 ℕ :=
  Pomset.par (ofList (threadLabels .x .y .z)) (ofList (threadLabels .y .x .w))

theorem dekker_mem : ∃ P ∈ dekker.ptsoNF, Nonempty (Iso P flat) := by
  obtain ⟨P₁, h₁, ⟨e₁⟩⟩ := thread_mem .x .y .z rfl
  obtain ⟨P₂, h₂, ⟨e₂⟩⟩ := thread_mem .y .x .w rfl
  unfold dekker
  exact ⟨_, mem_flushAroundCmd.2 ⟨[], [], _, [], [], rfl, ⟨P₁, P₂, h₁, h₂, rfl⟩, rfl, rfl⟩,
    ⟨(flushNothing _).trans ((seqCongr Buf.pomsetNil (Iso.refl _)).trans
      ((emptySeq _).trans (parCongr e₁ e₂)))⟩⟩

/-- Location-by-location simplification of concrete states. -/
local macro "l4" : tactic => `(tactic| first
  | (apply compat_l4; simp [OC, Footstep.seq, gl, bf, BState.empty])
  | (apply ext_l4; simp [Footstep.seq, gl, bf, BState.empty, allAt])
  | (apply zeta_l4; intro a e h; cases a <;> simp [Footstep.seq, gl, bf, BState.empty] at h <;>
    exact h.symm))

theorem step {A R : Set (Footstep L4 ℕ)} {E : List (L4 × ℕ)} {s₁ s₂ s₃ : Footstep L4 ℕ}
    (ha : s₁ ∈ A) (he : s₂ ∈ envFp E) (hr : s₃ ∈ R) (ok₁ : SeqOk s₁ s₂)
    (ok₂ : SeqOk (s₁.seq s₂) s₃) : (s₁.seq s₂).seq s₃ ∈ seqFp (seqFp A (envFp E)) R :=
  mem_seqFp (mem_seqFp ha he ok₁) hr ok₂

/-- Thread `x` under `[δ, x̄:=1, y=0, δ, x:=1, δ, z̄:=1, z:=1, y:=1, w:=1]`. -/
abbrev vF : Footstep L4 ℕ :=
  u.seq ((u.seq u).seq (((bw .x).seq u).seq (((rd .y).seq u).seq ((u.seq u).seq
    (((wr .x).seq u).seq ((u.seq u).seq (((bw .z).seq u).seq
      (((wr .z).seq ((ev .y).seq ((ev .w).seq u))).seq u))))))))

/-- Thread `y` under `[δ, ȳ:=1, x=0, δ, x:=1, z:=1, y:=1, δ, w̄:=1, w:=1]`. -/
abbrev vT : Footstep L4 ℕ :=
  u.seq ((u.seq u).seq (((bw .y).seq u).seq (((rd .x).seq u).seq
    ((u.seq ((ev .x).seq ((ev .z).seq u))).seq (((wr .y).seq u).seq ((u.seq u).seq
      (((bw .w).seq u).seq (((wr .w).seq u).seq u))))))))

theorem vF_mem : vF ∈ seqFp (envFp []) (chainFp [(.skip, []), (.bufWrite .x 1, []),
    (.read .y 0, []), (.skip, []), (.write .x 1, []), (.skip, []), (.bufWrite .z 1, []),
    (.write .z 1, [(.y, 1), (.w, 1)])]) := by
  refine mem_seqFp u_mem (step u_mem u_mem (step (bw_mem _) u_mem (step (rd_mem _) u_mem
    (step u_mem u_mem (step (wr_mem _) u_mem (step u_mem u_mem (step (bw_mem _) u_mem
      (step (wr_mem _) (ev_mem _ (ev_mem _ u_mem ?_) ?_) u_mem ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_)
        ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ <;> l4

theorem vT_mem : vT ∈ seqFp (envFp []) (chainFp [(.skip, []), (.bufWrite .y 1, []),
    (.read .x 0, []), (.skip, [(.x, 1), (.z, 1)]), (.write .y 1, []), (.skip, []),
    (.bufWrite .w 1, []), (.write .w 1, [])]) := by
  refine mem_seqFp u_mem (step u_mem u_mem (step (bw_mem _) u_mem (step (rd_mem _) u_mem
    (step u_mem (ev_mem _ (ev_mem _ u_mem ?_) ?_) (step (wr_mem _) u_mem (step u_mem u_mem
      (step (bw_mem _) u_mem (step (wr_mem _) u_mem u_mem ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_)
        ?_ ?_) ?_ ?_) ?_ ?_) ?_ <;> l4

/-- The linearisation: each thread's first four events, then the rest. -/
def flatEsRaw : List (Fin 8 ⊕ Fin 8) :=
  [.inl (0 : Fin 8), .inl (1 : Fin 8), .inl (2 : Fin 8), .inl (3 : Fin 8),
    .inr (0 : Fin 8), .inr (1 : Fin 8), .inr (2 : Fin 8), .inr (3 : Fin 8),
    .inl (4 : Fin 8), .inl (5 : Fin 8), .inl (6 : Fin 8), .inl (7 : Fin 8),
    .inr (4 : Fin 8), .inr (5 : Fin 8), .inr (6 : Fin 8), .inr (7 : Fin 8)]

/-- `flatEsRaw` as events of `flat`. -/
abbrev flatEs : List flat.E := flatEsRaw

/-- A decidable form of the order of `flat`. -/
def ltB : Fin 8 ⊕ Fin 8 → Fin 8 ⊕ Fin 8 → Bool
  | .inl a, .inl b => decide (a < b)
  | .inr a, .inr b => decide (a < b)
  | _, _ => false

theorem flat_lin : Lin flat (flatEs.map .inl) := by
  have hB : flatEsRaw.Pairwise (fun a b => ltB b a = false) := by decide
  refine lin_of_pairwise flatEs (show flatEsRaw.Nodup by decide)
    (fun e => (show ∀ e : Fin 8 ⊕ Fin 8, e ∈ flatEsRaw by decide) e)
    (hB.imp fun {a b} h hlt => ?_)
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [ltB, decide_eq_false_iff_not] at h
  · exact h hlt
  · exact hlt.elim
  · exact hlt.elim
  · exact h hlt

theorem chain_pw : ([(0 : Fin 8), 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Pairwise (· < ·) := by
  decide

theorem flat_exec : (allAt 0, allAt 1) ∈ Exec flat := by
  have : Nonempty (ofList (threadLabels .x .y .z)).E := ⟨⟨0, by decide⟩⟩
  have : Nonempty (ofList (threadLabels .y .x .w)).E := ⟨⟨0, by decide⟩⟩
  have hF : FP (ofList (threadLabels .x .y .z)) ((flatEs.map .inl).filterMap Slot.parLeftProj)
      vF := by
    have := chain_mem (P := ofList (threadLabels .x .y .z))
      [((0 : Fin 8), []), ((1 : Fin 8), []), ((2 : Fin 8), []), ((3 : Fin 8), []),
        ((4 : Fin 8), []), ((5 : Fin 8), []), ((6 : Fin 8), []), ((7 : Fin 8), [(.y, 1), (.w, 1)])]
      (by simp) chain_pw
      (fun e => (show ∀ e : Fin 8, e ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) by decide) e)
      [] vF vF_mem
    exact this
  have hT : FP (ofList (threadLabels .y .x .w)) ((flatEs.map .inl).filterMap Slot.parRightProj)
      vT := by
    have := chain_mem (P := ofList (threadLabels .y .x .w))
      [((0 : Fin 8), []), ((1 : Fin 8), []), ((2 : Fin 8), []), ((3 : Fin 8), [(.x, 1), (.z, 1)]),
        ((4 : Fin 8), []), ((5 : Fin 8), []), ((6 : Fin 8), []), ((7 : Fin 8), [])]
      (by simp) chain_pw
      (fun e => (show ∀ e : Fin 8, e ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) by decide) e)
      [] vT vT_mem
    exact this
  have hp : (union vF.1 vT.1, union vF.2 vT.2) ∈ pomsetFp flat (flatEs.map .inl) := by
    rw [pomsetFp_par_par]
    exact ⟨vF, hF, vT, hT, by l4, by l4, by l4, by l4, by l4, by l4, rfl⟩
  have he : ((union vF.1 vT.1, union vF.2 vT.2) : Footstep L4 ℕ) = (allAt 0, allAt 1) :=
    Prod.ext (by l4) (by l4)
  rw [he] at hp
  exact ⟨finite_l4 _, _, flat_lin, (allAt 0, allAt 1),
    ⟨hp, fun a e h => by cases a <;> simpa [allAt] using h.symm,
      fun a e h => by cases a <;> simpa [allAt] using h.symm⟩, fun _ _ h => h, by l4⟩

/-- The paper's Dekker witness under the variant: `z = w = 1` from all zeros. -/
theorem dekker_violation : (allAt 0, allAt 1) ∈ dekker.execNF := by
  obtain ⟨P, hP, ⟨e⟩⟩ := dekker_mem
  exact ⟨P, hP, (exec_iso e) ▸ flat_exec⟩

end Silmaril.Proofs.Semantics.SparcTso.TestVariant
