module

public import Silmaril.Semantics.SparcTso.Schedule.Defs
public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs
public import Silmaril.Proofs.Semantics.SparcTso.Schedule.Counterexample

/-!
# Writes of `P_PO` pomsets are guarded

Every global write of a `P_PO(c)` pomset has a non-write predecessor, namely an event
of the expression it assigns (`cmd_guarded`). Expression pomsets are non-empty and
contain no global write. At the cut of a sequential composition `P₁;P₂`, the writes of
`P₂` are guarded inside `P₂` (`seq_cutGuarded`). An arbitrary cut need not be guarded:
in `δ → x := v` the cut `{δ}` leaves the write without a predecessor
(`LiteralSkip.not_cutGuarded`).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Schedule

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Schedule
open Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

/-- No event is a global write. -/
def NoWrite (P : TPomset Loc Val) : Prop := ∀ a, ¬ (P.label a).IsWrite

theorem noWrite_single {l : Act Loc Val} (h : ¬ l.IsWrite) : NoWrite (single.{0} l) := fun _ => h

theorem noWrite_par {P Q : TPomset Loc Val} (hP : NoWrite P) (hQ : NoWrite Q) :
    NoWrite (par P Q) := by
  rintro (a | a); exacts [hP a, hQ a]

theorem vexp_noWrite : ∀ (e : VExp Loc Val) {p}, p ∈ e.ppo → NoWrite p.1 ∧ Nonempty p.1.E
  | .val _, _, rfl => ⟨noWrite_single id, ⟨PUnit.unit⟩⟩
  | .var _, _, ⟨_, rfl⟩ => ⟨noWrite_single id, ⟨PUnit.unit⟩⟩
  | .bin _ e₁ e₂, _, ⟨_, _, _, _, h₁, h₂, rfl⟩ =>
    ⟨noWrite_par (vexp_noWrite e₁ h₁).1 (vexp_noWrite e₂ h₂).1,
      ⟨.inl (vexp_noWrite e₁ h₁).2.some⟩⟩

theorem bexp_noWrite : ∀ (b : BExp Loc Val) {p}, p ∈ b.ppo → NoWrite p.1
  | .lit _, _, rfl => noWrite_single id
  | .not b, _, ⟨P, b', h, rfl⟩ => bexp_noWrite b (p := (P, b')) h
  | .rel _ e₁ e₂, _, ⟨_, _, _, _, h₁, h₂, rfl⟩ =>
    noWrite_par (vexp_noWrite e₁ h₁).1 (vexp_noWrite e₂ h₂).1
  | .conn _ b₁ b₂, _, ⟨_, _, _, _, h₁, h₂, rfl⟩ =>
    noWrite_par (bexp_noWrite b₁ h₁) (bexp_noWrite b₂ h₂)

theorem guarded_of_noWrite {P : TPomset Loc Val} (h : NoWrite P) : Guarded P :=
  fun q hq => absurd hq (h q)

theorem guarded_seq {P Q : TPomset Loc Val} (hP : Guarded P) (hQ : Guarded Q) :
    Guarded (seq P Q) := by
  rintro ⟨a | a, ha⟩ hw
  · obtain ⟨a', h', hlt⟩ := hP a hw
    exact ⟨⟨.inl a', Or.inl rfl⟩, h', hlt⟩
  · obtain ⟨a', h', hlt⟩ := hQ a hw
    exact ⟨⟨.inr a', ha⟩, h', hlt⟩

theorem guarded_par {P Q : TPomset Loc Val} (hP : Guarded P) (hQ : Guarded Q) :
    Guarded (par P Q) := by
  rintro (a | a) hw
  · obtain ⟨a', h', hlt⟩ := hP a hw
    exact ⟨.inl a', h', hlt⟩
  · obtain ⟨a', h', hlt⟩ := hQ a hw
    exact ⟨.inr a', h', hlt⟩

theorem guarded_omegaSeq {Q : ℕ → TPomset Loc Val} (hQ : ∀ n, Guarded (Q n)) :
    Guarded (omegaSeq Q) := by
  rintro ⟨⟨n, a⟩, ha⟩ hw
  obtain ⟨a', h', hlt⟩ := hQ n a hw
  exact ⟨⟨⟨n, a'⟩, ha⟩, h', Or.inr ⟨rfl, hlt⟩⟩

theorem guarded_assign {Q : TPomset Loc Val} (hQ : NoWrite Q) (hne : Nonempty Q.E)
    (x : Loc) (v : Val) : Guarded (seq Q (single (.write x v))) := by
  rintro ⟨a | a, ha⟩ hw
  · exact absurd hw (hQ a)
  · exact ⟨⟨.inl hne.some, Or.inl rfl⟩, hQ _, trivial⟩

theorem seqSet_guarded {S₁ S₂ : Set (TPomset Loc Val)} (h₁ : ∀ P ∈ S₁, Guarded P)
    (h₂ : ∀ P ∈ S₂, Guarded P) : ∀ P ∈ seqSet S₁ S₂, Guarded P := by
  rintro _ ⟨P₁, hP₁, P₂, hP₂, rfl⟩
  exact guarded_seq (h₁ P₁ hP₁) (h₂ P₂ hP₂)

theorem ppoAt_guarded (b : BExp Loc Val) (t : Bool) : ∀ P ∈ b.ppoAt t, Guarded P :=
  fun _ h => guarded_of_noWrite (bexp_noWrite b h)

theorem unrollPo_guarded (b : BExp Loc Val) {C : Set (TPomset Loc Val)}
    (hC : ∀ P ∈ C, Guarded P) : ∀ n, ∀ P ∈ unrollPo b C n, Guarded P
  | 0 => ppoAt_guarded b false
  | n + 1 => seqSet_guarded (ppoAt_guarded b true) (seqSet_guarded hC (unrollPo_guarded b hC n))

theorem cmd_guarded : ∀ (c : Cmd Loc Val), ∀ P ∈ c.ppo, Guarded P
  | .skip, _, rfl => guarded_of_noWrite (noWrite_single id)
  | .assign _ e, _, ⟨_, _, h, rfl⟩ =>
    guarded_assign (vexp_noWrite e h).1 (vexp_noWrite e h).2 _ _
  | .seq c₁ c₂, P, h => seqSet_guarded (cmd_guarded c₁) (cmd_guarded c₂) P h
  | .par c₁ c₂, _, ⟨P₁, h₁, P₂, h₂, rfl⟩ =>
    guarded_par (cmd_guarded c₁ P₁ h₁) (cmd_guarded c₂ P₂ h₂)
  | .ite b c₁ c₂, P, h => by
      rcases h with h | h
      · exact seqSet_guarded (ppoAt_guarded b true) (cmd_guarded c₁) P h
      · exact seqSet_guarded (ppoAt_guarded b false) (cmd_guarded c₂) P h
  | .whileDo b c, P, h => by
      rcases h with h | ⟨B, K, hB, hK, rfl⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
        exact unrollPo_guarded b (cmd_guarded c) n P hn
      · exact guarded_omegaSeq fun n =>
          guarded_seq (ppoAt_guarded b true _ (hB n)) (cmd_guarded c _ (hK n))

theorem seq_cut {P₁ P₂ : TPomset Loc Val} :
    ∀ a b : (seq P₁ P₂).E, leftCut a → ¬ leftCut b → (seq P₁ P₂).lt a b := by
  rintro ⟨a | a, _⟩ ⟨b | b, _⟩ ha hb
  · exact absurd rfl hb
  · trivial
  · exact absurd ha (by simp [leftCut])
  · exact absurd ha (by simp [leftCut])

theorem seq_cutGuarded {P₁ P₂ : TPomset Loc Val} (h : Guarded P₂) :
    CutGuarded (seq P₁ P₂) leftCut := by
  rintro ⟨a | a, ha⟩ hl hw
  · exact absurd rfl hl
  · obtain ⟨a', h', hlt⟩ := h a hw
    exact ⟨⟨.inr a', ha⟩, by simp [leftCut], h', hlt⟩

namespace LiteralSkip

open Silmaril.Semantics.SparcTso.Schedule.LiteralSkip

/-- The cut `{δ}` of `δ → x := v ∈ P_PO(x := v)` is sequential but not guarded. -/
theorem not_cutGuarded (x : Loc) (v : Val) :
    (∀ a b, a = d x v → b ≠ d x v → (pomset x v).lt a b) ∧
      ¬ CutGuarded (pomset x v) fun e => e = d x v := by
  refine ⟨fun a b ha hb => ?_, fun h => ?_⟩
  · subst ha
    rcases cases x v b with rfl | rfl
    · exact absurd rfl hb
    · exact (lt_iff x v _ _).2 ⟨rfl, rfl⟩
  · obtain ⟨q, hqd, hqw, -⟩ := h (w x v) (d_ne_w x v).symm trivial
    rcases cases x v q with rfl | rfl
    · exact hqd rfl
    · exact hqw trivial

end LiteralSkip

end Silmaril.Proofs.Semantics.SparcTso.Schedule
