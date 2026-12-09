module

public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs
public import Silmaril.Semantics.Pomset.Thms
public import Mathlib.Data.Fintype.EquivFin

/-!
# SPARC TSO: program-order denotations are program orders

Every pomset in `P_PO(e)`, `P_PO(b)` and `P_PO(c)` carries only `A_PO` labels and has
the finite height property (Def. 2.2).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.ProgramOrder

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

theorem single_po {l : Act Loc Val} (h : l.IsPo) : ProgramOrder (single.{0} l) where
  po _ := h
  finiteHeight _ := @Subtype.finite PUnit.{1} _ _

theorem par_po {P Q : TPomset Loc Val} (hP : ProgramOrder P) (hQ : ProgramOrder Q) :
    ProgramOrder (par P Q) where
  po e := by rcases e with e | e; exacts [hP.po e, hQ.po e]
  finiteHeight := hP.finiteHeight.par hQ.finiteHeight

theorem seq_po {P Q : TPomset Loc Val} (hP : ProgramOrder P) (hQ : ProgramOrder Q) :
    ProgramOrder (Pomset.seq P Q) where
  po e := by rcases e with ⟨e | e, _⟩; exacts [hP.po e, hQ.po e]
  finiteHeight := hP.finiteHeight.seq hQ.finiteHeight

theorem omegaSeq_po {Q : ℕ → TPomset Loc Val} (hQ : ∀ n, ProgramOrder (Q n)) :
    ProgramOrder (omegaSeq Q) where
  po e := (hQ e.1.1).po e.1.2
  finiteHeight := FiniteHeight.omegaSeq fun n => (hQ n).finiteHeight

theorem vexp_po : ∀ (e : VExp Loc Val) {p}, p ∈ e.ppo → ProgramOrder p.1
  | .val _, _, rfl => single_po trivial
  | .var _, _, ⟨_, rfl⟩ => single_po trivial
  | .bin _ e₁ e₂, _, ⟨_, _, _, _, h₁, h₂, rfl⟩ => par_po (vexp_po e₁ h₁) (vexp_po e₂ h₂)

theorem bexp_po : ∀ (b : BExp Loc Val) {p}, p ∈ b.ppo → ProgramOrder p.1
  | .lit _, _, rfl => single_po trivial
  | .not b, _, ⟨P, b', h, rfl⟩ => bexp_po b (p := (P, b')) h
  | .rel _ e₁ e₂, _, ⟨_, _, _, _, h₁, h₂, rfl⟩ => par_po (vexp_po e₁ h₁) (vexp_po e₂ h₂)
  | .conn _ b₁ b₂, _, ⟨_, _, _, _, h₁, h₂, rfl⟩ => par_po (bexp_po b₁ h₁) (bexp_po b₂ h₂)

theorem seqSet_po {S₁ S₂ : Set (TPomset Loc Val)} (h₁ : ∀ P ∈ S₁, ProgramOrder P)
    (h₂ : ∀ P ∈ S₂, ProgramOrder P) : ∀ P ∈ seqSet S₁ S₂, ProgramOrder P := by
  rintro _ ⟨P₁, hP₁, P₂, hP₂, rfl⟩
  exact seq_po (h₁ P₁ hP₁) (h₂ P₂ hP₂)

theorem ppoAt_po (b : BExp Loc Val) (t : Bool) : ∀ P ∈ b.ppoAt t, ProgramOrder P :=
  fun _ h => bexp_po b h

theorem unrollPo_po (b : BExp Loc Val) {C : Set (TPomset Loc Val)}
    (hC : ∀ P ∈ C, ProgramOrder P) : ∀ n, ∀ P ∈ unrollPo b C n, ProgramOrder P
  | 0 => ppoAt_po b false
  | n + 1 => seqSet_po (ppoAt_po b true) (seqSet_po hC (unrollPo_po b hC n))

theorem cmd_po : ∀ (c : Cmd Loc Val), ∀ P ∈ c.ppo, ProgramOrder P
  | .skip, _, rfl => single_po trivial
  | .assign _ e, _, ⟨_, _, h, rfl⟩ => seq_po (vexp_po e h) (single_po trivial)
  | .seq c₁ c₂, P, h => seqSet_po (cmd_po c₁) (cmd_po c₂) P h
  | .par c₁ c₂, _, ⟨P₁, h₁, P₂, h₂, rfl⟩ => par_po (cmd_po c₁ P₁ h₁) (cmd_po c₂ P₂ h₂)
  | .ite b c₁ c₂, P, h => by
      rcases h with h | h
      · exact seqSet_po (ppoAt_po b true) (cmd_po c₁) P h
      · exact seqSet_po (ppoAt_po b false) (cmd_po c₂) P h
  | .whileDo b c, P, h => by
      rcases h with h | ⟨B, K, hB, hK, rfl⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
        exact unrollPo_po b (cmd_po c) n P hn
      · exact omegaSeq_po fun n => seq_po (ppoAt_po b true _ (hB n)) (cmd_po c _ (hK n))

end Silmaril.Proofs.Semantics.SparcTso.ProgramOrder
