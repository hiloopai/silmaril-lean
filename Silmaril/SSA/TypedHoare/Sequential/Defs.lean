module

public import Silmaril.SSA.TypedHoare.Defs
public import Silmaril.SSA.Conservativity.Sequential
public import Silmaril.SSA.SeparationInstitution.Native.Refined

/-! # Sequential SSA over a nominal separation algebra

Interpret real code in Neel Krishnaswami's refined region semantics.
Native triples quantify over every compatible frame and compare fresh
results modulo binding. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace Silmaril.SSA.TypedHoare.Sequential

open _root_.SSA SSA.Nom SSA.Ref Silmaril.Logic.Hoare.Typed

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  (I : Ref.Model A S W)

abbrev Region (Γ : Ctx S) (l : S.LTy) := RTm I Γ l .reg

/-- One lowering for the pure and effectful instructions of λ_lab. -/
abbrev embed {Γ l} (r : Reg S Γ l) : Region I Γ l :=
  Conservativity.Sequential.embed I r

abbrev refined := Frontend.native (Region I)
abbrev lexical := Frontend.lexical (embed I)

variable {I} (F : Frontend (Region I))

/-- A precondition ranges over immutable environments and owned parts.
The postcondition may refer to the original environment. -/
noncomputable abbrev model : Pointwise F.program where
  State i := I.env (F.context i) × W
  Post i o := I.env (F.context i) → Set (I.lab (F.exits o) × W)
  valid r Q s := I.M.Triple ((F.lower r).den s.1) {s.2} (Q s.1)
  ends r s := ∀ g w, SepAlg.Join s.2 g w →
    ¬ I.M.Diverges ((F.lower r).den s.1) w ∧ ¬ I.M.Blocked ((F.lower r).den s.1) w

noncomputable abbrev logic := (model F).logic

@[reducible] noncomputable instance : HasHoareLogic (no_index F.program) F := ⟨logic F⟩

/-- A source derivation with its effect annotation and assertion syntax.
The client may restrict the inputs. Preserve the exact exit predicate,
including its nominal support. -/
def Derived (Sg : Specs I) (E : EffAlg I) (m : Mode) {i o}
    (p : (logic F).Pre i) (r : F.program.Code i o) (q : (logic F).Post i o) : Prop :=
  ∃ (P : Assn I (F.context i)) (L : LTyR I (F.context i) (F.exits o)) (ε : E.E (F.context i)),
    p ≤ pre P.sat ∧ q = L.post ∧ Der Sg E (.reg m L (F.lower r) P ε)

noncomputable abbrev proofs (Sg : Specs I) (E : EffAlg I) : ProofSystem (logic F) :=
  ⟨Derived F Sg E .part, Derived F Sg E .tot⟩

end Silmaril.SSA.TypedHoare.Sequential
