module

public import Silmaril.SSA.TypedHoare.Defs
public import Silmaril.SSA.SeparationInstitution.Concurrent.Languages

/-! # From concurrent separation logic to scheduled SSA programs

The open logic of Neel Krishnaswami carries thread and lock tokens
and a level with outstanding obligations. A scheduled region starts
with an empty token store. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace Silmaril.SSA.TypedHoare.Concurrent

open _root_.SSA SSA.Nom SSA.Ref SSA.SepAlg Silmaril.Logic.Hoare.Typed
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} (T : ThrModel I)

abbrev Region (Γ : Ctx S) (l : S.LTy) := CTm T Γ l .reg

abbrev embed {Γ l} (r : Reg S Γ l) : Region T Γ l := r.emb T

abbrev refined := Frontend.native (Region T)
abbrev lexical := Frontend.lexical (embed T)

variable {T} {Γ : Ctx S} {l : S.LTy}

/-- The initial owned part is paired with no tokens, maximal level and
no obligations. The other heap parts belong to the outside frame. -/
def entry (P : CAssn T Γ) : Set (I.env Γ × W) :=
  {s | ((s.2, emp), Obs.obs ⊤ ∅) ∈ P.sat s.1}

/-- The root's postcondition may describe a subpart of the final heap. -/
def exit (L : LTyR T.parts Γ l) (γ : I.env Γ) : Set (I.lab l × W) :=
  Machine.plus (postD L γ (Obs.obs ⊤ ∅))

/-- Every allowed root return at the initial level discharges its obligations. -/
def Discharged (L : LTyR T.parts Γ l) : Prop :=
  ∀ γ x a O, (a, Obs.obs ⊤ O) ∈ L.at γ x → O = ∅

/-- Include the scheduler and erase only the thread-node annotations. -/
noncomputable abbrev scheduled (r : Region T Γ l) (γ : I.env Γ) :=
  run (St.init (Tree.forget (r.den γ)))

variable (F : Frontend (Region T))

noncomputable abbrev model : Pointwise F.program where
  State i := I.env (F.context i) × W
  Post i o := I.env (F.context i) → Set (I.lab (F.exits o) × W)
  valid r Q s := I.Mt.withSched.Triple (scheduled (F.lower r) s.1) {s.2} (Q s.1)
  ends r s := ∀ g w, Join s.2 g w →
    ¬ I.Mt.withSched.Diverges (scheduled (F.lower r) s.1) w ∧
    ¬ I.Mt.withSched.Blocked (scheduled (F.lower r) s.1) w

noncomputable abbrev logic := (model F).logic

@[reducible] noncomputable instance : HasHoareLogic (no_index F.program) F := ⟨logic F⟩

/-- Use the source calculus without the two effect-transport rules.
Closing a total proof additionally requires discharge at every exit. -/
def Derived (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) (m : Mode) {i o}
    (p : (logic F).Pre i) (r : F.program.Code i o) (q : (logic F).Post i o) : Prop :=
  ∃ (P : CAssn T (F.context i)) (L : LTyR T.parts (F.context i) (F.exits o)) (ε : E.E (F.context i)),
    p ≤ entry P ∧ q = exit L ∧ (m = .tot → Discharged L) ∧
      CDerOn Sg E Ax CRule.NoEqEffect (.reg m L (F.lower r) P ε)

noncomputable abbrev proofs (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) : ProofSystem (logic F) :=
  ⟨Derived F Sg E Ax .part, Derived F Sg E Ax .tot⟩

end Silmaril.SSA.TypedHoare.Concurrent
