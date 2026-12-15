module

public import Silmaril.SSA.Krishnaswami.Ord.Syntax.Interfaces.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Syntax.Flow

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S} (P : Iface S Γ L)

/-- The interfaces as a `Flow`: the sets of names `use`, `bound` and `J` of each node, the inputs
and the exits. -/
def flow : Flow (Lab P.N) ((A : S.Ty) × P.VarName A) ((A : S.Ty) × P.LabName A) where
  use n := names (P.useName n)
  bound n := names (fun _ y => GVar.bnd n y) ∪ names (P.entName n)
  jump n := names (P.jmpName n)
  inp := names fun _ x => GVar.inp x
  exit := names fun _ x => GLab.exit x
  lab b := ⟨b.1, .blk b.2⟩
  bound_disj := by exact proof_bound_disj P
  inp_disj := by exact proof_inp_disj P
  lab_inj := by
    rintro ⟨A, ℓ⟩ ⟨A', ℓ'⟩ h
    cases h
    rfl
  lab_exit := by
    rintro ⟨A, ℓ⟩ ⟨x, hx⟩
    cases hx

end Iface

/-- A program `G` with `Σ ⊢ G`: a main block and a block for each label, each typed on its own
with the interface that `Σ` gives it, `Γ', x : A ⊢ β ⊣ Δ ▷ J`. -/
structure Prog {Γ L : Ctx S} (P : Iface S Γ L) where
  blk : ∀ n : P.Node, Blk S (ent n ++ P.use n) (P.bnd n) (P.jmp n)

/-- In every block of the program, `J` is exactly the set of labels that occur. -/
def Prog.Exact {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P) : Prop := ∀ n, (G.blk n).Exact

end SSA.Ord
