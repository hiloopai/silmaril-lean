module

public import Silmaril.SSA.MemoryDialects.Typed.Thms
public import Silmaril.SSA.SeparationInstitution.Concurrent.Languages

/-!
# Typed separation contracts for whole-cell memory dialects

Each code name supplies the actual upstream thread pool at every input.
The base and UB policy select the endpoint relation. The per-word safety
judgment tests conflict-free scheduled observations with arbitrary frames.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Dialects

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open MemoryDialects MemoryDialects.Typed
open scoped ProdAlg

variable {X G N : Type} [Nominal Nat X]

/-- The resource is the source heap.
Only the auxiliary-cell decoder relates it to the dialect world. -/
def execution (b : Base) (p : Option RacePolicy) : Native.Meaning G Store X (G → State X) :=
  fun i pool pre post => ∀ h ∈ pre, ∀ g w aux s es σ' w' s',
    SepAlg.Join h g w → w.val = decode aux s → Schedule aux (pool i) w es σ' w' →
      b.observe p s es s' → ¬ Race .conflicts es →
        Guarantee (pool i) w g (Native.post post) aux es σ' w' s'

/-- Interpret an arbitrary named program through its input-indexed pools. -/
def Contract (b : Base) (p : Option RacePolicy) (lower : N → G → State X)
    (t : N) (pre : G → Set Store) (post : G → Set (X × Store)) : Prop :=
  (Native.room (execution b p) (Native.codeLink lower)).Entails ∅
    (Native.contract pre t (fun i => Native.fiber (post i)))

variable {Γ : Ctx Std.sig} {l k : Std.sig.LTy}

/-- Original operands at the current input. Only the pool's formulas
are erased, exactly as in the source scheduler theorem. -/
noncomputable def regionPool (r : CTm T Γ l .reg) (γ : I.env Γ) : State (I.lab l) :=
  St.init (Tree.forget (r.den γ))

noncomputable def labelPool (t : CTm T Γ l (.lab k)) (i : I.env Γ × I.lab k) : State (I.lab l) :=
  St.init (Tree.forget (t.den i.1 i.2))

def entry (p : Set (Concurrent.Owned T)) : Set Store := {h | mainPart h ∈ p}

noncomputable def post (L : LTyR T.parts Γ l) (γ : I.env Γ) : Set (I.lab l × Store) :=
  Machine.plus (postD L γ (Obs.obs ⊤ ∅))

end Silmaril.SSA.SeparationInstitution.Dialects
