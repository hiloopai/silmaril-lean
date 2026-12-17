module

public import Silmaril.SSA.StandardLazyBack.Heap.Defs

/-! Independent examples in Neel Krishnaswami's standard SC semantics.
See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.StandardLazyBack.Quiet

open Pool SepAlg
open SC.Pool (LibSt)
open V292a0645.SC.Pool (LzSt)
open scoped ProdAlg

noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev sem := (Std.thrD16 ℕ).sem
abbrev Resource := Part ℕ (Heap ℕ) (Std.Fml ℕ)
abbrev Thread := Tree (thrSigF ℕ (Std.Fml ℕ) S).R Unit
abbrev Config := Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Unit

/-- The existing product algebra, selected locally to avoid repeated instance search. -/
local instance resourceAlg : SepAlg Resource := NomSepAlg.toSepAlg ℕ

/-- The entire initially known and seen domain. -/
def D : Finset ℕ := {0}

/-- Stateless and resource-free. Every move is marked and quiet, makes no
names and reports exactly `k` learned names, with no preferred keys. -/
abbrev observer (k : ℕ) : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit where
  Q := Unit
  part _ := emp
  move _ B N l acc _ := B = ∅ ∧ N.card = k ∧ l = .quiet ∧ acc = true

/-- The observer cannot resume a result as a thread of the rest. -/
def resume (_ : Unit) (_ : Resource) (_ : Thread) : Prop := False

abbrev liberal (k : ℕ) := SC.Pool.Env.liberal M sem (observer k) (fun _ => False)
abbrev guarded (k : ℕ) := V292a0645.SC.Pool.Env.lazyOf M sem (observer k) D resume
abbrev historical (k : ℕ) := V4648594c.SC.Pool.Env.lazyOf M sem (observer k) D resume

/-- No liberal threads, private keys or stand-ins. -/
abbrev base : LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit Unit := LibSt.start S Unit emp ()

/-- The two lazy revisions and the stop-only check share this rest state type. -/
abbrev RestState := LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit (LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit Unit)

/-- No rest threads, waiting names, bindings or parked tokens. -/
abbrev rest : RestState := LzSt.start S Unit (emp : Resource) base D

/-- Outside the two observer layers, the pool can be empty or have threads. -/
abbrev source (σ : Config) : Finset ℕ × Config × (RestState ⊕ (RestState × Resource)) :=
  (D, σ, .inl rest)

abbrev empty : Config := base.pool

/-- The concrete liberal start for the backward transfer from the empty pool. -/
abbrev target : Finset ℕ × Config × (liberal 1).Q := (D, empty, base)

end
end SSA.StandardLazyBack.Quiet
