module

public import Silmaril.SSA.RALockTranslation.Flow.Thms

/-! Poll a protected cell in Neel Krishnaswami's §8.7 and §9.4(d)
machines. A held view crosses a back edge in the RA loop.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)]
  (g : Registry A L El) (i : L) (x τ : A)
  {ready : Val A → Bool} {Q : Set (Val A × Heap A)} {s t : Finset A}

/-- Exit on an accepted value. Otherwise reacquire. -/
def retry (ready : Val A → Bool) (v : Val A) : Val A ⊕ Bool :=
  if ready v then .inl v else .inr false

/-- The true loop state owns the resource until the read ends. -/
def pollHeld (i : L) : Bool → Finset L
  | false => ∅
  | true => {i}

/-- Poll a cell. The first round takes the guard. The second reads,
releases and tests the reply. -/
noncomputable def sourcePoll (ready : Val A → Bool) : Bool → Tree (sourceSig A).R (Val A ⊕ Bool)
  | false => (sourceBlock g [i] [] (Tree.ret ())).bind fun _ => Tree.ret (.inr true)
  | true => (sourceBlock g [] [i] (headRead x)).bind fun v => Tree.ret (retry ready v)

/-- The two compiled loop states use the same private view. -/
noncomputable def reservedPoll (ready : Val A → Bool) :
    Bool → Tree (raLockSig A (Val A) El).R (Val A ⊕ Bool)
  | false => (reservedBlock g τ [i] [] (Tree.ret ())).bind fun _ => Tree.ret (.inr true)
  | true => (reservedBlock g τ [] [i] (headRead x)).bind fun v => Tree.ret (retry ready v)

end SSA.RALockTranslation
