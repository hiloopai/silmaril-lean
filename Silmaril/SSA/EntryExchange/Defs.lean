module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.RecordBasis.Defs

/-! # Reversible changes of an SSA entry using an owned cell

New definitions for Neel Krishnaswami's *ssa-v2*, base §4.11 and theory
§1.9. See `NOTICES/KrishnaswamiSSA` for the source and pinned revision.
-/

@[expose] public noncomputable section

namespace SSA.EntryExchange

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty}

/-- A partial bijection between pairs of an argument and the word at
a named address. Each direction must commute with renaming. -/
structure Exchange (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A B : sig.Ty) where
  slot : Var Γ (.base .loc)
  graph : (model N).env Γ → (model N).ty A × Val N → (model N).ty B × Val N → Prop
  equivariant : ∀ (π : FinPerm N) γ u v, graph γ u v → graph (π • γ) (π • u) (π • v)
  forward : ∀ {γ u v v'}, graph γ u v → graph γ u v' → v = v'
  backward : ∀ {γ u u' v}, graph γ u v → graph γ u' v → u = u'

namespace Exchange
variable (e : Exchange N Γ A B)

/-- Use the same cell to undo the exchange. -/
def inverse : Exchange N Γ B A :=
  ⟨e.slot, fun γ v u => e.graph γ u v, fun π γ v u => e.equivariant π γ u v, e.backward, e.forward⟩

/-- Ignore an extra logical parameter. -/
def lift (C : sig.Ty) : Exchange N (C :: Γ) A B :=
  ⟨.s e.slot, fun γ => e.graph γ.1, fun π γ => e.equivariant π γ.1, e.forward, e.backward⟩

def address (γ : (model N).env Γ) : N := (model N).val (.var e.slot) γ

/-- Exact state change, leaving the rest of the owned heap untouched. -/
def Moves (γ : (model N).env Γ) (x : (model N).ty A) (w : Heap N)
    (y : (model N).ty B) (w' : Heap N) : Prop :=
  ∃ a b f, e.graph γ (x, a) (y, b) ∧
    Join (Heap.single (e.address γ) a) f w ∧ Join (Heap.single (e.address γ) b) f w'

/-- Every admitted input owns the cell and has a forward image. -/
def Enabled (P : Assn (model N) (A :: Γ)) : Prop :=
  ∀ γ x w, w ∈ P.sat (γ, x) → ∃ y w', e.Moves γ x w y w'

theorem move_smul (π : FinPerm N) {γ x w y w'} (h : e.Moves γ x w y w') :
    e.Moves (π • γ) (π • x) (π • w) (π • y) (π • w') := by
  obtain ⟨a, b, f, g, j, h⟩ := h
  refine ⟨π • a, π • b, π • f, e.equivariant π _ _ _ g, ?_⟩
  simpa only [address, Model.val_smul, Heap.smul_single] using! And.intro (NomSepAlg.join_smul π j) (NomSepAlg.join_smul π h)

/-- Transport the entry assertion along the state change. -/
def image (P : Assn (model N) (A :: Γ)) : Assn (model N) (B :: Γ) where
  sat δ := {w' | ∃ x w, w ∈ P.sat (δ.1, x) ∧ e.Moves δ.1 x w δ.2 w'}
  smul_mem π δ _ h := let ⟨x, w, hp, hm⟩ := h
    ⟨π • x, π • w, P.smul_mem π (δ.1, x) w hp, move_smul e π hm⟩

/-- Store the second component and jump with the first. -/
def put (s : Var Γ (.base .loc)) : RTm (model N) (.prod B (.base .val) :: Γ) (.arr B) .reg :=
  .letpair (.var .z) (.op .write (.pair (.var (.s (.s (.s s)))) (.var .z))
    (.app .stoup (.var (.s (.s .z)))))

/-- The graph read by the ghost observation on an exact singleton. -/
def foot : Assn (model N) (.prod B (.base .val) :: A :: Γ) where
  sat δ := {p | ∃ v, e.graph δ.1.1 (δ.1.2, v) δ.2 ∧ p = Heap.single (e.address δ.1.1) v}
  smul_mem := by
    rintro π ⟨⟨γ, x⟩, y⟩ _ ⟨v, g, rfl⟩
    refine ⟨π • v, e.equivariant π _ _ _ g, ?_⟩
    change π • Heap.single (e.address γ) v = Heap.single (e.address (π • γ)) (π • v)
    rw [Heap.smul_single, address, address, Model.val_smul]; rfl

/-- The original syntax implementing the exchange. No client or entry
assertion occurs in the code. -/
def run : RTm (model N) Γ (.arr B) (.lab (.arr A)) :=
  .lam (.observe (.prod B (.base .val)) e.foot (put (.s e.slot)))

end Exchange

open RecordBasis RecordSaturation
variable {Y : sig.Ty}

/-- A finite sequence of reversible changes, ending when the argument
is visible or uniquely recoverable from any framed input. -/
inductive Staged : {A : sig.Ty} → Assn (model N) (A :: Γ) → Prop where
  | visible {A : sig.Ty} {P : Assn (model N) (A :: Γ)} : P.Entails (known N Γ A) → Staged P
  | recover {A : sig.Ty} {P : Assn (model N) (A :: Γ)} : (∀ γ, (P.fam γ).Functional) → Staged P
  | step {A B : sig.Ty} (e : Exchange N Γ A B) {P : Assn (model N) (A :: Γ)} :
      e.Enabled P → Staged (e.image P) → Staged P

/-- The addresses named by the selected location variables. Aliases count once. -/
def keys (γ : (model N).env Γ) (slots : List (Var Γ (.base .loc))) : Finset N :=
  (slots.map fun s => (model N).val (.var s) γ).toFinset

/-- Names occurring in the words at the listed addresses. -/
def stored (w : Heap N) (K : Finset N) : Finset N :=
  K.biUnion fun k => (w.val k).elim ∅ Val.names

/-- Addresses whose current contents have no names outside the environment. -/
def usable (γ : (model N).env Γ) (w : Heap N) (K : Finset N) : Finset N :=
  K.filter fun k => (w.val k).elim ∅ Val.names ⊆ supp γ

/-- All the listed cells are owned. Every distinct name of the argument
absent from the environment and the stored words can fit into one usable cell. -/
def Capacity (slots : List (Var Γ (.base .loc))) (P : Assn (model N) (A :: Γ)) : Prop :=
  ∀ γ x w, w ∈ P.sat (γ, x) →
    let K := keys γ slots
    K ⊆ w.dom ∧ (supp (𝔸 := N) x \ (supp γ ∪ stored w K)).card ≤ (usable γ w K).card

/-- Test the minimal heaps after hiding, separately at each leaf. -/
def ExEntries : {k : sig.LTy} → LTyR (model N) (Y :: Γ) k → Prop
  | _, .top => True
  | _, .arr _ P _ => Staged (basis (hidden P))
  | _, .prod M U => ExEntries M ∧ ExEntries U

/-- Test the part of the joint basis with ambiguous arguments and
conflicting sides. No test is imposed on the rest of the union. -/
def MeetEntries : {k : sig.LTy} → LTyR (model N) Γ k → LTyR (model N) Γ k → Prop
  | _, .top, .top => True
  | _, .arr _ P _, .arr _ Q _ => Staged (core P Q)
  | _, .prod M U, .prod M' U' => MeetEntries M M' ∧ MeetEntries U U'

end SSA.EntryExchange
