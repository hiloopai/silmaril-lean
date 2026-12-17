module

public import Silmaril.SSA.RoundNames.Repair.Defs

/-! Unmarked repairs through a chain of guarding locks in the standard SC heap. -/

@[expose] public section
namespace SSA.Pool.RoundNames
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] {S : ActSig}
  {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)}

/-- An edge in the graph of free locks. Opening b gives a share of a.
Held locks have no outgoing edges. -/
def Guards (T : Tbl 𝔸 (Heap 𝔸) Fml) (b a : 𝔸) : Prop :=
  ∃ Q r, T.lk.val b = some (Q, .free r) ∧ a ∈ r.2.2.1.dom

/-- A finite way to reach a share of a by opening other free locks.
No join of a stopped thread is permitted here because it consumes the handle. -/
inductive LockPath (sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)) (a : 𝔸) :
    Tbl 𝔸 (Heap 𝔸) Fml → Part 𝔸 (Heap 𝔸) Fml → Prop where
  | here {T g} : a ∈ g.2.2.1.dom → LockPath sem a T g
  | under {T g b p T' g'} : b ≠ a → TAct sem T g (.acquire b p) T' g' →
      LockPath sem a T' g' → LockPath sem a T g

/-- Name policy for the actor restoring the payload. G supplies the
extra names for the quiet write, such as a recently revealed atom. -/
inductive Edit (G : Finset 𝔸) :
    Part 𝔸 (Heap 𝔸) Fml → MvLbl 𝔸 (Heap 𝔸) Fml X → Part 𝔸 (Heap 𝔸) Fml → Prop where
  | take {g g' a r} : a ∈ supp g → supp (𝔸 := 𝔸) g' = supp g ∪ supp r →
      Edit G g (.node (.acquire a r)) g'
  | put {g g' a r} : a ∈ supp g → supp (𝔸 := 𝔸) g = supp g' ∪ supp r →
      Edit G g (.node (.release a r)) g'
  | write {g g'} : supp g' ⊆ G ∪ supp g → Edit G g .quiet g'

/-- An environment for auxiliary, unmarked moves. Native EMove still
checks the table action and the fit before and after each move. -/
def editor (G : Finset 𝔸) (Fml X : Type) [Nominal 𝔸 Fml] : Env 𝔸 (Heap 𝔸) Fml X where
  Q := Part 𝔸 (Heap 𝔸) Fml
  part := id
  move g B N l m g' := B = ∅ ∧ N = ∅ ∧ m = false ∧ Edit G g l g'

instance editor.action (G : Finset 𝔸) : MulAction (FinPerm 𝔸) (editor G Fml X).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Part 𝔸 (Heap 𝔸) Fml))

/-- A finite sequence of environment moves only, with no thread steps
or marks. The known set D stays fixed at every position. -/
def Edits (sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)) (G D : Finset 𝔸)
    (σ : Cfg 𝔸 S (Heap 𝔸) Fml X) (g : Part 𝔸 (Heap 𝔸) Fml)
    (τ : Cfg 𝔸 S (Heap 𝔸) Fml X) (h : Part 𝔸 (Heap 𝔸) Fml) : Prop :=
  let E := editor G Fml X
  Relation.ReflTransGen
    (fun u v : Cfg 𝔸 S (Heap 𝔸) Fml X × E.Q =>
      EMove sem E.part (fun q B N l q' => E.move q B N l false q') (D, u) (D, v))
    (σ, g) (τ, h)

end SSA.Pool.RoundNames
