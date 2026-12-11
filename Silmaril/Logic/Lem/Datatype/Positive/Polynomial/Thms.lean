module

public import Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Tree
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Polynomial.Layer
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Polynomial.Paths

/-! # Exact decomposition, complete enumeration and empty-argument search -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Polynomial
variable {H : Header} {G : Group H} {s : Field H} {A B D : Type}

theorem Paths.mem_enum (t : Paths) (p : t.Index) : p ∈ t.enum := Proofs.mem_positions t p
theorem Paths.nodup (t : Paths) : t.enum.Nodup := Proofs.positions_nodup t

theorem empty_complete {n k} (t : Template n k) (x : (code t).Applied Empty) : (empty? t).isSome :=
  Proofs.empty_complete t x

variable (C : H.Atom → Container) {test : H.Atom → Bool} {V : H.Atom → Type}
    (ok : Valid G test) (leaf : ∀ a, test a → V a ≃ (C a).Applied A)

theorem fill_split (v : G.Tree V s) (h : valid test s) :
    fill C ok leaf (split C ok leaf v h).1 (split C ok leaf v h).2 h = v :=
  Proofs.fill_split C ok leaf v h

theorem split_fill (x : Layer C G s A) (h : valid test s) :
    split C ok leaf (fill C ok leaf x.1 x.2 h) h = x :=
  Proofs.split_fill C ok leaf x.1 x.2 h

/-- Simultaneous trees preserve the branch at every node, the shape
of each external slot and every child occurrence in that shape. -/
def layerEquiv (h : valid test s) : G.Tree V s ≃ Layer C G s A :=
  ⟨fun v => split C ok leaf v h, fun x => fill C ok leaf x.1 x.2 h,
    fun v => fill_split C ok leaf v h, fun x => split_fill C ok leaf x h⟩

namespace Layer
variable {C}

def map (f : A → B) (x : Layer C G s A) : Layer C G s B := ⟨x.1, fun j => f (x.2 j)⟩
theorem map_id (x : Layer C G s A) : x.map id = x := rfl
theorem map_comp (f : A → B) (g : B → D) (x : Layer C G s A) :
    (x.map f).map g = x.map (g ∘ f) := rfl
def congr (e : A ≃ B) : Layer C G s A ≃ Layer C G s B :=
  Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ => e

end Layer

theorem valid_mono {u v : H.Atom → Bool} (h : ∀ a, u a → v a) (s : Field H) :
    valid u s → valid v s := Proofs.valid_mono h s

abbrev Slots (G : Group H) := Valid G (fun a => accepts a.val)
abbrev fields (a : H.Atom) := code a.val

end Silmaril.Logic.Lem.Datatype.Positive.Polynomial
