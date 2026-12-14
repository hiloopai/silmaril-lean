module

public import Silmaril.Calculi.Forth.TypedInstitution.Recursive.Observed

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution.Recursive

open Silmaril.Calculi.Forth Silmaril.Calculi.Forth.TypedInstitution
open Silmaril.Calculi.Forth.TypedInstitution.Recursive
open Silmaril.Calculi Elgot Premonoidal.Data
open scoped Elgot.Nondet

variable {T : Type} {m : Type → Type} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
  (φ : ForspElgot.IterHom m SetM) {X : Signature T} (M : Model X (sig (T := T) (m := m)))
  {i o s : Typed.Shape T} (a b : Arrow .general X i o)

private theorem mem (x : Typed.Stack M.target.sig.spec i) (w : M.target.World)
    (r : Effects.Reply M.target.sig.alphabet.Atom M.target.World) :
    (⟨x.val, w⟩, r) ∈ M.behavior (categorical (possible φ)) a ↔
      ∃ y, y ∈ outputs φ M a x w ∧ r = Premonoidal.Recursive.reply y := by
  rw [adequate]
  have e := Premonoidal.Recursive.observed_iff M.target.rules M.target.definitions φ M.target.realizes
    (rel := (support φ).spec M.target.raw) rfl (a.map M.names).typing x w r
  exact ⟨fun h => e.mp h.2, fun h => ⟨⟨x.property, trivial⟩, e.mpr h⟩⟩

theorem possible_le_iff :
    M.Sat (categorical (possible φ)) ⟨i, o, .le a b⟩ ↔
      ∀ x w, outputs φ M a x w ⊆ outputs φ M b x w := by
  constructor
  · intro h x w y hy
    have ha := (mem φ M a x w (Premonoidal.Recursive.reply y)).mpr ⟨y, hy, rfl⟩
    obtain ⟨z, hz, eq⟩ := (mem φ M b x w _).mp (h ha)
    obtain ⟨hx, hw⟩ := Effects.Store.mk.inj (Effects.Reply.ok.inj eq)
    have e : y = z := Prod.ext (Subtype.ext hx) hw
    exact e.symm ▸ hz
  · rintro h ⟨⟨xs, w⟩, r⟩ ha
    obtain ⟨hx, hr⟩ := ha
    obtain ⟨y, hy, eq⟩ := (mem φ M a ⟨xs, hx⟩ w r).mp ⟨hx, hr⟩
    exact (mem φ M b ⟨xs, hx⟩ w r).mpr ⟨y, h _ _ hy, eq⟩

private theorem framed (x : Typed.Stack M.target.sig.spec i) (tail : Typed.Stack M.target.sig.spec s)
    (w : M.target.World) (z : Typed.Stack M.target.sig.spec (o ++ s) × M.target.World) :
    z ∈ outputs φ M (a.frame s) (append x tail) w ↔
      ∃ y, y ∈ outputs φ M a x w ∧ z = (append y.1 tail, y.2) := by
  let g : StateT M.target.World m (Typed.Stack M.target.sig.spec o) := (meaning M a).of x
  unfold outputs
  rw [meaning_frame, Premonoidal.Concrete.frame_append]
  change z ∈ₘ φ.map (((fun y => append y tail) <$> g).run w) ↔
    ∃ y, y ∈ₘ φ.map (g.run w) ∧ z = (append y.1 tail, y.2)
  rw [StateT.run_map, ← bind_pure_comp, φ.map_bind, Nondet.mem_bind_iff]
  simp only [φ.map_pure, Nondet.mem_pure_iff]

theorem possible_frame_le (s : Typed.Shape T) (h : M.Sat (categorical (possible φ)) ⟨i, o, .le a b⟩) :
    M.Sat (categorical (possible φ)) ⟨_, _, .le (a.frame s) (b.frame s)⟩ := by
  apply (possible_le_iff φ M _ _).mpr
  intro xs w z
  rw [← append_cut xs, framed, framed]
  exact fun ⟨y, hy, eq⟩ => ⟨y, (possible_le_iff φ M _ _).mp h _ _ hy, eq⟩

theorem reflect_frame_le (tail : Typed.Stack M.target.sig.spec s)
    (h : M.Sat (categorical (possible φ)) ⟨_, _, .le (a.frame s) (b.frame s)⟩) :
    M.Sat (categorical (possible φ)) ⟨i, o, .le a b⟩ := by
  apply (possible_le_iff φ M _ _).mpr
  intro x w y hy
  have ha := (framed φ M a x tail w (append y.1 tail, y.2)).mpr ⟨y, hy, rfl⟩
  have hb := (possible_le_iff φ M _ _).mp h (append x tail) w ha
  obtain ⟨z, hz, eq⟩ := (framed φ M b x tail w _).mp hb
  have e := congrArg (fun r => ((cut o s r.1).2, r.2)) eq
  simp only [cut_append, Prod.mk.eta] at e
  exact e.symm ▸ hz

end Silmaril.Proofs.Calculi.Forth.TypedInstitution.Recursive
