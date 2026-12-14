module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Adequacy.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Adequacy

/-! # Closed typed arrows, open Forth effects and independent finite executions -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open CategoryTheory
open Typed Concrete
open scoped Elgot.Nondet

variable {A N P T W : Type} {S : Spec A P T} {sig : Signatures N T}
  {i j o s : Shape T} {xs ys ws : Code A N P}
  {m : Type → Type} [Monad m] [LawfulMonad m] [Elgot.Iterate m] [Elgot.LawfulElgotMonad m]
  (rules : Effects.Rules A N P) (b : Bodies S sig rules.dict)
  {raw : Effects.HandlerM m A P W} {h : Prefix S (StateT W m)}

/-- The independent untyped machine may start above an extra suffix.
The categorical result restores that suffix and retains the final world. -/
theorem code_frame (hm : Realizes raw h) (f : HasType S sig ws i o) (x : Stack S i)
    (tail : Stack S s) (w : W) :
    Denotation.code rules raw ws ⟨x.val ++ tail.val, w⟩ =
      observe tail <$> (run rules b h f x).run w :=
  Proofs.code_frame rules b hm f x tail w

theorem code_eq (hm : Realizes raw h) (f : HasType S sig ws i o) (x : Stack S i) (w : W) :
    Denotation.code rules raw ws ⟨x.val, w⟩ = reply <$> (run rules b h f x).run w :=
  Proofs.code_eq rules b hm f x w

/-- The full handled interaction tree agrees in the base monad. -/
theorem fold_tree_eq (hm : Realizes raw h) (f : HasType S sig ws i o) (x : Stack S i) (w : W) :
    Elgot.ITree.Interpret.fold (Denotation.eventHandler raw) (Denotation.tree rules (.start ws x.val w)) =
      reply <$> (run rules b h f x).run w :=
  (Denotation.fold_tree rules raw _).trans (code_eq rules b hm f x w)

/-- Different signatures, derivations and dictionary witnesses agree if
a single untyped primitive handler realizes the model. -/
theorem coherent {sig' : Signatures N T} (b' : Bodies S sig' rules.dict) (hm : Realizes raw h)
    (f : HasType S sig ws i o) (g : HasType S sig' ws i o) :
    meaning rules b h f = meaning rules b' h g :=
  Proofs.coherent rules b b' hm f g

/-- Framing the typing derivation agrees with tensoring the closed arrow.
The two recursive solutions can have different control spaces. -/
theorem meaning_frame (hm : Realizes raw h) (f : HasType S sig ws i o) (s : Shape T) :
    meaning rules b h (f.frame s) =
      ((stackLayout S).lift (J (StateT W m))).frame s (meaning rules b h f) :=
  Proofs.meaning_frame rules b hm f s

variable {rel : Effects.PrimSpec A P W} {p : Prefix S (StateT W SetM)}

/-- Finite observations transfer along an iteration-preserving monad morphism. -/
theorem observed_iff (φ : ForspElgot.IterHom m SetM) (hm : Realizes raw h)
    (agree : (fun p st => φ.map (raw p st)) = Denotation.relational rel)
    (f : HasType S sig ws i o) (x : Stack S i) (w : W) (r : Effects.Reply A W) :
    Effects.Exec rules rel (.start ws x.val w) r ↔
      ∃ y, y ∈ₘ φ.map ((run rules b h f x).run w) ∧ r = reply y := by
  rw [← Denotation.mem_code rules rel ws ⟨x.val, w⟩, ← agree, ← Denotation.map_code,
    code_eq rules b hm f, ← bind_pure_comp, φ.map_bind, Elgot.Nondet.mem_bind_iff]
  simp only [φ.map_pure, Elgot.Nondet.mem_pure_iff]

/-- All and only finite relational executions, including the final world.
No determinism, finite branching or termination is required. -/
theorem exec_iff (hm : Realizes (Denotation.relational rel) p) (f : HasType S sig ws i o)
    (x : Stack S i) (w : W) (r : Effects.Reply A W) :
    Effects.Exec rules rel (.start ws x.val w) r ↔
      ∃ y, y ∈ₘ (run rules b p f x).run w ∧ r = reply y := by
  rw [← Denotation.mem_code rules rel ws ⟨x.val, w⟩, code_eq rules b hm f,
    ← bind_pure_comp, Elgot.Nondet.mem_bind_iff]
  simp only [Elgot.Nondet.mem_pure_iff]

/-- Open interaction-tree paths use the same observation and handler relation. -/
theorem tree_iff (hm : Realizes (Denotation.relational rel) p) (f : HasType S sig ws i o)
    (x : Stack S i) (w : W) (r : Effects.Reply A W) :
    Denotation.Returns rel (Denotation.tree rules (.start ws x.val w)) r ↔
      ∃ y, y ∈ₘ (run rules b p f x).run w ∧ r = reply y :=
  Denotation.returns_iff.trans (exec_iff rules b hm f x w r)

end Silmaril.Calculi.Forth.Premonoidal.Recursive
