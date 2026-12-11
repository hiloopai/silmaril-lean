module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Defs
public import Silmaril.Logic.Lem.Development.Source.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Whole.LibrarySites.Meaning

/-! # Agreement of library type printers at their uses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites
open Core Elaboration Reconstruction Library
variable {P : Word.Profile} {D : TypeModel} {t : Surface.Target}
  {w v : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

/-- Reuse the word linker's check. On the two prover selections it
recognizes exactly the three independently specified forms. -/
theorem spelling_iff {c xs text args} (on : (wordToken t).isSome) :
    Word.typeRepOK t P c xs (.backend text args) = true ↔ Spelling P t c xs text args :=
  Proofs.spelling_iff on

theorem Spelling.interpretation {c xs text args} (h : Spelling P t c xs text args) (m : P.Realizes D) :
    ∀ ν, table P t text c.arity = some (D.interpret c ν) :=
  Proofs.interpretation h m

variable {K : Carriers} {a : Carrier P t s d pub}

/-- Necessary and sufficient local obligation for a different interpretation.
Agreement is required only on the printed operator. -/
theorem Carrier.agrees_iff (a : Carrier P t s d pub) (m : P.Realizes D) :
    a.Agrees K D ↔ K t a.token a.head.arity = table P t a.token a.head.arity :=
  ⟨fun h => (h (fun _ => 0)).trans (a.spelling.interpretation m _).symm,
   fun h ν => h.trans (a.spelling.interpretation m ν)⟩

theorem Carrier.Agrees.after (h : a.Agrees K w.types) (tail : Extension w v) :
    a.Agrees K v.types := by rw [tail.types_eq]; exact h

/-- Specialize the operator at arbitrary ordered type arguments, including
applications containing other nominal types and further substitutions. -/
theorem Carrier.Agrees.inst (h : a.Agrees K D) {n m} (ν : Fin a.head.numArity → Nat)
    (args : Fin a.head.arity → Ty n) (σ : Fin n → Ty m) (δ : TyEnv m) :
    letI := D
    (K t a.token a.head.arity).map (fun op => op (fun i => ((args i).subst σ).denote δ)) =
      some (((Ty.named a.head ν args).subst σ).denote δ) := by
  let _ := D
  rw [h ν, Option.map_some, Ty.denote_subst]
  simp only [Ty.denote, Ty.denote_subst]

theorem wordAt_width {name n text} (token : wordToken t = some text) (found : P.lookup name = some n) :
    wordAt (table P) t text n = some ⟨BitVec n, 0⟩ :=
  Proofs.wordAt_width token found

/-- No assumption on the rest of the foreign table. The two required
equalities can each be recovered from `Carrier.agrees_iff`. -/
theorem wordAt_transport {name n text} (token : wordToken t = some text) (found : P.lookup name = some n)
    (word : K t text 1 = table P t text 1) (width : K t (toString n) 0 = table P t (toString n) 0) :
    wordAt K t text n = some ⟨BitVec n, 0⟩ := by
  unfold wordAt
  rw [word, width]
  exact wordAt_width token found

theorem Header.empty (h : Header P t s f d pub) : Whole.operands d.val = [] :=
  Proofs.empty h

theorem Header.unchanged (h : Header P t s f d pub) : v = w := by cases h <;> rfl

/-- The issued step preserves every primitive assignment, even when
other parts of the development have open interpretation obligations. -/
theorem Header.bijective (h : Header P t s f d pub) (Q : Development.InstallPolicy) (C : Development.Contract w.frag) :
    Function.Bijective (Development.inclusion Q f C).reduct :=
  Development.no_install_bijective Q f C (by cases h <;> rfl)

/-- A type directive always supplies a witness. In particular a table
omitting its exact token cannot satisfy the law for this installation. -/
theorem carrier_at {x : Whole.Installation (contract P t) f s d pub} (hx : law P t K x)
    {dst id ps rhs} (e : d.val = .directive (.typeRep dst id ps rhs)) :
    ∃ a : Carrier P t s d pub, a.Agrees K w.types := by
  obtain ⟨a⟩ := Proofs.of_typeRep x.authorized.2 e
  exact ⟨a, hx.2 a⟩

def certificate (on : w.rules.map Rules.target = some t) (h : Header P t s f d pub) :
    Whole.Installation (contract P t) f s d pub where
  plan i := Fin.elim0 (Fin.cast (congrArg List.length h.empty) i)
  authorized := ⟨on, h⟩
  trees i := Fin.elim0 (Fin.cast (congrArg List.length h.empty) i)

theorem certified (x : Whole.Installation (contract P t) f s d pub) (m : P.Realizes w.types) :
    law P t (table P) x :=
  ⟨x.authorized.2.unchanged, fun a => a.spelling.interpretation m⟩

end Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites
