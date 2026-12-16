module

public import Silmaril.SSA.AssertionPowerset.HeapRules.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.HeapRules.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.HeapTheory

open _root_.SSA SSA.SepAlg
variable (D : Data) [DecidableEq D.Loc] {L : D.sig.LTy}
    {p q : D.spec.Point L}

theorem front_run {f : Kind} {a : D.Input f} {k : D.Output f → D.spec.Point L}
    (h : Front D p f a k) : p.eval.1 = seq (D.spec.impl.eop f a) (fun x => (k x).eval.1) :=
  Proofs.front_run D h

theorem independent (f g : Kind) (a : D.Input f) (b : D.Input g)
    (e : (D.spec.contract f a).Ghost) (e' : (D.spec.contract g b).Ghost)
    (h : f.independent g) :
    Commutes (star ((D.spec.contract f a).pre e) ((D.spec.contract g b).pre e'))
      (D.spec.impl.eop f a) (D.spec.impl.eop g b) :=
  Proofs.independent D f g a b e e' h

theorem models [Infinite D.Loc] : D.spec.Models (Law D) :=
  Proofs.models D

theorem law_typing [Infinite D.Loc] {U F : Set D.State} {Q : Post D.State (D.spec.Exit L)}
    (h : Law D p q F) (hu : U ⊆ star F Set.univ) : p.der U Q ↔ q.der U Q :=
  Proofs.law_typing D h hu

theorem derive_law [Infinite D.Loc] {U F : Set D.State} {Q : Post D.State (D.spec.Exit L)}
    (h : Law D p q F) (hu : U ⊆ star F Set.univ) (hp : p.der U Q) :
    D.spec.EqDer (Law D) false false p q U Q :=
  Proofs.derive_law D h hu hp

/-- (M8) Pairwise syntactic independence suffices even for nested loops. -/
theorem regions {Γ Δ : Ctx D.sig} {M : D.sig.LTy} {P B : D.sig.CTy}
    {t : LTm D.sig Γ L P} {s : LTm D.sig Δ M B}
    {γ : D.spec.Env Γ} {δ : D.spec.Env Δ} {x : D.spec.Arg P} {y : D.spec.Arg B}
    {U V : Set D.State} {Q : Post D.State (D.spec.Exit L)} {R : Post D.State (D.spec.Exit M)}
    (dt : D.spec.Der true t γ x U Q) (ds : D.spec.Der true s δ y V R)
    (h : ∀ f ∈ Spec.uses t, ∀ g ∈ Spec.uses s, Kind.independent f g) :
    Commutes (star U V) (D.spec.run t γ x) (D.spec.run s δ y) :=
  Proofs.regions D dt ds h

/-- (C4) The four heap specifications discharge every primitive hypothesis. -/
theorem complete_with_heap_rules [Infinite D.Loc] {Γ : Ctx D.sig} {P : D.sig.CTy}
    {t s : LTm D.sig Γ L P} {U : D.spec.Refine Γ P} {Q : D.spec.Refine Γ (.lab L)} :
    D.spec.Proves (Law D) true t s U Q ↔ D.spec.Equivalent t s U Q :=
  Proofs.complete_with_heap_rules D

end Silmaril.SSA.AssertionPowerset.HeapTheory
