module

public import Silmaril.Logic.Hoare.Fragment.Evaluation

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

open Algebra CategoryTheory

namespace Interpretation

variable {P : Program} [Algebra P] [Lawful P] (M : Interpretation P)
  (agrees : ∀ {i o} {a b : P.Code i o}, Lawful.equiv.r a b → M.eval a = M.eval b)
  {i j : P.Input} {o : P.Output}

include agrees in
theorem respects_of_eval : Respects M.logic :=
  ⟨fun e => M.partial_iff_eval_eq (agrees e) _ _, fun e => M.must_iff_eval_eq (agrees e) _⟩

/-- Evaluate equivalence classes. The supplied direction suffices,
even if distinct classes have the same denotation. -/
def denoteClass : Hom i o → (Kernel.program M.State M.Escape).Code (out i) o :=
  Quotient.lift M.denote fun _ _ e => congrArg Kernel.mk (agrees e)

@[simp] theorem denoteClass_ofCode (a : P.Code i o) :
    M.denoteClass agrees (ofCode a) = M.denote a := rfl

section
variable [Respects M.logic]

def classRefinement : Transport.Refinement (quotientLogic M.logic)
    (Kernel.semantics M.State M.Escape).logic where
  input := out (P := P)
  output := id
  code := M.denoteClass agrees
  pre p := p
  post q := q
  pre_mono := fun h => h
  post_mono := fun h => h
  mapPartial {_ _ _ c _} := Quotient.inductionOn c (fun _ h => h)
  mapTotal {_ _ _ c _} := Quotient.inductionOn c (fun _ h => h)

theorem classRefinement_exact : Transport.Exact (M.classRefinement agrees) where
  reflectPartial {_ _ _ c _} := Quotient.inductionOn c (fun _ h => h)
  reflectTotal {_ _ _ c _} := Quotient.inductionOn c (fun _ h => h)

/-- Factoring through the quotient gives the same maps on indices,
code and assertions as direct evaluation. -/
theorem refinement_factor :
    (quotientRefinement M.logic).comp (M.classRefinement agrees) = M.refinement := rfl

/-- Progress is preserved and reflected even without a valid partial judgment. -/
theorem must_denoteClass (p : M.logic.Pre i) (c : Hom i o) :
    (Kernel.semantics M.State M.Escape).logic.must p (M.denoteClass agrees c) ↔
      (quotientLogic M.logic).must p c :=
  Quotient.inductionOn c fun _ => Iff.rfl

theorem wlp_denoteClass (c : Hom i o) (q : M.Post i o) :
    wlp (Kernel.semantics M.State M.Escape).logic (M.denoteClass agrees c) q =
      wlp (quotientLogic M.logic) c q :=
  Quotient.inductionOn c fun _ => rfl

theorem wp_denoteClass (c : Hom i o) (q : M.Post i o) :
    wp (Kernel.semantics M.State M.Escape).logic (M.denoteClass agrees c) q =
      wp (quotientLogic M.logic) c q :=
  Quotient.inductionOn c fun _ => rfl

end

variable [Compositional M]

theorem denoteClass_comp (a : Hom i (out j)) (b : Hom j o) :
    M.denoteClass agrees (comp a b) = seq (M.denoteClass agrees a) (M.denoteClass agrees b) :=
  Quotient.inductionOn₂ a b fun _ _ => M.denote_seq _ _

/-- Evaluate composable fragments without adding an instance to
either language's input type. -/
def functor : Boundary P ⥤ Boundary (Kernel.program M.State M.Escape) where
  obj i := ⟨out i.entry⟩
  map a := ofCode (M.denoteClass agrees a)
  map_id i := congrArg ofCode (M.denote_skip i.entry)
  map_comp a b := congrArg ofCode (M.denoteClass_comp agrees a b)

theorem faithful
    (reflect : ∀ {i j : P.Input} {a b : P.Code i (out j)},
      M.eval a = M.eval b → Lawful.equiv.r a b) :
    (M.functor agrees).Faithful where
  map_injective {_ _ a b} :=
    Quotient.inductionOn₂ a b fun _ _ e => Quotient.sound (reflect (Quotient.exact e))

/-- Faithfulness only tests output interfaces that can enter another fragment. -/
theorem faithful_iff :
    (M.functor agrees).Faithful ↔ ∀ {i j : P.Input} {a b : P.Code i (out j)},
      M.eval a = M.eval b → Lawful.equiv.r a b :=
  ⟨fun h {i j a b} e => Quotient.exact (h.map_injective (X := ⟨i⟩) (Y := ⟨j⟩)
    (a₁ := ofCode a) (a₂ := ofCode b) (Quotient.sound e)), M.faithful agrees⟩

end Interpretation

end Silmaril.Logic.Hoare.Fragment
