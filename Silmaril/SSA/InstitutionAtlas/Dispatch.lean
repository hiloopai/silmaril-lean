module

public import Silmaril.SSA.LabelSyntax.Lexical.Thms
public import Silmaril.SSA.IndexedKrishnaswami.SSA
public import Silmaril.SSA.CalculusInstitution.IndexedAmbient

/-!
# Removing a switch that only reconstructs its input

Client of Neel Krishnaswami's lexical and ordinary SSA. Each alternative
can carry a different tuple. The producer can perform effects or loop.
-/

@[expose] public section

namespace Silmaril.SSA.InstitutionAtlas.Dispatch

open _root_.SSA _root_.SSA.Indexed
open Silmaril.SSA.CalculusInstitution CategoryTheory
open scoped Silmaril.SSA.LabelSyntax

variable {S : Sig} {Γ : Ctx S} {d : Dialect} {n : Nat}
    (f : Form d n) (A : Fin n → S.Ty) (producer : Expr d S .imp Γ (sum.fold A))

/-- Branch on the result and send the original tag and payload to exit zero. -/
def before : Region d S Γ [sum.fold A] :=
  .cases f A producer (fun i => .br .z (.tag f A i (.var .z)))

/-- Bind once, then jump. This is strict even for a singleton family. -/
def after : Rgn S Γ [sum.fold A] :=
  lexSSA% [] [out] { let x ← embed(producer.expand); br out(x) }

/-- Use the strict coproduct η law with a continuation that forwards its argument. -/
theorem eliminate : Rgn.Eqv (before f A producer).expand (after A producer) := by
  simpa only [before, after, Region.expand, Expr.expand, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure]
    using Lex.cases_eta (J := [sum.fold A]) A producer.expand (.br .z (.var .z))

/-- Compare well-formed graphs in the quotient by inherited region equality. -/
theorem flat_agree (target : Dialect) :
    Provable.graph (before f A producer).flat =
      Provable.graph (Region.quote target (after A producer)).flat := by
  rw [Provable.graph_flat, Provable.graph_flat, Provable.tree, Provable.tree, Region.expand_quote]
  exact Quotient.sound (eliminate f A producer)

/-- Keep the two distinct program operands in the finer expansion quotient. -/
noncomputable def rewrite : Equation (programs d).language S :=
  ⟨(Γ, [sum.fold A]), (Flat.split d).classOf (before f A producer).flat,
    (Flat.split d).classOf (Region.quote d (after A producer)).flat⟩

universe u v w i

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {H : Type i} (K : H → IndexedElgotFreyd.{w} V)
    {T : Indexed.Signature d} (link : S ⟶ Profile.expand T)

/-- Use the certificate in an ambient λ_lab institution. The local link may
identify symbols. The model category retains isomorphisms of effects. -/
theorem compiled_valid (M : Freyd.Model K (Profile.expand T)) :
    ((IndexedAmbient.labIsos K d).obj T).Sat M
      (IndexedAmbient.compile (S := T) ⟨S, link, rewrite f A producer⟩) := by
  rw [IndexedAmbient.sat_compile_iso K (Freyd.ModelIso.refl M)]
  exact (Freyd.restrict link M.interp).sound_lab ((Provable.graph_eq_iff _ _).mp (flat_agree f A producer d))

end Silmaril.SSA.InstitutionAtlas.Dispatch
