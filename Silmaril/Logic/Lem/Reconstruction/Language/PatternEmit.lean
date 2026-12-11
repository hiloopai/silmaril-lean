module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternEmitDefs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.PatternEmit

/-! # Implementing pattern steps from primitive observations and source hits -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns
open Core Elaboration Expression

variable {D : TypeModel} {O : @Pattern.Observations D} {ns : Namespace}
section
variable {F : Fragment} {M : @Model D F} {ps : List String} {δ : TyEnv ps.length} {ops : @Ops D _ δ}
    {sizes : List (String × Nat)} {values : List (Key × Scheme)} {notes : Notes} {l : Pattern.Locals ps.length}
    {a : Ty ps.length} {rows : Pattern.Expression.Rows} {R : Pattern.Resolver M ps.length}
    {A : Arms ns ps sizes l a rows values notes} {B : Pattern.Source.Arms R l a rows}

theorem Arms.hits_iff (h : A.Implements ops B) (ρ : Env δ l.ctx) (x : Val δ a) :
    A.Hits ops ρ x ↔ B.Hits δ ρ x :=
  Proofs.hits h ρ x

variable {q : Site ps} {n : Nat} {qs us : Fin n → Site ps} {p : Form ns ps sizes values notes q qs}

theorem Aligned.reindex {t : Pattern.Source.Form R q us} (h : Aligned ops p t) (eq : us = qs) :
    Aligned ops p (eq ▸ t) := by cases eq; exact h

theorem strict_iff {t : Pattern.Source.Form R q qs} (I : Inputs D)
    (h : ∀ δ, Aligned (I.ops δ).patterns p t) (bs : ∀ i, (qs i).Code F) :
    Pattern.Source.strict t bs ↔ ∀ δ, covered (I.ops δ).patterns p (fun i => (bs i).eval M δ) :=
  Proofs.strict I h bs

end

variable {w : World} {g : Store} {M : @Model D w.frag} {c : Demand}
    {R : Pattern.Resolver M c.params.length} {q : Site c.params} {n : Nat} {qs : Fin n → Site c.params}
    {p : Form ns c.params c.sizes g.values g.ordinary q qs} {t : Pattern.Source.Form R q qs}
    (I : Inputs D) (f : Symbols g w) (lists : Pattern.Includes M Lists.model)
    (bs : ∀ i, (qs i).Code w.frag)

/-- The value law holds even for partial patterns, with the common
designated point on a miss. -/
theorem agrees (h : ∀ δ, Aligned (I.ops δ).patterns p t) :
    Packet.agrees I M (Packet.pack f (step p t lists)) bs :=
  fun δ => (h δ).evaluation lists bs

/-- Pull the strict profile's test back to the source matcher.
`Pattern.Source.licensed` supplies the included profile's license. -/
theorem permitted (h : ∀ δ, Aligned (I.ops δ).patterns p t)
    (lic : Licensed w ns (Pattern.Source.code (R := R) lists) Pattern.Source.strict)
    (full : ∀ δ, covered (I.ops δ).patterns p (fun i => (bs i).eval M δ)) :
    Packet.permitted (Packet.pack f (step p t lists)) bs :=
  lic t bs ((strict_iff I h bs).mpr full)

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns
