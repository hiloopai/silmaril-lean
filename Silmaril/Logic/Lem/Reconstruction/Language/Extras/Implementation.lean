module

public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.ImplementationDefs
public import Silmaril.Logic.Lem.Reconstruction.Language.Emission
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Extras.Implementation

/-! # Realization by field observations and recursive Lem binder expansions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras
open Core Expression
open Sugar.Source (applyT MonadInfo)

variable {F : Fragment} {D : TypeModel} {M : Model F} {g : Store} {ns : Elaboration.Namespace}
    {ps : List String} {sizes : List (String × Nat)} {δ : TyEnv ps.length}

theorem Records.realizes (v : @Inputs D _ δ) (emit : Handler (Records ns ps) (Site.Code F)) :
    Realizes M δ emit (fun op cs => op.Implements v M cs (emit op cs))
      (Records.meaning v.patterns.field v.records) :=
  fun _ _ law => Proofs.records law

section
variable [O : @Pattern.Observations D] (L : Sugar.Library M) {ops : @Patterns.Ops D _ δ}

/-- Evaluate the domain before extending the environment. Pattern
misses contribute no element, and every successful list occurrence
contributes one segment in order. -/
theorem Ranges.evaluation {l seen bs q n} {qs : Fin n → Site ps}
    {s : Ranges g ns ps sizes l seen bs q qs} {cs : Children F qs} {e : Sugar.Expr M l q.inner}
    (sets : ∀ a e p, q = .image a e p → Sugar.Sets.Realizes D)
    (h : s.Implements ops cs e) (ρ : Env δ l.ctx) :
    (e.lower L).eval M δ ρ = q.read δ (s.value ops (fun i => (cs i).eval M δ) ρ) :=
  Proofs.ranges L sets h ρ

/-- The resolved module's bind sees the recursively interpreted
continuation. Only the refutable alternative needs a completion. -/
theorem Lines.evaluation {m : MonadInfo g.frag} {f : Hom g.frag F} {l bs n b result} {qs : Fin n → Site ps}
    {s : Lines g ns ps sizes m.t b result l bs qs} {cs : Children F qs}
    {e : Sugar.Expr M l (applyT m.t b)} (h : s.Implements ops f m cs e) (ρ : Env δ l.ctx) :
    (e.lower L).eval M δ ρ = s.value (M.reduct f) ops m (fun i => (cs i).eval M δ) ρ :=
  Proofs.lines L h ρ

theorem Binders.realizes (f : Hom g.frag F) (emit : Handler (Binders g ns ps sizes) (Site.Code F)) :
    Realizes M δ emit (fun op cs => op.Implements ops f L cs (emit op cs)) (Binders.meaning (M.reduct f) ops) :=
  fun _ _ law => Proofs.binders L law

end

variable {w : Elaboration.World} {c : Demand} {q : Site c.params} {n : Nat} {qs : Fin n → Site c.params}

def Records.step (op : Records ns c.params q qs) (build : Children w.frag qs → q.Code w.frag) :
    Step w (c.forms g ns) q qs :=
  ⟨.inr (.inl (.inr (.inl op))), build⟩

def Binders.step (op : Binders g ns c.params c.sizes q qs) (build : Children w.frag qs → q.Code w.frag) :
    Step w (c.forms g ns) q qs :=
  ⟨.inr (.inl (.inr (.inr op))), build⟩

variable (f : Symbols g w) {I : Language.Inputs D} {M : @Model D w.frag}
    {cs : Children w.frag qs} {build : Children w.frag qs → q.Code w.frag}

/-- Only the implementation at the chosen children needs the laws. -/
theorem Records.agrees {op : Records ns c.params q qs}
    (h : ∀ δ, op.Implements (I.ops δ) M cs (build cs)) :
    Packet.agrees I M (Packet.pack f (op.step build)) cs :=
  fun δ => Proofs.records (h δ)

theorem Binders.agrees [O : @Pattern.Observations D] (L : Sugar.Library M)
    {op : Binders g ns c.params c.sizes q qs}
    (h : ∀ δ, op.Implements (I.ops δ).patterns f.plain L cs (build cs)) :
    Packet.agrees I M (Packet.pack f (op.step build)) cs :=
  fun δ => Proofs.binders L (h δ)

end Silmaril.Logic.Lem.Reconstruction.Language.Extras
