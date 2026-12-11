module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternEmit
public import Silmaril.Logic.Lem.Pattern.Number.Thms
public import Silmaril.Logic.Lem.Reconstruction.Language.Qualified.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Language.RetentionDefs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.PatternNumber

/-! # Realizing a numeric pattern by the selected library projections -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns
open Core Elaboration

variable {F : Fragment} {n : Nat} {a b : Ty n} {notes : Notes} {ns : Namespace}
    {D : TypeModel} {δ : TyEnv n} {M : @Model D F} {f : Hom (Number.fragment notes) F}
    {data : Hom Data.fragment F}

section
variable {ps outer : List String} {sizes : List (String × Nat)} {values : List (Key × Scheme)}
    {t : Ty ps.length} {s : Surface.Span} (u : Number.Methods notes ns t)

@[expose] def Binds.number {raw k} : Binds ns ps sizes ⟨s, .lit (.num raw k)⟩ t [] outer values notes :=
  ⟨_, .number u, fun _ => rfl, .nil⟩

@[expose] def Binds.shifted {x k} : Binds ns ps sizes ⟨s, .add x k⟩ t [(x.val, t)] outer values notes :=
  ⟨_, .shifted u, by intro l; unfold Tree.shifted; split <;> rfl, by simp⟩
end

namespace Number

section
variable {g g' : Store} {w z : World}

/-- Read the designated interpretation at the canonical key and
exact scheme. The fallback is unreachable for registered factories. -/
@[expose] def table (z : World) (M : @Model D z.frag) : Model names := fun s k =>
  match z.lookup k with
  | none => fun δ => (s.body.denote δ).point
  | some ⟨a, t⟩ => if eq : a = s then M s (eq ▸ t) else fun δ => (s.body.denote δ).point

theorem table_at (M : @Model D z.frag) {s k} {t : z.frag.Const s} (eq : z.lookup k = some ⟨s, t⟩) :
    table z M s k = M s t := by
  simp [table, eq]

/-- One table for the last world gives the same dictionary values
at all earlier lexical sites of the link. -/
theorem table_after (s : Symbols g w) (e : Extension w z) (M : @Model D z.frag) :
    (s.read (M.reduct e.hom)).qualified.reduct (slots g) = (table z M).reduct keys := by
  funext a x
  cases x with
  | mk k p seen => exact (table_at M (e.lookup (s.fits _ (.factory k p seen)))).symm

theorem agrees_of_table (s : Symbols g w) (e : Extension w z) (M : @Model D z.frag)
    (obs : Qualified.Observe D) (read : ∀ {m} (η : TyEnv m), (obs η).factories = table z M)
    {k p} (h : (k, p) ∈ (Qualified.inventory g).context.factories) :
    Qualified.FactoryAgrees obs (s.read (M.reduct e.hom)).qualified h := by
  intro m η; rw [read η]
  exact (congrFun (congrFun (table_after s e M) _) (.mk k p h)).symm

theorem agrees_retained {A : Valuation D g} {B : Valuation D g'} (keep : A.Retains B)
    {obs : Qualified.Observe D} {k p} {h : (k, p) ∈ (Qualified.inventory g).context.factories}
    (h' : (k, p) ∈ (Qualified.inventory g').context.factories)
    (law : Qualified.FactoryAgrees obs A.qualified h) : Qualified.FactoryAgrees obs B.qualified h' :=
  fun η => (law η).trans (keep.qualified .factory)

end

/-- The ordered dictionaries and the three projected terms satisfy
the same certificate used by the linked pattern resolver. -/
theorem Methods.selected {g : Store} {w : World} (s : Symbols g w)
    {base : TypeModel} {hd : w.types = Library.Scalar.types base}
    (u : Methods g.ordinary ns a) (lib : Library.Adapter.Imports base w hd) (k : Nat) :
    letI := Library.Scalar.types base
    Pattern.Number.Selected lib (context g.ordinary) ns k
      (u.code ((slots g).comp s.qualified) w.data ((Library.Scalar.payload k).map lib.scalar.hom)) :=
  Proofs.selected s u lib k

/-- Each registered factory has its designated interpretation at its
own builder scheme. No law of the projected method is assumed. -/
theorem Method.eval {path key} {v : Valid notes} (u : Method v path key a b) {A : @Model D names}
    (hf : M.reduct f = A.reduct keys) (hd : M.reduct data = Data.model) :
    (u.code f data).value M δ = u.value A δ :=
  Proofs.eval u hf hd

variable {ops : @Ops D n δ} {k : Nat} (u : Methods notes ns a)
    {payload : Pattern.Closed F (Library.Scalar.numeral : Ty n)}

theorem Methods.converted (hf : M.reduct f = ops.factories.reduct keys) (hd : M.reduct data = Data.model)
    (hv : payload.value M δ = ops.numeral k) :
    (u.code f data payload).numeral.value M δ = u.threshold ops k :=
  congr (u.convert.eval (δ := δ) hf hd) hv

end Number

variable {O : @Pattern.Observations D} {ops : @Ops D n δ} {k : Nat} (u : Number.Methods notes ns a)

/-- A converted numeral pattern also needs a certified equality test
on the scrutinee type. -/
theorem Implements.number (c : Pattern.Constant M a) (h : c.value.value M δ = u.threshold ops k) :
    Implements ops (.via (.number u k) .wild) c.pat :=
  .via (by intro x y; simp only [Pattern.Shape.rel, Part.rel, h]) .wild

/-- Once the projections and the raw numeral are realized, the
threshold check and the newly bound value follow from compilation. -/
theorem Implements.shifted (P : Pattern.Includes M Pattern.Primitives.model) (x : String)
    {payload : Pattern.Closed F (Library.Scalar.numeral : Ty n)}
    (hf : M.reduct f = ops.factories.reduct Number.keys) (hd : M.reduct data = Data.model)
    (hv : payload.value M δ = ops.numeral k) :
    Implements ops (.shifted u k x)
      (if k = 0 then .bind x else (u.code f data payload).offset.pat P x) :=
  Number.Proofs.shifted u P _ x (u.converted hf hd hv) (u.le.eval hf hd) (u.sub.eval hf hd)

/-- A positive offset tests the converted threshold against the
input, then subtracts the threshold from that same input. -/
theorem Tree.shifted_succ (x : String) (l : Pattern.Locals n) (y : Val δ a) (ρ : Env δ l.ctx)
    (σ : Env δ (l.ctx.push a)) :
    (Tree.shifted u (k+1) x).Matches ops y l ρ σ ↔
      u.le.value ops.factories δ (u.threshold ops (k+1)) y = true ∧
        ρ.push (u.sub.value ops.factories δ y (u.threshold ops (k+1))) = σ := by
  simp [Tree.shifted, Tree.Matches, Tree.scope, Part.rel, Literal.value]

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns
