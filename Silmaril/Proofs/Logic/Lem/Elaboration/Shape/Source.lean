module

public import Silmaril.Logic.Lem.Elaboration.Shape.Expression
public import Silmaril.Logic.Lem.Elaboration.Layout.Defs
import Silmaril.Proofs.Logic.Lem.Elaboration.Shape.Lookup

public section
namespace Silmaril.Logic.Lem.Elaboration.Shape.Proofs
open Core (Ty Ctx)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {δ : Locals Γ} {k : Ty ps.length}

theorem annotation_tuple {ts : List Surface.Ty} (amb : ¬ TupleShape.clear k) :
    TypeOf ns ps (.tuple ts) k ↔
      2 ≤ ts.length ∧ ∃ ks : Fin ts.length → Ty ps.length,
        k = TupleShape.tuple (List.ofFn ks) ∧ ∀ i, TypeOf ns ps (ts.get i).val (ks i) := by
  constructor
  · intro h
    cases h with
    | clear _ hc => exact (amb hc).elim
    | tuple ks hn hs => exact ⟨hn, ks, rfl, hs⟩
  · rintro ⟨hn, ks, rfl, hs⟩
    exact .tuple ks hn hs

theorem expression_tuple {es : List Surface.Expr} (amb : ¬ TupleShape.clear k) :
    Grouping w ns ps ls Γ δ (.tuple es) k ↔
      2 ≤ es.length ∧ ∃ ks : Fin es.length → Ty ps.length,
        k = TupleShape.tuple (List.ofFn ks) ∧ ∀ i, Grouping w ns ps ls Γ δ (es.get i).val (ks i) := by
  constructor
  · intro h
    cases h with
    | clear hc => exact (amb hc).elim
    | tuple ks hn hs => exact ⟨hn, ks, rfl, hs⟩
  · rintro ⟨hn, ks, rfl, hs⟩
    exact .tuple ks hn hs

theorem local_key {p : Surface.Path} {i : Fin ls.length}
    (shadow : ls.finIdxOf? p.root.val = some i) (amb : ¬ TupleShape.clear k) :
    Grouping w ns ps ls Γ δ (.ident p) k ↔
      p.rest = [] ∧ ∃ x, δ i = some x ∧ k = x.val := by
  constructor
  · intro h
    cases h with
    | clear hc => exact (amb hc).elim
    | localKey hl hp hx =>
      cases Option.some.inj (hl.symm.trans shadow)
      exact ⟨hp, _, hx, rfl⟩
    | globalKey _ hl _ _ _ _ => simp [shadow] at hl
  · rintro ⟨hp, x, hx, rfl⟩
    exact .localKey shadow hp hx

theorem promised {t s out x ascii src b} (h : Action t s (.spec x ascii src) out [])
    (hk : out.promisedKey x.val = some b) :
    ∃ env sig, (env = s.visible ∨ env = .mk [] [] []) ∧ SpecifiesIn env src sig ∧
      ∃ key : Scheme sig.scheme, TypeOf env sig.params src.body.val key.val ∧ b = ⟨sig.scheme, key⟩ := by
  cases h with
  | inactive ha => cases ha
  | spec _ _ hs shape =>
    rw [specified] at hk
    cases shape with
    | none => cases hk
    | some z => exact ⟨_, _, .inr rfl, hs, z.val, z.property, (Option.some.inj hk).symm⟩
  | scopedSpec _ _ _ hs shape =>
    rw [specified] at hk
    cases shape with
    | none => cases hk
    | some z => exact ⟨_, _, .inl rfl, hs, z.val, z.property, (Option.some.inj hk).symm⟩

theorem priority {α} (x a y b : Option α) :
    ((x <|> y.map (fun z => a.getD z)) <|> (a <|> b)) = ((x <|> a) <|> (y <|> b)) := by
  cases x <;> cases a <;> cases y <;> rfl

end Silmaril.Logic.Lem.Elaboration.Shape.Proofs
