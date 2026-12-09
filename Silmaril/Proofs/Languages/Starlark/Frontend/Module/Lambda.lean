module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark.Frontend Silmaril.Languages.Starlark.Frontend.Module

theorem normalizesLambdaWith_iff (mode : PlacementMode) (outside : mode ≠ .lambdaGenerator)
    (outsideModule : mode ≠ .moduleGenerator) (span : Span) (positional : List LocatedParameter)
    (keywordOnly : Option LocatedKeywordOnly) (kwargs : Option LocatedKeywordCollector) (body : CallOperand)
    (out : Except Diagnostic LoweredPlacement) :
    NormalizesLambda positional keywordOnly kwargs body out ↔
      lowerPlacementWith mode (.lambda span positional keywordOnly kwargs body) = out := by
  rw [lowerPlacement_lambda mode span positional keywordOnly kwargs body outside outsideModule]
  constructor
  · intro h
    cases h <;> simp [lowerLambdaAt, *, bind, Except.bind, pure, Except.pure]
  · rintro rfl
    cases header : lowerLambdaHeader positional keywordOnly kwargs with
    | error error =>
      by_cases placement : error.kind = .unsupported .comprehensionPosition
      · cases staged : lowerPlacedLambdaHeader positional keywordOnly kwargs with
        | error failed => simpa [lowerLambdaAt, header, placement, staged, bind, Except.bind] using
            (NormalizesLambda.stagedHeaderError (body := body) header placement staged)
        | ok normalized =>
          cases loweredBody : lowerLambdaBody body with
          | error failed => simpa [lowerLambdaAt, header, placement, staged, loweredBody, bind, Except.bind] using
              (NormalizesLambda.stagedBodyError header placement staged loweredBody)
          | ok value => simpa [lowerLambdaAt, header, placement, staged, loweredBody, bind, Except.bind, pure, Except.pure] using
              (NormalizesLambda.emitStaged header placement staged loweredBody)
      · simpa [lowerLambdaAt, header, placement, bind, Except.bind] using
          (NormalizesLambda.headerError (body := body) header placement)
    | ok lowered =>
      obtain ⟨params, calls⟩ := lowered
      cases loweredBody : lowerLambdaBody body with
      | error error => simpa [lowerLambdaAt, header, loweredBody, bind, Except.bind] using
          (NormalizesLambda.bodyError header loweredBody)
      | ok value => simpa [lowerLambdaAt, header, loweredBody, bind, Except.bind, pure, Except.pure] using
          (NormalizesLambda.emit header loweredBody)

theorem lowerLambdaBody_of_ordinaryComprehension (span : Span) (head : ComprehensionHead CallOperand)
    (target : TargetPattern ⊕ CallOperand) (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand))
    (out : Silmaril.Languages.Starlark.Modules.Resolve.CompExpr × List ApplicationSpans)
    (normalized : lowerComprehension head target iterable clauses = .ok out) :
    lowerLambdaBody (.comprehension span head target iterable clauses) = .ok (.inr out.1, out.2) := by
  change lowerPlacementWith .lambdaBody (.comprehension span head target iterable clauses) = _
  have refusal : lowerOperand (.comprehension span head target iterable clauses) =
      .error ⟨.unsupported .comprehensionPosition, span⟩ := by rw [lowerOperand.eq_def] <;> rfl
  simp [lowerPlacementWith.eq_def, refusal, normalized, bind, Except.bind, pure, Except.pure]

theorem normalizesReusedGenerator_iff (site : ReusedGeneratorSite) (out : LoweredPlacement) :
    NormalizesReusedGenerator site out ↔ lowerReusedGenerator site = .ok out := by
  constructor
  · intro h
    cases h <;> simp [lowerReusedGenerator, *, bind, Except.bind, pure, Except.pure]
  · intro ran
    cases h : lowerLambdaHeader site.parameters site.keywordOnly site.kwargs with
    | error => simp [lowerReusedGenerator, h, bind, Except.bind] at ran
    | ok pair =>
      obtain ⟨header, calls⟩ := pair
      cases b : lowerOperand site.body with
      | error => simp [lowerReusedGenerator, h, b, bind, Except.bind] at ran
      | ok body =>
        cases s : lowerOperand site.second with
        | error => simp [lowerReusedGenerator, h, b, s, bind, Except.bind] at ran
        | ok second =>
          cases f : site.filters.mapM lowerOperand with
          | error => simp [lowerReusedGenerator, h, b, s, f, bind, Except.bind] at ran
          | ok filters =>
            cases v : lowerOperand site.first with
            | error => simp [lowerReusedGenerator, h, b, s, f, v, bind, Except.bind] at ran
            | ok first =>
              simp [lowerReusedGenerator, h, b, s, f, v, bind, Except.bind, pure, Except.pure] at ran
              subst out
              simpa [List.append_assoc] using NormalizesReusedGenerator.emit h b s f v

theorem lowerLambdaBody_reusedGenerator (span : Span) (head : ComprehensionHead CallOperand)
    (target : TargetPattern ⊕ CallOperand) (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand))
    (site : ReusedGeneratorSite) (error : Diagnostic)
    (ordinary : lowerComprehension head target iterable clauses = .error error)
    (recognized : reusedGeneratorSite? head target iterable clauses = some site) :
    lowerLambdaBody (.comprehension span head target iterable clauses) = lowerReusedGenerator site := by
  change lowerPlacementWith .lambdaBody (.comprehension span head target iterable clauses) = _
  have refusal : lowerOperand (.comprehension span head target iterable clauses) =
      .error ⟨.unsupported .comprehensionPosition, span⟩ := by rw [lowerOperand.eq_def] <;> rfl
  simp [lowerPlacementWith.eq_def, refusal, ordinary, recognized, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Starlark.Frontend.Module
