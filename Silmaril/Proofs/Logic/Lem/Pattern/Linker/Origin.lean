module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Proofs

open Core Elaboration

variable {P : Profile} {r : Rules} {D : TypeModel} {v : World}
  {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {e : Surface.ExprNode} {a : Ty ps.length} {code : Linked v.frag ps.length ls.length}

theorem annotation_fits {f : Frame} (lib : Imports f) (obs : @Observations f.types)
    {t : Surface.Ty} (h : letI := f.types; letI := obs; (lib.resolver ns ps obs).annotationAt? t a = some a) :
    Annotation.Fits ns ps t a := by
  let depth := t.span.stop.offset + 1
  change ((lowerTypeIn ns ps depth t).toOption.map Subtype.val <|>
    if (Annotation.check ns ps depth t a).isSome then some a else none) = some a at h
  cases g : (lowerTypeIn ns ps depth t).toOption with
  | some v =>
    rw [g] at h
    exact .inl (Option.some.inj h ▸ v.property)
  | none =>
    cases j : Annotation.check ns ps depth t a with
    | none => simp [g, j] at h
    | some ok => exact ok.down

theorem origin_in (h : Lowers v ns ps ls Γ e a code) (hr : v.rules = some r) (only : GovernedExpr P r e)
    (he : needsStep e) : Origin P v ns ps ls Γ e a code := by
  cases h with
  | adapter w f _ _ hw rule =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact (only.direct rule).elim
  | step w f _ t cs hw rule children =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact ⟨w, f, t, cs, rfl, only.children rule, children⟩
  | lam _ dom _ =>
    obtain ⟨_, _, eq, _⟩ := dom
    exact nomatch he.symm.trans eq
  | letIn eq _ _ => exact nomatch he.symm.trans eq
  | _ => cases he

private theorem enclosed_term (h : Lowers v ns ps ls Γ e a code) (hr : v.rules = some r)
    (only : ∀ {node}, Encloses node → GovernedExpr P r node) (he : Encloses e) :
    ∃ u : Term v.frag Γ a, u.erase = code ∧ EnclosedOrigin P v ns ps ls e u := by
  induction h with
  | adapter w f _ _ hw rule =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact ((only he).direct rule).elim
  | step w f _ t cs hw rule children _ =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact ⟨t.map f.hom, rfl, .here ⟨w, f, t, cs, rfl, (only he).children rule, children⟩⟩
  | lam hd dom _ ih =>
    cases he with
    | here hn =>
      obtain ⟨_, _, eq, _⟩ := dom
      exact nomatch hn.symm.trans eq
    | lam hn =>
      obtain ⟨u, rfl, spec⟩ := ih hn
      exact ⟨.lam u, rfl, .lam hd dom spec⟩
  | letIn eq _ _ _ _ => cases he with | here hn => exact nomatch hn.symm.trans eq
  | paren _ ih => cases he with
    | here hn => cases hn
    | paren hn => exact (ih hn).imp fun _ hu => ⟨hu.1, .paren hu.2⟩
  | block _ ih => cases he with
    | here hn => cases hn
    | block hn => exact (ih hn).imp fun _ hu => ⟨hu.1, .block hu.2⟩
  | typed hat _ ih => cases he with
    | here hn => cases hn
    | typed hn => exact (ih hn).imp fun _ hu => ⟨hu.1, .typed hat hu.2⟩
  | _ => cases he with | here hn => cases hn

theorem enclosed_origin {u : Term v.frag Γ a} (h : Lowers v ns ps ls Γ e a u.erase)
    (hr : v.rules = some r) (only : ∀ {node}, Encloses node → GovernedExpr P r node)
    (he : Encloses e) : EnclosedOrigin P v ns ps ls e u := by
  obtain ⟨t, eq, spec⟩ := enclosed_term h hr only he
  exact Term.erase_injective eq ▸ spec

private theorem agreesAt {s : Scheme} {D : TypeModel} (h : v.types = D)
    (c : v.frag.Const s) (u : Body v.frag s)
    (eq : ∀ δ, v.runtimeAt h s c δ = @Term.value _ D _ _ (v.runtimeAt h) u δ) :
    ∀ δ, v.runtime s c δ = @Term.value _ v.types _ _ v.runtime u δ := by
  cases h
  exact eq

theorem definition_origin {k spec rhs} (h : Defines v k ns spec rhs) (hr : v.rules = some r)
    (only : ∀ {node}, Encloses node → GovernedExpr P r node) (he : Encloses rhs.val) :
    ∃ (sig : Signature) (b : SavedBody v.runtime v.lookup k),
      (∀ s ∈ spec, s = sig) ∧ b.scheme = sig.scheme ∧ EnclosedOrigin P v ns sig.params [] rhs.val b.term := by
  obtain ⟨sig, w, u, f, c, admitted, _, _, lowers, found, eq, _⟩ := h
  have agrees := agreesAt f.types_eq c (u.map f.hom) (fun δ => by
    let _ := w.types
    simp only [Term.value, Term.eval_map, f.runtime_reduct]
    exact eq δ)
  refine ⟨sig, ⟨sig.scheme, c, found, u.map f.hom, agrees⟩, ?_, rfl, enclosed_origin lowers hr only he⟩
  intro s hs
  cases hs
  rcases admitted with yes | ⟨no, _⟩
  · exact yes
  · cases no

theorem declaration_after {w z : World} {s : Scope} {d : Surface.Decl} {p : Publication}
    {c : Premise w.frag ps} (h : declaration P w.frame s d p v.frame c) (f : Extension v z) :
    declaration P w.frame s d p z.frame c := by
  obtain ⟨lib, ev, src, rhs, hl, hd, a, pat, hp, u, hr, hg, ht, pub, hc, binds⟩ := h
  exact ⟨lib, ev, src, rhs, hl, f.types_eq.trans hd, a, pat, hp, u, hr, hg, ht, pub, hc, binds.map f⟩

theorem source_bindings_in {inputs : List Surface.File} (b : DevelopmentWith r D inputs)
    {k : Key} {ts : Surface.Targets} {binding : Surface.Binding Surface.Expr}
    (occ : InSources inputs k (.value (.plain ts binding))) (on : selected r.target ts = true)
    (pattern : bindingRhs binding = none) (only : Governed P r (.value (.plain ts binding))) :
    SourceBindings P b.world k (.value (.plain ts binding)) := by
  rcases b.defined occ on with ⟨_, _, _, _, h, _⟩ | ⟨s, span, p, path, ok, w, i, f, fresh, _⟩
  · exact nomatch pattern.symm.trans h
  obtain ⟨q, policy, rule⟩ := i.justified
  have eq : q = r :=
    Option.some.inj (policy.symm.trans ((i.extension.comp f).rules_eq.symm.trans b.files.extension.rules_eq))
  subst q
  rcases rule with bad | ⟨cs, checked, children⟩
  · exact (only.direct bad).elim
  obtain ⟨c, rfl, spec⟩ := only.children checked
  have rhs : Justified w s.visible c.child := children _ (.head _)
  refine ⟨w, i.extension.comp f, s, span, p, c, path, ok, fun x hx => (fresh x hx).1,
    rhs, ?_, declaration_after spec f⟩
  rw [Term.erase_map]
  exact Lowers.map (i.extension.comp f) rhs

end Silmaril.Logic.Lem.Pattern.Linker.Proofs
