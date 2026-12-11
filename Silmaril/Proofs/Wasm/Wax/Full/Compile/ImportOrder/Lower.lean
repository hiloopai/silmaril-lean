module

public import Silmaril.Wasm.Wax.Full.Compile.ImportOrder.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder.Stage

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Compile.ImportOrder
open Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Elab

variable (g : String) (xs : List Row)

/-- The zero initializer reduces in any registry configuration in either field pass. -/
private theorem pass (C : FieldCtx) (E : ModuleEnv) (fr : List (String × String × Bool))
    (cd : Bool) (hc : C.cfg = configWith fr cd) (hf : C.opts.collectForms = false)
    (ho : C.opts.owners = none) :
    (lowerFields C (source g xs) { env := E }).map (fun t => (t.out, t.name)) =
      .ok (defined g :: block (grouped C xs) xs, none) := by
  let s : FieldState :=
    { env := { E with globals := E.globals ++ [(g, false, .i32)] }
      defined := [((g, false, .i32), C.path)]
      out := [defined g], prov := [.leaf C.run] }
  have hz : lowerLocatedRec ((source g xs).head (by simp [source])) { env := E } C = .ok s := by
    simp only [source, List.head_cons, Located.noLoc, lowerLocatedRec, lowerField,
      hc, hf, ho]
    with_unfolding_all rfl
  unfold lowerFields
  change (lowerFieldsRec ((source g xs).head (by simp [source]) :: [sourceBlock xs]) _ _).map _ = _
  rw [lowerFieldsRec, hz]
  exact lowerBlock xs C s

private abbrev Col := List (String × SubType) × ModuleEnv

private theorem collectRows (s : Col)
    (f : ImportDecl → Col → Except String (ForInStep Col))
    (h : ∀ r t, f (decl r).desc t =
      .ok (.yield (t.1, { t.2 with globals := t.2.globals ++ [(r.name, false, .i32)] }))) :
    forIn ((xs.map decl).map (·.desc)) s f = .ok
      (s.1, { s.2 with globals := s.2.globals ++ xs.map fun r => (r.name, false, .i32) }) := by
  induction xs generalizing s with
  | nil => simp; rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.forIn_cons, h]
    simp only [bind, Except.bind, ih]
    simp

private def importsEnv : ModuleEnv :=
  { types := [("<string>", stringType)], recGroups := [["<string>"]]
    globals := xs.map fun r => (r.name, false, .i32) }

private theorem collect : collectEnv (source g xs) =
    .ok ([("<string>", stringType)], importsEnv xs) := by
  simp only [collectEnv, source, sourceBlock, Located.noLoc, List.forIn_cons, List.forIn_nil,
    pure_bind]
  rw [collectRows xs] <;> intros <;> with_unfolding_all rfl

private theorem noDup (ns : List String) (h : ns.Nodup) : Check.checkModule.dup ns = none := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    simp [Check.checkModule.dup, hn, ih ht]

private abbrev Seen := List String × List String

private theorem checkRows (s : Seen)
    (f : Located ImportDecl → Seen → Except String (ForInStep Seen))
    (h : ∀ r t, f (decl r) t =
      .ok (.yield (t.1 ++ (if r.visible then [r.name] else []), t.2))) :
    forIn (xs.map decl) s f =
      .ok (s.1 ++ (xs.filter Row.visible).map Row.name, s.2) := by
  induction xs generalizing s with
  | nil => simp; rfl
  | cons x xs ih =>
    rw [List.map_cons, List.forIn_cons, h]
    simp only [bind, Except.bind, ih]
    cases hv : x.visible <;> simp [hv]

/-- The checker handles singleton blocks separately from its loop over larger blocks. -/
private theorem checked (h : (xs.map Row.name ++ [g]).Nodup) :
    Check.checkModule (source g xs) = .ok () := by
  have hs : Check.declaredSigs (source g xs) = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x with | mk n v => cases v <;> exact ih (List.nodup_cons.mp h).2
  have hd : Check.checkModule.dup (g :: (xs.filter Row.visible).map Row.name) = none := by
    apply noDup
    have hn : (g :: xs.map Row.name).Nodup := by
      obtain ⟨ht, _, hx⟩ := List.nodup_append.mp h
      exact List.nodup_cons.mpr ⟨fun hg => hx g hg g (by simp) rfl, ht⟩
    exact hn.sublist (((List.filter_sublist (p := Row.visible)).map Row.name).cons_cons g)
  have ht : Check.checkTypeNames (source g xs) = .ok () := by with_unfolding_all rfl
  have ha : Check.checkAttrs (Check.allowedAttrs (source g xs |>.head (by simp [source])).desc)
      [⟨"export", none, none, .dummy⟩] = .ok () := by with_unfolding_all rfl
  have hb : Check.checkAttrs (Check.importAttrs (.global false .i32))
      [⟨"export", none, none, .dummy⟩] true = .ok () := by with_unfolding_all rfl
  have he (n : String) : exports n [⟨"export", none, none, .dummy⟩] = .ok [n] := by
    with_unfolding_all rfl
  have hn : ([⟨"export", none, none, .dummy⟩] : List Attribute).any (·.name == "start") = false := rfl
  unfold Check.checkModule
  rw [ht, hs]
  simp only [source, List.head_cons, Located.noLoc] at ha
  cases xs with
  | nil => with_unfolding_all rfl
  | cons x xs =>
    cases xs with
    | nil =>
      obtain ⟨n, v⟩ := x
      cases v
      · with_unfolding_all rfl
      · change Check.checkModule.dup [g, n] = none at hd
        simp only [source, sourceBlock, Located.noLoc, List.map_cons, List.map_nil, decl,
          List.forIn_cons, List.forIn_nil, ha, hb, he, ↓reduceIte,
          bind, Except.bind, pure, Except.pure, List.nil_append, List.cons_append, hn, Bool.false_eq_true, hd]
        with_unfolding_all rfl
    | cons y ys =>
      simp only [source, sourceBlock, Located.noLoc, List.map_cons,
        List.forIn_cons (α := Located (ModuleField Loc)), List.forIn_nil,
        ha, he, bind, Except.bind, pure, Except.pure]
      rw [← List.map_cons, ← List.map_cons, checkRows]
      · simp only [List.nil_append, List.cons_append, hd]
        with_unfolding_all rfl
      · rintro ⟨_, v⟩ t; cases v <;> with_unfolding_all rfl

private theorem features (off cd : Bool) : Check.checkFeatures (source g xs) false off cd = .ok () := by
  have hu : Check.usesCustomDescriptors (source g xs) = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  simp [Check.checkFeatures, hu]
  rfl

private theorem emptyFields (c : Bool) {α : Type} (f : Target.Text.ModuleField → List α)
      (hd : f (defined g) = [])
      (hs : ∀ x, f (single x) = []) (he : ∀ x, f (sibling x) = [])
      (hg : f (group xs) = []) : (defined g :: block c xs).flatMap f = [] := by
  cases c <;> simp [block, hd, hs, hg]
  rintro _ x _ _ rfl; exact he x

private theorem noExtra (c : Bool) (r : String → String) (sigs : List (String × FuncType))
    (d : Bool) : synthesizedFields r sigs (defined g :: block c xs) d = [] := by
  unfold synthesizedFields
  rw [emptyFields] <;> try { intros; with_unfolding_all rfl }
  rw [emptyFields] <;> intros <;> with_unfolding_all rfl

private theorem passResult {C : FieldCtx} {E : ModuleEnv} {fr : List (String × String × Bool)}
    {cd : Bool} {p : Except String FieldState} (hp : lowerFields C (source g xs) { env := E } = p)
    (hc : C.cfg = configWith fr cd) (hf : C.opts.collectForms = false)
    (ho : C.opts.owners = none) :
    ∃ s, p = .ok s ∧
      s.out = defined g :: block (grouped C xs) xs ∧ s.name = none := by
  subst p
  have hp := pass g xs C E fr cd hc hf ho
  cases hh : lowerFields C (source g xs) { env := E } with
  | error e => rw [hh] at hp; contradiction
  | ok s => rw [hh] at hp; exact ⟨s, rfl, Prod.mk.inj (Except.ok.inj hp)⟩

private theorem okBind {a b : Type} (x : a) (f : a → Except String b) :
    (Except.ok x >>= f) = f x := rfl

public theorem lower (c : Bool) (fs : List (Feature × Bool)) (h : (xs.map Row.name ++ [g]).Nodup) :
    lowerModule (source g xs) { compactImports := c, features := fs } =
      .ok (staged (c && decide (xs.length ≥ 2)) g xs) := by
  have hex : expandSplices (source g xs) = .ok (source g xs) := by with_unfolding_all rfl
  have hf : flattenConditionals (source g xs) = source g xs := by with_unfolding_all rfl
  unfold lowerModule lowerModuleProv lowerModuleAll
  simp only [hex, okBind, checked g xs h, hf, collect]
  have hdecl : declaresCustomDescriptors (source g xs) = false := by with_unfolding_all rfl
  have hcompact : DeclaredFeatures.checkCompactImports (source g xs) fs = .ok () := by
    with_unfolding_all rfl
  have hflag : DeclaredFeatures.compactImportsOn (source g xs) c = c := by
    cases c <;> with_unfolding_all rfl
  simp only [hdecl, features, okBind, hcompact, hflag, pure_bind]
  generalize hp : lowerFields _ _ _ = p
  obtain ⟨pre, rfl, _, _⟩ := passResult g xs hp rfl rfl rfl
  rw [okBind]
  generalize hs : lowerFields _ _ _ = s
  obtain ⟨st, rfl, hout, hname⟩ := passResult g xs hs rfl rfl rfl
  change st.out = defined g :: block (c && decide (xs.length ≥ 2)) xs at hout
  have hann : featureAnnotations (source g xs) = .ok [] := by with_unfolding_all rfl
  simp only [okBind, hout, hname, noExtra, List.append_nil, hann, reorder]
  rw [emptyFields] <;> intros <;> with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportOrder
