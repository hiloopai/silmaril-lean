module

import Silmaril.Logic.Lem.Indreln.Source.Chain.Nominal
import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Thms
import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Logic.Lem.Indreln.Source.Separate.Standard
import tests.lem.standard.Logical
meta import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Thms
meta import Silmaril.Logic.Lem.Indreln.Source.Chain.Nominal
meta import Silmaril.Logic.Lem.Standard.Thms
meta import Silmaril.Logic.Lem.Indreln.Source.Separate.Standard
meta import tests.lem.standard.Logical

/-! Compare the installed schemes with the pinned backend environments. -/

open Silmaril.Logic.Lem Elaboration Indreln.Source Recursion.Nominal

private def spelling {n} : Core.Ty n → String
  | .nat => "nat"
  | .list a => "(list " ++ spelling a ++ ")"
  | .arr a b => spelling a ++ " -> " ++ spelling b
  | .named c _ _ => if c.arity == 0 && c.numArity == 0 then String.intercalate "." (c.modulePath ++ [c.name])
      else "<applied>"
  | _ => "<unsupported>"

private def policy {t} (p : Standard.Prepared t) :=
  (Predicate.rules p.groups t).union
    ((Collect.rules p.groups t).union ((Mutual.rules p.groups t).union p.rules rfl) rfl) rfl

private def nominal {t} (p : Standard.Prepared t) : Elaboration.Adapter (policy p) p.types :=
  Predicate.extend p rfl (Collect.extend p rfl (Mutual.adapter p))

private theorem owns {t} (p : Standard.Prepared t) : Adapter.OwnsRelations (policy p) :=
  Adapter.OwnsRelations.predicate.union
    (Adapter.OwnsRelations.collect.union (Adapter.OwnsRelations.mutualRec.union p.ownsRelations rfl) rfl) rfl

private def run (t : Surface.Target) (f : Surface.File) (rest : List Surface.File)
    (count : Nat) : Check (List String) :=
  let start := f.decls.findIdx (·.span.start.line == 1476)
  (Chain.check f start count).bind fun original =>
  let pre := original.before.filter fun d =>
    let n := d.span.start.line
    n ≤ 304 || (count ≥ 4 && 1276 ≤ n && n ≤ 1321) || (count ≥ 5 && n == 1252)
  let focus := {f with decls := pre ++ original.groups}
  (Chain.check focus pre.length count).bind fun c =>
  let fs := c.file :: rest
  (Standard.prepare t fs (profile := Tests.Standard.mathematical t)).bind fun p =>
  (linkFilesWith _ _ (nominal p).hooks fs).bind fun d => do
    if on : selected t .all ∧ moduleName focus = some "Caml_typedef" then
      have _ := c.linked (owns p) d (.head _) on.2 on.1
      unless c.relations.map (·.name.val) == ["JdomEB", "JdomE", "Jlookup_EB", "Jidx_bound", "JTtps_kind"].take count do
        reject default "unexpected groups"
      c.clauses.mapM fun r => do
        let key := r.name.val ++ "_witness"
        let some ⟨sig, _⟩ := d.world.lookup ["Caml_typedef", key] | reject r.name.span "missing constructor"
        unless sig.arity == 0 do reject r.name.span "expected monomorphic constructor"
        return key ++ " : " ++ spelling sig.body
    else reject default "wrong selection or input"

private theorem occurs {d : Surface.Decl} {ds : List Surface.Decl} {path} (h : d ∈ ds) :
    Occurs d.val path ds path := by
  induction h with
  | head => cases d; exact .head
  | tail _ _ ih => exact .tail ih

-- These groups have no generated values. They can refer to preceding
-- predicates in guards, including the negated lookup under forall.
private def reductions (t : Surface.Target) (f : Surface.File) (rest : List Surface.File) : Check Unit :=
  let focus := {f with decls := f.decls.filter fun d =>
    let n := d.span.start.line
    n ≤ 304 || (1341 ≤ n && n ≤ 1470) || [410,447,3099,3129,3803,3822].contains n}
  let fs := focus :: rest
  (Standard.prepare t fs (profile := Tests.Standard.mathematical t)).bind fun p =>
  (linkFilesWith _ _ (nominal p).hooks fs).bind fun d => do
    if on : selected t .all ∧ moduleName focus = some "Caml_typedef" then
      let mut sites := []
      for item in focus.decls.attach do
        match eq : item.val.val with
        | .relations .all [r] rules =>
          have src : InSources fs ["Caml_typedef"] (.relations .all [r] rules) :=
            ⟨focus, .head _, _, on.2, eq ▸ occurs item.property⟩
          have _ := Adapter.source_relations (owns p) d src on.1
          unless (d.world.lookup ["Caml_typedef", r.name.val]).isSome do reject item.val.span "missing predicate"
          sites := sites ++ [(r.name.val, rules.length)]
        | _ => pure ()
      unless sites == [("Jfunval",4), ("JRuprim",5), ("JSlookup",2), ("JRstore",4)] do
        reject default "incomplete reduction groups"
    else reject default "wrong selection or input"

private def params : Surface.TypeNode → List Surface.Ty
  | .arrow a ⟨_, b⟩ => a :: params b
  | _ => []

-- Only the allocation pass receives these annotations. Every clause
-- of c.file comes from the original file with its original binders.
private def propose {f : Surface.File} (c : Chain.Run f)
    (hints : Surface.Rule → Option Surface.Ty) : Check Surface.File := do
  let cs ← c.clauses.mapM fun r => do
    let some a := hints r | reject r.name.span "missing proposed telescope"
    let as := params a.val
    unless as.length == r.binders.length do reject r.name.span "different field count"
    return {r with binders := (r.binders.zip as).map fun ((x, _),ty) => (x, some ty)}
  return {f with decls := c.before ++ [⟨c.declaration.span, .relations .all c.relations cs⟩]}

-- Probe only the installation reader on the issued jobs. The other
-- declarations and ordinary expressions need their own Whole contracts.
private def matchedCode {P A policy w js v} (R : @Reconstruction.Whole.Reader P A policy)
    (c : Code w js v) (hr : w.rules = policy) : List (Nat × Nat) :=
  match c with
  | .done _ => []
  | .defn _ _ _ _ tail | .claim _ tail => matchedCode R tail hr
  | .install (d := d) i _ tail =>
    let later := matchedCode R tail (i.extension.rules_eq.trans hr)
    if (R.install hr i).isSome then (d.span.start.line, (Reconstruction.Whole.operands d.val).length) :: later
    else later

private def matchedFiles {P A policy t reg w fs out v} (R : @Reconstruction.Whole.Reader P A policy)
    (c : Files t reg w fs out v) (hr : w.rules = policy) : List (Nat × Nat) :=
  match c with
  | .nil .. => []
  | .cons a tail =>
    (if a.name == "Caml_typedef" then matchedCode R a.code hr else []) ++
      matchedFiles R tail (a.code.extension.rules_eq.trans hr)

private def compare {r D inputs} (adapter : Elaboration.Adapter r D)
    (dev : DevelopmentWith r D inputs) (f table : Surface.File) (clients : List Surface.File) : Check Unit := do
  unless table.decls.length == 264 do reject default "incomplete table"
  let ns := (fileScope dev.exports dev.world f "Caml_typedef").visible.overlay (publicNames dev.exports)
  let checks := (f.decls.flatMap Chain.members).filterMap fun r => r.check.map (·.val)
  let mut matched := 0
  for d in table.decls do
    let .spec x _ ty := d.val | reject d.span "expected a symbol scheme"
    let expected ← signatureIn ns 256 ty
    let k := ["Caml_typedef", x.val]
    let some sym := dev.world.lookup k | reject d.span ("missing " ++ x.val)
    unless sym.1 == expected.val.scheme do reject d.span ("different scheme for " ++ x.val)
    if checks.contains x.val then
      let some shape := Shape.specification 256 expected.property | reject d.span ("unknown pinned grouping for " ++ x.val)
      unless Shape.sourceScheme dev.world ns k expected.val.scheme == some shape.val do
        reject d.span ("different checker grouping for " ++ x.val)
      matched := matched + 1
  unless matched == 38 do reject default "incomplete checker table"
  let observed ← (linkAfter adapter.hooks dev clients).map fun next =>
    fun x => (next.claims.filter (fun cl => cl.key.head? == some x)).map Claim.run
  if clients.any (fun c => moduleName c == some "Domain_client") then
    unless observed "Domain_client" == [true, true, true] do reject default "unexpected JdomE result"
  unless observed "Idxsub_client" == [true, true, true, false] do reject default "unexpected JTidxsub result"

private def sites {w js v} : Code w js v → List (Nat × List String × List String)
  | .done _ => []
  | .defn _ _ _ _ tail | .claim _ tail => sites tail
  | .install (d := d) _ _ tail =>
    if d.val matches .relations .. then
      (d.span.start.line, (Chain.members d).map (·.name.val), (Chain.rules d).map (·.name.val)) :: sites tail
    else sites tail

private def fileSites {t reg w fs out v} : Files t reg w fs out v → List (Nat × List String × List String)
  | .nil .. => []
  | .cons a tail =>
    (if a.name == "Caml_typedef" then sites a.code else []) ++ fileSites tail

-- For the domain client only. Decide equality with a nullary constructor
-- using its allocated discriminator. Any other comparison retains the
-- mathematical fallback. Codec.with_eqs proves this changes no value.
private def nearLiteral {α : Type} (a : α) (test : ∀ x, Decidable (x = a))
    (fallback : DecidableEq α) : DecidableEq α := fun x y =>
  letI := test x
  letI := test y
  if h : x = a then h.symm ▸ decidable_of_iff (y = a) eq_comm
  else if e : y = a then isFalse fun q => h (q.trans e)
  else fallback x y

private def nominalEq {t} (p : Separate.Prepared t) (a : Core.Ty 0) (ctor : String)
    (fallback : DecidableEq (@Core.Val 0 p.standard.types Fin.elim0 a)) :
    Option (DecidableEq (@Core.Val 0 p.standard.types Fin.elim0 a)) := do
  let _ := p.standard.types
  let ⟨g,i,c⟩ ← p.standard.groups.lookupCtor rfl ["Caml_typedef", ctor]
  let inst ← Datatype.Adapter.arguments? (g.law.head i) a
  let b := g.focus i c inst.sizes inst.args
  if h : b.self = a ∧ (b.group.layout b.index b.tag).arity = 0 then
    let M := b.law.model
    let inc : Pattern.Includes M M := ⟨Core.Hom.id _, rfl⟩
    let point := (b.useOp inc (.literal h.2)).value M Fin.elim0
    let test : Core.Val Fin.elim0 b.self → Bool := (b.useOp inc .test).value M Fin.elim0
    let dec := fun x => decidable_of_iff (test x = true) (b.literal inc Fin.elim0 h.2 x)
    return h.1 ▸ nearLiteral point dec (h.1.symm ▸ fallback)
  else none

private def argEq {t} (p : Separate.Prepared t) (a : Core.Ty 0) :
    DecidableEq (@Core.Val 0 p.standard.types Fin.elim0 a) :=
  match a with
  | .list x =>
    letI := argEq p x
    inferInstanceAs (DecidableEq (List (@Core.Val 0 p.standard.types Fin.elim0 x)))
  | ty =>
    let Q := p.supply.predicates
    let fallback := fun x y : @Core.Val 0 p.standard.types Fin.elim0 ty =>
      decidable_of_iff (Q.test x y = true) (Q.test_iff x y)
    ((nominalEq p ty "EB_tv" fallback) <|> (nominalEq p ty "Name_tv" fallback)).getD fallback

@[instance_reducible] private def domainEq {t} (p : Separate.Prepared t) : Indreln.Generation.EqualArgs p.standard.types p.family.sig Fin.elim0 :=
  fun i x y =>
    if ["JdomEB", "JdomE"].contains (p.family.member i).name then
      letI (j : Fin (p.family.sig i).arity) := argEq p ((p.family.sig i).types j)
      decidable_of_iff (∀ j, x j = y j) funext_iff.symm
    else p.codec.eqs i x y

private def separate (t : Surface.Target) (f table : Surface.File) (rest clients : List Surface.File)
    (fields : Surface.Rule → Option Surface.Ty) : Check (List Nat) :=
  let inputs := f :: rest
  let path := ["Caml_typedef"]
  (Separate.prepare t inputs path fields (Tests.Standard.mathematical t)).bind fun p =>
  let reductions := Mapped.extend (fun _ => 0) p.supply (fun s _ => s.path == path) fields (nominal p.standard)
  let codec := {p.codec with eqs := domainEq p}
  let adapter := Separate.extend codec p.supply.predicates fields reductions
  (linkFilesWith _ _ adapter.hooks inputs).bind fun dev => do
    let groups := f.decls.filter (fun d => d.val matches .relations ..)
    let expected := groups.map fun d =>
      (d.span.start.line, (Chain.members d).map (·.name.val), (Chain.rules d).map (·.name.val))
    unless groups.length == 46 && (groups.flatMap Chain.rules).length == 310 &&
        p.family.members.length == 38 && p.family.slots.length == 173 && fileSites dev.files == expected do
      reject default "missing or reordered separate relation installation"
    let reader := Separate.Coverage.combined (owns p.standard) (fun _ => 0) codec
    let positions := groups.map fun d => (d.span.start.line, (Reconstruction.Whole.operands d.val).length)
    unless matchedFiles reader dev.files rfl == positions && (positions.map Prod.snd).sum == 1306 do
      reject default "different separate installation positions or operand counts"
    compare adapter dev f table clients
    return (fileSites dev.files).map Prod.fst

private def complete (t : Surface.Target) (f table : Surface.File) (rest clients : List Surface.File)
    (fields : Surface.Rule → Option Surface.Ty) : Check Unit :=
  let start := f.decls.findIdx (·.span.start.line == 1476)
  (Chain.check f start 31).bind fun c =>
  (propose c fields).bind fun seed =>
  (Standard.prepare t (seed :: rest) (profile := Tests.Standard.mathematical t)).bind fun p =>
  match p.predicates?, p.results? with
  | some q, some r =>
    let supply : Mapped.Supply p.types := ⟨q, p.layouts, p.witnessFields, p.witnesses, r⟩
    let adapter := Mapped.extend (Chain.layer c.groups) supply
      (fun s _ => s.path == ["Caml_typedef"]) fields (nominal p)
    let inputs := c.file :: rest
    (linkFilesWith _ _ adapter.hooks inputs).bind fun dev => do
      if on : selected t .all ∧ moduleName f = some "Caml_typedef" ∧
          Mapped.hasNested c.relations c.clauses then
        have _ := Mapped.interval c (owns p) dev (.head _) on.2.1 on.1 on.2.2
        have _ := Mapped.Coverage.operands_eq c
        have _ := Mapped.Coverage.source_nested (owns p) dev (c.source (.head _) on.2.1) on.1 on.2.2
        let reader := Mapped.Coverage.Inputs.reader (owns p) (Chain.layer c.groups)
        unless matchedFiles reader dev.files rfl == [(1476,724), (2898,36), (2990,48)] do
          reject default "different mapped installation positions or operand counts"
        let combined := Mapped.Coverage.Inputs.combined (owns p) (Chain.layer c.groups)
        let positions := (c.declaration :: c.after).map fun x =>
          (x.span.start.line, (Reconstruction.Whole.operands x.val).length)
        unless matchedFiles combined dev.files rfl == positions && (positions.map Prod.snd).sum == 1306 do
          reject default "missing relation operands in combined coverage"
        let mut nested := []
        for item in c.file.decls.attach do
          if item.val.span.start.line ≥ 2898 then
            match hd : item.val.val with
            | .relations .all [rel] rules =>
              if generates [rel] then reject item.val.span "unexpected generated values"
              have src : InSources inputs ["Caml_typedef"] (.relations .all [rel] rules) :=
                ⟨c.file, .head _, _, on.2.1, hd ▸ occurs item.property⟩
              have _ := Mapped.source_relations (owns p) dev src on.1
              if hit : Mapped.hasNested [rel] rules then
                have _ := Mapped.Coverage.source_nested (owns p) dev src on.1 hit
                nested := nested ++ [rel.name.val]
            | _ => reject item.val.span "expected a reduction group"
        unless nested == ["JM_matchP", "JM_match"] && c.after.length == 15 &&
            c.clauses.length == 173 && (c.after.flatMap Chain.rules).length == 137 do
          reject default "incomplete relation interval"
        compare adapter dev f table clients
      else reject default "wrong selection or missing nested premise"
  | _, _ => reject default "missing predicate model or result codec"

public def main (args : List String) : IO Unit := do
  let size :: args := args | throw (IO.userError "expected group count and paths")
  let full := size == "--full" || size == "--separate"
  let paths := if full then args.drop 2 else args
  let ss ← paths.mapM fun (p : String) => do return (p, ← IO.FS.readFile p)
  let base :: rest ← IO.ofExcept (parseSources ss) | throw (IO.userError "missing root")
  unless rest.length == 17 do throw (IO.userError "expected all 17 imports")
  for (flag, t) in [("-hol", Surface.Target.hol), ("-isa", .isabelle)] do
    if full then
      let [table, hints] := args.take 2 | throw (IO.userError "expected tables")
      let read := fun (path : String) => do
        IO.ofExcept (Surface.parseFileNamed path (← IO.FS.readFile path))
      let inputs := ["idxsub.lem", "idxsub_client.lem"] ++ (if size == "--separate" then ["domain_client.lem"] else [])
      let clients ← inputs.mapM fun path => read ("tests/lem/indreln/" ++ path)
      let anns := (← read hints).decls.filterMap fun d => match d.val with
        | .spec x _ scheme => some (x.val, scheme.body)
        | _ => none
      unless anns.length == 310 do throw (IO.userError "incomplete binder proposals")
      let fields := fun r : Surface.Rule => anns.lookup r.name.val
      let schemes ← read table
      if size == "--separate" then
        let lines ← IO.ofExcept (separate t base schemes rest clients fields)
        IO.println (flag ++ " " ++ String.intercalate " " (lines.map toString))
      else
        IO.ofExcept (complete t base schemes rest clients fields)
        IO.println (flag ++ " 310 264")
    else
      let count := size.toNat!
      for row in ← IO.ofExcept (run t base rest count) do IO.println (flag ++ " " ++ row)
      if count ≥ 4 then IO.ofExcept (reductions t base rest)
