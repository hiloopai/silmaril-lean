module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Conversions
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

/-! # Certify the polymorphic laws without bounding the element type or the sets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws
open Core Elaboration Literals Equations Choice
open Standard.VerifiedTargets.Emitted.Comparison (match?)

variable {w : World} {L : LogicLib w} {Q : Full w} {k : Codec w} {e : Structural L Q}
  {atKey : Key} {f : SetEqual L Q e} (g : Factory L Q f atKey) (on : w.rules.isSome)
  {D : TypeModel} (j : Carriers D)

include on in
theorem subsetEq_valid (s : Symbol w .subset) (sl : Realized .subset j.subset w.frame) :
    (subsetEq L Q g s).holds (Development.runtime w) :=
  Proofs.subsetEq_valid L Q g on j s sl

theorem subsetDef_valid (s : Symbol w .subset) (sl : Realized .subset j.subset w.frame)
    (m : Symbol w .member) (ml : Realized .member (Schemas.member j) w.frame)
    (cmp : Closed w (Basic.cmpTy .bool)) (C : Recursion.Ranked.Equality w cmp) :
    (subsetDef L Q s m cmp).holds (Development.runtime w) :=
  Proofs.subsetDef_valid L Q j s sl m ml cmp C

include on in
theorem filterEmpty_valid (h : Carriers w.types) (F : Filter L k Q) :
    (filterEmpty L Q k g F).holds (Development.runtime w) :=
  Proofs.filterEmpty_valid L Q k h g on F

include on in
theorem filterInsert_valid (F : Filter L k Q) (i : Symbol w .insert) (law : Realized .insert j.insert w.frame) :
    (filterInsert L Q k g F i).holds (Development.runtime w) :=
  Proofs.filterInsert_valid L Q k g on j F i law

variable (u : Symbol w .size) (ok : ∃ off, Realized .size (j.size off) w.frame)
    (cmp : Closed w (Basic.cmpTy .nat)) (C : Recursion.Ranked.Equality w cmp) (n : Closed w .nat)

include ok C on in
theorem nullSize_valid (no : Null L Q k g) (N : value n = (0 : Nat)) :
    (nullSize L Q k g u cmp n no).holds (Development.runtime w) :=
  Proofs.nullSize_valid L Q k g on j u ok cmp C n no N

include ok C in
theorem singletonSize_valid (s : One L k Q) (N : value n = (1 : Nat)) :
    (singletonSize L Q k u cmp n s).holds (Development.runtime w) :=
  Proofs.singletonSize_valid L Q k j u ok cmp C n s N

/-- Propose a method or numeral at ground type. The final comparison
checks its reverse instantiation in the original polymorphic sentence. -/
def ground? {arity d : Nat} : Core.Linked w.frag arity d → Option (Raw w)
  | .global r => some (.global ⟨r.scheme, r.sym, fun i => (r.args i).subst (fun _ => .nat)⟩)
  | .app f x => do return .app (← ground? f) (← ground? x)
  | _ => none

def operands? {arity d : Nat} (a : Ty 0) (x : Core.Linked w.frag arity d) :
    Option (Closed w (Basic.cmpTy a) × Option (Closed w a)) :=
  match x with
  | .lam _ b => operands? a b
  | .app f y =>
    let head := do
      let .app op _ := f | none
      let cmp ← (← ground? op).check Fin.elim0 (Basic.cmpTy a)
      return (cmp, (ground? y).bind (·.check Fin.elim0 a))
    head <|> operands? a f <|> operands? a y
  | _ => none

/-- Basic_classes has a specific Eq bool instance with equiv in its
first field. Reduced imports may use full structural equality. -/
def boolEquality? (L : LogicLib w) (op : Closed w (Basic.cmpTy .bool)) :
    Option (PLift (Recursion.Ranked.Equality w op)) :=
  letI := w.types
  Recursion.Ranked.equality w on 6 op <|> show Option (PLift (Recursion.Ranked.Equality w op)) from
    Enumeration.through? (a := Basic.cmpTy .bool) on
      (P := fun f => ∀ x y : Bool, f x y = true ↔ x = y) (fun u => do
        let ⟨eq⟩ ← Enumeration.sameValue? u (L.binary .equiv)
        return ⟨fun x y => by
          erw [eq]
          exact (Sugar.eval_binary L Fin.elim0 _ .equiv x y).trans Bool.eq_iff_iff.symm⟩) 4 op

inductive Site where
  | subsetEq | subsetDef | filterEmpty | filterInsert | nullSize | singletonSize

def Site.key : Site → Key
  | .subsetEq => ["Set","isSubsetOf_eq"]
  | .subsetDef => ["Set","isSubsetOf_def"]
  | .filterEmpty => ["Set","filter_emp"]
  | .filterInsert => ["Set","filter_insert"]
  | .nullSize => ["Set","null_size"]
  | .singletonSize => ["Set","null_singleton"]

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (imports : Imports p b) (part : Component p.rules r p.types)

include imports in
theorem size_import (hit : b.files.jobs.any (installs .size)) :
    ∃ off, Realized .size (p.carriers.size off) b.world.frame := Enumeration.Proofs.sizes imports hit

include imports in
theorem insert_import (hit : b.files.jobs.any (installs .insert)) :
    Realized .insert p.carriers.insert b.world.frame := Schemas.Proofs.insert_slot imports hit

include imports in
theorem member_import (hit : b.files.jobs.any (installs .member)) :
    Realized .member (Schemas.member p.carriers) b.world.frame := Schemas.Proofs.membership imports hit

include imports in
theorem subset_import (hit : b.files.jobs.any (installs .subset)) :
    Realized .subset p.carriers.subset b.world.frame := Schemas.Proofs.subset imports hit

def rule? (s : Site) (q : Sentence b.world.frag) : Option (Valid b.world) := do
  let L := logic p b
  let k := codec p b part
  let _ := b.world.types
  let on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let Q ← full? b.world Basic.Op.structural.key
  let e ← match? Basic.Op.structural.key (Basic.structural L Q)
  let f ← method? ["Set","setEqual"] (setBody L Q e)
  let g ← match? (← factoryKey? b.world) (factory L Q f)
  match s with
  | .subsetEq =>
    let z ← symbol? b.world .subset
    if hit : b.files.jobs.any (installs .subset) then
      return ⟨_, subsetEq_valid g on p.carriers z (subset_import b imports hit)⟩
    else none
  | .subsetDef =>
    let z ← symbol? b.world .subset
    let m ← symbol? b.world .member
    let (op,_) ← operands? .bool q.body.erase
    let ⟨law⟩ ← boolEquality? on L op
    if hit : b.files.jobs.any (installs .subset) ∧ b.files.jobs.any (installs .member) then
      return ⟨subsetDef L Q z m op, subsetDef_valid p.carriers z (subset_import b imports hit.1)
        m (member_import b imports hit.2) op law⟩
    else none
  | .filterEmpty =>
    let F ← match? ["Set","filter"] (filtering L k Q)
    return ⟨_, filterEmpty_valid g on (b.files.extension.types_eq.symm ▸ p.carriers) F⟩
  | .filterInsert =>
    let F ← match? ["Set","filter"] (filtering L k Q)
    let i ← symbol? b.world .insert
    if hit : b.files.jobs.any (installs .insert) then
      return ⟨_, filterInsert_valid g on p.carriers F i (insert_import b imports hit)⟩
    else none
  | .nullSize | .singletonSize =>
    let u ← symbol? b.world .size
    let (op,some n) ← operands? .nat q.body.erase | none
    let ⟨law⟩ ← Recursion.Ranked.equality b.world on 6 op
    let a ← Enumeration.number? on (Enumeration.scalars p b part) [0,1] n
    if hit : b.files.jobs.any (installs .size) then
      have size := size_import b imports hit
      if zero : a.val = 0 then
        guard (s matches .nullSize)
        let no ← match? ["Set","null"] (nullBody L Q k g)
        return ⟨_, nullSize_valid g on p.carriers u size op law n no (a.property.trans zero)⟩
      else if single : a.val = 1 then
        guard (s matches .singletonSize)
        let x ← match? ["Set","singleton"] (one L k Q)
        return ⟨_, singletonSize_valid p.carriers u size op law n x (a.property.trans single)⟩
      else none
    else none

def prove? (s : Site) : Option (Certificate b s.key) :=
  certify? b s.key (rule? b imports part s)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws
