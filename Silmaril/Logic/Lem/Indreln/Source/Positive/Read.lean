module

public import Silmaril.Logic.Lem.Indreln.Source.Positive.Batch
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Check a clause proposal against every original operand -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Positive
open Core Reconstruction.Expression
open Elaboration (World Namespace Scope Publication)

def inScope {d l n} {F : Fragment} {a : Ty n} {Γ : Ctx n d} (h : d = l)
    (b : Term F Γ a) : Term F (h ▸ Γ) a := by cases h; exact b

theorem toCore_inScope {d l n} {F : Fragment} {a : Ty n} {Γ : Ctx n d} (h : d = l)
    (b : Term F Γ a) : toCore h (inScope h b) = b := by cases h; rfl

variable {w : World} {ns : Namespace} {ps : List String} {ms : List Surface.Relation}
  {rs : List Surface.Rule} {σ : Signature ps.length ms.length}
  {ann : Surface.TypeNode → Ty ps.length → Prop} {X : Forms ps}
  {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
  (check : ∀ (t : Surface.Ty) a, Option (PLift (ann t.val a)))
  (read : Read.Reader w ns code ok)

def checkAnnotation? (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty)
    (a : Ty ps.length) : Option (PLift (Elaboration.TypeIn ns ps t.val a)) := do
  let ⟨b, hb⟩ ← (Elaboration.lowerTypeIn ns ps fuel t).toOption
  if h : b = a then some ⟨h ▸ hb⟩ else none

def checkLocal? (a : Ty ps.length) : (opt : Option Surface.Ty) → Option (PLift (∀ t, opt = some t → ann t.val a))
  | none => some ⟨fun _ h => nomatch h⟩
  | some t => (check t a).map fun h => ⟨fun _ eq => Option.some.inj eq ▸ h.down⟩

/-- A proposal supplies types and terms, never new syntax. The reader
checks children recursively and proves syntactic equality on emission. -/
def readRuleAt? (b : Inputs ps.length) (r : Surface.Rule) (v : Indreln.Positive.Clause w.frag σ b.tel) :
    Option {u : RuleTree w ns ps ms σ ann X r b // u.Meets code ok ∧ u.emit code = v} :=
  match v with
  | ⟨⟨n, Γ⟩, p, ⟨i, args⟩⟩ =>
    if hn : n = (localNames r).length then by
      subst n
      exact do
        if h : (b.names ms r).Nodup ∧ r.relation.val = memberNames ms i ∧ r.args.length = (σ i).arity then
          let hs ← Read.children? fun j => (checkLocal? check (Γ j) (annotation r j)).map ULift.up
          let prem ← read (b.names ms r) (b.ctx σ Γ) r.premise.val (inScope (b.width ms r) p)
          let vs ← Read.children? fun j => read (b.names ms r) (b.ctx σ Γ)
            (r.args.get (j.cast h.2.2.symm)).val (inScope (b.width ms r) (args j))
          let u : RuleTree w ns ps ms σ ann X r b :=
            ⟨Γ, h.1, fun j => (hs j).down.down, i, h.2.1, h.2.2, prem.tree, fun j => (vs j).tree⟩
          have hp := (congrArg (toCore (b.width ms r)) prem.emits).trans (toCore_inScope _ p)
          have hv := fun j => (congrArg (toCore (b.width ms r)) (vs j).emits).trans (toCore_inScope _ (args j))
          return ⟨u, ⟨prem.meets, fun j => (vs j).meets⟩,
            congr (congrArg (Indreln.Positive.Clause.mk ⟨_, Γ⟩) hp)
              (congrArg (Atom.mk i) (funext hv))⟩
        else none
    else none

def readGroupAt? (b : Inputs ps.length) (vs : Fin rs.length → Indreln.Positive.Clause w.frag σ b.tel) :
    Option {g : Group w ns ps ms rs σ ann X code b // g.Meets ok ∧ g.clauses = List.ofFn vs} := do
  if h : ms ≠ [] ∧ (ms.map (·.name.val)).Nodup ∧ (rs.map (·.name.val)).Nodup then
    let us ← Read.children? fun k => readRuleAt? check read b (rs.get k) (vs k)
    if covers : ∀ i, ∃ k, (us k).val.member = i then
      return ⟨⟨h.1, h.2.1, h.2.2, fun k => (us k).val, covers⟩, fun k => (us k).property.1,
        congrArg List.ofFn (funext fun k => (us k).property.2)⟩
    else none
  else none

def readRule? (r : Surface.Rule) (v : Indreln.Positive.Clause w.frag σ) :
    Option {u : RuleTree w ns ps ms σ ann X r // u.Meets code ok ∧ u.emit code = v} :=
  readRuleAt? check read .empty r v

def readGroup? (vs : Fin rs.length → Indreln.Positive.Clause w.frag σ) :
    Option {g : Group w ns ps ms rs σ ann X code // g.Meets ok ∧ g.clauses = List.ofFn vs} :=
  readGroupAt? check read .empty vs

/-- A reusable monotonicity proof for proposed Core clauses. Nothing
about the source is trusted here. -/
structure Proposal (w : World) (ps : List String) (members rules : Nat) where
  sig : Signature ps.length members
  clauses : Fin rules → Indreln.Positive.Clause w.frag sig
  mono : letI := w.types; ∀ δ, Monotone (Indreln.Positive.consequences w.runtime δ (List.ofFn clauses))

variable {T : TypeModel} {L : Dialect T} {t : Surface.Target} {s : Scope}
  {d : Surface.Decl} {ts : Surface.Targets} {pub : Publication}

/-- Check an ordinary batch, including the actual publication, pending
signatures, annotations and fresh keys. Size families can use `readGroup?`
directly with their own annotation checker. -/
def Proposal.check? (v : Proposal w ps ms.length rs.length)
    (ht : w.types = T) (src : d.val = .relations ts ms rs)
    {emit : Handler (L.forms w.frame s.visible ps) (Site.Code w.frag)}
    {ready : Condition (L.forms w.frame s.visible ps) w.frag}
    (go : Read.Reader w s.visible emit ready)
    (law : letI := w.types; ∀ δ, Realizes w.runtime δ emit ready (L.value w.frame ht s.visible ps δ))
    (fuel := 256) :
    Option {b : Batch L t w s d pub // HEq b.sig v.sig ∧ HEq b.group.clauses (List.ofFn v.clauses)} := do
  if h : Elaboration.selected t ts ∧ generates ms = false ∧ pub = Adapter.publication s ms rs ∧ ps.Nodup then
    let check := checkAnnotation? s.visible ps fuel
    let hs ← Read.children? fun i => (do
      let r := ms.get i
      let a := predicateTypes v.sig i
      if params : Elaboration.parameters r.scheme.quant = some ps then
        let ⟨ty⟩ ← check r.scheme.body a
        return (⟨⟨params, ty⟩⟩ : PLift (Header (Adapter.environment s) ps r (v.sig i)))
      else none).map ULift.up
    if fits : ∀ i, FitsSpec s (memberNames ms i) ⟨ps.length, predicateTypes v.sig i⟩ then
      if fresh : ∀ i, (w.lookup (s.key (memberNames ms i))).isNone ∧
          (w.familyAt (s.key (memberNames ms i))).isNone then
        let ⟨g, meets, exactCode⟩ ← readGroup? check go v.clauses
        let b : Batch L t w s d pub :=
          ⟨ht, ts, ms, rs, src, h.1, h.2.1, h.2.2.1, ps, h.2.2.2, v.sig, fun i => (hs i).down.down, fits,
            fun i => ⟨Option.isNone_iff_eq_none.mp (fresh i).1, Option.isNone_iff_eq_none.mp (fresh i).2⟩,
            emit, ready, g, meets, law, exactCode.symm ▸ v.mono⟩
        return ⟨b, HEq.rfl, heq_of_eq exactCode⟩
      else none
    else none
  else none

end Silmaril.Logic.Lem.Indreln.Source.Positive
