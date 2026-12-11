module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Refute a generated comparison with a free function input

Each operand applies the observer to a saved result. Distinguish the
two results with the actual reader from the original indexed link. -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved.Observer

open Lem
open Lem.Datatype.Indexed.Ground.Client
open Indexed.Vine (original)
open HigherOrder (sw tw)
open scoped Lem.Shallow
set_option maxRecDepth 30000
attribute [local irreducible] original specialized Table.erase bud fallen ids
attribute [local irreducible] ToIsabelle.Variant.Indexed.Example.g ToIsabelle.Variant.Ground.Example.checked

noncomputable abbrev site := root.types ids.maps
def vars : Fin 1 → T := fun _ => .arr root .bool
noncomputable abbrev ctx := ids.context vars
def imported := [bud.binding ids (.arr .bool root), fallen.binding ids root]

theorem bty : Table.bud.type = .arr .bool site.dst := by apply of_decide_eq_true; lem_rfl
theorem fty : Table.fallen.type = site.dst := by apply of_decide_eq_true; lem_rfl

section
variable {F : Core.Fragment} (r s : Core.Ref F 0) (b : Bool)

/-- The Boolean selects an operand at syntax construction time.
Slot zero is a free observer. -/
def watchTree : Core.Linked F 0 1 :=
  .app (.var 0) (if b then .app (.global r) (.bool true) else .global s)

variable {a : Core.Ty 0} (hr : r.type = .arr .bool a) (hs : s.type = a)

def watch : Core.Term F (fun _ : Fin 1 => .arr a .bool) .bool :=
  .app (.var 0) (if b then .app (r.term hr) (.bool true) else s.term hs)

theorem watch_erase : (watch r s b hr hs).erase = watchTree r s b := by
  cases b <;> simp only [watch, watchTree, Bool.false_eq_true, ↓reduceIte, Core.Term.erase, Core.Ref.erase_term]

theorem watch_map {G : Core.Fragment} (f : Core.Hom F G) :
    (watchTree r s b).map f = watchTree (r.map f) (s.map f) b := by cases b <;> rfl

theorem watch_refs : Lem.ToHOL.refs (watch r s b hr hs) = [if b then r else s] := by
  have ref (u : Core.Ref F 0) (a : Core.Ty 0) {t : Core.Ty 0} (eq : u.type = t) :
      Lem.ToHOL.refs (u.term (Γ := fun _ : Fin 1 => .arr a .bool) eq) = [u] := by cases eq; rfl
  cases b <;> simp [watch, Lem.ToHOL.refs, ref]
end

def tree (b : Bool) := watchTree (bud.binding ids _).src (fallen.binding ids _).src b

noncomputable def src (b : Bool) : Core.Term sw.frag ctx.src .bool :=
  watch bud.src.ref fallen.src.ref b (Core.Ty.subst_id _) (Core.Ty.subst_id _)

noncomputable def dst (b : Bool) : Core.Term Table.frag ctx.dst .bool :=
  watch Table.bud Table.fallen b bty fty

theorem tree_eq (b : Bool) : (src b).erase = tree b :=
  (watch_erase ..).trans (congrArg₂ (fun r s => watchTree r s b) bud.src.published_eq.symm fallen.src.published_eq.symm)

def propose (b : Bool) := translate? ids imported vars (tree b)
theorem accepted_call (b : Bool) : (propose b).isSome := by cases b <;> lem_rfl
def output (b : Bool) := (propose b).get (accepted_call b)
def target (c : Bool) := watchTree (bud.binding ids _).dst (fallen.binding ids _).dst c
def check? (b c : Bool) := Client.operand? (output b) .bool (target c)

theorem target_eq (b : Bool) : (dst b).erase.map Table.erase = target b := by
  have u := Client.map_published bud (Cases.lookup Table.bud (.head _))
  have v := Client.map_published fallen (Cases.lookup Table.fallen (.tail _ (.tail _ (.head _))))
  exact (congrArg (Core.Linked.map Table.erase) (watch_erase Table.bud Table.fallen b bty fty)).trans
    ((watch_map ..).trans (congrArg₂ (fun r s => watchTree r s b) u v))

/-- The crossed proposals have the correct type and fail the syntax check. -/
theorem matched (b c : Bool) : (check? b c).isSome = (b == c) :=
  by cases b <;> cases c <;> lem_rfl

theorem actual (b : Bool) : Elaborates sw tw ctx .bool (src b).erase ((dst b).map Table.erase).erase :=
  Client.of_translation (output b) (a := .bool) ((matched b b).trans (beq_self_eq_true b))
    (tree_eq b) (target_eq b)

theorem uses : Lem.ToHOL.refs (dst true) ++ Lem.ToHOL.refs (dst false) = names :=
  congrArg₂ List.append (watch_refs Table.bud Table.fallen true bty fty)
    (watch_refs Table.bud Table.fallen false bty fty)

open Lem.Standard.VerifiedTargets.Emitted (Equation)
variable {O : TypeOps} (L : Library O) (K : KernelModel O)
  (std : @FromLem.Standard O tw.types L K.families)
  (base : ∀ r ∈ Cases.inputs, Table.ok L K r) (laws : Laws L K)
  (V : Family.Vocabulary 0)

attribute [local irreducible] rows names Table.budRow Table.fallenRow Cases.inputs
include laws in
private theorem holds : ∀ u ∈ (rows L).map (Client.Row.step std), u.holds := by
  simp only [List.forall_mem_map, Client.Row.step]; exact laws

include std base laws in
theorem transfer :
    (kernelRoom O).Sat (.mk K) (Client.comparison (Table.link L) (dst true) (dst false)).lower ↔
      (kernelRoom V.ops).Sat (.mk (Basic.induced V (src true) (src false) sw.runtime Fin.elim0).toKernel)
        (Basic.compareAt V (src true) (src false)).lower :=
  Client.elaborates_iff std V (Γ := ctx) (a := .bool) (rows := (rows L).map (Client.Row.step std))
    (src true) (src false) (dst true) (dst false) (actual true) (actual false)
    (Equation.check_subset (schedule L K std) (by rw [uses])) base (holds L K std laws)

noncomputable def observer : @Core.Env _ _ sw.types Fin.elim0 ctx.src :=
  fun _ => cast (by lem_rfl) (sw.runtime _ Indexed.Vine.before.read.symbol Fin.elim0)

theorem hit : run sw.runtime (src true) observer = true := by
  lem_show Indexed.Vine.hit.Holds
  exact Indexed.Vine.hit_holds

theorem miss : run sw.runtime (src false) observer = false := by
  lem_show Indexed.Vine.miss.claim.run = false
  exact Indexed.Vine.miss_false

private theorem uses_one (b : Bool) : Lem.ToHOL.refs (dst b) ⊆ names := by
  rw [← uses]; cases b
  · exact fun _ h => List.mem_append_right _ h
  · exact fun _ h => List.mem_append_left _ h

private theorem observed (b : Bool) : run sw.runtime (src b) (ctx.env (ctx.env.symm observer)) = b := by
  refine (congrArg (run sw.runtime (src b)) (ctx.env.apply_symm_apply observer)).trans ?_
  exact Bool.casesOn b miss hit

include std base laws in
/-- The actual indexed reader, transported as a function input,
returns opposite Booleans on the two named HOL4 operands. -/
theorem witness (b : Bool) {Δ} (v : Slots L ctx.dst Δ) (η : Env K.families (Δ.map (Fam.subst Fin.elim0)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst Fin.elim0)).denote (K.restrict (Table.sig L)) η)
      (ctx.env.symm observer i)) :
    ((translate (Table.link L) (dst b) v).subst Fin.elim0).denote (K.restrict (Table.sig L)) η = b := by
  have h := (laws_iff L K std base).mp laws
  exact (eq_of_heq (Client.value std (actual b).program (dst b) rfl
    (fun r hr => h r (uses_one b hr)) v (ctx.env.symm observer) η vars)).trans (observed b)

theorem source_refutes :
    ¬ (kernelRoom V.ops).Sat (.mk (Basic.induced V (src true) (src false) sw.runtime Fin.elim0).toKernel)
        (Basic.compareAt V (src true) (src false)).lower := by
  intro h
  have e := (Basic.kernel_compare_iff ..).mp h observer
  exact Bool.false_ne_true ((hit.symm.trans e).trans miss).symm

include std base laws in
theorem refutes : ¬ (kernelRoom O).Sat (.mk K) (Client.comparison (Table.link L) (dst true) (dst false)).lower := by
  obtain ⟨U⟩ := Family.vocabulary_exists 0
  exact (transfer L K std base laws U).not.mpr (source_refutes U)

/-- Keep the sign of the refutation as part of the compared native sentence. -/
noncomputable def negative : Sentence (Table.sig L) :=
  (Client.comparison (Table.link L) (dst true) (dst false)).eq (.bool false)

include std base laws in
theorem signed : (kernelRoom O).Sat (.mk K) (negative L).lower := by
  apply (sat_lower K _).mpr
  apply (Term.denote_eq_iff ..).mpr
  exact Bool.eq_false_iff.mpr ((sat_lower K _).not.mp (refutes L K std base laws))

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved.Observer
