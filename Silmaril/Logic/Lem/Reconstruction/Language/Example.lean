module

public import Silmaril.Logic.Lem.Reconstruction.Language.Example.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Typing the inline body before publication and reading the imported identity -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Example
open Core Elaboration
open Examples (client path src key sig span)
open scoped Shallow

theorem template : Directives.Linker.TemplateAt .hol before decl.val key (some "flag") 0 value :=
  .binding (x := ⟨span lib 11 15, "flag"⟩) (.inline rfl) rfl (.local (by decide)) rfl rfl

def plan : Plan decl := Settings.single sig.params (.start sig.result)

def installed : Installed .hol {} before decl pub store where
  plan := plan
  header := .settings (.template (src := value) sig (.start sig.result) template rfl
    ⟨.nil, Nat.zero_le _⟩ .here (.fresh rfl ⟨rfl, rfl, rfl, rfl⟩ (.inl rfl) rfl))
  terms := Fin.cases (fun _ => ⟨.bool, trivial⟩) fun i => i.elim0

def supplier : FileTree selection [] {} lib first store where
  boundary := ⟨by lem_rfl, rfl, by decide +kernel⟩
  block := .step (xs := first.jobs) (ys := []) decl
    (.install rfl rfl rfl (by lem_rfl) rfl (fun h => Bool.noConfusion h) rfl)
    (.install rfl rfl) (.done (.done rfl rfl rfl))
  trace := .cons (.install installed) (.nil store)

theorem resolves : opened.visible.Resolves (components path) key :=
  .child (m := first.finalScope.exports) rfl (by lem_rfl) (.value (by lem_rfl))

def flag : Ref store.frag 0 := ⟨sig.scheme, ⟨key, by lem_rfl⟩, Fin.elim0⟩

def test : (matrix [] ⟨[], Fin.elim0⟩).Term store opened.visible src.val :=
  ⟨.global (ps := []) (ls := []) (Γ := Fin.elim0) (p := path) flag rfl resolves (store.symbol flag.sym), trivial⟩

def consumer : FileTree selection reg store client second store where
  boundary := ⟨by lem_rfl, by lem_rfl, by decide +kernel⟩
  block := .step (u := opened) (xs := []) (ys := second.jobs) (client.decls[0]'(by decide))
    (.modules (.cons (.child (by lem_rfl) (.here first.finalScope.exports)) .nil)) .modules
    (.step (xs := second.jobs) (ys := []) (client.decls[1]'(by decide))
      (.claim (x := ⟨span client 18 22, "seen"⟩) rfl (by decide)) (.claim rfl) (.done (.done rfl rfl rfl)))
  trace := .cons (.claim (ds := ⟨[], Fin.elim0⟩) (.written .closed .nil) rfl test) (.nil store)

def linked : Language.Development selection [] {} exports store :=
  ⟨sources.val, [lib, client], List.Perm.swap .., .cons supplier (.cons consumer (.nil _ _))⟩

theorem parsed : Parses selection [] {} [("client.lem", "import Dep assert seen : Dep.flag"),
    ("dep.lem", "let inline flag = true")] exports store :=
  ⟨sources.val, sources.property, linked_iff.mpr ⟨linked, rfl⟩⟩

theorem required : (exports.lookup "Client").map Interface.requires = some ["Dep"] ∧
    opened.visible.Resolves (components path) key ∧ store.known key sig.scheme :=
  ⟨by lem_rfl, resolves, by lem_rfl⟩

theorem missing (g u : Store) (b : Outline) : ¬ FileTyped selection [] g client b u :=
  fun h => (by decide +kernel : ¬ Ready [] client) h.1.ready

end Silmaril.Logic.Lem.Reconstruction.Language.Example
