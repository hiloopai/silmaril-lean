# Explicit scope phase certificates

[`ScopeCertificate`](../../Silmaril/Languages/Python/Source/Scope/Certificate/Defs.lean)
is a source-independent interface retaining an explicit lexical tree and scope
tree, a collection equation and a resolution equation. Its
[`analyzed`](../../Silmaril/Languages/Python/Source/Scope/Certificate/Thms.lean)
theorem composes those phase equations into an analyzer equation without
unfolding either private implementation. It assumes no analyzer-success result,
does not run a checker, and changes no executable or admission definition.

The interface alone does not manufacture certificates. In particular, kernel
certification of a concrete compiler output needs explicit tree data and proved
phase equations, followed by the compiler's own lowering and linking equations.
A computed Boolean or compiled replay is not a substitute for those proofs.

The captured prepared-hook development has a local-only exact-source experiment
which reifies phase outputs at the scope owner site and then checks the
certificate in a downstream module. Its generated fixture material is not
bundled here, and the shared scope owner is unchanged. This does not establish a
complete exact-source compiler or runner theorem.

```sh
lake build +Silmaril.Languages.Python.Source.Scope.Certificate.Thms --wfail
```

A transitive axiom inspection of `ScopeCertificate.analyzed` must report only
`propext`, `Classical.choice` and `Quot.sound` (or a subset). No new axiom or
`native_decide` is used.
