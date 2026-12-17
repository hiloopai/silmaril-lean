"""Compare the three generated OLRd size declarations across two representations of Set."""

import json

# In 4.34, Set T unfolds to T → Prop. SizeOf generation adds an
# instance for proofs of membership in sem q. In the Silmaril toolchain
# Set is a structure. No membership-proof size is read on either side.
_RECORDS = {"SSA.SC.Pool.OLRd." + s for s in ("_sizeOf_1", "_sizeOf_inst", "mk.sizeOf_spec")}
_CALLS = {"SSA.Vcf4d4394.SC.Pool.OLRd." + s for s in ("_sizeOf_1", "_sizeOf_inst")}
_INDEX = 30


def _var(i):
    return ["var", i]


def _app(f, *xs):
    for x in xs:
        f = ["app", f, x]
    return f


# ∀ q : Fml, ∀ p : Part 𝔸 W Fml, SizeOf (sem q p)
_PART = _app(["const", "SSA.Part", [{"param": "u"}]], _var(30), _var(26), _var(24))
_SIZE = _app(["const", "SizeOf", ["zero"]], _app(_var(15), _var(1), _var(0)))
_MEM_SIZE = ["pi", "default", _var(23), ["pi", "default", _PART, _SIZE]]


def _lower(x, depth):
    """Delete an unused binder. Permit forwarding it only at the same slot in the two helpers."""
    tag = x[0]
    if tag == "var":
        if x[1] == depth:
            raise ValueError("The size of a membership proof is used")
        return _var(x[1] - (x[1] > depth))
    if tag in ("const", "sort", "lit"):
        return x
    if tag == "proj":
        return [tag, x[1], x[2], _lower(x[3], depth)]
    if tag in ("lam", "pi"):
        return [tag, x[1], _lower(x[2], depth), _lower(x[3], depth + 1)]
    if tag == "let":
        return [tag, x[1], _lower(x[2], depth), _lower(x[3], depth), _lower(x[4], depth + 1)]
    if tag != "app":
        raise ValueError(f"Unexpected size expression {tag}")
    args = []
    while x[0] == "app":
        args.append(x[2])
        x = x[1]
    args.reverse()
    if x[0] == "const" and x[1] in _CALLS:
        if len(args) <= _INDEX or args.pop(_INDEX) != _var(depth):
            raise ValueError("Unexpected size instance at a helper call")
    return _app(_lower(x, depth), *(_lower(arg, depth) for arg in args))


def _remove(expr, tag):
    for _ in range(_INDEX):
        if expr[0] != tag:
            raise ValueError("Unexpected telescope")
        expr = expr[3]
    if expr[:3] != [tag, "instImplicit", _MEM_SIZE]:
        raise ValueError("Missing generated proof-size instance")
    expr[:] = _lower(expr[3], 0)


def compare(source, port):
    """Require all other compiler exports to match byte for byte."""
    seen = set()
    for a, b in zip(source.splitlines(), port.splitlines(), strict=True):
        if a == b:
            continue
        before, after = json.loads(a), json.loads(b)
        name = before[0]
        if name not in _RECORDS or name in seen:
            raise ValueError(f"Different compiler record {name}")
        seen.add(name)
        typ, val = before[1][1]
        _remove(typ, "pi")
        if val is not None:
            _remove(val, "lam")
        if before != after:
            raise ValueError(f"Different size declaration {name}")
    if seen != _RECORDS:
        raise ValueError("Different compiler size convention")
