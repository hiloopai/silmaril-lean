"""Independent scope, edge and effect policies."""

import re
from collections import Counter


def function_filter(*, sources=(), include=(), exclude=()):
    sources, include, exclude = (tuple(map(re.compile, group))
                                 for group in (sources, include, exclude))

    def matches(patterns, text):
        return any(pattern.fullmatch(text) for pattern in patterns)

    def accepts(function):
        source = (function.location or {}).get("source") or {}
        return (
            (not sources or matches(sources, source.get("path", "")))
            and (not include or matches(include, function.symbol))
            and not matches(exclude, function.symbol)
        )

    return accepts


def open_direct(call, role):
    return ("import" if role == "declaration-only" else "call"), "open"


def resolved_direct(call, role):
    if role == "selected":
        return "call", "finite"
    return open_direct(call, role)


EDGE_POLICIES = {"resolved-direct": resolved_direct, "open-direct": open_direct}


def unknown_effects(function, calls, inventory):
    return {"observed": {}, "hypotheses": [], "proved": [], "unknown": ["runtime-effects"]}


EFFECT_NAMES = {
    "allocation": re.compile(r"(?:sqlite3(?:Db)?(?:Malloc|Realloc|Free)\w*|malloc|calloc|realloc|free)"),
    "filesystem": re.compile(
        r"sqlite3Os\w*|(?:pread|pwrite|open|close|read|write|fsync|mmap|unlink)(?:64)?"),
    "synchronization": re.compile(r"sqlite3(?:Mutex\w*|_mutex_\w+)|pthread_\w+"),
}


def syntax_effects(function, calls, inventory):
    observed = Counter(function.observed)
    hypotheses = []
    for call in calls:
        if call.target is None:
            observed["indirect-call"] += 1
            continue
        target = inventory.functions[call.target]
        observed["direct-call"] += 1
        if not target.definition:
            observed["declaration-only-call"] += 1
        for effect, pattern in EFFECT_NAMES.items():
            if pattern.fullmatch(target.symbol):
                hypotheses.append({"effect": effect, "siteId": call.id, "symbol": target.symbol,
                                   "basis": "direct-callee-name"})
    return {"observed": dict(sorted(observed.items())), "hypotheses": hypotheses,
            "proved": [], "unknown": ["runtime-effects"]}


EFFECT_POLICIES = {"unknown": unknown_effects, "syntax": syntax_effects}
