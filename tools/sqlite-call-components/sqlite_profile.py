"""SQLite architecture labels for candidate selection."""

import re


# The parent views are unions of their ownership leaves.
HIERARCHY = {
    "sqlite": "",
    "leaves": "sqlite",
    "integer-arithmetic": "leaves",
    "byte-codec": "leaves",
    "varint": "byte-codec",
    "byte-order": "byte-codec",
    "frontend": "sqlite",
    "tokenizer": "frontend",
    "parser": "frontend",
    "execution": "sqlite",
    "vdbe": "execution",
    "builtins": "execution",
    "storage": "sqlite",
    "btree": "storage",
    "pager": "storage",
    "wal": "storage",
    "platform": "sqlite",
    "vfs": "platform",
    "runtime": "platform",
    "unclassified": "sqlite",
}

SLICES = {
    "query-path": ("frontend", "execution", "btree", "byte-codec"),
    "persistence-path": ("btree", "pager", "wal", "vfs", "byte-codec"),
}

LABEL_RULES = {
    "integer-arithmetic": r"sqlite3(?:AddInt64|SubInt64|MulInt64|AbsInt32|FloorLog2|LogEst(?:Add|ToInt|FromDouble)?)",
    "varint": r"sqlite3(?:GetVarint(?:32)?|PutVarint|VarintLen)|getVarint(?:32)?|putVarint(?:32|64)?",
    "byte-order": r"sqlite3(?:Get|Put)(?:2|4|8)byte|get[24]byte(?:NotZero)?|put[24]byte",
    "tokenizer": r"sqlite3(?:GetToken|KeywordCode|KeywordName|KeywordCheck|KeywordCount)|keywordCode|getToken",
    "parser": r"sqlite3(?:RunParser|Parser[A-Z]\w*|Parser)|yy\w+|sqlite3(?:Select|Expr|Where|Resolve|CodeSubselect)\w*",
    "vdbe": r"sqlite3Vdbe\w*|vdbe\w+|sqlite3(?:_step|_reset|_finalize)",
    "builtins": r"sqlite3(?:RegisterBuiltinFunctions|RegisterDateTimeFunctions|Json\w*)|(?:[a-z]\w*)(?:Func|Step|Finalize|Inverse)|json[A-Z]\w*",
    "btree": r"sqlite3Btree\w*|btree\w+|balance(?:_\w+|[A-Z]\w*)?|fillInCell|defragmentPage|allocateBtreePage|freePage2?",
    "pager": r"sqlite3(?:Pager|Pcache|PCache)\w*|pager\w+|pcache\w+|subjRequiresPage|readDbPage",
    "wal": r"sqlite3Wal\w*|wal\w+",
    "vfs": r"sqlite3(?:Os\w+|_vfs_(?:find|register|unregister)|_os_(?:init|end))|unix[A-Z]\w*|posix[A-Z]\w*",
    "runtime": r"sqlite3(?:Malloc\w*|DbMalloc\w*|DbFree\w*|Realloc\w*|Mutex\w*|Mem\w*|_malloc(?:64)?|_realloc(?:64)?|_free|_mutex_\w+|_initialize|_shutdown|_config)|pthread\w+",
}
COMPILED_RULES = {owner: re.compile(pattern, re.ASCII) for owner, pattern in LABEL_RULES.items()}
CLONE_SUFFIX = re.compile(r"(?:\.(?:isra|constprop|part)\.\d+|\.cold(?:\.\d+)?)+$")


def matching_leaves(label):
    names = [CLONE_SUFFIX.sub("", name) for name in label.split(" | ")]
    return sorted(owner for owner, rule in COMPILED_RULES.items()
                  if any(rule.fullmatch(name) for name in names))


# Observed import-name families are an effect proxy, including families such as libm
# whose calls may have floating-point environment or errno behavior.
EFFECT_HINTS = {
    "allocation": r"malloc|free|realloc|calloc|malloc_usable_size",
    "filesystem": r"open(?:64)?|close|read|write|l?seek(?:64)?|f?stat(?:64)?|"
                  r"pread(?:64)?|pwrite(?:64)?|ftruncate(?:64)?|f?sync|access|unlink|"
                  r"fcntl(?:64)?|m(?:map(?:64)?|unmap|remap)|mkdir|rmdir|readlink|"
                  r"getcwd|fchmod|fchown|statx",
    "threading": r"pthread_\w+",
    "time": r"time|gettimeofday|clock_gettime|nanosleep|localtime(?:_r)?|gmtime(?:_r)?|usleep",
    "dynamic-loading": r"dlopen|dlsym|dlerror|dlclose",
    "memory-and-string": r"mem\w+|str\w+",
}

COMPILED_EFFECTS = {kind: re.compile(pattern, re.ASCII) for kind, pattern in EFFECT_HINTS.items()}


def import_effect(label):
    name = label.split("@", 1)[0]
    return next((kind for kind, rule in COMPILED_EFFECTS.items() if rule.fullmatch(name)),
                "other-external")
