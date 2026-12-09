events = []
items = [1.0, 1, -0.0, 0, True, None]

def member_bytes(s):
    return [repr(x) for x in s]

def prepare():
    events.append(1)
    items.append(2)
    return items

empty = member_bytes(set())
s = set(prepare())
list_result = member_bytes(s)
tuple_result = member_bytes(set((None, True, 0, -0.0, 1, 1.0)))
grown = member_bytes(set(list(range(11, -1, -1))))
holder = [s, s, set(items)]

def reached(events, tag, value):
    events.append(tag)
    return value

def bad_member(events):
    return set(reached(events, 1, [7, []]))

def wrong_operand(events):
    return set(reached(events, 1, 3))

def keywords_before_arity(events):
    return set(reached(events, 1, 3), reached(events, 2, []), key=reached(events, 3, None))

def arity_before_projection(events):
    return set(reached(events, 1, 3), reached(events, 2, []))

def active_alias(events):
    s = set([1, 2])
    alias = s
    for member in s:
        events.append(member)
        alias.add([])

def at_limit():
    return member_bytes(set([0] * 1024))

def over_limit():
    return member_bytes(set([0] * 1025))

def late_bad_member(events):
    return set(reached(events, 1, [0] * 1024 + [{}]))

def text_key():
    return member_bytes(set(['go accepts this']))
