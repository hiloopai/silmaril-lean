def gen():
    for i in range(1):
        yield i

it = gen()
x = next(it)
