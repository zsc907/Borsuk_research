from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import combinations, product
from operator import add


def quad(a=0, b=0):
    return (Q(a), Q(b))


def plus(x, y):
    return tuple(map(add, x, y))


def scale(x, n):
    return tuple(n * term for term in x)


def minus(x, y):
    return plus(x, scale(y, -1))


def times(x, y):
    a, b = x
    c, d = y
    return (a * c + 3 * b * d, a * d + b * c)


def sign(x):
    a, b = x
    if a >= 0 and b >= 0:
        return int(a > 0 or b > 0)
    if a <= 0 and b <= 0:
        return -1
    difference = a * a - 3 * b * b
    return ((difference > 0) - (difference < 0)) * (1 if a > 0 else -1)


def sum_quad(terms):
    result = quad()
    for term in terms:
        result = plus(result, term)
    return result


def det(matrix):
    (a, b, c), (d, e, f), (g, h, i) = matrix
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def vertices(rows):
    result = set()
    for active in combinations(rows, 3):
        matrix, rhs = zip(*active)
        determinant = det(matrix)
        if determinant == 0:
            continue
        columns = []
        for column in range(3):
            numerator = [det([
                [values[j] if j != column else int(i == row) for j in range(3)]
                for i, values in enumerate(matrix)
            ]) for row in range(3)]
            columns.append(scale(
                sum_quad(scale(value, n) for value, n in zip(rhs, numerator)),
                Q(1, determinant),
            ))
        point = tuple(columns)
        if all(sign(minus(bound, sum_quad(scale(x, n) for x, n in zip(point, normal))))
               >= 0 for normal, bound in rows):
            result.add(point)
    return result


def distance_sq(x, y):
    differences = [minus(a, b) for a, b in zip(x, y)]
    return sum_quad(times(d, d) for d in differences)


largest = cmp_to_key(lambda x, y: sign(minus(x, y)))
octahedron = [(normal, quad(0, Q(1, 2))) for normal in product((-1, 1), repeat=3)]
axes = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
outer = octahedron + [(tuple(-n for n in axis), quad(Q(1, 2))) for axis in axes]
east = [((-1, 0, 0), quad(Q(-1, 10))),
        ((-1, 1, 0), quad()), ((-1, 0, 1), quad())]
p0 = vertices(outer + [(axis, quad(Q(1, 10))) for axis in axes])
p1 = vertices(outer + east + [((0, 1, 1), quad(Q(1, 4)))])
p_star = vertices(octahedron + east + [((0, -1, -1), quad(Q(-1, 4)))])
center = (quad(Q(1, 4)),) * 3

assert (len(p0), len(p1), len(p_star)) == (16, 15, 8)
d0 = max((distance_sq(a, b) for a, b in combinations(p0, 2)), key=largest)
d1 = max((distance_sq(a, b) for a, b in combinations(p1, 2)), key=largest)
r_star_sq = max((distance_sq(a, center) for a in p_star), key=largest)
assert d0 == quad(Q(43, 25), Q(-1, 2))
assert d1 == quad(Q(1, 2), Q(1, 4))
assert r_star_sq == quad(Q(17, 16), Q(-1, 2))
assert sign(minus(d1, d0)) == 1
assert sign(minus(d1, scale(r_star_sq, 4))) == 1
