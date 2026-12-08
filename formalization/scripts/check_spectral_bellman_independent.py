"""Reconstruct and verify the certificate with standard-library rationals only."""

from fractions import Fraction as Q
from math import comb
from sys import version_info


ALPHA = Q(41, 40)
GAMMA = Q(7, 10)


def numerator(x, y, z):
    L = x * y + x * z + y * z + x * y * z
    A, B, C = (lam * (2 - lam) for lam in (x, y, z))
    # Use trace-free diagonal coordinates (d1, -d1-d3, d3).
    u, v = A - B, C - B
    m11 = 2 * L * (2 - x - y) + u * u
    m22 = 2 * L * (2 - y - z) + v * v
    m12 = 2 * L * (1 - y) + u * v
    t1, t2 = ALPHA * L - GAMMA * u, -GAMMA * v
    determinant = m11 * m22 - m12 * m12
    adjugate_pairing = m22 * t1 * t1 + m11 * t2 * t2 - 2 * m12 * t1 * t2
    factor = (1 + y) * (1 + z)
    return (
        (2 * GAMMA * factor - ALPHA**2 * L * (2 + y + z)) * determinant
        - 2 * factor * adjugate_pairing
    )


def lagrange_coefficients(nodes):
    result = []
    for node in nodes:
        coefficients = [Q(1)]
        for other in nodes:
            if other == node:
                continue
            multiplied = [Q(0)] * (len(coefficients) + 1)
            for degree, value in enumerate(coefficients):
                multiplied[degree] -= value * other / (node - other)
                multiplied[degree + 1] += value / (node - other)
            coefficients = multiplied
        result.append(coefficients)
    return result


def positive_factor(x, t):
    return (1 - x) * (4 * x + t * (1 - x * x))


def interpolate():
    x_nodes = tuple(Q(i, 14) for i in range(1, 14))
    proportions = tuple(Q(i, 14) for i in range(7))
    t_nodes = tuple(4 * a * (1 - a) for a in proportions)
    samples = tuple(
        tuple(6400 * numerator(x, (1 - x) * a, (1 - x) * (1 - a)) for a in proportions)
        for x in x_nodes
    )
    l_x = lagrange_coefficients(x_nodes[:10])
    l_t = lagrange_coefficients(t_nodes[:4])
    coefficients = [[Q(0)] * 4 for _ in range(10)]
    for i in range(10):
        for j in range(4):
            value = samples[i][j] / positive_factor(x_nodes[i], t_nodes[j])
            for a in range(10):
                for b in range(4):
                    coefficients[a][b] += value * l_x[i][a] * l_t[j][b]

    # The symmetric polynomial N has total degree <=12 in x,y,z.
    # Replacing y+z and yz thus gives bidegree <=(12,6) in x,t.
    # The polynomial reconstructed above times positive_factor has
    # bidegree <=(12,4). Agreement on the 13x7 grid verifies the identity.
    for i, x in enumerate(x_nodes):
        for j, t in enumerate(t_nodes):
            value = sum(coefficients[a][b] * x**a * t**b for a in range(10) for b in range(4))
            assert samples[i][j] == positive_factor(x, t) * value
    return coefficients


def bernstein_grid(c):
    return [
        [
            sum(
                c[a][b] * Q(comb(i, a) * comb(j, b), comb(9, a) * comb(3, b))
                for a in range(i + 1)
                for b in range(j + 1)
            )
            for j in range(4)
        ]
        for i in range(10)
    ]


def split_rows(values):
    output = [[], []]
    for row in values:
        left, right = [row[0]], [row[-1]]
        while len(row) > 1:
            row = [(row[i] + row[i + 1]) / 2 for i in range(len(row) - 1)]
            left.append(row[0])
            right.insert(0, row[-1])
        output[0].append(left)
        output[1].append(right)
    return output


def certify(grid, depth=0):
    bound = min(min(row) for row in grid)
    if bound > 0:
        return [(bound, depth)]
    assert depth < 8
    if depth % 2:
        parts = split_rows(grid)
    else:
        parts = [list(zip(*part)) for part in split_rows(list(zip(*grid)))]
    return [bound for part in parts for bound in certify(part, depth + 1)]


def main():
    terminal = certify(bernstein_grid(interpolate()))
    minimum = min(bound for bound, _ in terminal)
    depth = max(d for _, d in terminal)
    assert (minimum, len(terminal), depth) == (
        Q(7381292806391759, 26599385299156992),
        14,
        8,
    )
    print("Python", ".".join(str(item) for item in version_info[:3]))
    print("Independent 13x7 rational polynomial identity verified.")
    print(f"α={ALPHA}, min={minimum}, rectangles={len(terminal)}, max depth={depth}.")


if __name__ == "__main__":
    main()
