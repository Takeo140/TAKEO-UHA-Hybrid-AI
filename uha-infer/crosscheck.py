"""Lean 版・C++ 版を、任意精度整数の参照実装と照合する。
ランダムな多層モデル (square 活性化、バイアス、範囲外入力、大きすぎる重みを含む)。
License: Apache 2.0  Copyright (c) 2026 Takeo Yamamoto"""
import random, subprocess, sys

LEAN, CPP = ".lake/build/bin/uhainfer", "./infer"

def reference(layers, n, B, x):
    A = B
    for act, W, b in layers:
        A = max(sum(abs(p)+abs(q) for p, q in row)*A + max(abs(c), abs(d))
                for row, (c, d) in zip(W, b))
        if act: A = 2*A*A
    if 2*A*A >= 2**63 or any(abs(v) > B for z in x for v in z):
        return "REJECT"
    for act, W, b in layers:
        y = []
        for row, (br, bi) in zip(W, b):
            r = br + sum(p*c - q*d for (p, q), (c, d) in zip(row, x))
            i = bi + sum(p*d + q*c for (p, q), (c, d) in zip(row, x))
            y.append((r*r - i*i, 2*r*i) if act else (r, i))
        x = y
    sc = [r*r + i*i for r, i in x]
    return str(sc.index(max(sc)))

def main(trials=300):
    rnd = random.Random(1)
    total = rejected = 0
    for _ in range(trials):
        n, B = rnd.randint(1, 6), rnd.choice([1, 7, 127])
        mag = rnd.choice([1, 3, 20, 1000, 10**6, 2**40])
        g = lambda m: (rnd.randint(-m, m), rnd.randint(-m, m))
        layers, dim = [], n
        for _ in range(rnd.randint(1, 3)):
            rows = rnd.randint(1, 5)
            layers.append((rnd.randint(0, 1), [[g(mag) for _ in range(dim)] for _ in range(rows)],
                           [g(mag) for _ in range(rows)]))
            dim = rows
        xs = [[g(B + (rnd.random() < 0.02)) for _ in range(n)] for _ in range(20)]
        flat = lambda v: " ".join(f"{a} {b}" for a, b in v)
        with open("/tmp/m.txt", "w") as f:
            f.write(f"{n} {B} {len(layers)}\n")
            for act, W, b in layers:
                f.write(f"{act} {len(W)} {len(W[0])}\n" + "\n".join(map(flat, W)) + "\n" + flat(b) + "\n")
        open("/tmp/s.txt", "w").write(f"{len(xs)}\n" + "\n".join(map(flat, xs)) + "\n")
        want = [reference(layers, n, B, x) for x in xs]
        for exe in (LEAN, CPP):
            got = subprocess.run([exe, "/tmp/m.txt", "/tmp/s.txt"], capture_output=True,
                                 text=True, check=True).stdout.split()
            if got != want:
                sys.exit(f"MISMATCH {exe}: {got} != {want}")
        total += len(xs); rejected += want.count("REJECT")
    print(f"random models {trials}, inputs {total} (answered {total-rejected}, rejected {rejected}): all match")

main()
