"""学習 (浮動小数) → 整数化 → model.txt / samples.txt / Weights.lean を生成。
License: Apache 2.0  Copyright (c) 2026 Takeo Yamamoto
課題: 雑音を含む複素正弦波 16 点から周波数 (正負 4 つずつ、8 クラス) を判定する。"""
import numpy as np

N, FREQS, B = 16, [-4, -3, -2, -1, 1, 2, 3, 4], 127
rng = np.random.default_rng(0)

def data(count, sigma=1.4):
    y = rng.integers(len(FREQS), size=count)
    t = np.arange(N)
    f = np.array(FREQS)[y][:, None]
    phase = rng.uniform(0, 2*np.pi, (count, 1))
    amp = rng.uniform(0.5, 1.0, (count, 1))
    x = amp*np.exp(1j*(2*np.pi*f*t/N + phase))
    x += sigma*(rng.standard_normal((count, N)) + 1j*rng.standard_normal((count, N)))/np.sqrt(2)
    q = lambda v: np.clip(np.rint(v*50), -B, B).astype(np.int64)
    return q(x.real), q(x.imag), y

def train(steps=3000, lr=0.02):
    W = 0.01*(rng.standard_normal((8, N)) + 1j*rng.standard_normal((8, N)))
    m = np.zeros_like(W); v = np.zeros(W.shape)
    for s in range(1, steps+1):
        re, im, y = data(256)
        x = (re + 1j*im)/50
        o = x @ W.T
        z = np.abs(o)**2
        p = np.exp(z - z.max(1, keepdims=True)); p /= p.sum(1, keepdims=True)
        p[np.arange(len(y)), y] -= 1
        g = 2*(p*o).T @ x.conj()/len(y) + 1e-3*W
        m = 0.9*m + 0.1*g; v = 0.99*v + 0.01*np.abs(g)**2
        W -= lr*(m/(1-0.9**s))/(np.sqrt(v/(1-0.99**s)) + 1e-8)
    return W

def predict_int(wr, wi, re, im):
    """任意精度の整数による参照実装 (オーバーフローしない)。"""
    out = []
    for r, s in zip(re.tolist(), im.tolist()):
        sc = []
        for a, b in zip(wr, wi):
            u = sum(p*c - q*d for p, q, c, d in zip(a, b, r, s))
            w = sum(p*d + q*c for p, q, c, d in zip(a, b, r, s))
            sc.append(u*u + w*w)
        out.append(sc.index(max(sc)))
    return out

W = train()
k = 127/max(np.abs(W.real).max(), np.abs(W.imag).max())
wr = np.rint(W.real*k).astype(int).tolist(); wi = np.rint(W.imag*k).astype(int).tolist()
re, im, y = data(2000)
pf = (np.abs((re+1j*im) @ W.T)**2).argmax(1)
pi = predict_int(wr, wi, re, im)
print(f"float accuracy {np.mean(pf == y):.4f} / int8 accuracy {np.mean(np.array(pi) == y):.4f}")

with open("model.txt", "w") as f:
    f.write(f"{N} {B} 1\n0 8 {N}\n")
    for a, b in zip(wr, wi):
        f.write(" ".join(f"{p} {q}" for p, q in zip(a, b)) + "\n")
    f.write("0 0 "*8 + "\n")
with open("samples.txt", "w") as f:
    f.write(f"{len(y)}\n")
    for r, s, t in zip(re.tolist(), im.tolist(), y.tolist()):
        f.write(" ".join(f"{a} {b}" for a, b in zip(r, s)) + f" {t}\n")
open("expected.txt", "w").write("".join(f"{p}\n" for p in pi))

c = lambda a, b: f"⟨{a}, {b}⟩"
rows = ",\n    ".join("[" + ", ".join(c(p, q) for p, q in zip(a, b)) + "]" for a, b in zip(wr, wi))
open("Weights.lean", "w").write(f'''import UHAInfer
/-! train.py が生成した学習済み重み。License: Apache 2.0 -/
open UHA.Infer

def demoModel : Model Int :=
  [{{ W := [
    {rows}],
     b := List.replicate 8 ⟨0, 0⟩,
     act := .id }}]

/-- 学習済み重みの次元は正しい -/
theorem demo_shaped : wellShaped {N} demoModel = true := by decide

/-- 入力の各成分が ±{B} 以内なら、64 ビット推論は厳密 -/
theorem demo_fits : fits demoModel {B} = true := by decide

/-- 上の 2 つから: 次元と範囲を満たすすべての入力で Z[i] のスコアと一致する -/
theorem demo_exact (x : List (C Int)) (hx : ∀ z ∈ x, Bounded {B} z) :
    scores64 (demoModel.map (Layer.map enc)) (x.map (C.map enc)) = scores demoModel x :=
  scores_exact _ _ x hx demo_fits
''')
