// UHA-DComplex-64 推論核の C++ 版 (Lean の定義と同じ計算)。C++20
// License: Apache 2.0  Copyright (c) 2026 Takeo Yamamoto
// build: g++ -O3 -std=c++20 infer.cpp -o infer
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
struct C { u64 re = 0, im = 0; };
static C operator+(C a, C b) { return {a.re + b.re, a.im + b.im}; }
static C operator*(C a, C b) { return {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; }
struct Layer { int act; std::size_t rows, cols; std::vector<C> W, b; };

static std::int64_t read(std::ifstream& f) {
  std::int64_t v;
  if (!(f >> v)) throw std::runtime_error("read error");
  return v;
}
static void expect_end(std::ifstream& f) {
  f >> std::ws;
  if (!f.eof()) throw std::runtime_error("extra data");
}
static std::size_t size(std::ifstream& f) {
  auto v = read(f);
  if (v < 0 || v > 1000000) throw std::runtime_error("bad size");
  return static_cast<std::size_t>(v);
}
static u64 mag(u64 v) { return static_cast<std::int64_t>(v) < 0 ? 0 - v : v; }

// 飽和加算・乗算: 上限 CAP を超えた時点で CAP に固定する
static constexpr u128 CAP = u128(1) << 64;
static u128 sadd(u128 a, u128 b) { return std::min(CAP, a + b); }
static u128 smul(u128 a, u128 b) { return (a && b > CAP / a) ? CAP : std::min(CAP, a * b); }

static bool fits(const std::vector<Layer>& m, u64 B) {
  u128 A = B;
  for (const auto& L : m) {
    u128 best = 0;
    for (std::size_t r = 0; r < L.rows; ++r) {
      u128 l1 = 0;
      for (std::size_t c = 0; c < L.cols; ++c) {
        C w = L.W[r * L.cols + c];
        l1 = sadd(l1, u128(mag(w.re)) + mag(w.im));
      }
      best = std::max(best, sadd(smul(l1, A), std::max(mag(L.b[r].re), mag(L.b[r].im))));
    }
    A = L.act == 1 ? smul(2, smul(best, best)) : best;
  }
  return smul(2, smul(A, A)) < (u128(1) << 63);
}

int main(int argc, char** argv) try {
  if (argc < 3) { std::cerr << "usage: infer model.txt samples.txt [--labels]\n"; return 2; }
  bool labelled = argc > 3 && std::string(argv[3]) == "--labels";
  std::ifstream mf(argv[1]), sf(argv[2]);
  std::size_t n = size(mf);
  u64 B = size(mf);
  std::vector<Layer> m(size(mf));
  auto cplx = [](std::ifstream& f) { C z; z.re = u64(read(f)); z.im = u64(read(f)); return z; };
  std::size_t dim = n;
  for (auto& L : m) {
    L.act = static_cast<int>(size(mf));
    L.rows = size(mf);
    L.cols = size(mf);
    if (L.act > 1 || L.cols != dim) throw std::runtime_error("bad layer");
    L.W.resize(L.rows * L.cols);
    for (auto& w : L.W) w = cplx(mf);
    L.b.resize(L.rows);
    for (auto& b : L.b) b = cplx(mf);
    dim = L.rows;
  }
  expect_end(mf);
  const bool cert = n > 0 && dim > 0 && fits(m, B);
  std::size_t count = size(sf), ok = 0;
  std::ostringstream out;  // 入力全体を検査してから出力する
  for (std::size_t s = 0; s < count; ++s) {
    std::vector<C> x(n);
    bool inside = true;
    for (auto& z : x) { z = cplx(sf); inside &= mag(z.re) <= B && mag(z.im) <= B; }
    std::int64_t label = labelled ? read(sf) : -1;
    if (!cert || !inside) { out << "REJECT\n"; continue; }
    for (const auto& L : m) {
      std::vector<C> y(L.rows);
      for (std::size_t r = 0; r < L.rows; ++r) {
        C acc;
        for (std::size_t c = 0; c < L.cols; ++c) acc = acc + L.W[r * L.cols + c] * x[c];
        acc = acc + L.b[r];
        y[r] = L.act == 1 ? acc * acc : acc;
      }
      x.swap(y);
    }
    std::size_t best = 0;
    std::int64_t top = -1;
    for (std::size_t i = 0; i < x.size(); ++i) {
      auto sc = static_cast<std::int64_t>(x[i].re * x[i].re + x[i].im * x[i].im);
      if (sc > top) { top = sc; best = i; }
    }
    out << best << '\n';
    ok += static_cast<std::int64_t>(best) == label;
  }
  expect_end(sf);
  std::cout << out.str();
  if (labelled) std::cerr << "correct " << ok << " / " << count << '\n';
  return 0;
} catch (const std::exception& e) {
  std::cerr << "error: " << e.what() << '\n';
  return 1;
}
