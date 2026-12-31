# The minimum ReLU width for five inputs and three outputs

**The minimum is 8.** This repository contains a Lean proof for fully connected feedforward networks with biases, coordinatewise ReLU in the hidden layers and an affine output. Depth is arbitrary and finite. Width bounds every hidden layer. Approximation is uniform on each compact set.

**结论是 8。** 源码同时证明了宽度 7 的定量下界和宽度 8 的构造性上界。[中文证明](Proof.zh.md) 给出完整推导、反例公式及已有工作的范围。

## What the proof establishes

The theorem `Width53.sharp` in [Width53.lean](Width53.lean) states `∀ w : ℕ, universal w ↔ 8 ≤ w`. The equivalent least-element theorem is `Width53.minimum_width`. Both refer to the original problem definitions.

For a concrete obstruction, set

$$
p=2(x_2x_3-x_1x_4), \qquad
q=2(x_1x_3+x_2x_4), \qquad
r=x_1^2+x_2^2-x_3^2-x_4^2.
$$

Define the quartic map

$$
P(x)=\big(2(pq-x_5r),\ 2(x_5q+pr),\ x_5^2+p^2-q^2-r^2\big).
$$

Every network $g$ of width at most seven has

$$
\max_{x\in[-4,4]^5}\|g(x)-P(x)\|_\infty \ge \tfrac12 .
$$

For $P(2x-\mathbf 1)$ on the unit cube the lower bound is $1/18$. These are certified lower bounds. The optimal approximation errors are unknown here. `Width53.Explicit.real_formula_gap` checks the polynomial in real coordinates, and `Width53.Explicit.unit_cube_gap` checks the centered form. The source uses zero-based indices.

The [proof outline](Proof.md) explains how a nonzero double suspension obstructs a seven-dimensional projected homeomorphism and how ordered affine clamps give an eight-neuron construction.

## Verify the proof

The pinned toolchain is **Lean 4.38.0-rc2**. On Linux, with that toolchain installed, the shortest check is to download the [v1.0.0 verification bundle](https://github.com/Ironstarboy/relu-width-5-3/releases/download/v1.0.0/ReLU53-verified.zip), extract it and run the following in its `ReLU53` directory.

```sh
python3 verify.py
```

This uses Python 3.10 or later and the Lean installation. It checks the file manifest and the exported declarations, then replays the proof and its dependencies in an empty kernel environment. No Mathlib or network access is needed for that replay. Allow at least 1 GB of temporary storage. `python3 verify.py --both` tests both the ordinary and paranoid kernel builds. The [recorded runs](evidence/integrated.log) list the 11 theorems and the three axioms `propext`, `Classical.choice` and `Quot.sound`.

From a Git checkout, the 81 MB [compressed certificate](https://github.com/Ironstarboy/relu-width-5-3/releases/download/v1.0.0/Width53.ndjson.xz) belongs at `certificate/Width53.ndjson.xz`. Its SHA-256 is `b33ca5e8adf0453b94cc733dad8d06698bbe7c2a7d36abdbd753e70ef66d5eb6`.

### Rebuild from source

The checkout includes the exact subset of the two topology libraries used by the proof. With elan and Git installed, run these commands in the repository root.

```sh
lake exe cache get
lake build +Width53:olean
lake env lean --trust=0 -j4 Width53.lean
lake env lean --trust=0 -j4 Companion.lean
```

The first run downloads Mathlib and its dependencies. [Reproduction details](Verification.md) give the export command, versions, hashes and audit scope.

## Scope and attribution

The statement was posed as Open Problem 1 in [Shmalo's paper](https://zenodo.org/records/25169344/files/relu-width-two-outputs.pdf) and formalized by @thatoneguy006 for [Left to Solve](https://lefttosolve.com/p/g-relu-minimal-width-5-3). The target is `¬ universal 7`. [Companion.lean](Companion.lean) checks both topological hypotheses of the [separate R2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/418869) in the full toolchain. The platform uses a different dependency policy. Its review and scoring are separate.

The proof and formalization were developed with OpenAI Codex (GPT-6). [Attribution and source versions](NOTICE.md) describe the earlier arguments, the independently proposed spin approach, and the bundled third-party files. No priority claim is made.
