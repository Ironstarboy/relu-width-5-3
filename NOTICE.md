# Acknowledgments and source versions

The proof and Lean development are published by Ironstarboy with OpenAI Codex (GPT-6). The result concerns the fixed dimensions $(5,3)$ for uniform approximation on compact sets. No claim of priority or peer review is made.

## Problem and earlier work

* [Shmalo, Uniform approximation with two outputs needs width n + 2](https://zenodo.org/records/25169344/files/relu-width-two-outputs.pdf) asks the five-input, three-output question as Open Problem 1. The perturbation argument in Lemma 3 and the earlier work of [Chu and Weinkove, Lemma 5.1](https://arxiv.org/pdf/2610.20229) motivate the passage to projections of injective maps. Here it is applied to all seven input coordinates on a thick disk.
* [Left to Solve](https://lefttosolve.com/p/g-relu-minimal-width-5-3) uses the goal `¬ universal 7`. The definitions `Vec`, `layer`, `Net` and `universal` are reproduced from the [statement by @thatoneguy006](https://github.com/lefttosolve2/open-math-agents/blob/c27a55d6046827c28cbc83ce77eb57875718e504/statements/g-relu-minimal-width-5-3.lean) in open-math-agents (475 stars), under the upstream project's [Apache 2.0 license](https://github.com/lefttosolve2/open-math-agents/blob/c27a55d6046827c28cbc83ce77eb57875718e504/LICENSE). The placeholder theorem is replaced by a proof in this project.
* [PythonProgrammer77's proposed spin obstruction](https://github.com/PythonProgrammer77/open-math-agents/blob/f575d76adf8ba1c86344e3b4422f8b4c45d34dcb/research/cs/g-relu-minimal-width-5-3/spin-obstruction/README.md) (fork, 0 stars) already proposes the same numerical answer via a torus bundle and spin bordism. That note explicitly leaves the geometric proof outside Lean. The present formal argument uses a complex line and a nontrivial double suspension.
* [Hanin and Sellke](https://arxiv.org/abs/1710.11278) give the width $n+m$ upper bound. The radial ordering of affine clamps is also used in the [upper-bound file of Zhong and Zhou's Lean project](https://github.com/lowrank/min-width-relu-lean/blob/6dea69d7781c764b46d6e274a158097b42cd3182/MinWidthReLU/UpperRelu.lean) (1 star). Here all centers are chosen in the given compact set and the network construction targets the original inductive predicate directly.

## Bundled and pinned libraries

The selected source files in the two library directories are unmodified. The repository-level Lake configuration builds those directories locally. License files and upstream file headers are retained. The exported proof certificate includes transitive dependencies of the named declarations.

* [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/7e5df5431275b4b4a2ed2abb835344a65ddb57ac) (436 stars) supplies the cube model of sphere homotopy groups, the Hopf fibration and suspension operations. The 1,835 selected source modules are covered by the [TauCeti Apache 2.0 license](TauCeti/LICENSE).
* [Atlas of Spheres](https://github.com/konradvoelkel/spheres/tree/a4066cc479caf855ae4785010001c57d3ff07a69/lean) (0 stars) supplies the suspension and low-stem theorems. The 33 selected modules are covered by the [Atlas Apache 2.0 license](AtlasOfSpheres/LICENSE).
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/3b556f815b813d7d43e156c4ffc2c07abb413ce0) (4,955 stars) is the pinned mathematical library. The exact dependency revisions are recorded in [lake-manifest.json](lake-manifest.json). See its [Apache 2.0 license](licenses/mathlib4/LICENSE).
* [Lean 4](https://github.com/leanprover/lean4/tree/f0762daa887268d43a6198ba4c4eed7f8e3ad59b) (11,312 stars) supplies the compiler, kernel, exporter and replay tools in version 4.38.0-rc2. See the [Lean license](licenses/lean4/LICENSE).

GitHub star counts were checked on 31 December 2026. Each third-party component retains its own license and attribution.
