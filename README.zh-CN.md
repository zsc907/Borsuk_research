# 四至八维 Borsuk 数的上界

**Chen Zhisui** · [English](README.md)

设 $b(d)$ 为使 $\mathbb{R}^d$ 中任意有界正直径点集都能划分为至多 $b(d)$ 块的最小整数，其中每块的直径都严格小于原集的直径。本文证明下表所列的五个上界。证明将划分问题归约为 $S^{d-3}$ 的闭块覆盖，要求同一块中的任意两个向量内积非负。

## 成果与相关工作

这些成果的初版发布后，我了解到已有其他公开工作降低了这些维数的上界。下表比较适用于任意有界正直径点集的上界。

| 维数 | 本文证明的上界 | 相关公开工作的上界 |
|---|---:|---|
| 4 | **6** | 6，[Logan R. Chalmers](https://arxiv.org/abs/2611.17375) 与 [Alexander Tolmachev](https://arxiv.org/abs/2611.16775) |
| 5 | **10** | 11，[NerimoZ](https://github.com/NerimoZ/borsuk-two-contacts) |
| 6 | **17** | 19，[NerimoZ](https://github.com/NerimoZ/borsuk-two-contacts) |
| 7 | **30** | 33，[Shiwei Chen](https://hub.valency.io/works/W_z5j4awcv) |
| 8 | **46** | 47，[NerimoZ](https://github.com/NerimoZ/borsuk-two-contacts) |

本文的四维上界与所引结果相同。五至八维的上界分别比表中对应的公开结果少 1、2、3、1 块。

## 论文

| 语言 | PDF | LaTeX |
|---|---|---|
| English | [PDF](paper/borsuk_upper_bounds_4_to_8_en.pdf) | [LaTeX](paper/borsuk_upper_bounds_4_to_8_en.tex) |
| 简体中文 | [PDF](paper/borsuk_upper_bounds_4_to_8_zh.pdf) | [LaTeX](paper/borsuk_upper_bounds_4_to_8_zh.tex) |

两版均含完整证明，以及七维证书的数据和精确核验步骤。编译时在 `paper/` 中对对应的源文件运行 LuaLaTeX，直至交叉引用稳定。两份源文件使用 CTeX 宏包和 Fandol 字体。

## 四维共球集的 Borsuk 五分定理

若四维欧氏空间中正直径紧集的全部直径对端点位于同一个球面上，则该集可由至多五个直径严格较小的紧集覆盖。由此推出，每个正直径有界共球集都可划分为至多五个直径严格较小的部分。正四维单纯形的五个顶点说明共球集的五块上界最优。

| 语言 | PDF | LaTeX |
|---|---|---|
| English | [PDF](paper/borsuk_cospherical_four_en.pdf) | [LaTeX](paper/borsuk_cospherical_four_en.tex) |
| 简体中文 | [PDF](paper/borsuk_cospherical_four_zh.pdf) | [LaTeX](paper/borsuk_cospherical_four_zh.tex) |

附录的顶点数和精确上界可用 Python 3 运行[投影覆盖复算脚本](paper/verify_cospherical_projection.py)复核。

## Lean 核验

五个主定理 `borsuk_four`、`borsuk_five`、`borsuk_six`、`borsuk_seven` 和 `borsuk_eight` 位于 [`BorsukFormal/Bounds.lean`](BorsukFormal/Bounds.lean)。工程使用 Lean 和 Mathlib 4.35.0，覆盖等距活跃弦分支、严格缩径划分及七维证书。Lean 内核核验了 252 组活跃方程、排序室的 32 个极点、18 个轨道代表、原多面体的 238 个极点与全部 28 个等号面。

[共球子模块](BorsukFormal/Cospherical.lean)的两个主定理位于 [`Main.lean`](BorsukFormal/Cospherical/Main.lean)。`compactCover_of_cospherical_diameterEndpoints` 对应直径对端点共球的紧覆盖定理，`strictPartition_of_bounded_cospherical` 对应有界共球集的划分推论。

安装 [Elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。

```sh
lake exe cache get
lake build BorsukFormal
lake env lean AxiomAudit.lean
```

[公理审计](AxiomAudit.lean) 显示，七个主定理各自只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。随附的 Brouwer 依赖保留了[上游来源](vendor/fixed-point-theorems/UPSTREAM.txt)和[许可证](vendor/fixed-point-theorems/LICENSE)。

## AI 使用声明

我使用了 OpenAI Codex 中的 6.2Astra、6.3Astra 和 6.2Sol，以协助整理和核查证明、进行 Lean 形式化，以及撰写和翻译稿件。我对本文内容负责。
