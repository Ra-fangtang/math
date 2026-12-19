# 数学问题与证明

这里按领域收录数学问题、证明和可复现的计算。每道题有独立目录，题目首页说明研究范围、主要结论和复核方法。

*Mathematical problems, proofs, and reproducible computations, organized by subject.*

## 问题索引

| 领域 | 问题 | 已有结果 | 阅读与复核 |
| --- | --- | --- | --- |
| 图论 | [Erdős–Gyárfás 猜想](graph-theory/erdos-gyarfas/) | 已证明树宽至多 4 的情形。树宽 3 和 4 的最优上界分别为 16 和 32。 | [论文 PDF](graph-theory/erdos-gyarfas/paper/main.pdf) · [Lean 4](graph-theory/erdos-gyarfas/lean4/) · [验证记录](graph-theory/erdos-gyarfas/verification/) |[![Hexagon](https://img.shields.io/badge/Hexagon-2612.04340-0f766e.svg)](https://hexagonmath.org/2612.04340)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25418997.svg)](https://doi.org/10.5281/zenodo.25418997)|

## 目录约定

每道题使用 `领域/题目/` 两级路径，目录名采用小写英文和连字符，例如 `graph-theory/erdos-gyarfas/`。同一问题的不同结果和后续修订放在同一个题目目录中。

| 题目内的路径 | 内容 |
| --- | --- |
| `README.md` | 问题陈述、已解决的范围与阅读指引 |
| `paper/` | 论文、证明笔记和排版源文件 |
| `lean4/` | Lean 4 形式化证明与构建说明 |
| `computation/` | 构造程序、计算脚本和数据 |
| `referee/` | 独立复核程序与审稿记录 |
| `verification/` | 可复现的检查步骤与运行日志 |

各题按需设置子目录。新增问题时，在对应领域下创建题目目录，并在上方索引中加入一行。


