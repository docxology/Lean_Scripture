# LaTeX preamble

Injected by the Template renderer before Pandoc's PDF pass. DejaVu Sans Mono
carries the logical glyphs of the Lean listings; FreeSerif covers Hebrew and
Arabic letters cited in the text; WenQuanYi Zen Hei covers the classical
Chinese quotations (all are standard Linux fonts). Equations are numbered within
sections. Definitions, theorems, propositions, corollaries, examples, axioms
and claims are written as fenced Divs (`::: {.theorem #thm:x title="…"}`) and
numbered by the Template's `formalism.lua` filter, identically in every output
format; the amsthm declarations below serve raw `\begin{theorem}` blocks.

```latex
\usepackage{amsmath,amssymb,amsfonts,amsthm}
\usepackage[margin=1.5cm,top=1.6cm,bottom=1.8cm,footskip=0.7cm]{geometry}
\usepackage{graphicx,float}
\usepackage{booktabs,longtable,array}
\usepackage{xcolor}
\usepackage{hyperref}
\hypersetup{colorlinks=true,linkcolor=red,citecolor=red,urlcolor=red,anchorcolor=red,filecolor=red}
\usepackage{natbib}
\numberwithin{equation}{section}
\theoremstyle{plain}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{example}[theorem]{Example}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
\IfFontExistsTF{DejaVu Sans Mono}{\setmonofont{DejaVu Sans Mono}[Scale=0.85]}{}
```
