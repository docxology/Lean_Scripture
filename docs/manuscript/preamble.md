# LaTeX preamble

Injected by the Template renderer before Pandoc's PDF pass. DejaVu Sans Mono
carries the logical glyphs of the Lean listings; FreeSerif covers Hebrew and
Arabic letters cited in the text; WenQuanYi Zen Hei covers the classical
Chinese quotations (all are standard Linux fonts).

```latex
\usepackage{amsmath,amssymb,amsfonts,amsthm}
\usepackage[margin=2.4cm]{geometry}
\usepackage{graphicx,float}
\usepackage{booktabs,longtable,array}
\usepackage{xcolor}
\usepackage{hyperref}
\hypersetup{colorlinks=true,linkcolor=blue,citecolor=blue,urlcolor=blue}
\usepackage{natbib}
\IfFontExistsTF{DejaVu Sans Mono}{\setmonofont{DejaVu Sans Mono}[Scale=0.85]}{}
```
