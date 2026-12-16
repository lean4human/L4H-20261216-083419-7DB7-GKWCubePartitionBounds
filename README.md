# Quantitative bounds for counts of subcube partitions

## Original statement

For some absolute $C>0$ and all sufficiently large $d$, $a-Cnd^{-1/3}(\log d)^{4/3}\le\log R\le\log Z\le\log f\le a+Cnd^{-1/4}$ and $\log Z\le a+Cnd^{-1/3}$.

## Source or original work

Guo, Kuang and Wang give the proof in the cited edition.

## Definitions and assumptions

A subcube of the binary cube fixes some coordinates. Its dimension counts the free coordinates. Put $n=2^{d-1}$. Write $f_D(d)$ for the number of partitions with dimensions in $D$, a single index for one allowed dimension and no index for unrestricted dimensions. $p=\sqrt3-1$, $\alpha=(1-p)/2$, $\gamma=-\log p-\alpha$, $a=n(\log d-1+\gamma)$. $R=f_{\{1,2\}}(d)$, $Z=f_{\{0,1,2\}}(d)$, $f=f(d)$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 3, Theorem 1.2

Theorem 1.2 . There exists an absolute constant C>0 such that, for all sufficiently large d , \begin{split}n(\log d-1+\gamma)-C\,n\,d^{-1/3}(\log d)^{4/3}&\leq\log R_{d}\leq\log Z_{d}\leq\log f(d)\\ &\leq n(\log d-1+\gamma)+C\,n\,d^{-1/4}.\end{split} (1.4) Moreover, \log Z_{d}\leq n(\log d-1+\gamma)+C\,n\,d^{-1/3} .
