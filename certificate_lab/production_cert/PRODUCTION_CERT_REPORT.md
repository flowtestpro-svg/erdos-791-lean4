# Production certificate for Erdős Problem #791

## Certified bounds

Let $A\subseteq\{0,\ldots,n\}$ have $k\ge1$ elements and cover every integer from $0$ through $n$ by sums of two elements, allowing repetition. The large-range and uniform estimates are

$$
n\le \frac{422777}{1000000}k^2+\frac{489}{50}k\quad(n\ge10^7),\qquad
n\le \frac{422777}{1000000}k^2+122k\quad(k\ge1).
$$

Consequently $\limsup_{k\to\infty} n_2^\flat(k)/k^2\le 0.422777$ and $\liminf_{n\to\infty}g(n)^2/n\ge1000000/422777>2.36531315$. The exact reciprocal lies strictly between $2.36531315$ and $2.36531316$. Integer division gives the lower decimal in units of $10^{-8}$.

| Comparison with the 64-leaf predecessor | Baseline | New coefficient minus baseline |
|---|---:|---:|
| Certified coefficient | $0.432333$ | $-0.009556$ exactly |
| Unrounded bottleneck estimate | $\approx0.432332159219$ | $\approx-0.009555159$ to nine decimal places |

## Structure and exact checks

The period is $6$, the horizon is $R=72$, and the tilt $\lambda=5/4$ uses $\rho_n=(8n-5)/(8n+5)$. The angular parameter is $\alpha_{\rm rat}=10471974/10000000<\pi/3$. The rational unit approximation to the sixth turn is
$$
w_6=\frac{236052993+408855776i}{472105985},\qquad
2\operatorname{Re}(w_6)-1=\frac1{472105985}.
$$
The degree-12 envelope uses 32 pairs of interval boxes at scale $10^8$, with $B_{\rm up}/D_{\rm wm}=295/10^6$. The exact discrete anchor slack exceeds $6.70\times10^{-6}$, above the $5\times10^{-6}$ threshold used in Lean.

The 748-leaf tree is a cover by closed cones. Adjacent cones share boundary rays. At harmonic 5 the axis-aligned root split yields quadrants with 702, 44, 1 and 1 leaves. The first two children are bisections and the other two are leaves. The 78 rotated splits use rays $(21,20),(-20,21),(-21,-20),(20,-21)$ divided by $29$. There are 81 axis-aligned splits and 270 bisections. The maximum depth is 20 and the largest ray denominator is 733. The 27 active harmonics are
$$
5,12,17,18,19,20,22,23,24,25,26,28,29,30,31,32,33,34,35,36,37,40,42,43,46,47,53.
$$

Each of 171 PSD leaves has 72 blocks. For all 12,312 blocks the verifier checks $D_Q Q_{\rm int}=\sum_j d_jv_jv_j^{\mathsf T}$ with $D_Q>0$ and $d_j\ge0$. Of the 8,163 blocks with zero leading entry, 7,378 are zero matrices and 785 have a nonzero trailing block. Integer row elimination independently gives 7,378, 109, 676 and 4,149 blocks of rank 0, 1, 2 and 3, respectively.

The three positive $W_{\max}$ values in millionths are 62 on leaf 63, 64,681 on leaf 311 and 75 on leaf 609. Thus the observed maximum is $0.064681$. The remaining 168 values are negative. Accounting for $\sum_r s_r$ in $w_{0,\rm eff}=w_0+W_{\max}+\sum_r s_r$ gives increases on leaves 63, 311, 476, 609, 642 and 649 and decreases on the other 165 PSD leaves.

At $N_0=10^7$ the worst finite ratio is $43040550000000/101804618904827\approx0.4227760043013064$ on leaf 296. The 50-digit continuous calculation at $\pi/3$ on that leaf gives approximately $0.4227690345666491$. The exact verifier checks the paired linear inequalities at $K_{\min}=4472$ and the two join conditions at $4722$ and $4723$ using $c_{\rm mid}=2241/5000$ and $d_{\rm mid}=17/10$. Run the independent intermediate bridge verifier as well to check that input certificate.

## Sampled diagnostics and continuous guarantees

The numerical verifier samples 16,385 equally spaced nodes including both endpoints on each arc using NumPy binary64. Leaf and node indices start at zero. The last column gives the exact SOS slacks that certify the corresponding inequalities on the full arcs.

| Quantity | Leaves | Minimizing leaf, node | Approximate binary64 grid minimum | Exact SOS slack |
|---|---:|---:|---:|---:|
| $K$ | 748 | 500, 12204 | $1.4130128\times10^{-5}$ | $9.3277091\times10^{-9}$ |
| $G$ | 748 | 6, 2091 | $1.4384526\times10^{-5}$ | $1.5648924\times10^{-9}$ |
| $W_{\max}-W$ | 171 | 631, 13626 | $2.7906414\times10^{-5}$ | $3.8427943\times10^{-9}$ |

## Replay

Run these commands from this directory. The first exercises the generator's metadata formatter without importing the discovery solver or rewriting the certificate. The second checks the metadata independently by rational inequalities and verifies the integer witnesses. The third uses 50-digit interval arithmetic for the envelope and integrals, 50-digit point calculations for eigenvalues and binary64 for the grids.

```sh
python3 generate_nextgen_cert.py --check-metadata
python3 verify_nextgen_cert_exact.py
python3 verify_nextgen_cert_mpmath50.py
```

The last two commands write the deterministic reference reports in this directory. Their JSON excludes elapsed time. The low binary64 digits can vary with the numerical libraries.
