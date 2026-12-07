# Signed $W(F_4)$ Positivstellensatz Coercivity of $H_{\mathrm{ord}}$, Zero-Quadrature Proof of the 4D $D_4$ Coleman–Weinberg Antiparadox, and Wrap-Free $L=8$ $\mathrm{SU}(3)$ Lattice Yang–Mills QMC

**AIRR.SCIENCE Record:** `ARR-2026-1K4F6BC1KC9D5SS3`  
**Author:** Lluis Eriksson  
**License:** MIT

## Core Results

1. **Signed $W(F_4)$ Commutant on $B_{120}$ & Exact Pure $O(4)$ Classifier (`thm01`, `thm02`, `thm05`):**
   - Switching from the unsigned (twisted-coset) $W(F_4)$ action to the signed gauge-potential action ($A_i \mapsto -A_i$ when $g e_i = -e_j$) yields a **25-dimensional symmetric commutant** ($1{,}152$ vanishing pairs) with **12 exact rational central idempotents** ($\mathrm{glcm}=576$, all $300$ full $120\times 120$ centrality commutators $E_a B_j = B_j E_a$ verified, dims $1+1+4+4+6+8+8+12+16+18+18+24=120$).
   - Across all $14{,}400$ pairs in $B_{120} \times B_{120}$, the 3 symmetric odd bilinear $O(4)$ invariants $(e_a\cdot e_b,\ (m_a\cdot e_b)(m_b\cdot e_a),\ (m_a\cdot e_a)(m_b\cdot e_b))$ vanish simultaneously **if and only if** $(a,b)$ lies in the $1{,}152$-pair vanishing subspace, and together with 4 even $O(4)$ polynomials classify all 25 signed orbits with zero collisions.
2. **Global Sharp Spectral Bounds for $H_{\mathrm{ord}}(p) \equiv 3 H_{K_3}(p)$ (`thm04`, `thm06`, `thm07`):**
   - **Upper bound ($\lambda_{12} \le 48$) & 3-point triality $X$-orbit uniqueness:** Exact 2-orbit inner-shell identity $48 I_{12} - H_{\mathrm{ord}}(p) = 3 Z_{24}(p)^\dagger (4 I_{24} + A_{\mathrm{signed}}) Z_{24}(p)$ with spectrum $\{0^2, 2^8, 4^9, 8^4, 12^1\}$ and exact rank-2 $B_{24}$ kernel projector $24 P_{\ker,24} = [2,-2,0,2,-1,1,0,\dots,0]$.
   - **Global sharp IR acoustic coercivity ($\lambda_2(H_{\mathrm{ord}}(p)) \ge \frac{1}{3}\Delta_{D_4}(p)$):** Exact 12-entry small-integer Gram identity $12 H_{\mathrm{ord}}(p) + 18 v_0(p)v_0(p)^\dagger - 4\Delta_{D_4}(p) I_{12} = Z(p)^\dagger G_{\mathrm{coerc}} Z(p)$ ($\max|v| = 46$, rank 87, nullity 33, all 12 isotypic blocks exact rational sums of $\le 2$ squares).
3. **First Zero-Quadrature Analytic Proof of the 4D $D_4$ Coleman–Weinberg Antiparadox (`thm08`–`thm10`):**
   - Exact integer BZ trace moments $k=1..6$ for both $H_{\mathrm{alt}}$ (up to $31{,}121{,}411{,}328$) and $H_{\mathrm{ord}}$ (up to $12{,}250{,}559{,}232$), exact degree-6 Hermite–Rolle rational weight systems, kernel-verified $7\times 7$ rational Bernstein basis transformation $B M_{\mathrm{ord}} = T_{\mathrm{Bern}}$ certifying $b_0,\dots,b_5 \le 0$ and $b_6 = 0$ ($P_{\mathrm{lo}}(\lambda)\le 0$ on $[0,1]$), $D_4$ spherical $4$-design ($\sum (p\cdot e_j)^4 = 6\|p\|^4$), continuous 16-corner $24$-cell bound $\Delta_{D_4}(p)\ge 12$, and exact 18-term $\operatorname{arctanh}$ rational intervals prove:
     $$\delta_{\mathrm{CW}}^{D_4} = \langle\ln\det' H_{\mathrm{alt}}\rangle_{\mathrm{BZ}} - \langle\ln\det' H_{\mathrm{ord}}\rangle_{\mathrm{BZ}} \le -0.017446 < -\frac{17}{1000} < 0.$$
4. **Wrap-Free $L=8$ Tree Propagator & 21-Chain 4D $\mathrm{SU}(3)$ Cabibbo–Marinari QMC (`thm11`):**
   - On $L=8$ ($V=2{,}048$ sites, $24{,}576$ $\mathrm{SU}(3)$ links, $0$ $3\times 3$ wrap pairs vs.\ $6$ on $L=6$), tree-level $\chi_\perp^{\mathrm{tree}}(3,3) = +0.004792$ ($R_{\mathrm{tree}}^{L=8}(3,3) = 1.4416$) and all 9 non-perturbative $L=8$ chains give strictly positive $\chi_\perp(3,3) > 0$ ($+5.1\sigma$ to $+16.9\sigma$).
   - Hot-vs-cold $L=8$ controls catch a $-4.9\sigma$ finite-volume metastable sector trapping at $\beta=1.9$ and $\sim 3\sigma$ slow-mode autocorrelation in extended $2\times 2$ Creutz ratios at $\beta=1.5$; the cold-start magic ($w^*=2/3$) and hot-start pure $K_3$ branches exhibit strictly monotonic $\chi_\perp(3,3)$ in $\beta$.

## Reproduction

```bash
# 1. Zero-float symbolic verification (10/10 AST-audited certificates)
python src/verify_zero_float.py

# 2. Standalone Lean 4.36.0 formalization (2,395 lines, zero imports, zero sorry, -DwarningAsError=true)
#    SHA-256: bd2c7e672ac4569951a47cf7a783c66016e61b8268efcf171344f9cf5fc7773f
lean -DwarningAsError=true lean/D4HordCoercivityAndZeroQuadCW.lean

# 3. Full pytest regression suite (16/16 tests)
pytest -v tests/test_verify.py

# 4. Exact L=8 wrap-free tree propagator benchmark
python src/verify_l8_tree_propagator.py

# 5. Re-generate Type-42 PDF figures
python src/make_figures.py
```
