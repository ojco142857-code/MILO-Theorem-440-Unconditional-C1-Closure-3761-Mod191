# Logro #29 — Teorema #440 de MILO (`c1_3761_4`)

**Cierre incondicional en `Z[i]/(191)` de la clase `a ≡ 4 (mod 8)` para la familia triprima `L = 5^a · 17 · 3761` en régimen `c = 1` y extensión a la progresión infinita `a = 8q + 4`**

*Unconditional closure in `Z[i]/(191)` of the exponent class `a ≡ 4 (mod 8)` for the triprime family `L = 5^a · 17 · 3761` in regime `c = 1`, and algebraic extension to the infinite progression `a = 8q + 4`*

- **Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)
- **Teorema del Índice Maestro:** `#440` (`MILO.Codigo05.Bloque2.c1_3761_4`, Sección `Código #5`, `FORMAL_N3/Codigo05_Familias_3761_7853_10133_Bloque2_C1.lean`, L107)
- **Verificación formal:** Lean `4.36.0` + Mathlib (`0` errores, `0` warnings, `0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar `[propext, Quot.sound]`)

---

## Español

### Resumen matemático
En el programa **MILO** para el problema del cuadrado mágico $3 \times 3$ de cuadrados estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 sumas mágicas, primitividad), las ramas $N_1$ ($\omega(E) = 1$) y $N_2$ ($\omega(E) = 2$) están completamente cerradas, y el frente activo se concentra en centros triprimos $N_3$ ($\omega(E) = 3$).

El **Teorema `#440`** (`c1_3761_4`) certifica que, para la familia triprima
$$L = 5^a \cdot 17 \cdot 3761 \qquad (5 \equiv 5,\; 17 \equiv 1,\; 3761 \equiv 1 \pmod 8),$$
en el régimen $c = 1$ (`SING = ((0,), (1,), (2,))`), el filtro gaussiano exacto sobre el primo inerte $s = 191 \equiv 3 \pmod 4$ elimina las $8$ subclases $k \in \{0,1,\dots,7\} \pmod 8$ de la clase de exponente $a \equiv 4 \pmod 8$ frente a los $48$ patrones admisibles (`0` sobrevivientes).

El módulo verificado (`Teorema440CierreC1Familia3761Verificado.lean`) demuestra además cinco motores estructurales:
1. **Normalización gaussiana exacta (`normalizacion_fases_3761_mod191_440`):** $5 = 1^2 + 2^2$, $17 = 1^2 + 4^2$, $3761 = 25^2 + 56^2$, con fases unitarias $h_0 = (15, 106)$, $h_1 = (179, 95)$, $h_2 = (71, 58) \in (\mathbb{Z}/191\mathbb{Z})[i]$, norma $N(h_j) = 1$, rotación pura $h_0^4 = (0, 190) = -i$, semiperíodo $h_0^8 = (190, 0) = -1$ y orden exacto $16$.
2. **Colapso geométrico en $a = 4$ (`colapso_rotacion_clase4_440`):** la rotación $-i$ satisface $\operatorname{Im}((-i)z) = -\operatorname{Re}(z)$, colapsando $s_1(4) = \{71, 120\}$, $s_2(4) = \{12, 179\}$, reduciendo los $4$ pares de `cop` a solo $2$ pares distintos ($\{59, 132\}$ y $\{74, 117\}$) e induciendo la simetría de reflexión $s_0(4, k) = s_0(4, 8 - k)$ para $k \in \{1, 2, 3\}$.
3. **Extensión a infinitos exponentes (`periodicidad_infinita_clase4_440`):** como $h_0^8 = -1$, para **todo** $q \in \mathbb{N}$ y **todo** $k \in \mathbb{N}$ la compatibilidad exacta en $a = 8q + 4$ se reduce a `false`, cerrando una progresión infinita de centros triprimos.
4. **Refuerzo a 96 patrones (`cierre_fuerte_96_patrones_440`):** incluso permitiendo $S_0 \in \{d_-, d_+\}$ (las $4 \times 24 = 96$ permutaciones totales), en $a = 4$ sobreviven `0` clases.
5. **Necesidad de hipótesis (`necesidad_hipotesis_440`):** contraejemplo exacto $(1, 0, 6, 1) \pmod 7$ mostrando por qué $s = 7$ no cierra `3761` (al tener $3761 \equiv 1 \pmod 8$), y falso candidato $(59, 71, 12, 130) \pmod{191}$ mostrando la necesidad del acoplamiento simultáneo $(y - x \in d_-) \wedge (y + x \in d_+)$.

### Delimitación honesta del alcance
Este logro cierra incondicionalmente la clase $a \equiv 4 \pmod 8$ ($a = 8q + 4$, $q \in \mathbb{N}$) de la familia $L = 5^a \cdot 17 \cdot 3761$ en el régimen $c = 1$ (pieza estructural del cierre global de $c = 1$ para esta familia junto con $a \not\equiv 4 \pmod 8$). **No** cierra por sí solo el régimen $c \ge 2$, ni el cierre global de $N_3$, ni la existencia o inexistencia general de un cuadrado mágico $9/9$ con $\omega(E) \ge 4$.

---

## English

### Mathematical Summary
Within the **MILO** research program on the strictly positive $3 \times 3$ magic square of squares ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 magic sums, primitivity), **Theorem `#440`** (`c1_3761_4`) proves that for the triprime family $L = 5^a \cdot 17 \cdot 3761$ in regime $c = 1$, the exact Gaussian filter modulo the inert prime $s = 191 \equiv 3 \pmod 4$ rules out all $8$ subclasses $k \in \mathrm{Fin}\;8$ for $a \equiv 4 \pmod 8$ across all $48$ admissible patterns (`0` survivors).

The verified Lake target (`Teorema440CierreC1Familia3761Verificado.lean`) further proves:
- Exact Gaussian normalization of $h_0 = (15, 106)$, $h_1 = (179, 95)$, $h_2 = (71, 58)$ in $(\mathbb{Z}/191\mathbb{Z})[i]$ with $N(h_j) = 1$, $h_0^4 = -i$, $h_0^8 = -1$, and order $16$;
- Geometric collapse induced by $h_0^4 = -i$ and reflection symmetry $k \leftrightarrow 8 - k$;
- **Unconditional algebraic extension to infinitely many exponents** $a = 8q + 4$ for all $q, k \in \mathbb{N}$;
- Strengthened elimination across all $96$ total permutations (`0` survivors);
- Two formalized necessity counterexamples: modulo $s = 7$ (`(1, 0, 6, 1) mod 7`) and without simultaneous sum-difference coupling modulo $191$ (`(59, 71, 12, 130) mod 191`).

### Honest Scope Delimitation
This package unconditionally closes the infinite arithmetic progression $a = 8q + 4$ ($q \in \mathbb{N}$) of the family $L = 5^a \cdot 17 \cdot 3761$ in regime $c = 1$. It does **not** by itself close $c \ge 2$, global $N_3$, or the general $9/9$ problem with $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos exactos)

| Archivo | Descripción |
| :--- | :--- |
| `Articulo_Cientifico_Teorema_440.pdf` / `.tex` | Artículo científico autocontenido (A4) |
| `Demostracion_Completa_Teorema_440.pdf` / `.tex` | Demostración paso a paso completa y tablas exactas (A4) |
| `Teorema440CierreC1Familia3761.lean` | Extracto puro del Teorema `#440` (`c1_3761_4`) |
| `Teorema440CierreC1Familia3761Verificado.lean` | Motores estructurales, extensión infinita y Teorema Maestro |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen certificado de compilación y axiomas |
| `verificacion_lean_registro.txt` | Salida íntegra de compilación en serie (`EXIT_CODE = 0`) |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible de Lake (`v4.36.0`) |
| `README.md` | Documentación científica bilingüe |

## Verificación reproducible (Lean 4.36.0)

```bash
export LEAN_NUM_THREADS=1
lake build Teorema440CierreC1Familia3761
lake build Teorema440CierreC1Familia3761Verificado
```

Todas las declaraciones verificadas dependen exclusivamente de los axiomas estándar constructivos `[propext, Quot.sound]`, con `0 sorry`, `0 sorryAx` y sin `native_decide`.
