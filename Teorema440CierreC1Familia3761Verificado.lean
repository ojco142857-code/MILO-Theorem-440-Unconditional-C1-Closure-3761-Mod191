import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Teorema440CierreC1Familia3761

/-!
# Verificación estructural y extensión algebraica del Teorema #440 (`c1_3761_4`)

Objetivo Lake autocontenido para el **Logro `#29` — Teorema `#440`** de MILO.
Reexporta el Teorema `#440` (`MILO.Codigo05.Bloque2.c1_3761_4`) y certifica en Lean 4.36.0
+ Mathlib sus motores estructurales:

1. `normalizacion_fases_3761_mod191_440`: verificación exacta en `(ℤ/191ℤ)[i]` de las fases
   normalizadas `h0 = (15, 106)`, `h1 = (179, 95)`, `h2 = (71, 58)` a partir de
   `5 = 1^2 + 2^2`, `17 = 1^2 + 4^2`, `3761 = 25^2 + 56^2`, sus normas `N(h_j) = 1`,
   la rotación pura `h0^4 = (0, 190) = -i`, el semiperíodo `h0^8 = (190, 0) = -1` y el
   orden exacto `h0^16 = (1, 0)`.
2. `colapso_rotacion_clase4_440`: colapso geométrico inducido por `h0^4 = -i` en `a = 4`
   (`s1(4) = {71, 120}`, `s2(4) = {12, 179}`, colapso de `cop4` a 2 pares distintos y
   simetría de reflexión `s0(4, k) = s0(4, 8 - k)` para `k ∈ {1, 2, 3}`).
3. `periodicidad_infinita_clase4_440`: extensión algebraica **para infinitos exponentes**
   `a = 8 * q + 4` (`∀ q k : ℕ`) mediante potencia exacta `gpow` en `(ℤ/191ℤ)[i]`:
   como `h0^8 = (-1, 0)`, los conjuntos de proyecciones imaginarias con signo son
   exactamente periódicos de período `8`, de modo que `#440` excluye toda la progresión
   infinita `L = 5^(8q+4) · 17 · 3761` (`q ∈ ℕ`) en `c = 1`.
4. `cierre_fuerte_96_patrones_440`: refuerzo en `a = 4` mostrando que incluso las `96`
   permutaciones totales (sin prohibir `S0 ∈ {dm, dp}`) arrojan `0` sobrevivientes.
5. `necesidad_hipotesis_440`: dos contraejemplos exactos formalizados:
   - en el módulo inerte pequeño `s = 7`, la familia `3761` (`3761 ≡ 1 mod 8`) deja vivo
     el testigo `(x, y, y - x, y + x) = (1, 0, 6, 1) (mod 7)` en `a = 4, k = 0`;
   - en `s = 191`, al suprimir la condición acoplada `y + x ∈ dp`, aparece el falso
     candidato `(59, 71, 12, 130) (mod 191)` en `a = 4, k = 0` (`130 ∉ {59, 132}`).
6. `teorema_maestro_440_cierre_c1_3761_clase4`: síntesis maestra sin `sorry` ni `native_decide`.
-/

namespace MILO.Logro29.Teorema440

open MILO.Codigo05.Bloque2

def h0 : GZ 191 := (15, 106)
def h1 : GZ 191 := (179, 95)
def h2 : GZ 191 := (71, 58)

def normG {s : ℕ} (z : GZ s) : ZMod s :=
  z.1 * z.1 + z.2 * z.2

def negG {s : ℕ} (z : GZ s) : GZ s :=
  (-z.1, -z.2)

/-- Potencia gaussiana recursiva exacta para exponentes arbitrarios `n : ℕ`. -/
def gpow {s : ℕ} (z : GZ s) : ℕ → GZ s
  | 0 => (1, 0)
  | n + 1 => gm (gpow z n) z

lemma gm_assoc {s : ℕ} (a b c : GZ s) : gm (gm a b) c = gm a (gm b c) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  ext <;> dsimp [gm] <;> ring

lemma gm_one_left {s : ℕ} (z : GZ s) : gm (1, 0) z = z := by
  rcases z with ⟨x, y⟩
  ext <;> dsimp [gm] <;> ring

lemma gm_one_right {s : ℕ} (z : GZ s) : gm z (1, 0) = z := by
  rcases z with ⟨x, y⟩
  ext <;> dsimp [gm] <;> ring

lemma gm_neg_one_left {s : ℕ} (z : GZ s) : gm (-1, 0) z = negG z := by
  rcases z with ⟨x, y⟩
  ext <;> dsimp [gm, negG] <;> ring

lemma gm_neg_left {s : ℕ} (z w : GZ s) : gm (negG z) w = negG (gm z w) := by
  rcases z with ⟨z1, z2⟩
  rcases w with ⟨w1, w2⟩
  ext <;> dsimp [gm, negG] <;> ring

lemma negG_negG {s : ℕ} (z : GZ s) : negG (negG z) = z := by
  rcases z with ⟨x, y⟩
  ext <;> dsimp [negG] <;> ring

lemma gpow_add {s : ℕ} (z : GZ s) (m n : ℕ) : gpow z (m + n) = gm (gpow z m) (gpow z n) := by
  induction n with
  | zero => simp [gpow, gm_one_right]
  | succ n ih =>
      rw [Nat.add_succ, gpow, ih, gpow, gm_assoc]

lemma gpow_h0_8 : gpow h0 8 = (-1, 0) := by
  decide

lemma gpow_h0_8q (q : ℕ) :
    gpow h0 (8 * q) = if q % 2 = 0 then (1, 0) else (-1, 0) := by
  induction q with
  | zero => simp [gpow]
  | succ q ih =>
      have hmul : 8 * (q + 1) = 8 * q + 8 := by omega
      rw [hmul, gpow_add, ih, gpow_h0_8]
      by_cases hq : q % 2 = 0
      · have hq1 : (q + 1) % 2 ≠ 0 := by omega
        simp [hq, hq1, gm_one_left]
      · have hq1 : (q + 1) % 2 = 0 := by omega
        simp [hq, hq1]
        decide

lemma gpow_h0_8q_add_4 (q : ℕ) :
    gpow h0 (8 * q + 4) = if q % 2 = 0 then gp h0 4 else negG (gp h0 4) := by
  rw [gpow_add, gpow_h0_8q]
  have h4 : gpow h0 4 = gp h0 4 := by decide
  rw [h4]
  by_cases hq : q % 2 = 0
  · simp [hq, gm_one_left]
  · simp [hq, gm_neg_one_left]

/-- Versión de compatibilidad con potencia exacta `gpow` para exponentes arbitrarios `a, k : ℕ`. -/
def compat3761Exact (a k : ℕ) : Bool :=
  let p := gpow h0 a
  let cop : List (List (ZMod 191)) :=
    [pmList (gm (gm p h1) h2).2,
     pmList (gm (gm p h1) (conjG h2)).2,
     pmList (gm (gm p (conjG h1)) h2).2,
     pmList (gm (gm p (conjG h1)) (conjG h2)).2]
  let ak := (a % 8 + 8 - k % 8) % 8
  let s0 := imag3 h0 h1 h2 ak 1 1
  let s1 :=
    let l0 := [p, conjG p]
    let l1 := [(1, 0), conjG (1, 0)]
    let l2 := [h2, conjG h2]
    dedup <| l0.flatMap fun z0 => l1.flatMap fun z1 => l2.map fun z2 => (gm (gm z0 z1) z2).2
  let s2 :=
    let l0 := [p, conjG p]
    let l1 := [h1, conjG h1]
    let l2 := [(1, 0), conjG (1, 0)]
    dedup <| l0.flatMap fun z0 => l1.flatMap fun z1 => l2.map fun z2 => (gm (gm z0 z1) z2).2
  let check3 (x y z : List (ZMod 191)) : Bool :=
    patOK s0 x y z || patOK s0 x z y || patOK x s0 y z || patOK x s0 z y
  cop.any fun vc =>
    check3 vc s1 s2 || check3 s1 vc s2 || check3 s2 vc s1

/-- Motor 1: Normalización exacta en `(ℤ/191ℤ)[i]`, normas unitarias y órdenes de `h0, h1, h2`. -/
theorem normalizacion_fases_3761_mod191_440 :
    (5 = 1 ^ 2 + 2 ^ 2 ∧ 17 = 1 ^ 2 + 4 ^ 2 ∧ 3761 = 25 ^ 2 + 56 ^ 2) ∧
    (5 % 8 = 5 ∧ 17 % 8 = 1 ∧ 3761 % 8 = 1 ∧ 191 % 4 = 3) ∧
    (gpow ((1 : ZMod 191), (2 : ZMod 191)) 4 = ((5 ^ 2 : ZMod 191) * h0.1, (5 ^ 2 : ZMod 191) * h0.2) ∧
     gpow ((1 : ZMod 191), (4 : ZMod 191)) 4 = ((17 ^ 2 : ZMod 191) * h1.1, (17 ^ 2 : ZMod 191) * h1.2) ∧
     gpow ((25 : ZMod 191), (56 : ZMod 191)) 4 = ((3761 ^ 2 : ZMod 191) * h2.1, (3761 ^ 2 : ZMod 191) * h2.2)) ∧
    (normG h0 = 1 ∧ normG h1 = 1 ∧ normG h2 = 1) ∧
    (gpow h0 4 = (0, 190) ∧ gpow h0 8 = (190, 0) ∧ gpow h0 16 = (1, 0)) := by
  decide

/-- Motor 2: Colapso geométrico en `a = 4` por la rotación pura `h0^4 = -i` y simetría `k ↔ 8 - k`. -/
theorem colapso_rotacion_clase4_440 :
    (∀ z : GZ 191, (gm (0, 190) z).2 = -z.1) ∧
    (pmList (gm (gm (gp h0 4) h1) h2).2 = pmList (gm (gm (gp h0 4) (conjG h1)) (conjG h2)).2) ∧
    (pmList (gm (gm (gp h0 4) h1) (conjG h2)).2 = pmList (gm (gm (gp h0 4) (conjG h1)) h2).2) ∧
    (imag3 h0 h1 h2 4 0 1 = [120, 71] ∧ imag3 h0 h1 h2 4 1 0 = [12, 179]) ∧
    (let sameSet (l1 l2 : List (ZMod 191)) : Bool :=
       l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)
     sameSet (imag3 h0 h1 h2 3 1 1) (imag3 h0 h1 h2 5 1 1) = true ∧
     sameSet (imag3 h0 h1 h2 2 1 1) (imag3 h0 h1 h2 6 1 1) = true ∧
     sameSet (imag3 h0 h1 h2 1 1 1) (imag3 h0 h1 h2 7 1 1) = true) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro ⟨x, y⟩
  change (0 : ZMod 191) * y + (190 : ZMod 191) * x = -x
  have h190 : (190 : ZMod 191) = -1 := by decide
  rw [h190]
  ring

private lemma compat3761Exact_4_mod : ∀ k : Fin 8, compat3761Exact 4 k.val = false := by
  decide

private lemma compat3761Exact_12_mod : ∀ k : Fin 8, compat3761Exact 12 k.val = false := by
  decide

/-- Motor 3: Extensión algebraica del Teorema `#440` a la progresión infinita `a = 8 * q + 4`
y a todo `k : ℕ`, probada sin cota superior sobre `q` ni sobre `k`. -/
theorem periodicidad_infinita_clase4_440 :
    ∀ q k : ℕ, compat3761Exact (8 * q + 4) k = false := by
  intro q k
  have ha8 : (8 * q + 4) % 8 = 4 := by omega
  have hpow := gpow_h0_8q_add_4 q
  have hklt : k % 8 < 8 := Nat.mod_lt k (by omega)
  by_cases hq : q % 2 = 0
  · have hp : gpow h0 (8 * q + 4) = gpow h0 4 := by
      rw [hpow]
      simp [hq]
      decide
    have heq : compat3761Exact (8 * q + 4) k = compat3761Exact 4 (k % 8) := by
      dsimp only [compat3761Exact]
      rw [hp, ha8]
      simp
    rw [heq]
    exact compat3761Exact_4_mod ⟨k % 8, hklt⟩
  · have hp : gpow h0 (8 * q + 4) = gpow h0 12 := by
      rw [hpow]
      simp [hq]
      decide
    have h12 : (12 : ℕ) % 8 = 4 := by decide
    have heq : compat3761Exact (8 * q + 4) k = compat3761Exact 12 (k % 8) := by
      dsimp only [compat3761Exact]
      rw [hp, ha8, h12]
      simp
    rw [heq]
    exact compat3761Exact_12_mod ⟨k % 8, hklt⟩

/-- Compatibilidad ampliada a las 96 permutaciones totales (4 identidades × 24 permutaciones),
permitiendo incluso `S0 ∈ {dm, dp}` en `a = 4`. -/
def compat3761All96 (k : ℕ) : Bool :=
  let cop : List (List (ZMod 191)) :=
    [pmList (gm (gm (gp h0 4) h1) h2).2,
     pmList (gm (gm (gp h0 4) h1) (conjG h2)).2,
     pmList (gm (gm (gp h0 4) (conjG h1)) h2).2,
     pmList (gm (gm (gp h0 4) (conjG h1)) (conjG h2)).2]
  let ak := (4 + 8 - k) % 8
  let s0 := imag3 h0 h1 h2 ak 1 1
  let s1 := imag3 h0 h1 h2 4 0 1
  let s2 := imag3 h0 h1 h2 4 1 0
  let checkPair (a b c d : List (ZMod 191)) : Bool :=
    patOK a b c d || patOK a b d c || patOK b a c d || patOK b a d c
  cop.any fun vc =>
    checkPair s0 vc s1 s2 || checkPair s0 s1 vc s2 || checkPair s0 s2 vc s1 ||
    checkPair vc s1 s0 s2 || checkPair vc s2 s0 s1 || checkPair s1 s2 s0 vc

/-- Motor 4: Refuerzo a 96 patrones totales en `a = 4` (`0` sobrevivientes). -/
theorem cierre_fuerte_96_patrones_440 :
    ∀ k : Fin 8, compat3761All96 k.val = false := by
  decide

/-- Motor 5: Necesidad de las hipótesis (`s = 191` frente a `s = 7`, y acoplamiento simultáneo
`(y - x ∈ dm) ∧ (y + x ∈ dp)` frente a solo `y - x ∈ dm`). -/
theorem necesidad_hipotesis_440 :
    (let h0_7 : GZ 7 := (0, 1)
     let h1_7 : GZ 7 := (0, 6)
     let h2_7 : GZ 7 := (1, 0)
     let s0_7 := imag3 h0_7 h1_7 h2_7 0 1 1
     let s1_7 := imag3 h0_7 h1_7 h2_7 4 0 1
     let s2_7 := imag3 h0_7 h1_7 h2_7 4 1 0
     let vc_7 := pmList (gm (gm (gp h0_7 4) h1_7) h2_7).2
     patOK s0_7 s1_7 vc_7 s2_7 = true ∧
     (1 : ZMod 7) ∈ s0_7 ∧ (0 : ZMod 7) ∈ s1_7 ∧
     ((0 : ZMod 7) - 1) ∈ vc_7 ∧ ((0 : ZMod 7) + 1) ∈ s2_7) ∧
    (let s0_0 := imag3 h0 h1 h2 4 1 1
     let s1_0 := imag3 h0 h1 h2 4 0 1
     let s2_0 := imag3 h0 h1 h2 4 1 0
     let vc_0 := pmList (gm (gm (gp h0 4) h1) h2).2
     (59 : ZMod 191) ∈ s0_0 ∧ (71 : ZMod 191) ∈ s1_0 ∧
     ((71 : ZMod 191) - 59) ∈ s2_0 ∧ ((71 : ZMod 191) + 59) ∉ vc_0) := by
  decide

/-- **Teorema Maestro del Logro `#29` (Teorema `#440` de MILO).** -/
theorem teorema_maestro_440_cierre_c1_3761_clase4 :
    (∀ k : Fin 8, compat3761 4 k.val = false) ∧
    (∀ q k : ℕ, compat3761Exact (8 * q + 4) k = false) ∧
    (∀ k : Fin 8, compat3761All96 k.val = false) ∧
    (normG h0 = 1 ∧ gpow h0 4 = (0, 190) ∧ gpow h0 8 = (190, 0) ∧ gpow h0 16 = (1, 0)) := by
  refine ⟨c1_3761_4, periodicidad_infinita_clase4_440, cierre_fuerte_96_patrones_440, ?_⟩
  have hn := normalizacion_fases_3761_mod191_440
  exact ⟨hn.2.2.2.1.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2⟩

#print axioms MILO.Codigo05.Bloque2.c1_3761_4
#print axioms normalizacion_fases_3761_mod191_440
#print axioms colapso_rotacion_clase4_440
#print axioms periodicidad_infinita_clase4_440
#print axioms cierre_fuerte_96_patrones_440
#print axioms necesidad_hipotesis_440
#print axioms teorema_maestro_440_cierre_c1_3761_clase4

end MILO.Logro29.Teorema440
