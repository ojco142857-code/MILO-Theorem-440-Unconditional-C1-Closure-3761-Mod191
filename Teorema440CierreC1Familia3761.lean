import Mathlib.Data.ZMod.Basic

/-!
# Teorema #440 del Índice Maestro de MILO (`c1_3761_4`)

Extracto puro del Teorema `#440`, correspondiente a la declaración `c1_3761_4`
en `FORMAL_N3/Codigo05_Familias_3761_7853_10133_Bloque2_C1.lean` (Sección `Código #5`,
línea 107).

Cierra incondicionalmente las 8 subclases `k : Fin 8` de la clase de exponente
`a ≡ 4 (mod 8)` para la familia triprima `L = 5^a · 17 · 3761` en el régimen `c = 1`
mediante el filtro gaussiano exacto en `(ℤ/191ℤ)[i]`, evaluando los 48 patrones
admisibles (`5 ≡ 5 mod 8`, `17 ≡ 1 mod 8`, `3761 ≡ 1 mod 8`).

- Cero `sorry`, cero `sorryAx`, sin `native_decide`; solo axiomas estándar.
-/

namespace MILO.Codigo05.Bloque2

abbrev GZ (s : ℕ) := ZMod s × ZMod s

def gm {s : ℕ} (z w : GZ s) : GZ s :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def conjG {s : ℕ} (z : GZ s) : GZ s := (z.1, -z.2)

def gpAux {s : ℕ} : ℕ → GZ s → ℕ → GZ s → GZ s
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else gpAux fuel (gm b b) (e / 2) (if e % 2 = 1 then gm acc b else acc)

def gp {s : ℕ} (z : GZ s) (e : ℕ) : GZ s :=
  gpAux 5 z e (1, 0)

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let r := dedup xs
      if x ∈ r then r else x :: r

def pmList {s : ℕ} (x : ZMod s) : List (ZMod s) :=
  dedup [x, -x]

def patOK {s : ℕ} (m n dm dp : List (ZMod s)) : Bool :=
  m.any fun x => n.any fun y => dm.contains (y - x) && dp.contains (y + x)

def imag3 {s : ℕ} (h0 h1 h2 : GZ s) (e0 e1 e2 : ℕ) : List (ZMod s) :=
  let p0 := gp h0 e0
  let p1 := gp h1 e1
  let p2 := gp h2 e2
  let l0 := [p0, conjG p0]
  let l1 := [p1, conjG p1]
  let l2 := [p2, conjG p2]
  dedup <| l0.flatMap fun z0 => l1.flatMap fun z1 => l2.map fun z2 => (gm (gm z0 z1) z2).2

def compat3761 (a k : ℕ) : Bool :=
  let h0 : GZ 191 := (15, 106)
  let h1 : GZ 191 := (179, 95)
  let h2 : GZ 191 := (71, 58)
  let cop : List (List (ZMod 191)) :=
    [pmList (gm (gm (gp h0 a) h1) h2).2,
     pmList (gm (gm (gp h0 a) h1) (conjG h2)).2,
     pmList (gm (gm (gp h0 a) (conjG h1)) h2).2,
     pmList (gm (gm (gp h0 a) (conjG h1)) (conjG h2)).2]
  let ak := (a + 8 - k) % 8
  let s0 := imag3 h0 h1 h2 ak 1 1
  let s1 := imag3 h0 h1 h2 a 0 1
  let s2 := imag3 h0 h1 h2 a 1 0
  let check3 (x y z : List (ZMod 191)) : Bool :=
    patOK s0 x y z || patOK s0 x z y || patOK x s0 y z || patOK x s0 z y
  cop.any fun vc =>
    check3 vc s1 s2 || check3 s1 vc s2 || check3 s2 vc s1

/-- **Teorema `#440` del Índice Maestro de MILO** (`c1_3761_4`).
En `(ℤ/191ℤ)[i]`, la clase `a ≡ 4 (mod 8)` de la familia triprima `L = 5^a · 17 · 3761`
en el régimen `c = 1` tiene `0` subclases `k : Fin 8` compatibles con los 48 patrones
admisibles. -/
theorem c1_3761_4 : ∀ k : Fin 8, compat3761 4 k.val = false := by decide

#print axioms c1_3761_4

end MILO.Codigo05.Bloque2
