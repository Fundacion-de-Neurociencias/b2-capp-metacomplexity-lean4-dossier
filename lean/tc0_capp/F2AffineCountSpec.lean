namespace F2Affine

def xorVec {r : Nat} (u v : Fin r → Bool) : Fin r → Bool :=
  fun i => xor (u i) (v i)

/-- Exact sum `∑_{x ∈ {0,1}^|cols|} f(c ⊕ ∑_j x_j · cols[j])` in pure `Init`. -/
def evalAffineSum {r : Nat} :
    List (Fin r → Bool) → (Fin r → Bool) → ((Fin r → Bool) → Nat) → Nat
  | [],      c, f => f c
  | v :: vs, c, f => evalAffineSum vs c f + evalAffineSum vs (xorVec c v) f

def extractFirst {α : Type} (p : α → Bool) : List α → Option (α × List α)
  | []      => none
  | x :: xs =>
      if p x then some (x, xs)
      else match extractFirst p xs with
        | none         => none
        | some (y, ys) => some (y, x :: ys)

/-- Column-echelon Gaussian elimination over `F_2^r` with pivots at rows `p = 0 .. r - 1`. -/
def echelonAux {r : Nat} (fuel p : Nat) (hp : p + fuel = r)
    (cols : List (Fin r → Bool)) : List (Fin r → Bool) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
      let idx : Fin r := ⟨p, by omega⟩
      match extractFirst (fun v => v idx) cols with
      | none => echelonAux fuel' (p + 1) (by omega) cols
      | some (piv, rest) =>
          let tail := rest.map (fun v => if v idx then xorVec v piv else v)
          piv :: echelonAux fuel' (p + 1) (by omega) tail

def echelonBasis {r : Nat} (cols : List (Fin r → Bool)) : List (Fin r → Bool) :=
  echelonAux r 0 (Nat.zero_add r) cols

end F2Affine
