import Frattini
import RelatorWitnesses

set_option autoImplicit false

namespace Family046

def complementColumns (u v : Coefficients) (image : Columns) : Columns :=
  fun j =>
    let k := j % 8
    let c := multiply (power u (2 * (k / 4))) (power v (k % 4))
    if j < 8 then c else act image c

def checkBasisInverse (columns inverse : Columns) : Bool := allColumns fun j =>
    act columns (inverse j) == shiftBasis j && act inverse (columns j) == shiftBasis j

def checkRelatorBasis (a c : ℕ) : Bool :=
  let u := shiftLinear a c
  let witnesses := relatorWitnesses[4 * a + c]!
  ((nonzeroForms.zipIdx).all fun (v, index) =>
    (v == u) ||
      let pair := witnesses[index]!
      checkBasisInverse (complementColumns u v (sigmaMinusIdentity a c)) (fun j => (pair[0]!)[j]!) &&
        checkBasisInverse (complementColumns u v (sigma a c)) (fun j => (pair[1]!)[j]!))

set_option maxRecDepth 4096 in
theorem relator_basis_checks (a c : Fin 4) :
    shiftLinear a c ≠ 0 → checkRelatorBasis a c = true := by
  fin_cases a <;> fin_cases c <;> decide

end Family046
