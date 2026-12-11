module

public import TfnpLean.Results.EndOfLineFNP
public import TfnpLean.Results.PureCircuitFNP
public import TfnpLean.Results.BimatrixNashFNP
public import TfnpLean.Results.PureCircuitToBimatrixPolyTime
public import TfnpLean.Results.BimatrixNashToEndOfLinePolyTime

/-!
# Membership and completeness of Bimatrix-Nash and Pure-Circuit in PPAD

Composes:
* `BimatrixNash.encoded ∈ FNP` with `BimatrixNash.reducesTo_endOfLine` and
  `EndOfLine.problem_isTotal` to show `BimatrixNash.encoded ∈ PPAD`, giving
  `BimatrixNash.complete_PPAD : Complete PPAD BimatrixNash.encoded`.
* `PureCircuit.encoded norPurify ∈ FNP` with `PureCircuit.reducesTo_bimatrixNash` and
  `BimatrixNash.reducesTo_endOfLine` to show `PureCircuit.encoded norPurify ∈ PPAD`, giving
  `PureCircuit.complete_PPAD : Complete PPAD (PureCircuit.encoded PureCircuit.norPurify)`.
-/

namespace TfnpLean

open PureCircuit

namespace BimatrixNash

/-- `BimatrixNash.encoded` is total via the Lemke-Howson reduction to `EndOfLine.encoded`. -/
public theorem encoded_isTotal : BimatrixNash.encoded.IsTotal :=
  reducesTo_endOfLine.isTotal EndOfLine.problem_isTotal

/-- `BimatrixNash.encoded` belongs to `TFNP`. -/
public theorem encoded_mem_TFNP : BimatrixNash.encoded ∈ TFNP :=
  ⟨encoded_mem_FNP, encoded_isTotal⟩

/-- `BimatrixNash.encoded` belongs to `PPAD`. -/
public theorem mem_PPAD : BimatrixNash.encoded ∈ PPAD :=
  ⟨encoded_mem_TFNP, reducesTo_endOfLine⟩

/-- `BimatrixNash.encoded` is `PPAD`-complete. -/
public theorem complete_PPAD : Complete PPAD BimatrixNash.encoded :=
  ⟨mem_PPAD, hard_PPAD⟩

end BimatrixNash

namespace PureCircuit

/-- `PureCircuit.encoded norPurify` reduces to `EndOfLine.encoded` via `BimatrixNash.encoded`. -/
public theorem reducesTo_endOfLine :
    ReducesTo (PureCircuit.encoded norPurify) EndOfLine.encoded :=
  reducesTo_bimatrixNash.trans BimatrixNash.reducesTo_endOfLine

/-- `PureCircuit.encoded norPurify` is total. -/
public theorem encoded_isTotal : (PureCircuit.encoded norPurify).IsTotal :=
  reducesTo_endOfLine.isTotal EndOfLine.problem_isTotal

/-- `PureCircuit.encoded norPurify` belongs to `TFNP`. -/
public theorem encoded_mem_TFNP : PureCircuit.encoded norPurify ∈ TFNP :=
  ⟨encoded_mem_FNP norPurify, encoded_isTotal⟩

/-- `PureCircuit.encoded norPurify` belongs to `PPAD`. -/
public theorem mem_PPAD : PureCircuit.encoded norPurify ∈ PPAD :=
  ⟨encoded_mem_TFNP, reducesTo_endOfLine⟩

/-- `PureCircuit.encoded norPurify` is `PPAD`-complete (DFHM24 Theorem 2.1). -/
public theorem complete_PPAD : Complete PPAD (PureCircuit.encoded norPurify) :=
  ⟨mem_PPAD, hard_PPAD⟩

end PureCircuit

end TfnpLean
