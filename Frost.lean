import Frost.Group.PrimeOrder
import Frost.Shamir.Poly
import Frost.Shamir.Lagrange
import Frost.Feldman.Commitment
import Frost.PoK.Schnorr
import Frost.PoK.VCVio
import Frost.DKG.Party
import Frost.DKG.Execution
import Frost.DKG.Correctness
import Frost.DKG.Properties
import Frost.DKG.SimKeyGen
import Frost.DKG.Secrecy
import Frost.DKG.Reduction
import Frost.DKG.Interface

/-!
  # FROST in Lean 4 — Phase 1: distributed key generation

  Root module: every module must be imported here, or the build does not check it.
  See `README.md` for the checked claims and `docs/PaperMap.md` for the map from KG20 to Lean.
-/
