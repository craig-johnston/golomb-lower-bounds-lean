import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208058 : CertTree := (.conflictDup 4 7 8 11)
theorem t208058_ok : checkTreeNode 12 85 15 [2,4,11,0,9,1,12,7,14,3,5] [] [] t208058 = true := by
  decide +kernel
def t208057 : CertTree := (.conflictDup 1 4 4 8)
theorem t208057_ok : checkTreeNode 12 85 15 [2,4,11,14,9,1,12,7,0,3,5] [] [] t208057 = true := by
  decide +kernel
def t208056 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208056_ok : checkTreeNode 12 85 15 [2,4,11,0,9,1,12,7,0,3,5] [14] [] t208056 = true := by
  decide +kernel
def t208055 : CertTree := (.conflictDup 4 7 7 10)
theorem t208055_ok : checkTreeNode 12 85 15 [2,4,0,7,14,1,10,13,9,3,5] [] [] t208055 = true := by
  decide +kernel
def t208054 : CertTree := (.conflictDup 1 4 7 10)
theorem t208054_ok : checkTreeNode 12 85 15 [2,4,14,7,0,1,10,13,9,3,5] [] [] t208054 = true := by
  decide +kernel
def t208053 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t208053_ok : checkTreeNode 12 85 15 [2,4,0,7,0,1,10,13,9,3,5] [14] [] t208053 = true := by
  decide +kernel
def t201463 : CertTree := (.conflictDup 3 6 8 11)
theorem t201463_ok : checkTreeNode 12 85 14 [2,4,12,11,9,1,0,7,13,3,5] [] [] t201463 = true := by
  decide +kernel
def t201462 : CertTree := (.conflictDup 3 5 6 8)
theorem t201462_ok : checkTreeNode 12 85 14 [2,4,12,11,9,1,13,7,0,3,5] [] [] t201462 = true := by
  decide +kernel
def t201461 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201461_ok : checkTreeNode 12 85 14 [2,4,12,11,9,1,0,7,0,3,5] [13] [] t201461 = true := by
  decide +kernel
def t201460 : CertTree := (.branch false t208056 [(3,t208057),(8,t208058)])
theorem t201460_ok : checkTreeNode 12 85 14 [2,4,11,0,9,1,12,7,0,3,5] [] [] t201460 = true := by
  dsimp only [t201460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208056_ok,t208057_ok,t208058_ok]
  decide +kernel
def t201459 : CertTree := (.conflictDup 3 5 8 11)
theorem t201459_ok : checkTreeNode 12 85 14 [2,4,11,12,9,1,0,7,13,3,5] [] [] t201459 = true := by
  decide +kernel
def t201458 : CertTree := (.conflictDup 3 5 5 8)
theorem t201458_ok : checkTreeNode 12 85 14 [2,4,11,12,9,1,13,7,0,3,5] [] [] t201458 = true := by
  decide +kernel
def t201457 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201457_ok : checkTreeNode 12 85 14 [2,4,11,12,9,1,0,7,0,3,5] [13] [] t201457 = true := by
  decide +kernel
def t201456 : CertTree := (.branch false t208053 [(2,t208054),(4,t208055)])
theorem t201456_ok : checkTreeNode 12 85 14 [2,4,0,7,0,1,10,13,9,3,5] [] [] t201456 = true := by
  dsimp only [t201456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208053_ok,t208054_ok,t208055_ok]
  decide +kernel
def t201455 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t201455_ok : checkTreeNode 12 85 14 [2,4,0,7,13,1,10,0,9,3,5] [] [] t201455 = true := by
  decide +kernel
def t201454 : CertTree := (.conflictDup 1 3 8 11)
theorem t201454_ok : checkTreeNode 12 85 14 [2,4,13,7,0,1,10,0,9,3,5] [] [] t201454 = true := by
  decide +kernel
def t201453 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t201453_ok : checkTreeNode 12 85 14 [2,4,0,7,0,1,10,0,9,3,5] [13] [] t201453 = true := by
  decide +kernel
def t201452 : CertTree := (.conflictDup 4 7 7 10)
theorem t201452_ok : checkTreeNode 12 85 14 [2,4,0,7,10,1,13,9,12,3,5] [] [] t201452 = true := by
  decide +kernel
def t201451 : CertTree := (.conflictDup 2 4 8 11)
theorem t201451_ok : checkTreeNode 12 85 14 [2,4,13,7,10,1,0,9,12,3,5] [] [] t201451 = true := by
  decide +kernel
def t201450 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201450_ok : checkTreeNode 12 85 14 [2,4,0,7,10,1,0,9,12,3,5] [13] [] t201450 = true := by
  decide +kernel
def t201449 : CertTree := (.conflictDup 4 6 8 10)
theorem t201449_ok : checkTreeNode 12 85 14 [2,4,0,7,13,1,9,12,11,3,5] [] [] t201449 = true := by
  decide +kernel
def t201448 : CertTree := (.conflictDup 0 3 8 11)
theorem t201448_ok : checkTreeNode 12 85 14 [2,4,13,7,0,1,9,12,11,3,5] [] [] t201448 = true := by
  decide +kernel
def t201447 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201447_ok : checkTreeNode 12 85 14 [2,4,0,7,0,1,9,12,11,3,5] [13] [] t201447 = true := by
  decide +kernel
def t201446 : CertTree := (.conflictDup 4 7 7 9)
theorem t201446_ok : checkTreeNode 12 85 14 [2,4,0,7,9,1,13,11,12,3,5] [] [] t201446 = true := by
  decide +kernel
def t201445 : CertTree := (.conflictDup 2 4 8 11)
theorem t201445_ok : checkTreeNode 12 85 14 [2,4,13,7,9,1,0,11,12,3,5] [] [] t201445 = true := by
  decide +kernel
def t201444 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201444_ok : checkTreeNode 12 85 14 [2,4,0,7,9,1,0,11,12,3,5] [13] [] t201444 = true := by
  decide +kernel
def t186245 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186245_ok : checkTreeNode 12 85 13 [2,4,0,11,0,1,9,7,12,3,5] [] [] t186245 = true := by
  decide +kernel
def t186244 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t186244_ok : checkTreeNode 12 85 13 [2,4,0,11,12,1,9,7,0,3,5] [] [] t186244 = true := by
  decide +kernel
def t186243 : CertTree := (.conflictDup 1 3 6 8)
theorem t186243_ok : checkTreeNode 12 85 13 [2,4,12,11,0,1,9,7,0,3,5] [] [] t186243 = true := by
  decide +kernel
def t186242 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186242_ok : checkTreeNode 12 85 13 [2,4,0,11,0,1,9,7,0,3,5] [12] [] t186242 = true := by
  decide +kernel
def t186241 : CertTree := (.conflictDup 3 5 8 11)
theorem t186241_ok : checkTreeNode 12 85 13 [2,4,0,11,9,1,0,7,12,3,5] [] [] t186241 = true := by
  decide +kernel
def t186240 : CertTree := (.conflictDup 3 5 5 8)
theorem t186240_ok : checkTreeNode 12 85 13 [2,4,0,11,9,1,12,7,0,3,5] [] [] t186240 = true := by
  decide +kernel
def t186239 : CertTree := (.branch false t201461 [(6,t201462),(8,t201463)])
theorem t186239_ok : checkTreeNode 12 85 13 [2,4,12,11,9,1,0,7,0,3,5] [] [] t186239 = true := by
  dsimp only [t186239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201461_ok,t201462_ok,t201463_ok]
  decide +kernel
def t186238 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186238_ok : checkTreeNode 12 85 13 [2,4,0,11,9,1,0,7,0,3,5] [12] [] t186238 = true := by
  decide +kernel
def t186237 : CertTree := (.conflictDup 1 3 8 10)
theorem t186237_ok : checkTreeNode 12 85 13 [2,4,11,0,9,1,0,7,12,3,5] [] [] t186237 = true := by
  decide +kernel
def t186236 : CertTree := (.advance 5 7 t201460)
theorem t186236_ok : checkTreeNode 12 85 13 [2,4,11,0,9,1,12,7,0,3,5] [] [] t186236 = true := by
  dsimp only [t186236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201460_ok]
  decide +kernel
def t186235 : CertTree := (.branch false t201457 [(6,t201458),(8,t201459)])
theorem t186235_ok : checkTreeNode 12 85 13 [2,4,11,12,9,1,0,7,0,3,5] [] [] t186235 = true := by
  dsimp only [t186235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201457_ok,t201458_ok,t201459_ok]
  decide +kernel
def t186234 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186234_ok : checkTreeNode 12 85 13 [2,4,11,0,9,1,0,7,0,3,5] [12] [] t186234 = true := by
  decide +kernel
def t186233 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186233_ok : checkTreeNode 12 85 13 [2,4,0,9,0,1,10,7,12,3,5] [] [] t186233 = true := by
  decide +kernel
def t186232 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t186232_ok : checkTreeNode 12 85 13 [2,4,0,9,12,1,10,7,0,3,5] [] [] t186232 = true := by
  decide +kernel
def t186231 : CertTree := (.conflictDup 0 3 5 8)
theorem t186231_ok : checkTreeNode 12 85 13 [2,4,12,9,0,1,10,7,0,3,5] [] [] t186231 = true := by
  decide +kernel
def t186230 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186230_ok : checkTreeNode 12 85 13 [2,4,0,9,0,1,10,7,0,3,5] [12] [] t186230 = true := by
  decide +kernel
def t186229 : CertTree := (.conflictDup 3 6 8 11)
theorem t186229_ok : checkTreeNode 12 85 13 [2,4,0,9,10,1,0,7,12,3,5] [] [] t186229 = true := by
  decide +kernel
def t186228 : CertTree := (.conflictDup 3 5 6 8)
theorem t186228_ok : checkTreeNode 12 85 13 [2,4,0,9,10,1,12,7,0,3,5] [] [] t186228 = true := by
  decide +kernel
def t186227 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t186227_ok : checkTreeNode 12 85 13 [2,4,12,9,10,1,0,7,0,3,5] [] [] t186227 = true := by
  decide +kernel
def t186226 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186226_ok : checkTreeNode 12 85 13 [2,4,0,9,10,1,0,7,0,3,5] [12] [] t186226 = true := by
  decide +kernel
def t186225 : CertTree := (.conflictDup 0 3 8 10)
theorem t186225_ok : checkTreeNode 12 85 13 [2,4,9,0,10,1,0,7,12,3,5] [] [] t186225 = true := by
  decide +kernel
def t186224 : CertTree := (.conflictDup 1 3 5 7)
theorem t186224_ok : checkTreeNode 12 85 13 [2,4,9,0,10,1,12,7,0,3,5] [] [] t186224 = true := by
  decide +kernel
def t186223 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t186223_ok : checkTreeNode 12 85 13 [2,4,9,12,10,1,0,7,0,3,5] [] [] t186223 = true := by
  decide +kernel
def t186222 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186222_ok : checkTreeNode 12 85 13 [2,4,9,0,10,1,0,7,0,3,5] [12] [] t186222 = true := by
  decide +kernel
def t186221 : CertTree := (.branch false t201453 [(2,t201454),(4,t201455),(7,t201456)])
theorem t186221_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,10,0,9,3,5] [] [] t186221 = true := by
  dsimp only [t186221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201453_ok,t201454_ok,t201455_ok,t201456_ok]
  decide +kernel
def t186220 : CertTree := (.conflictDup 5 8 8 11)
theorem t186220_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,10,9,12,3,5] [] [] t186220 = true := by
  decide +kernel
def t186219 : CertTree := (.conflictDup 3 5 6 8)
theorem t186219_ok : checkTreeNode 12 85 13 [2,4,0,7,12,1,10,9,0,3,5] [] [] t186219 = true := by
  decide +kernel
def t186218 : CertTree := (.conflictDup 2 4 6 8)
theorem t186218_ok : checkTreeNode 12 85 13 [2,4,12,7,0,1,10,9,0,3,5] [] [] t186218 = true := by
  decide +kernel
def t186217 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186217_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,10,9,0,3,5] [12] [] t186217 = true := by
  decide +kernel
def t186216 : CertTree := (.branch false t201450 [(2,t201451),(6,t201452)])
theorem t186216_ok : checkTreeNode 12 85 13 [2,4,0,7,10,1,0,9,12,3,5] [] [] t186216 = true := by
  dsimp only [t186216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201450_ok,t201451_ok,t201452_ok]
  decide +kernel
def t186215 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t186215_ok : checkTreeNode 12 85 13 [2,4,0,7,10,1,12,9,0,3,5] [] [] t186215 = true := by
  decide +kernel
def t186214 : CertTree := (.conflictDup 0 3 3 6)
theorem t186214_ok : checkTreeNode 12 85 13 [2,4,12,7,10,1,0,9,0,3,5] [] [] t186214 = true := by
  decide +kernel
def t186213 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186213_ok : checkTreeNode 12 85 13 [2,4,0,7,10,1,0,9,0,3,5] [12] [] t186213 = true := by
  decide +kernel
def t186212 : CertTree := (.branch false t201447 [(2,t201448),(4,t201449)])
theorem t186212_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,12,11,3,5] [] [] t186212 = true := by
  dsimp only [t186212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201447_ok,t201448_ok,t201449_ok]
  decide +kernel
def t186211 : CertTree := (.conflictDup 3 5 8 11)
theorem t186211_ok : checkTreeNode 12 85 13 [2,4,0,7,12,1,9,0,11,3,5] [] [] t186211 = true := by
  decide +kernel
def t186210 : CertTree := (.conflictDup 2 4 8 11)
theorem t186210_ok : checkTreeNode 12 85 13 [2,4,12,7,0,1,9,0,11,3,5] [] [] t186210 = true := by
  decide +kernel
def t186209 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186209_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,0,11,3,5] [12] [] t186209 = true := by
  decide +kernel
def t186208 : CertTree := (.conflictDup 6 8 8 11)
theorem t186208_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,11,12,3,5] [] [] t186208 = true := by
  decide +kernel
def t186207 : CertTree := (.conflictDup 3 6 6 8)
theorem t186207_ok : checkTreeNode 12 85 13 [2,4,0,7,12,1,9,11,0,3,5] [] [] t186207 = true := by
  decide +kernel
def t186206 : CertTree := (.dual 5 [(1,p 0x1725281e3148)] [])
theorem t186206_ok : checkTreeNode 12 85 13 [2,4,12,7,0,1,9,11,0,3,5] [] [] t186206 = true := by
  decide +kernel
def t186205 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t186205_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,11,0,3,5] [12] [] t186205 = true := by
  decide +kernel
def t186204 : CertTree := (.branch false t201444 [(2,t201445),(6,t201446)])
theorem t186204_ok : checkTreeNode 12 85 13 [2,4,0,7,9,1,0,11,12,3,5] [] [] t186204 = true := by
  dsimp only [t186204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201444_ok,t201445_ok,t201446_ok]
  decide +kernel
def t186203 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t186203_ok : checkTreeNode 12 85 13 [2,4,0,7,9,1,12,11,0,3,5] [] [] t186203 = true := by
  decide +kernel
def t186202 : CertTree := (.conflictDup 1 3 3 5)
theorem t186202_ok : checkTreeNode 12 85 13 [2,4,12,7,9,1,0,11,0,3,5] [] [] t186202 = true := by
  decide +kernel
def t186201 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186201_ok : checkTreeNode 12 85 13 [2,4,0,7,9,1,0,11,0,3,5] [12] [] t186201 = true := by
  decide +kernel
def t157380 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t157380_ok : checkTreeNode 12 85 12 [2,4,0,0,0,1,9,7,11,3,5] [] [] t157380 = true := by
  decide +kernel
def t157379 : CertTree := (.dual 5 [(1,p 0xb94940d1c318818c2),(2,p 0x1218c6)] [])
theorem t157379_ok : checkTreeNode 12 85 12 [2,4,0,0,11,1,9,7,0,3,5] [] [] t157379 = true := by
  decide +kernel
def t157378 : CertTree := (.branch false t186242 [(2,t186243),(4,t186244),(8,t186245)])
theorem t157378_ok : checkTreeNode 12 85 12 [2,4,0,11,0,1,9,7,0,3,5] [] [] t157378 = true := by
  dsimp only [t157378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186242_ok,t186243_ok,t186244_ok,t186245_ok]
  decide +kernel
def t157377 : CertTree := (.conflictDup 0 3 5 8)
theorem t157377_ok : checkTreeNode 12 85 12 [2,4,11,0,0,1,9,7,0,3,5] [] [] t157377 = true := by
  decide +kernel
def t157376 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t157376_ok : checkTreeNode 12 85 12 [2,4,0,0,0,1,9,7,0,3,5] [11] [] t157376 = true := by
  decide +kernel
def t157375 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t157375_ok : checkTreeNode 12 85 12 [2,4,0,0,9,1,0,7,11,3,5] [] [] t157375 = true := by
  decide +kernel
def t157374 : CertTree := (.dual 5 [(1,p 0xb94940d1c318818c2),(2,p 0x1218c6)] [])
theorem t157374_ok : checkTreeNode 12 85 12 [2,4,0,0,9,1,11,7,0,3,5] [] [] t157374 = true := by
  decide +kernel
def t157373 : CertTree := (.branch false t186238 [(2,t186239),(6,t186240),(8,t186241)])
theorem t157373_ok : checkTreeNode 12 85 12 [2,4,0,11,9,1,0,7,0,3,5] [] [] t157373 = true := by
  dsimp only [t157373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186238_ok,t186239_ok,t186240_ok,t186241_ok]
  decide +kernel
def t157372 : CertTree := (.branch false t186234 [(3,t186235),(6,t186236),(8,t186237)])
theorem t157372_ok : checkTreeNode 12 85 12 [2,4,11,0,9,1,0,7,0,3,5] [] [] t157372 = true := by
  dsimp only [t157372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186234_ok,t186235_ok,t186236_ok,t186237_ok]
  decide +kernel
def t157371 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157371_ok : checkTreeNode 12 85 12 [2,4,0,0,9,1,0,7,0,3,5] [11] [] t157371 = true := by
  decide +kernel
def t157370 : CertTree := (.branch false t186230 [(2,t186231),(4,t186232),(8,t186233)])
theorem t157370_ok : checkTreeNode 12 85 12 [2,4,0,9,0,1,10,7,0,3,5] [] [] t157370 = true := by
  dsimp only [t157370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186230_ok,t186231_ok,t186232_ok,t186233_ok]
  decide +kernel
def t157369 : CertTree := (.branch false t186226 [(2,t186227),(6,t186228),(8,t186229)])
theorem t157369_ok : checkTreeNode 12 85 12 [2,4,0,9,10,1,0,7,0,3,5] [] [] t157369 = true := by
  dsimp only [t157369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186226_ok,t186227_ok,t186228_ok,t186229_ok]
  decide +kernel
def t157368 : CertTree := (.branch false t186222 [(3,t186223),(6,t186224),(8,t186225)])
theorem t157368_ok : checkTreeNode 12 85 12 [2,4,9,0,10,1,0,7,0,3,5] [] [] t157368 = true := by
  dsimp only [t157368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186222_ok,t186223_ok,t186224_ok,t186225_ok]
  decide +kernel
def t157367 : CertTree := (.advance 8 10 t186221)
theorem t157367_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,10,0,9,3,5] [] [] t157367 = true := by
  dsimp only [t157367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186221_ok]
  decide +kernel
def t157366 : CertTree := (.branch false t186217 [(2,t186218),(4,t186219),(8,t186220)])
theorem t157366_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,10,9,0,3,5] [] [] t157366 = true := by
  dsimp only [t157366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186217_ok,t186218_ok,t186219_ok,t186220_ok]
  decide +kernel
def t157365 : CertTree := (.branch false t186213 [(2,t186214),(6,t186215),(8,t186216)])
theorem t157365_ok : checkTreeNode 12 85 12 [2,4,0,7,10,1,0,9,0,3,5] [] [] t157365 = true := by
  dsimp only [t157365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186213_ok,t186214_ok,t186215_ok,t186216_ok]
  decide +kernel
def t157364 : CertTree := (.branch false t186209 [(2,t186210),(4,t186211),(7,t186212)])
theorem t157364_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,9,0,11,3,5] [] [] t157364 = true := by
  dsimp only [t157364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186209_ok,t186210_ok,t186211_ok,t186212_ok]
  decide +kernel
def t157363 : CertTree := (.branch false t186205 [(2,t186206),(4,t186207),(8,t186208)])
theorem t157363_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,9,11,0,3,5] [] [] t157363 = true := by
  dsimp only [t157363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186205_ok,t186206_ok,t186207_ok,t186208_ok]
  decide +kernel
def t157362 : CertTree := (.dual 10002 [(1429,p 0x1754841c420c24418820c2),(1428,p 0x54842018c6),(1429,p 0x4210)] [])
theorem t157362_ok : checkTreeNode 12 85 12 [2,4,0,7,11,1,9,0,0,3,5] [] [] t157362 = true := by
  decide +kernel
def t157361 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t157361_ok : checkTreeNode 12 85 12 [2,4,11,7,0,1,9,0,0,3,5] [] [] t157361 = true := by
  decide +kernel
def t157360 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157360_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,9,0,0,3,5] [11] [] t157360 = true := by
  decide +kernel
def t157359 : CertTree := (.dual 2 [(1,p 0x44f1ce60e18c4)] [])
theorem t157359_ok : checkTreeNode 12 85 12 [2,4,0,7,9,1,0,0,11,3,5] [] [] t157359 = true := by
  decide +kernel
def t157358 : CertTree := (.branch false t186201 [(2,t186202),(6,t186203),(8,t186204)])
theorem t157358_ok : checkTreeNode 12 85 12 [2,4,0,7,9,1,0,11,0,3,5] [] [] t157358 = true := by
  dsimp only [t157358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186201_ok,t186202_ok,t186203_ok,t186204_ok]
  decide +kernel
def t157357 : CertTree := (.dual 10002 [(1429,p 0x1754841c420c24418820c2),(1428,p 0x54842018c6),(1429,p 0x4210)] [])
theorem t157357_ok : checkTreeNode 12 85 12 [2,4,0,7,9,1,11,0,0,3,5] [] [] t157357 = true := by
  decide +kernel
def t157356 : CertTree := (.conflictDup 0 3 3 6)
theorem t157356_ok : checkTreeNode 12 85 12 [2,4,11,7,9,1,0,0,0,3,5] [] [] t157356 = true := by
  decide +kernel
def t157355 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t157355_ok : checkTreeNode 12 85 12 [2,4,0,7,9,1,0,0,0,3,5] [11] [] t157355 = true := by
  decide +kernel
def t117458 : CertTree := (.branch false t157376 [(2,t157377),(3,t157378),(4,t157379),(8,t157380)])
theorem t117458_ok : checkTreeNode 12 85 11 [2,4,0,0,0,1,9,7,0,3,5] [] [] t117458 = true := by
  dsimp only [t117458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157376_ok,t157377_ok,t157378_ok,t157379_ok,t157380_ok]
  decide +kernel
def t117457 : CertTree := (.branch false t157371 [(2,t157372),(3,t157373),(6,t157374),(8,t157375)])
theorem t117457_ok : checkTreeNode 12 85 11 [2,4,0,0,9,1,0,7,0,3,5] [] [] t117457 = true := by
  dsimp only [t117457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157371_ok,t157372_ok,t157373_ok,t157374_ok,t157375_ok]
  decide +kernel
def t117456 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t117456_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,0,7,10,3,5] [] [] t117456 = true := by
  decide +kernel
def t117455 : CertTree := (.advance 5 7 t157370)
theorem t117455_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,10,7,0,3,5] [] [] t117455 = true := by
  dsimp only [t117455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157370_ok]
  decide +kernel
def t117454 : CertTree := (.advance 4 6 t157369)
theorem t117454_ok : checkTreeNode 12 85 11 [2,4,0,9,10,1,0,7,0,3,5] [] [] t117454 = true := by
  dsimp only [t117454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157369_ok]
  decide +kernel
def t117453 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117453_ok : checkTreeNode 12 85 11 [2,4,10,9,0,1,0,7,0,3,5] [] [] t117453 = true := by
  decide +kernel
def t117452 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117452_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,0,7,0,3,5] [10] [] t117452 = true := by
  decide +kernel
def t117451 : CertTree := (.conflictDup 1 3 8 10)
theorem t117451_ok : checkTreeNode 12 85 11 [2,4,9,0,0,1,0,7,10,3,5] [] [] t117451 = true := by
  decide +kernel
def t117450 : CertTree := (.dual 4 [(1,p 0xb4a46922106),(1,p 0x94a46922106)] [])
theorem t117450_ok : checkTreeNode 12 85 11 [2,4,9,0,0,1,10,7,0,3,5] [] [] t117450 = true := by
  decide +kernel
def t117449 : CertTree := (.advance 4 6 t157368)
theorem t117449_ok : checkTreeNode 12 85 11 [2,4,9,0,10,1,0,7,0,3,5] [] [] t117449 = true := by
  dsimp only [t117449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157368_ok]
  decide +kernel
def t117448 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117448_ok : checkTreeNode 12 85 11 [2,4,9,10,0,1,0,7,0,3,5] [] [] t117448 = true := by
  decide +kernel
def t117447 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t117447_ok : checkTreeNode 12 85 11 [2,4,9,0,0,1,0,7,0,3,5] [10] [] t117447 = true := by
  decide +kernel
def t117446 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t117446_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,10,9,3,5] [] [] t117446 = true := by
  decide +kernel
def t117445 : CertTree := (.advance 5 7 t157367)
theorem t117445_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,10,0,9,3,5] [] [] t117445 = true := by
  dsimp only [t117445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157367_ok]
  decide +kernel
def t117444 : CertTree := (.conflictDup 3 5 8 11)
theorem t117444_ok : checkTreeNode 12 85 11 [2,4,0,7,10,1,0,0,9,3,5] [] [] t117444 = true := by
  decide +kernel
def t117443 : CertTree := (.conflictDup 2 4 8 11)
theorem t117443_ok : checkTreeNode 12 85 11 [2,4,10,7,0,1,0,0,9,3,5] [] [] t117443 = true := by
  decide +kernel
def t117442 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t117442_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,0,9,3,5] [10] [] t117442 = true := by
  decide +kernel
def t117441 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t117441_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,9,10,3,5] [] [] t117441 = true := by
  decide +kernel
def t117440 : CertTree := (.advance 5 7 t157366)
theorem t117440_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,10,9,0,3,5] [] [] t117440 = true := by
  dsimp only [t117440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157366_ok]
  decide +kernel
def t117439 : CertTree := (.advance 4 6 t157365)
theorem t117439_ok : checkTreeNode 12 85 11 [2,4,0,7,10,1,0,9,0,3,5] [] [] t117439 = true := by
  dsimp only [t117439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157365_ok]
  decide +kernel
def t117438 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t117438_ok : checkTreeNode 12 85 11 [2,4,10,7,0,1,0,9,0,3,5] [] [] t117438 = true := by
  decide +kernel
def t117437 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117437_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,9,0,3,5] [10] [] t117437 = true := by
  decide +kernel
def t117436 : CertTree := (.branch false t157360 [(2,t157361),(4,t157362),(7,t157363),(8,t157364)])
theorem t117436_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,9,0,0,3,5] [] [] t117436 = true := by
  dsimp only [t117436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157360_ok,t157361_ok,t157362_ok,t157363_ok,t157364_ok]
  decide +kernel
def t117435 : CertTree := (.branch false t157355 [(2,t157356),(6,t157357),(7,t157358),(8,t157359)])
theorem t117435_ok : checkTreeNode 12 85 11 [2,4,0,7,9,1,0,0,0,3,5] [] [] t117435 = true := by
  dsimp only [t117435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157355_ok,t157356_ok,t157357_ok,t157358_ok,t157359_ok]
  decide +kernel
def t78570 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t78570_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,0,7,9,3,5] [] [] t78570 = true := by
  decide +kernel
def t78569 : CertTree := (.advance 5 7 t117458)
theorem t78569_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,9,7,0,3,5] [] [] t78569 = true := by
  dsimp only [t78569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117458_ok]
  decide +kernel
def t78568 : CertTree := (.advance 4 6 t117457)
theorem t78568_ok : checkTreeNode 12 85 10 [2,4,0,0,9,1,0,7,0,3,5] [] [] t78568 = true := by
  dsimp only [t78568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117457_ok]
  decide +kernel
def t78567 : CertTree := (.branch false t117452 [(2,t117453),(4,t117454),(6,t117455),(8,t117456)])
theorem t78567_ok : checkTreeNode 12 85 10 [2,4,0,9,0,1,0,7,0,3,5] [] [] t78567 = true := by
  dsimp only [t78567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117452_ok,t117453_ok,t117454_ok,t117455_ok,t117456_ok]
  decide +kernel
def t78566 : CertTree := (.branch false t117447 [(3,t117448),(4,t117449),(6,t117450),(8,t117451)])
theorem t78566_ok : checkTreeNode 12 85 10 [2,4,9,0,0,1,0,7,0,3,5] [] [] t78566 = true := by
  dsimp only [t78566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117447_ok,t117448_ok,t117449_ok,t117450_ok,t117451_ok]
  decide +kernel
def t78565 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t78565_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,0,7,0,3,5] [9] [] t78565 = true := by
  decide +kernel
def t78564 : CertTree := (.branch false t117442 [(2,t117443),(4,t117444),(6,t117445),(7,t117446)])
theorem t78564_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,0,9,3,5] [] [] t78564 = true := by
  dsimp only [t78564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117442_ok,t117443_ok,t117444_ok,t117445_ok,t117446_ok]
  decide +kernel
def t78563 : CertTree := (.branch false t117437 [(2,t117438),(4,t117439),(6,t117440),(8,t117441)])
theorem t78563_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,9,0,3,5] [] [] t78563 = true := by
  dsimp only [t78563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117437_ok,t117438_ok,t117439_ok,t117440_ok,t117441_ok]
  decide +kernel
def t78562 : CertTree := (.advance 5 7 t117436)
theorem t78562_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,9,0,0,3,5] [] [] t78562 = true := by
  dsimp only [t78562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117436_ok]
  decide +kernel
def t78561 : CertTree := (.advance 4 6 t117435)
theorem t78561_ok : checkTreeNode 12 85 10 [2,4,0,7,9,1,0,0,0,3,5] [] [] t78561 = true := by
  dsimp only [t78561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117435_ok]
  decide +kernel
def t78560 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t78560_ok : checkTreeNode 12 85 10 [2,4,9,7,0,1,0,0,0,3,5] [] [] t78560 = true := by
  decide +kernel
def t78559 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78559_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,0,0,3,5] [9] [] t78559 = true := by
  decide +kernel
def t42740 : CertTree := (.branch false t78565 [(2,t78566),(3,t78567),(4,t78568),(6,t78569),(8,t78570)])
theorem t42740_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,7,0,3,5] [] [] t42740 = true := by
  dsimp only [t42740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78565_ok,t78566_ok,t78567_ok,t78568_ok,t78569_ok,t78570_ok]
  decide +kernel
def t42739 : CertTree := (.branch false t78559 [(2,t78560),(4,t78561),(6,t78562),(7,t78563),(8,t78564)])
theorem t42739_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,0,0,0,3,5] [] [] t42739 = true := by
  dsimp only [t42739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78559_ok,t78560_ok,t78561_ok,t78562_ok,t78563_ok,t78564_ok]
  decide +kernel
def t21425 : CertTree := (.dual 10002 [(1429,p 0xba241cc3cd24418820c2),(1428,p 0x113c739869218c6)] [])
theorem t21425_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,0,7,3,5] [] [] t21425 = true := by
  decide +kernel
def t21424 : CertTree := (.advance 9 11 t42740)
theorem t21424_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,7,0,3,5] [] [] t21424 = true := by
  dsimp only [t21424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42740_ok]
  decide +kernel
def t21423 : CertTree := (.conflictDup 5 7 9 11)
theorem t21423_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,7,0,0,3,5] [] [] t21423 = true := by
  decide +kernel
def t21422 : CertTree := (.conflictDup 4 6 9 11)
theorem t21422_ok : checkTreeNode 12 85 8 [2,4,0,0,7,1,0,0,0,3,5] [] [] t21422 = true := by
  decide +kernel
def t21421 : CertTree := (.advance 9 11 t42739)
theorem t21421_ok : checkTreeNode 12 85 8 [2,4,0,7,0,1,0,0,0,3,5] [] [] t21421 = true := by
  dsimp only [t21421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42739_ok]
  decide +kernel
def t21420 : CertTree := (.dual 10002 [(1429,p 0x175d120e61e68841842082102),(1428,p 0x1344f1ce61a2108)] [])
theorem t21420_ok : checkTreeNode 12 85 8 [2,4,7,0,0,1,0,0,0,3,5] [] [] t21420 = true := by
  decide +kernel
def t21419 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t21419_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,0,0,3,5] [7] [] t21419 = true := by
  decide +kernel
def t10294 : CertTree := (.dual 10003 [(303,p 0xbae59cc4cf1c831a3082),(152,p 0xbaa49cc44d1883122082),(303,p 0xba641cc3cd1883122082),(1060,p 0x99e39cc34910830e1882)] [])
theorem t10294_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,0,0,6,3,5] [] [] t10294 = true := by
  decide +kernel
def t10293 : CertTree := (.dual 20 [(2,p 0x172d282241cc44d1883122082),(1,p 0x1729282241cc34910830e1882),(1,p 0x1525282241cc34910830e1882)] [])
theorem t10293_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,0,6,0,3,5] [] [] t10293 = true := by
  decide +kernel
def t10292 : CertTree := (.dual 16 [(1,p 0x175cb41c520c44f1c83162882),(1,p 0xba2420e34910830e1882),(1,p 0xaa2420e34910830e1882)] [])
theorem t10292_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,6,0,0,3,5] [] [] t10292 = true := by
  decide +kernel
def t10291 : CertTree := (.dual 10000 [(432,p 0x175d72ce612728f1c831a3082),(494,p 0x175d120e60e728d1883121882),(185,p 0xba678e730910830e1882),(62,p 0xaa278e730910830e1882),(555,p 0x4d11ce70e1882)] [])
theorem t10291_ok : checkTreeNode 12 85 7 [2,0,4,0,6,1,0,0,0,3,5] [] [] t10291 = true := by
  decide +kernel
def t10290 : CertTree := (.dual 10001 [(60,p 0x175d320e61e39481ca3162882),(181,p 0x175d320e61e39481ca3122082),(964,p 0x175d320e61e314814a3122082),(60,p 0x1755320e61e314814a3122082),(181,p 0x174d120e61e314814a3122082),(120,p 0xba288e730d14a4122082),(121,p 0x268a239cc14a50e1882)] [])
theorem t10290_ok : checkTreeNode 12 85 7 [2,0,4,6,0,1,0,0,0,3,5] [] [] t10290 = true := by
  decide +kernel
def t10289 : CertTree := (.conflictDup 0 2 9 11)
theorem t10289_ok : checkTreeNode 12 85 7 [2,6,4,0,0,1,0,0,0,3,5] [] [] t10289 = true := by
  decide +kernel
def t10288 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t10288_ok : checkTreeNode 12 85 7 [2,0,4,0,0,1,0,0,0,3,5] [6] [] t10288 = true := by
  decide +kernel
def t10287 : CertTree := (.branch false t21419 [(2,t21420),(3,t21421),(4,t21422),(6,t21423),(7,t21424),(8,t21425)])
theorem t10287_ok : checkTreeNode 12 85 7 [2,4,0,0,0,1,0,0,0,3,5] [] [] t10287 = true := by
  dsimp only [t10287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21419_ok,t21420_ok,t21421_ok,t21422_ok,t21423_ok,t21424_ok,t21425_ok]
  decide +kernel
def t4185 : CertTree := (.branch false t10288 [(1,t10289),(3,t10290),(4,t10291),(6,t10292),(7,t10293),(8,t10294)])
theorem t4185_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,0,0,0,3,5] [] [] t4185 = true := by
  dsimp only [t4185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10288_ok,t10289_ok,t10290_ok,t10291_ok,t10292_ok,t10293_ok,t10294_ok]
  decide +kernel
def t4184 : CertTree := (.dual 10000 [(769,p 0xb96b50b5a4ba641cc44d1883122082),(385,p 0xb96b50b5a4ba241cc3cd1083122082),(384,p 0xb96b50b5a48a241cc3c910830e1882),(385,p 0xb96b50b5a489e39cc34910830e1882),(3077,p 0x5ad6)] [])
theorem t4184_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,0,0,5,3,0] [] [] t4184 = true := by
  decide +kernel
def t4183 : CertTree := (.dual 10000 [(769,p 0xb96b5172d282641cc44d1883122082),(385,p 0xb96b5172d282241cc3cd1083122082),(384,p 0x2e5ad42d292241cc3c910830e1882),(385,p 0x2e5ad42d291e39cc34910830e1882),(3077,p 0x5ad6)] [])
theorem t4183_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,0,5,0,3,0] [] [] t4183 = true := by
  decide +kernel
def t4182 : CertTree := (.dual 10000 [(117,p 0xb96b5175cb41c4a0c44f1c83162882),(430,p 0xb96b5175cb41c4a0c44f1883162882),(117,p 0xb96b5175cb41c420c44f1883162882),(78,p 0xb96b5175cb41c420c3cb1483122082),(860,p 0x5cb5a8ba2420e34910830e1882),(195,p 0x5cb5a89a2420e2c910830e1882),(3203,p 0x5ad6)] [])
theorem t4182_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,5,0,0,3,0] [] [] t4182 = true := by
  decide +kernel
def t4181 : CertTree := (.dual 9998 [(294,p 0xb96b5175d728e61472911c831a3082),(294,p 0xb96b5175d524e612728f18831a3082),(294,p 0x2e5ad45d344739839ca18840e1882),(294,p 0x2e5ad45d33c739839ca18840e1882),(883,p 0xb96b51321080a1082),(882,p 0x5ad6)] [])
theorem t4181_ok : checkTreeNode 12 85 6 [2,0,4,0,5,1,0,0,0,3,0] [] [] t4181 = true := by
  decide +kernel
def t4180 : CertTree := (.dual 10001 [(60,p 0xb96b5175d320e61e39481ca3162882),(181,p 0xb96b5175d320e61e39481ca3122082),(964,p 0xb96b5175d320e61e314814a3122082),(60,p 0xb96b51755320e61e314814a3122082),(181,p 0xb96b5174d120e61e314814a3122082),(120,p 0x5cb5a8ba288e730d14a4122082),(121,p 0x172d6a268a239cc14a50e1882)] [])
theorem t4180_ok : checkTreeNode 12 85 6 [2,0,4,5,0,1,0,0,0,3,0] [] [] t4180 = true := by
  decide +kernel
def t4179 : CertTree := (.dual 8 [(1,p 0xb96b5175d120e61e68841842082102),(1,p 0x2e5ad45514473986922106),(2,p 0x5ad6)] [])
theorem t4179_ok : checkTreeNode 12 85 6 [2,5,4,0,0,1,0,0,0,3,0] [] [] t4179 = true := by
  decide +kernel
def t4178 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f1883162882),(1,p 0x172d6a2eba641cc3cd1483122082),(2,p 0x172d6a2eba241cc3cd1083122082),(3,p 0x5cb5a8ba288e730d14840e1882),(1,p 0x5cb5a888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t4178_ok : checkTreeNode 12 85 6 [2,0,4,0,0,1,0,0,0,3,0] [5] [] t4178 = true := by
  decide +kernel
def t4177 : CertTree := (.advance 0 2 t10287)
theorem t4177_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,0,0,0,3,5] [] [] t4177 = true := by
  dsimp only [t4177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10287_ok]
  decide +kernel
def t4176 : CertTree := (.dual 5 [(1,p 0xb96b50b5a4aa241cc3cd24418818c2),(2,p 0x5ad6)] [])
theorem t4176_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,0,0,5,3,0] [] [] t4176 = true := by
  decide +kernel
def t4175 : CertTree := (.dual 5 [(1,p 0xb96b51729282241cc3cd24418818c2),(2,p 0x5ad6)] [])
theorem t4175_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,0,5,0,3,0] [] [] t4175 = true := by
  decide +kernel
def t4174 : CertTree := (.conflictDup 0 2 5 7)
theorem t4174_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,5,0,0,3,0] [] [] t4174 = true := by
  decide +kernel
def t4173 : CertTree := (.conflictDup 0 2 4 6)
theorem t4173_ok : checkTreeNode 12 85 6 [2,4,0,0,5,1,0,0,0,3,0] [] [] t4173 = true := by
  decide +kernel
def t4172 : CertTree := (.dual 5 [(1,p 0xb96b51755120e61e314824418818c2),(2,p 0x5ad6)] [])
theorem t4172_ok : checkTreeNode 12 85 6 [2,4,0,5,0,1,0,0,0,3,0] [] [] t4172 = true := by
  decide +kernel
def t4171 : CertTree := (.dual 8 [(1,p 0xb96b5175d120e61e68841842082102),(1,p 0x2e5ad45514473986922106),(2,p 0x5ad6)] [])
theorem t4171_ok : checkTreeNode 12 85 6 [2,4,5,0,0,1,0,0,0,3,0] [] [] t4171 = true := by
  decide +kernel
def t4170 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t4170_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,0,0,0,3,0] [5] [] t4170 = true := by
  decide +kernel
def t1473 : CertTree := (.dual 10004 [(455,p 0x172d6a16b49754a39879e6922082),(454,p 0x172d6a16b4953c739869a48e1882),(455,p 0x172d6a16b4953c739869648e1882),(151,p 0x172d6a16b4953c739869248a1082),(758,p 0x172d6a16b4933c739869248a1082),(151,p 0x172d6a16b4933c739869238a1082),(303,p 0x172d6a16b4913c739869238a1082),(152,p 0x172d6a16b4913c739859238a1082),(303,p 0x5cb5a85ad23c739859238a1082)] [])
theorem t1473_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,0,4,3,0] [] [] t1473 = true := by
  decide +kernel
def t1472 : CertTree := (.dual 6 [(1,p 0x172d6a2e5a5044839889a4922082)] [])
theorem t1472_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,0,4,0,3,0] [] [] t1472 = true := by
  decide +kernel
def t1471 : CertTree := (.dual 10005 [(333,p 0x172d6a2eb96838b41889e7962882),(223,p 0x172d6a2eb96838a41889e6922082),(1000,p 0x172d6a2e890838841879648e1882),(555,p 0x2e5ad425291238a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t1471_ok : checkTreeNode 12 85 5 [2,0,0,0,0,1,4,0,0,3,0] [] [] t1471 = true := by
  decide +kernel
def t1470 : CertTree := (.dual 9998 [(294,p 0x172d6a2ebae51cc28e52279a3082),(294,p 0x172d6a2ebaa49cc24e51e69a3082),(294,p 0x172d6a2e9a239cc1ce51a38e1882),(294,p 0x172d6a2e99e39cc1ce51a38e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t1470_ok : checkTreeNode 12 85 5 [2,0,0,0,4,1,0,0,0,3,0] [] [] t1470 = true := by
  decide +kernel
def t1469 : CertTree := (.dual 6 [(1,p 0x172d6a2eba241cc3c72904922082)] [])
theorem t1469_ok : checkTreeNode 12 85 5 [2,0,0,4,0,1,0,0,0,3,0] [] [] t1469 = true := by
  decide +kernel
def t1468 : CertTree := (.branch false t4178 [(1,t4179),(3,t4180),(4,t4181),(6,t4182),(7,t4183),(8,t4184),(10,t4185)])
theorem t1468_ok : checkTreeNode 12 85 5 [2,0,4,0,0,1,0,0,0,3,0] [] [] t1468 = true := by
  dsimp only [t1468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4178_ok,t4179_ok,t4180_ok,t4181_ok,t4182_ok,t4183_ok,t4184_ok,t4185_ok]
  decide +kernel
def t1467 : CertTree := (.branch false t4170 [(2,t4171),(3,t4172),(4,t4173),(6,t4174),(7,t4175),(8,t4176),(10,t4177)])
theorem t1467_ok : checkTreeNode 12 85 5 [2,4,0,0,0,1,0,0,0,3,0] [] [] t1467 = true := by
  dsimp only [t1467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4170_ok,t4171_ok,t4172_ok,t4173_ok,t4174_ok,t4175_ok,t4176_ok,t4177_ok]
  decide +kernel
end Pure12L85
