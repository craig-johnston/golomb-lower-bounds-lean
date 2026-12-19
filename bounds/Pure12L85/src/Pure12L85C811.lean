import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209027 : CertTree := (.conflictDup 0 4 7 11)
theorem t209027_ok : checkTreeNode 12 85 16 [1,3,8,15,6,10,14,5,13,7,2] [] [] t209027 = true := by
  decide +kernel
def t209026 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209026_ok : checkTreeNode 12 85 16 [1,3,8,0,6,10,14,5,13,7,2] [15] [] t209026 = true := by
  decide +kernel
def t204432 : CertTree := (.branch false t209026 [(3,t209027)])
theorem t204432_ok : checkTreeNode 12 85 15 [1,3,8,0,6,10,14,5,13,7,2] [] [] t204432 = true := by
  dsimp only [t204432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209026_ok,t209027_ok]
  decide +kernel
def t204431 : CertTree := (.conflictDup 2 4 8 11)
theorem t204431_ok : checkTreeNode 12 85 15 [1,3,8,14,6,10,0,5,13,7,2] [] [] t204431 = true := by
  decide +kernel
def t204430 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t204430_ok : checkTreeNode 12 85 15 [1,3,8,0,6,10,0,5,13,7,2] [14] [] t204430 = true := by
  decide +kernel
def t204429 : CertTree := (.conflictDup 5 7 8 11)
theorem t204429_ok : checkTreeNode 12 85 15 [1,3,8,0,6,10,13,5,14,7,2] [] [] t204429 = true := by
  decide +kernel
def t204428 : CertTree := (.conflictDup 2 5 5 8)
theorem t204428_ok : checkTreeNode 12 85 15 [1,3,8,14,6,10,13,5,0,7,2] [] [] t204428 = true := by
  decide +kernel
def t204427 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204427_ok : checkTreeNode 12 85 15 [1,3,8,0,6,10,13,5,0,7,2] [14] [] t204427 = true := by
  decide +kernel
def t204426 : CertTree := (.conflictDup 2 4 8 10)
theorem t204426_ok : checkTreeNode 12 85 15 [1,3,8,13,6,10,0,5,14,7,2] [] [] t204426 = true := by
  decide +kernel
def t204425 : CertTree := (.conflictDup 3 5 6 8)
theorem t204425_ok : checkTreeNode 12 85 15 [1,3,8,13,6,10,14,5,0,7,2] [] [] t204425 = true := by
  decide +kernel
def t204424 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204424_ok : checkTreeNode 12 85 15 [1,3,8,13,6,10,0,5,0,7,2] [14] [] t204424 = true := by
  decide +kernel
def t193264 : CertTree := (.branch false t204430 [(3,t204431),(6,t204432)])
theorem t193264_ok : checkTreeNode 12 85 14 [1,3,8,0,6,10,0,5,13,7,2] [] [] t193264 = true := by
  dsimp only [t193264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204430_ok,t204431_ok,t204432_ok]
  decide +kernel
def t193263 : CertTree := (.branch false t204427 [(3,t204428),(8,t204429)])
theorem t193263_ok : checkTreeNode 12 85 14 [1,3,8,0,6,10,13,5,0,7,2] [] [] t193263 = true := by
  dsimp only [t193263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204427_ok,t204428_ok,t204429_ok]
  decide +kernel
def t193262 : CertTree := (.branch false t204424 [(6,t204425),(8,t204426)])
theorem t193262_ok : checkTreeNode 12 85 14 [1,3,8,13,6,10,0,5,0,7,2] [] [] t193262 = true := by
  dsimp only [t193262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204424_ok,t204425_ok,t204426_ok]
  decide +kernel
def t193261 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t193261_ok : checkTreeNode 12 85 14 [1,3,8,0,6,10,0,5,0,7,2] [13] [] t193261 = true := by
  decide +kernel
def t170238 : CertTree := (.conflictDup 4 7 8 11)
theorem t170238_ok : checkTreeNode 12 85 13 [1,3,0,11,7,6,9,5,12,8,2] [] [] t170238 = true := by
  decide +kernel
def t170237 : CertTree := (.conflictDup 1 3 5 7)
theorem t170237_ok : checkTreeNode 12 85 13 [1,3,12,11,7,6,9,5,0,8,2] [] [] t170237 = true := by
  decide +kernel
def t170236 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170236_ok : checkTreeNode 12 85 13 [1,3,0,11,7,6,9,5,0,8,2] [12] [] t170236 = true := by
  decide +kernel
def t170235 : CertTree := (.conflictDup 3 5 8 10)
theorem t170235_ok : checkTreeNode 12 85 13 [1,3,0,7,12,6,9,5,11,8,2] [] [] t170235 = true := by
  decide +kernel
def t170234 : CertTree := (.conflictDup 2 4 8 10)
theorem t170234_ok : checkTreeNode 12 85 13 [1,3,12,7,0,6,9,5,11,8,2] [] [] t170234 = true := by
  decide +kernel
def t170233 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170233_ok : checkTreeNode 12 85 13 [1,3,0,7,0,6,9,5,11,8,2] [12] [] t170233 = true := by
  decide +kernel
def t170232 : CertTree := (.conflictDup 5 8 8 10)
theorem t170232_ok : checkTreeNode 12 85 13 [1,3,0,7,11,6,9,5,12,8,2] [] [] t170232 = true := by
  decide +kernel
def t170231 : CertTree := (.conflictDup 1 3 5 7)
theorem t170231_ok : checkTreeNode 12 85 13 [1,3,12,7,11,6,9,5,0,8,2] [] [] t170231 = true := by
  decide +kernel
def t170230 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170230_ok : checkTreeNode 12 85 13 [1,3,0,7,11,6,9,5,0,8,2] [12] [] t170230 = true := by
  decide +kernel
def t170229 : CertTree := (.conflictDup 3 6 8 11)
theorem t170229_ok : checkTreeNode 12 85 13 [1,3,0,7,10,6,8,5,12,9,2] [] [] t170229 = true := by
  decide +kernel
def t170228 : CertTree := (.conflictDup 2 4 5 8)
theorem t170228_ok : checkTreeNode 12 85 13 [1,3,12,7,10,6,8,5,0,9,2] [] [] t170228 = true := by
  decide +kernel
def t170227 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170227_ok : checkTreeNode 12 85 13 [1,3,0,7,10,6,8,5,0,9,2] [12] [] t170227 = true := by
  decide +kernel
def t170226 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170226_ok : checkTreeNode 12 85 13 [1,3,7,0,9,6,0,5,8,12,2] [] [] t170226 = true := by
  decide +kernel
def t170225 : CertTree := (.dual 9998 [(833,p 0xb96a48b52068a41852082902),(2500,p 0xb5282108)] [])
theorem t170225_ok : checkTreeNode 12 85 13 [1,3,7,0,9,6,12,5,8,0,2] [] [] t170225 = true := by
  decide +kernel
def t170224 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t170224_ok : checkTreeNode 12 85 13 [1,3,7,12,9,6,0,5,8,0,2] [] [] t170224 = true := by
  decide +kernel
def t170223 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170223_ok : checkTreeNode 12 85 13 [1,3,7,0,9,6,0,5,8,0,2] [12] [] t170223 = true := by
  decide +kernel
def t170222 : CertTree := (.conflictDup 4 7 7 10)
theorem t170222_ok : checkTreeNode 12 85 13 [1,3,0,11,6,10,8,5,12,7,2] [] [] t170222 = true := by
  decide +kernel
def t170221 : CertTree := (.conflictDup 2 4 5 8)
theorem t170221_ok : checkTreeNode 12 85 13 [1,3,12,11,6,10,8,5,0,7,2] [] [] t170221 = true := by
  decide +kernel
def t170220 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170220_ok : checkTreeNode 12 85 13 [1,3,0,11,6,10,8,5,0,7,2] [12] [] t170220 = true := by
  decide +kernel
def t170219 : CertTree := (.conflictDup 4 7 7 10)
theorem t170219_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,8,5,12,7,2] [] [] t170219 = true := by
  decide +kernel
def t170218 : CertTree := (.conflictDup 2 4 5 8)
theorem t170218_ok : checkTreeNode 12 85 13 [1,3,11,12,6,10,8,5,0,7,2] [] [] t170218 = true := by
  decide +kernel
def t170217 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t170217_ok : checkTreeNode 12 85 13 [1,3,11,0,6,10,8,5,0,7,2] [12] [] t170217 = true := by
  decide +kernel
def t170216 : CertTree := (.conflictDup 5 7 8 10)
theorem t170216_ok : checkTreeNode 12 85 13 [1,3,0,10,6,11,8,5,12,7,2] [] [] t170216 = true := by
  decide +kernel
def t170215 : CertTree := (.conflictDup 1 4 4 7)
theorem t170215_ok : checkTreeNode 12 85 13 [1,3,12,10,6,11,8,5,0,7,2] [] [] t170215 = true := by
  decide +kernel
def t170214 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170214_ok : checkTreeNode 12 85 13 [1,3,0,10,6,11,8,5,0,7,2] [12] [] t170214 = true := by
  decide +kernel
def t170213 : CertTree := (.conflictDup 2 4 8 11)
theorem t170213_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,8,5,12,7,2] [] [] t170213 = true := by
  decide +kernel
def t170212 : CertTree := (.conflictDup 0 4 5 8)
theorem t170212_ok : checkTreeNode 12 85 13 [1,3,11,10,6,12,8,5,0,7,2] [] [] t170212 = true := by
  decide +kernel
def t170211 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t170211_ok : checkTreeNode 12 85 13 [1,3,11,10,6,0,8,5,0,7,2] [12] [] t170211 = true := by
  decide +kernel
def t170210 : CertTree := (.conflictDup 4 7 7 10)
theorem t170210_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,10,5,12,7,2] [] [] t170210 = true := by
  decide +kernel
def t170209 : CertTree := (.conflictDup 1 3 6 8)
theorem t170209_ok : checkTreeNode 12 85 13 [1,3,12,11,6,8,10,5,0,7,2] [] [] t170209 = true := by
  decide +kernel
def t170208 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170208_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,10,5,0,7,2] [12] [] t170208 = true := by
  decide +kernel
def t170207 : CertTree := (.conflictDup 3 6 6 9)
theorem t170207_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,11,5,10,7,2] [] [] t170207 = true := by
  decide +kernel
def t170206 : CertTree := (.conflictDup 0 4 7 11)
theorem t170206_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,11,5,10,7,2] [] [] t170206 = true := by
  decide +kernel
def t170205 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170205_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,11,5,10,7,2] [12] [] t170205 = true := by
  decide +kernel
def t170204 : CertTree := (.conflictDup 4 6 8 10)
theorem t170204_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,10,5,11,7,2] [] [] t170204 = true := by
  decide +kernel
def t170203 : CertTree := (.conflictDup 2 4 8 11)
theorem t170203_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,10,5,11,7,2] [] [] t170203 = true := by
  decide +kernel
def t170202 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170202_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,10,5,11,7,2] [12] [] t170202 = true := by
  decide +kernel
def t170201 : CertTree := (.conflictDup 5 7 8 11)
theorem t170201_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,10,5,12,7,2] [] [] t170201 = true := by
  decide +kernel
def t170200 : CertTree := (.conflictDup 1 3 6 8)
theorem t170200_ok : checkTreeNode 12 85 13 [1,3,12,8,6,11,10,5,0,7,2] [] [] t170200 = true := by
  decide +kernel
def t170199 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170199_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,10,5,0,7,2] [12] [] t170199 = true := by
  decide +kernel
def t170198 : CertTree := (.branch false t193261 [(3,t193262),(6,t193263),(8,t193264)])
theorem t170198_ok : checkTreeNode 12 85 13 [1,3,8,0,6,10,0,5,0,7,2] [] [] t170198 = true := by
  dsimp only [t170198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193261_ok,t193262_ok,t193263_ok,t193264_ok]
  decide +kernel
def t135132 : CertTree := (.conflictDup 5 7 8 10)
theorem t135132_ok : checkTreeNode 12 85 12 [1,3,0,0,7,6,11,5,9,8,2] [] [] t135132 = true := by
  decide +kernel
def t135131 : CertTree := (.conflictDup 3 6 7 11)
theorem t135131_ok : checkTreeNode 12 85 12 [1,3,0,11,7,6,0,5,9,8,2] [] [] t135131 = true := by
  decide +kernel
def t135130 : CertTree := (.conflictDup 1 3 7 9)
theorem t135130_ok : checkTreeNode 12 85 12 [1,3,11,0,7,6,0,5,9,8,2] [] [] t135130 = true := by
  decide +kernel
def t135129 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t135129_ok : checkTreeNode 12 85 12 [1,3,0,0,7,6,0,5,9,8,2] [11] [] t135129 = true := by
  decide +kernel
def t135128 : CertTree := (.dual 4 [(1,p 0xd24318818c2)] [])
theorem t135128_ok : checkTreeNode 12 85 12 [1,3,0,0,7,6,9,5,11,8,2] [] [] t135128 = true := by
  decide +kernel
def t135127 : CertTree := (.branch false t170236 [(2,t170237),(8,t170238)])
theorem t135127_ok : checkTreeNode 12 85 12 [1,3,0,11,7,6,9,5,0,8,2] [] [] t135127 = true := by
  dsimp only [t135127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170236_ok,t170237_ok,t170238_ok]
  decide +kernel
def t135126 : CertTree := (.conflictDup 1 3 6 8)
theorem t135126_ok : checkTreeNode 12 85 12 [1,3,11,0,7,6,9,5,0,8,2] [] [] t135126 = true := by
  decide +kernel
def t135125 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135125_ok : checkTreeNode 12 85 12 [1,3,0,0,7,6,9,5,0,8,2] [11] [] t135125 = true := by
  decide +kernel
def t135124 : CertTree := (.conflictDup 3 5 7 9)
theorem t135124_ok : checkTreeNode 12 85 12 [1,3,0,9,7,6,0,5,11,8,2] [] [] t135124 = true := by
  decide +kernel
def t135123 : CertTree := (.conflictDup 3 5 6 8)
theorem t135123_ok : checkTreeNode 12 85 12 [1,3,0,9,7,6,11,5,0,8,2] [] [] t135123 = true := by
  decide +kernel
def t135122 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t135122_ok : checkTreeNode 12 85 12 [1,3,11,9,7,6,0,5,0,8,2] [] [] t135122 = true := by
  decide +kernel
def t135121 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135121_ok : checkTreeNode 12 85 12 [1,3,0,9,7,6,0,5,0,8,2] [11] [] t135121 = true := by
  decide +kernel
def t135120 : CertTree := (.conflictDup 5 7 8 10)
theorem t135120_ok : checkTreeNode 12 85 12 [1,3,0,7,0,6,11,5,9,8,2] [] [] t135120 = true := by
  decide +kernel
def t135119 : CertTree := (.conflictDup 4 6 8 10)
theorem t135119_ok : checkTreeNode 12 85 12 [1,3,0,7,11,6,0,5,9,8,2] [] [] t135119 = true := by
  decide +kernel
def t135118 : CertTree := (.conflictDup 0 4 7 10)
theorem t135118_ok : checkTreeNode 12 85 12 [1,3,11,7,0,6,0,5,9,8,2] [] [] t135118 = true := by
  decide +kernel
def t135117 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135117_ok : checkTreeNode 12 85 12 [1,3,0,7,0,6,0,5,9,8,2] [11] [] t135117 = true := by
  decide +kernel
def t135116 : CertTree := (.branch false t170233 [(2,t170234),(4,t170235)])
theorem t135116_ok : checkTreeNode 12 85 12 [1,3,0,7,0,6,9,5,11,8,2] [] [] t135116 = true := by
  dsimp only [t135116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170233_ok,t170234_ok,t170235_ok]
  decide +kernel
def t135115 : CertTree := (.branch false t170230 [(2,t170231),(8,t170232)])
theorem t135115_ok : checkTreeNode 12 85 12 [1,3,0,7,11,6,9,5,0,8,2] [] [] t135115 = true := by
  dsimp only [t135115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170230_ok,t170231_ok,t170232_ok]
  decide +kernel
def t135114 : CertTree := (.conflictDup 1 3 6 8)
theorem t135114_ok : checkTreeNode 12 85 12 [1,3,11,7,0,6,9,5,0,8,2] [] [] t135114 = true := by
  decide +kernel
def t135113 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135113_ok : checkTreeNode 12 85 12 [1,3,0,7,0,6,9,5,0,8,2] [11] [] t135113 = true := by
  decide +kernel
def t135112 : CertTree := (.conflictDup 3 5 7 9)
theorem t135112_ok : checkTreeNode 12 85 12 [1,3,0,7,9,6,0,5,11,8,2] [] [] t135112 = true := by
  decide +kernel
def t135111 : CertTree := (.conflictDup 3 5 6 8)
theorem t135111_ok : checkTreeNode 12 85 12 [1,3,0,7,9,6,11,5,0,8,2] [] [] t135111 = true := by
  decide +kernel
def t135110 : CertTree := (.conflictDup 0 3 4 6)
theorem t135110_ok : checkTreeNode 12 85 12 [1,3,11,7,9,6,0,5,0,8,2] [] [] t135110 = true := by
  decide +kernel
def t135109 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135109_ok : checkTreeNode 12 85 12 [1,3,0,7,9,6,0,5,0,8,2] [11] [] t135109 = true := by
  decide +kernel
def t135108 : CertTree := (.conflictDup 1 4 8 10)
theorem t135108_ok : checkTreeNode 12 85 12 [1,3,9,7,0,6,0,5,11,8,2] [] [] t135108 = true := by
  decide +kernel
def t135107 : CertTree := (.conflictDup 2 4 6 8)
theorem t135107_ok : checkTreeNode 12 85 12 [1,3,9,7,0,6,11,5,0,8,2] [] [] t135107 = true := by
  decide +kernel
def t135106 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t135106_ok : checkTreeNode 12 85 12 [1,3,9,7,11,6,0,5,0,8,2] [] [] t135106 = true := by
  decide +kernel
def t135105 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t135105_ok : checkTreeNode 12 85 12 [1,3,9,7,0,6,0,5,0,8,2] [11] [] t135105 = true := by
  decide +kernel
def t135104 : CertTree := (.conflictDup 3 5 6 8)
theorem t135104_ok : checkTreeNode 12 85 12 [1,3,0,7,9,6,11,5,8,10,2] [] [] t135104 = true := by
  decide +kernel
def t135103 : CertTree := (.conflictDup 2 4 8 10)
theorem t135103_ok : checkTreeNode 12 85 12 [1,3,11,7,9,6,0,5,8,10,2] [] [] t135103 = true := by
  decide +kernel
def t135102 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135102_ok : checkTreeNode 12 85 12 [1,3,0,7,9,6,0,5,8,10,2] [11] [] t135102 = true := by
  decide +kernel
def t135101 : CertTree := (.branch false t170227 [(2,t170228),(8,t170229)])
theorem t135101_ok : checkTreeNode 12 85 12 [1,3,0,7,10,6,8,5,0,9,2] [] [] t135101 = true := by
  dsimp only [t135101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170227_ok,t170228_ok,t170229_ok]
  decide +kernel
def t135100 : CertTree := (.conflictDup 4 7 8 11)
theorem t135100_ok : checkTreeNode 12 85 12 [1,3,0,7,9,6,8,5,11,10,2] [] [] t135100 = true := by
  decide +kernel
def t135099 : CertTree := (.conflictDup 1 3 5 7)
theorem t135099_ok : checkTreeNode 12 85 12 [1,3,11,7,9,6,8,5,0,10,2] [] [] t135099 = true := by
  decide +kernel
def t135098 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t135098_ok : checkTreeNode 12 85 12 [1,3,0,7,9,6,8,5,0,10,2] [11] [] t135098 = true := by
  decide +kernel
def t135097 : CertTree := (.branch false t170223 [(3,t170224),(6,t170225),(9,t170226)])
theorem t135097_ok : checkTreeNode 12 85 12 [1,3,7,0,9,6,0,5,8,0,2] [] [] t135097 = true := by
  dsimp only [t135097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170223_ok,t170224_ok,t170225_ok,t170226_ok]
  decide +kernel
def t135096 : CertTree := (.conflictDup 4 6 6 8)
theorem t135096_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,11,5,8,7,2] [] [] t135096 = true := by
  decide +kernel
def t135095 : CertTree := (.conflictDup 3 5 8 11)
theorem t135095_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,0,5,8,7,2] [] [] t135095 = true := by
  decide +kernel
def t135094 : CertTree := (.conflictDup 0 3 8 10)
theorem t135094_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,0,5,8,7,2] [] [] t135094 = true := by
  decide +kernel
def t135093 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t135093_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,0,5,8,7,2] [11] [] t135093 = true := by
  decide +kernel
def t135092 : CertTree := (.conflictDup 3 5 6 8)
theorem t135092_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,11,5,8,7,2] [] [] t135092 = true := by
  decide +kernel
def t135091 : CertTree := (.conflictDup 4 6 8 11)
theorem t135091_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,0,5,8,7,2] [] [] t135091 = true := by
  decide +kernel
def t135090 : CertTree := (.conflictDup 0 3 8 10)
theorem t135090_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,0,5,8,7,2] [] [] t135090 = true := by
  decide +kernel
def t135089 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135089_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,0,5,8,7,2] [11] [] t135089 = true := by
  decide +kernel
def t135088 : CertTree := (.conflictDup 5 7 8 11)
theorem t135088_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,8,5,10,7,2] [] [] t135088 = true := by
  decide +kernel
def t135087 : CertTree := (.conflictDup 3 5 8 10)
theorem t135087_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,8,5,10,7,2] [] [] t135087 = true := by
  decide +kernel
def t135086 : CertTree := (.conflictDup 0 3 7 9)
theorem t135086_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,8,5,10,7,2] [] [] t135086 = true := by
  decide +kernel
def t135085 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135085_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,8,5,10,7,2] [11] [] t135085 = true := by
  decide +kernel
def t135084 : CertTree := (.conflictDup 5 7 8 10)
theorem t135084_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,5,11,7,2] [] [] t135084 = true := by
  decide +kernel
def t135083 : CertTree := (.branch false t170220 [(2,t170221),(8,t170222)])
theorem t135083_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,8,5,0,7,2] [] [] t135083 = true := by
  dsimp only [t135083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170220_ok,t170221_ok,t170222_ok]
  decide +kernel
def t135082 : CertTree := (.branch false t170217 [(3,t170218),(8,t170219)])
theorem t135082_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,8,5,0,7,2] [] [] t135082 = true := by
  dsimp only [t135082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170217_ok,t170218_ok,t170219_ok]
  decide +kernel
def t135081 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135081_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,8,5,0,7,2] [11] [] t135081 = true := by
  decide +kernel
def t135080 : CertTree := (.conflictDup 3 5 7 9)
theorem t135080_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,5,11,7,2] [] [] t135080 = true := by
  decide +kernel
def t135079 : CertTree := (.branch false t170214 [(2,t170215),(8,t170216)])
theorem t135079_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,8,5,0,7,2] [] [] t135079 = true := by
  dsimp only [t135079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170214_ok,t170215_ok,t170216_ok]
  decide +kernel
def t135078 : CertTree := (.branch false t170211 [(5,t170212),(8,t170213)])
theorem t135078_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,8,5,0,7,2] [] [] t135078 = true := by
  dsimp only [t135078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170211_ok,t170212_ok,t170213_ok]
  decide +kernel
def t135077 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135077_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,8,5,0,7,2] [11] [] t135077 = true := by
  decide +kernel
def t135076 : CertTree := (.conflictDup 5 7 8 11)
theorem t135076_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,11,5,10,7,2] [] [] t135076 = true := by
  decide +kernel
def t135075 : CertTree := (.conflictDup 3 5 8 10)
theorem t135075_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,0,5,10,7,2] [] [] t135075 = true := by
  decide +kernel
def t135074 : CertTree := (.conflictDup 0 3 7 9)
theorem t135074_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,0,5,10,7,2] [] [] t135074 = true := by
  decide +kernel
def t135073 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t135073_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,0,5,10,7,2] [11] [] t135073 = true := by
  decide +kernel
def t135072 : CertTree := (.conflictDup 5 7 8 10)
theorem t135072_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,10,5,11,7,2] [] [] t135072 = true := by
  decide +kernel
def t135071 : CertTree := (.branch false t170208 [(2,t170209),(8,t170210)])
theorem t135071_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,10,5,0,7,2] [] [] t135071 = true := by
  dsimp only [t135071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170208_ok,t170209_ok,t170210_ok]
  decide +kernel
def t135070 : CertTree := (.conflictDup 0 3 6 8)
theorem t135070_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,10,5,0,7,2] [] [] t135070 = true := by
  decide +kernel
def t135069 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t135069_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,10,5,0,7,2] [11] [] t135069 = true := by
  decide +kernel
def t135068 : CertTree := (.conflictDup 3 5 7 9)
theorem t135068_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,0,5,11,7,2] [] [] t135068 = true := by
  decide +kernel
def t135067 : CertTree := (.conflictDup 3 5 6 8)
theorem t135067_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,11,5,0,7,2] [] [] t135067 = true := by
  decide +kernel
def t135066 : CertTree := (.conflictDup 1 3 4 6)
theorem t135066_ok : checkTreeNode 12 85 12 [1,3,11,10,6,8,0,5,0,7,2] [] [] t135066 = true := by
  decide +kernel
def t135065 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135065_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,0,5,0,7,2] [11] [] t135065 = true := by
  decide +kernel
def t135064 : CertTree := (.branch false t170205 [(2,t170206),(5,t170207)])
theorem t135064_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,11,5,10,7,2] [] [] t135064 = true := by
  dsimp only [t135064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170205_ok,t170206_ok,t170207_ok]
  decide +kernel
def t135063 : CertTree := (.conflictDup 4 6 8 10)
theorem t135063_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,0,5,10,7,2] [] [] t135063 = true := by
  decide +kernel
def t135062 : CertTree := (.conflictDup 2 4 8 11)
theorem t135062_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,0,5,10,7,2] [] [] t135062 = true := by
  decide +kernel
def t135061 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135061_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,0,5,10,7,2] [11] [] t135061 = true := by
  decide +kernel
def t135060 : CertTree := (.branch false t170202 [(2,t170203),(5,t170204)])
theorem t135060_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,10,5,11,7,2] [] [] t135060 = true := by
  dsimp only [t135060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170202_ok,t170203_ok,t170204_ok]
  decide +kernel
def t135059 : CertTree := (.branch false t170199 [(2,t170200),(8,t170201)])
theorem t135059_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,10,5,0,7,2] [] [] t135059 = true := by
  dsimp only [t135059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170199_ok,t170200_ok,t170201_ok]
  decide +kernel
def t135058 : CertTree := (.conflictDup 0 3 6 8)
theorem t135058_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,10,5,0,7,2] [] [] t135058 = true := by
  decide +kernel
def t135057 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135057_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,10,5,0,7,2] [11] [] t135057 = true := by
  decide +kernel
def t135056 : CertTree := (.conflictDup 4 6 7 9)
theorem t135056_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,0,5,11,7,2] [] [] t135056 = true := by
  decide +kernel
def t135055 : CertTree := (.conflictDup 4 6 6 8)
theorem t135055_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,11,5,0,7,2] [] [] t135055 = true := by
  decide +kernel
def t135054 : CertTree := (.conflictDup 1 3 3 5)
theorem t135054_ok : checkTreeNode 12 85 12 [1,3,11,8,6,10,0,5,0,7,2] [] [] t135054 = true := by
  decide +kernel
def t135053 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135053_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,0,5,0,7,2] [11] [] t135053 = true := by
  decide +kernel
def t135052 : CertTree := (.advance 0 3 t170198)
theorem t135052_ok : checkTreeNode 12 85 12 [1,3,8,0,6,10,0,5,0,7,2] [] [] t135052 = true := by
  dsimp only [t135052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170198_ok]
  decide +kernel
def t96864 : CertTree := (.branch false t135129 [(2,t135130),(3,t135131),(6,t135132)])
theorem t96864_ok : checkTreeNode 12 85 11 [1,3,0,0,7,6,0,5,9,8,2] [] [] t96864 = true := by
  dsimp only [t96864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135129_ok,t135130_ok,t135131_ok,t135132_ok]
  decide +kernel
def t96863 : CertTree := (.branch false t135125 [(2,t135126),(3,t135127),(8,t135128)])
theorem t96863_ok : checkTreeNode 12 85 11 [1,3,0,0,7,6,9,5,0,8,2] [] [] t96863 = true := by
  dsimp only [t96863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135125_ok,t135126_ok,t135127_ok,t135128_ok]
  decide +kernel
def t96862 : CertTree := (.branch false t135121 [(2,t135122),(6,t135123),(8,t135124)])
theorem t96862_ok : checkTreeNode 12 85 11 [1,3,0,9,7,6,0,5,0,8,2] [] [] t96862 = true := by
  dsimp only [t96862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135121_ok,t135122_ok,t135123_ok,t135124_ok]
  decide +kernel
def t96861 : CertTree := (.conflictDup 3 6 8 11)
theorem t96861_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,5,10,9,2] [] [] t96861 = true := by
  decide +kernel
def t96860 : CertTree := (.conflictDup 3 5 6 8)
theorem t96860_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,10,5,0,9,2] [] [] t96860 = true := by
  decide +kernel
def t96859 : CertTree := (.conflictDup 1 3 4 6)
theorem t96859_ok : checkTreeNode 12 85 11 [1,3,10,8,7,6,0,5,0,9,2] [] [] t96859 = true := by
  decide +kernel
def t96858 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t96858_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,5,0,9,2] [10] [] t96858 = true := by
  decide +kernel
def t96857 : CertTree := (.conflictDup 3 6 8 11)
theorem t96857_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,5,9,10,2] [] [] t96857 = true := by
  decide +kernel
def t96856 : CertTree := (.conflictDup 3 5 6 8)
theorem t96856_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,10,5,9,0,2] [] [] t96856 = true := by
  decide +kernel
def t96855 : CertTree := (.conflictDup 0 3 7 9)
theorem t96855_ok : checkTreeNode 12 85 11 [1,3,10,8,7,6,0,5,9,0,2] [] [] t96855 = true := by
  decide +kernel
def t96854 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96854_ok : checkTreeNode 12 85 11 [1,3,0,8,7,6,0,5,9,0,2] [10] [] t96854 = true := by
  decide +kernel
def t96853 : CertTree := (.conflictDup 0 3 9 11)
theorem t96853_ok : checkTreeNode 12 85 11 [1,3,8,0,7,6,0,5,9,10,2] [] [] t96853 = true := by
  decide +kernel
def t96852 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t96852_ok : checkTreeNode 12 85 11 [1,3,8,0,7,6,10,5,9,0,2] [] [] t96852 = true := by
  decide +kernel
def t96851 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t96851_ok : checkTreeNode 12 85 11 [1,3,8,10,7,6,0,5,9,0,2] [] [] t96851 = true := by
  decide +kernel
def t96850 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t96850_ok : checkTreeNode 12 85 11 [1,3,8,0,7,6,0,5,9,0,2] [10] [] t96850 = true := by
  decide +kernel
def t96849 : CertTree := (.branch false t135117 [(2,t135118),(4,t135119),(6,t135120)])
theorem t96849_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,0,5,9,8,2] [] [] t96849 = true := by
  dsimp only [t96849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135117_ok,t135118_ok,t135119_ok,t135120_ok]
  decide +kernel
def t96848 : CertTree := (.branch false t135113 [(2,t135114),(4,t135115),(8,t135116)])
theorem t96848_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,9,5,0,8,2] [] [] t96848 = true := by
  dsimp only [t96848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135113_ok,t135114_ok,t135115_ok,t135116_ok]
  decide +kernel
def t96847 : CertTree := (.branch false t135109 [(2,t135110),(6,t135111),(8,t135112)])
theorem t96847_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,0,5,0,8,2] [] [] t96847 = true := by
  dsimp only [t96847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135109_ok,t135110_ok,t135111_ok,t135112_ok]
  decide +kernel
def t96846 : CertTree := (.branch false t135105 [(4,t135106),(6,t135107),(8,t135108)])
theorem t96846_ok : checkTreeNode 12 85 11 [1,3,9,7,0,6,0,5,0,8,2] [] [] t96846 = true := by
  dsimp only [t96846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135105_ok,t135106_ok,t135107_ok,t135108_ok]
  decide +kernel
def t96845 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t96845_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,10,5,8,9,2] [] [] t96845 = true := by
  decide +kernel
def t96844 : CertTree := (.conflictDup 3 5 8 10)
theorem t96844_ok : checkTreeNode 12 85 11 [1,3,0,7,10,6,0,5,8,9,2] [] [] t96844 = true := by
  decide +kernel
def t96843 : CertTree := (.conflictDup 2 4 8 10)
theorem t96843_ok : checkTreeNode 12 85 11 [1,3,10,7,0,6,0,5,8,9,2] [] [] t96843 = true := by
  decide +kernel
def t96842 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96842_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,0,5,8,9,2] [10] [] t96842 = true := by
  decide +kernel
def t96841 : CertTree := (.branch false t135102 [(2,t135103),(6,t135104)])
theorem t96841_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,0,5,8,10,2] [] [] t96841 = true := by
  dsimp only [t96841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135102_ok,t135103_ok,t135104_ok]
  decide +kernel
def t96840 : CertTree := (.conflictDup 4 6 6 8)
theorem t96840_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,10,5,8,0,2] [] [] t96840 = true := by
  decide +kernel
def t96839 : CertTree := (.conflictDup 1 3 7 9)
theorem t96839_ok : checkTreeNode 12 85 11 [1,3,10,7,9,6,0,5,8,0,2] [] [] t96839 = true := by
  decide +kernel
def t96838 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96838_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,0,5,8,0,2] [10] [] t96838 = true := by
  decide +kernel
def t96837 : CertTree := (.conflictDup 5 8 8 10)
theorem t96837_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,8,5,10,9,2] [] [] t96837 = true := by
  decide +kernel
def t96836 : CertTree := (.advance 9 11 t135101)
theorem t96836_ok : checkTreeNode 12 85 11 [1,3,0,7,10,6,8,5,0,9,2] [] [] t96836 = true := by
  dsimp only [t96836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135101_ok]
  decide +kernel
def t96835 : CertTree := (.conflictDup 1 3 6 8)
theorem t96835_ok : checkTreeNode 12 85 11 [1,3,10,7,0,6,8,5,0,9,2] [] [] t96835 = true := by
  decide +kernel
def t96834 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t96834_ok : checkTreeNode 12 85 11 [1,3,0,7,0,6,8,5,0,9,2] [10] [] t96834 = true := by
  decide +kernel
def t96833 : CertTree := (.branch false t135098 [(2,t135099),(8,t135100)])
theorem t96833_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,8,5,0,10,2] [] [] t96833 = true := by
  dsimp only [t96833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135098_ok,t135099_ok,t135100_ok]
  decide +kernel
def t96832 : CertTree := (.conflictDup 4 6 7 9)
theorem t96832_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,8,5,10,0,2] [] [] t96832 = true := by
  decide +kernel
def t96831 : CertTree := (.conflictDup 1 3 6 8)
theorem t96831_ok : checkTreeNode 12 85 11 [1,3,10,7,9,6,8,5,0,0,2] [] [] t96831 = true := by
  decide +kernel
def t96830 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96830_ok : checkTreeNode 12 85 11 [1,3,0,7,9,6,8,5,0,0,2] [10] [] t96830 = true := by
  decide +kernel
def t96829 : CertTree := (.conflictDup 3 6 8 11)
theorem t96829_ok : checkTreeNode 12 85 11 [1,3,0,7,8,6,0,5,10,9,2] [] [] t96829 = true := by
  decide +kernel
def t96828 : CertTree := (.conflictDup 3 5 6 8)
theorem t96828_ok : checkTreeNode 12 85 11 [1,3,0,7,8,6,10,5,0,9,2] [] [] t96828 = true := by
  decide +kernel
def t96827 : CertTree := (.conflictDup 0 3 4 6)
theorem t96827_ok : checkTreeNode 12 85 11 [1,3,10,7,8,6,0,5,0,9,2] [] [] t96827 = true := by
  decide +kernel
def t96826 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t96826_ok : checkTreeNode 12 85 11 [1,3,0,7,8,6,0,5,0,9,2] [10] [] t96826 = true := by
  decide +kernel
def t96825 : CertTree := (.advance 0 3 t135097)
theorem t96825_ok : checkTreeNode 12 85 11 [1,3,7,0,9,6,0,5,8,0,2] [] [] t96825 = true := by
  dsimp only [t96825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135097_ok]
  decide +kernel
def t96824 : CertTree := (.conflictDup 6 8 8 10)
theorem t96824_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,10,5,8,7,2] [] [] t96824 = true := by
  decide +kernel
def t96823 : CertTree := (.branch false t135093 [(2,t135094),(3,t135095),(6,t135096)])
theorem t96823_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,0,5,8,7,2] [] [] t96823 = true := by
  dsimp only [t96823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135093_ok,t135094_ok,t135095_ok,t135096_ok]
  decide +kernel
def t96822 : CertTree := (.branch false t135089 [(2,t135090),(5,t135091),(6,t135092)])
theorem t96822_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,0,5,8,7,2] [] [] t96822 = true := by
  dsimp only [t96822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135089_ok,t135090_ok,t135091_ok,t135092_ok]
  decide +kernel
def t96821 : CertTree := (.conflictDup 1 3 7 9)
theorem t96821_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,0,5,8,7,2] [] [] t96821 = true := by
  decide +kernel
def t96820 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t96820_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,0,5,8,7,2] [10] [] t96820 = true := by
  decide +kernel
def t96819 : CertTree := (.branch false t135085 [(2,t135086),(3,t135087),(5,t135088)])
theorem t96819_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,5,10,7,2] [] [] t96819 = true := by
  dsimp only [t96819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135085_ok,t135086_ok,t135087_ok,t135088_ok]
  decide +kernel
def t96818 : CertTree := (.branch false t135081 [(2,t135082),(3,t135083),(8,t135084)])
theorem t96818_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,8,5,0,7,2] [] [] t96818 = true := by
  dsimp only [t96818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135081_ok,t135082_ok,t135083_ok,t135084_ok]
  decide +kernel
def t96817 : CertTree := (.branch false t135077 [(2,t135078),(5,t135079),(8,t135080)])
theorem t96817_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,8,5,0,7,2] [] [] t96817 = true := by
  dsimp only [t96817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135077_ok,t135078_ok,t135079_ok,t135080_ok]
  decide +kernel
def t96816 : CertTree := (.conflictDup 1 3 6 8)
theorem t96816_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,8,5,0,7,2] [] [] t96816 = true := by
  decide +kernel
def t96815 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96815_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,8,5,0,7,2] [10] [] t96815 = true := by
  decide +kernel
def t96814 : CertTree := (.branch false t135073 [(2,t135074),(3,t135075),(6,t135076)])
theorem t96814_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,5,10,7,2] [] [] t96814 = true := by
  dsimp only [t96814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135073_ok,t135074_ok,t135075_ok,t135076_ok]
  decide +kernel
def t96813 : CertTree := (.branch false t135069 [(2,t135070),(3,t135071),(8,t135072)])
theorem t96813_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,10,5,0,7,2] [] [] t96813 = true := by
  dsimp only [t96813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135069_ok,t135070_ok,t135071_ok,t135072_ok]
  decide +kernel
def t96812 : CertTree := (.branch false t135065 [(2,t135066),(6,t135067),(8,t135068)])
theorem t96812_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,0,5,0,7,2] [] [] t96812 = true := by
  dsimp only [t96812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135065_ok,t135066_ok,t135067_ok,t135068_ok]
  decide +kernel
def t96811 : CertTree := (.conflictDup 0 3 4 6)
theorem t96811_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,0,5,0,7,2] [] [] t96811 = true := by
  decide +kernel
def t96810 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t96810_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,5,0,7,2] [10] [] t96810 = true := by
  decide +kernel
def t96809 : CertTree := (.branch false t135061 [(2,t135062),(5,t135063),(6,t135064)])
theorem t96809_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,5,10,7,2] [] [] t96809 = true := by
  dsimp only [t96809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135061_ok,t135062_ok,t135063_ok,t135064_ok]
  decide +kernel
def t96808 : CertTree := (.branch false t135057 [(2,t135058),(5,t135059),(8,t135060)])
theorem t96808_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,10,5,0,7,2] [] [] t96808 = true := by
  dsimp only [t96808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135057_ok,t135058_ok,t135059_ok,t135060_ok]
  decide +kernel
def t96807 : CertTree := (.branch false t135053 [(2,t135054),(6,t135055),(8,t135056)])
theorem t96807_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,0,5,0,7,2] [] [] t96807 = true := by
  dsimp only [t96807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135053_ok,t135054_ok,t135055_ok,t135056_ok]
  decide +kernel
def t96806 : CertTree := (.conflictDup 0 3 3 5)
theorem t96806_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,0,5,0,7,2] [] [] t96806 = true := by
  decide +kernel
def t96805 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96805_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,5,0,7,2] [10] [] t96805 = true := by
  decide +kernel
def t96804 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t96804_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,0,5,10,7,2] [] [] t96804 = true := by
  decide +kernel
def t96803 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t96803_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,10,5,0,7,2] [] [] t96803 = true := by
  decide +kernel
def t96802 : CertTree := (.advance 1 3 t135052)
theorem t96802_ok : checkTreeNode 12 85 11 [1,3,8,0,6,10,0,5,0,7,2] [] [] t96802 = true := by
  dsimp only [t96802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135052_ok]
  decide +kernel
def t96801 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t96801_ok : checkTreeNode 12 85 11 [1,3,8,10,6,0,0,5,0,7,2] [] [] t96801 = true := by
  decide +kernel
def t96800 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t96800_ok : checkTreeNode 12 85 11 [1,3,8,0,6,0,0,5,0,7,2] [10] [] t96800 = true := by
  decide +kernel
def t59362 : CertTree := (.advance 9 11 t96864)
theorem t59362_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,0,5,9,8,2] [] [] t59362 = true := by
  dsimp only [t59362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96864_ok]
  decide +kernel
def t59361 : CertTree := (.advance 9 11 t96863)
theorem t59361_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,9,5,0,8,2] [] [] t59361 = true := by
  dsimp only [t59361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96863_ok]
  decide +kernel
def t59360 : CertTree := (.advance 9 11 t96862)
theorem t59360_ok : checkTreeNode 12 85 10 [1,3,0,9,7,6,0,5,0,8,2] [] [] t59360 = true := by
  dsimp only [t59360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96862_ok]
  decide +kernel
def t59359 : CertTree := (.conflictDup 0 3 4 6)
theorem t59359_ok : checkTreeNode 12 85 10 [1,3,9,0,7,6,0,5,0,8,2] [] [] t59359 = true := by
  decide +kernel
def t59358 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t59358_ok : checkTreeNode 12 85 10 [1,3,0,0,7,6,0,5,0,8,2] [9] [] t59358 = true := by
  decide +kernel
def t59357 : CertTree := (.branch false t96858 [(2,t96859),(6,t96860),(8,t96861)])
theorem t59357_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,0,5,0,9,2] [] [] t59357 = true := by
  dsimp only [t59357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96858_ok,t96859_ok,t96860_ok,t96861_ok]
  decide +kernel
def t59356 : CertTree := (.branch false t96854 [(2,t96855),(6,t96856),(9,t96857)])
theorem t59356_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,0,5,9,0,2] [] [] t59356 = true := by
  dsimp only [t59356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96854_ok,t96855_ok,t96856_ok,t96857_ok]
  decide +kernel
def t59355 : CertTree := (.conflictDup 3 5 5 7)
theorem t59355_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,9,5,0,0,2] [] [] t59355 = true := by
  decide +kernel
def t59354 : CertTree := (.conflictDup 0 3 4 6)
theorem t59354_ok : checkTreeNode 12 85 10 [1,3,9,8,7,6,0,5,0,0,2] [] [] t59354 = true := by
  decide +kernel
def t59353 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t59353_ok : checkTreeNode 12 85 10 [1,3,0,8,7,6,0,5,0,0,2] [9] [] t59353 = true := by
  decide +kernel
def t59352 : CertTree := (.conflictDup 1 3 9 11)
theorem t59352_ok : checkTreeNode 12 85 10 [1,3,8,0,7,6,0,5,0,9,2] [] [] t59352 = true := by
  decide +kernel
def t59351 : CertTree := (.branch false t96850 [(3,t96851),(6,t96852),(9,t96853)])
theorem t59351_ok : checkTreeNode 12 85 10 [1,3,8,0,7,6,0,5,9,0,2] [] [] t59351 = true := by
  dsimp only [t59351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96850_ok,t96851_ok,t96852_ok,t96853_ok]
  decide +kernel
def t59350 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t59350_ok : checkTreeNode 12 85 10 [1,3,8,0,7,6,9,5,0,0,2] [] [] t59350 = true := by
  decide +kernel
def t59349 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t59349_ok : checkTreeNode 12 85 10 [1,3,8,9,7,6,0,5,0,0,2] [] [] t59349 = true := by
  decide +kernel
def t59348 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t59348_ok : checkTreeNode 12 85 10 [1,3,8,0,7,6,0,5,0,0,2] [9] [] t59348 = true := by
  decide +kernel
def t59347 : CertTree := (.advance 9 11 t96849)
theorem t59347_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,5,9,8,2] [] [] t59347 = true := by
  dsimp only [t59347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96849_ok]
  decide +kernel
def t59346 : CertTree := (.advance 9 11 t96848)
theorem t59346_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,9,5,0,8,2] [] [] t59346 = true := by
  dsimp only [t59346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96848_ok]
  decide +kernel
def t59345 : CertTree := (.advance 9 11 t96847)
theorem t59345_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,0,5,0,8,2] [] [] t59345 = true := by
  dsimp only [t59345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96847_ok]
  decide +kernel
def t59344 : CertTree := (.advance 9 11 t96846)
theorem t59344_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,0,5,0,8,2] [] [] t59344 = true := by
  dsimp only [t59344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96846_ok]
  decide +kernel
def t59343 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59343_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,5,0,8,2] [9] [] t59343 = true := by
  decide +kernel
def t59342 : CertTree := (.branch false t96842 [(2,t96843),(4,t96844),(6,t96845)])
theorem t59342_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,5,8,9,2] [] [] t59342 = true := by
  dsimp only [t59342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96842_ok,t96843_ok,t96844_ok,t96845_ok]
  decide +kernel
def t59341 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t59341_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,9,5,8,0,2] [] [] t59341 = true := by
  decide +kernel
def t59340 : CertTree := (.branch false t96838 [(2,t96839),(6,t96840),(9,t96841)])
theorem t59340_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,0,5,8,0,2] [] [] t59340 = true := by
  dsimp only [t59340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96838_ok,t96839_ok,t96840_ok,t96841_ok]
  decide +kernel
def t59339 : CertTree := (.conflictDup 0 3 7 9)
theorem t59339_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,0,5,8,0,2] [] [] t59339 = true := by
  decide +kernel
def t59338 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t59338_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,0,5,8,0,2] [9] [] t59338 = true := by
  decide +kernel
def t59337 : CertTree := (.branch false t96834 [(2,t96835),(4,t96836),(8,t96837)])
theorem t59337_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,8,5,0,9,2] [] [] t59337 = true := by
  dsimp only [t59337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96834_ok,t96835_ok,t96836_ok,t96837_ok]
  decide +kernel
def t59336 : CertTree := (.conflictDup 5 7 7 9)
theorem t59336_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,8,5,9,0,2] [] [] t59336 = true := by
  decide +kernel
def t59335 : CertTree := (.branch false t96830 [(2,t96831),(8,t96832),(9,t96833)])
theorem t59335_ok : checkTreeNode 12 85 10 [1,3,0,7,9,6,8,5,0,0,2] [] [] t59335 = true := by
  dsimp only [t59335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96830_ok,t96831_ok,t96832_ok,t96833_ok]
  decide +kernel
def t59334 : CertTree := (.conflictDup 0 3 6 8)
theorem t59334_ok : checkTreeNode 12 85 10 [1,3,9,7,0,6,8,5,0,0,2] [] [] t59334 = true := by
  decide +kernel
def t59333 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t59333_ok : checkTreeNode 12 85 10 [1,3,0,7,0,6,8,5,0,0,2] [9] [] t59333 = true := by
  decide +kernel
def t59332 : CertTree := (.branch false t96826 [(2,t96827),(6,t96828),(8,t96829)])
theorem t59332_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,0,5,0,9,2] [] [] t59332 = true := by
  dsimp only [t59332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96826_ok,t96827_ok,t96828_ok,t96829_ok]
  decide +kernel
def t59331 : CertTree := (.conflictDup 4 6 7 9)
theorem t59331_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,0,5,9,0,2] [] [] t59331 = true := by
  decide +kernel
def t59330 : CertTree := (.conflictDup 4 6 6 8)
theorem t59330_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,9,5,0,0,2] [] [] t59330 = true := by
  decide +kernel
def t59329 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t59329_ok : checkTreeNode 12 85 10 [1,3,9,7,8,6,0,5,0,0,2] [] [] t59329 = true := by
  decide +kernel
def t59328 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t59328_ok : checkTreeNode 12 85 10 [1,3,0,7,8,6,0,5,0,0,2] [9] [] t59328 = true := by
  decide +kernel
def t59327 : CertTree := (.conflictDup 0 3 9 11)
theorem t59327_ok : checkTreeNode 12 85 10 [1,3,7,0,0,6,0,5,8,9,2] [] [] t59327 = true := by
  decide +kernel
def t59326 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t59326_ok : checkTreeNode 12 85 10 [1,3,7,0,0,6,9,5,8,0,2] [] [] t59326 = true := by
  decide +kernel
def t59325 : CertTree := (.advance 1 3 t96825)
theorem t59325_ok : checkTreeNode 12 85 10 [1,3,7,0,9,6,0,5,8,0,2] [] [] t59325 = true := by
  dsimp only [t59325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96825_ok]
  decide +kernel
def t59324 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t59324_ok : checkTreeNode 12 85 10 [1,3,7,9,0,6,0,5,8,0,2] [] [] t59324 = true := by
  decide +kernel
def t59323 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t59323_ok : checkTreeNode 12 85 10 [1,3,7,0,0,6,0,5,8,0,2] [9] [] t59323 = true := by
  decide +kernel
def t59322 : CertTree := (.conflictDup 0 3 9 11)
theorem t59322_ok : checkTreeNode 12 85 10 [1,3,7,0,8,6,0,5,0,9,2] [] [] t59322 = true := by
  decide +kernel
def t59321 : CertTree := (.conflictDup 4 6 7 9)
theorem t59321_ok : checkTreeNode 12 85 10 [1,3,7,0,8,6,0,5,9,0,2] [] [] t59321 = true := by
  decide +kernel
def t59320 : CertTree := (.conflictDup 4 6 6 8)
theorem t59320_ok : checkTreeNode 12 85 10 [1,3,7,0,8,6,9,5,0,0,2] [] [] t59320 = true := by
  decide +kernel
def t59319 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t59319_ok : checkTreeNode 12 85 10 [1,3,7,9,8,6,0,5,0,0,2] [] [] t59319 = true := by
  decide +kernel
def t59318 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t59318_ok : checkTreeNode 12 85 10 [1,3,7,0,8,6,0,5,0,0,2] [9] [] t59318 = true := by
  decide +kernel
def t59317 : CertTree := (.branch false t96820 [(2,t96821),(3,t96822),(5,t96823),(6,t96824)])
theorem t59317_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,5,8,7,2] [] [] t59317 = true := by
  dsimp only [t59317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96820_ok,t96821_ok,t96822_ok,t96823_ok,t96824_ok]
  decide +kernel
def t59316 : CertTree := (.branch false t96815 [(2,t96816),(3,t96817),(5,t96818),(8,t96819)])
theorem t59316_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,8,5,0,7,2] [] [] t59316 = true := by
  dsimp only [t59316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96815_ok,t96816_ok,t96817_ok,t96818_ok,t96819_ok]
  decide +kernel
def t59315 : CertTree := (.branch false t96810 [(2,t96811),(3,t96812),(6,t96813),(8,t96814)])
theorem t59315_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,5,0,7,2] [] [] t59315 = true := by
  dsimp only [t59315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96810_ok,t96811_ok,t96812_ok,t96813_ok,t96814_ok]
  decide +kernel
def t59314 : CertTree := (.branch false t96805 [(2,t96806),(5,t96807),(6,t96808),(8,t96809)])
theorem t59314_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,5,0,7,2] [] [] t59314 = true := by
  dsimp only [t59314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96805_ok,t96806_ok,t96807_ok,t96808_ok,t96809_ok]
  decide +kernel
def t59313 : CertTree := (.branch false t96800 [(3,t96801),(5,t96802),(6,t96803),(8,t96804)])
theorem t59313_ok : checkTreeNode 12 85 10 [1,3,8,0,6,0,0,5,0,7,2] [] [] t59313 = true := by
  dsimp only [t59313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96800_ok,t96801_ok,t96802_ok,t96803_ok,t96804_ok]
  decide +kernel
def t31434 : CertTree := (.branch false t59358 [(2,t59359),(3,t59360),(6,t59361),(8,t59362)])
theorem t31434_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,5,0,8,2] [] [] t31434 = true := by
  dsimp only [t31434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59358_ok,t59359_ok,t59360_ok,t59361_ok,t59362_ok]
  decide +kernel
def t31433 : CertTree := (.conflictDup 4 6 7 9)
theorem t31433_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,5,8,0,2] [] [] t31433 = true := by
  decide +kernel
def t31432 : CertTree := (.conflictDup 4 6 6 8)
theorem t31432_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,8,5,0,0,2] [] [] t31432 = true := by
  decide +kernel
def t31431 : CertTree := (.branch false t59353 [(2,t59354),(6,t59355),(8,t59356),(9,t59357)])
theorem t31431_ok : checkTreeNode 12 85 9 [1,3,0,8,7,6,0,5,0,0,2] [] [] t31431 = true := by
  dsimp only [t31431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59353_ok,t59354_ok,t59355_ok,t59356_ok,t59357_ok]
  decide +kernel
def t31430 : CertTree := (.branch false t59348 [(3,t59349),(6,t59350),(8,t59351),(9,t59352)])
theorem t31430_ok : checkTreeNode 12 85 9 [1,3,8,0,7,6,0,5,0,0,2] [] [] t31430 = true := by
  dsimp only [t31430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59348_ok,t59349_ok,t59350_ok,t59351_ok,t59352_ok]
  decide +kernel
def t31429 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t31429_ok : checkTreeNode 12 85 9 [1,3,0,0,7,6,0,5,0,0,2] [8] [] t31429 = true := by
  decide +kernel
def t31428 : CertTree := (.branch false t59343 [(2,t59344),(4,t59345),(6,t59346),(8,t59347)])
theorem t31428_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,0,5,0,8,2] [] [] t31428 = true := by
  dsimp only [t31428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59343_ok,t59344_ok,t59345_ok,t59346_ok,t59347_ok]
  decide +kernel
def t31427 : CertTree := (.branch false t59338 [(2,t59339),(4,t59340),(6,t59341),(9,t59342)])
theorem t31427_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,0,5,8,0,2] [] [] t31427 = true := by
  dsimp only [t31427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59338_ok,t59339_ok,t59340_ok,t59341_ok,t59342_ok]
  decide +kernel
def t31426 : CertTree := (.branch false t59333 [(2,t59334),(4,t59335),(8,t59336),(9,t59337)])
theorem t31426_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,8,5,0,0,2] [] [] t31426 = true := by
  dsimp only [t31426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59333_ok,t59334_ok,t59335_ok,t59336_ok,t59337_ok]
  decide +kernel
def t31425 : CertTree := (.branch false t59328 [(2,t59329),(6,t59330),(8,t59331),(9,t59332)])
theorem t31425_ok : checkTreeNode 12 85 9 [1,3,0,7,8,6,0,5,0,0,2] [] [] t31425 = true := by
  dsimp only [t31425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59328_ok,t59329_ok,t59330_ok,t59331_ok,t59332_ok]
  decide +kernel
def t31424 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t31424_ok : checkTreeNode 12 85 9 [1,3,8,7,0,6,0,5,0,0,2] [] [] t31424 = true := by
  decide +kernel
def t31423 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t31423_ok : checkTreeNode 12 85 9 [1,3,0,7,0,6,0,5,0,0,2] [8] [] t31423 = true := by
  decide +kernel
def t31422 : CertTree := (.conflictDup 1 3 9 11)
theorem t31422_ok : checkTreeNode 12 85 9 [1,3,7,0,0,6,0,5,0,8,2] [] [] t31422 = true := by
  decide +kernel
def t31421 : CertTree := (.branch false t59323 [(3,t59324),(4,t59325),(6,t59326),(9,t59327)])
theorem t31421_ok : checkTreeNode 12 85 9 [1,3,7,0,0,6,0,5,8,0,2] [] [] t31421 = true := by
  dsimp only [t31421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59323_ok,t59324_ok,t59325_ok,t59326_ok,t59327_ok]
  decide +kernel
def t31420 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t31420_ok : checkTreeNode 12 85 9 [1,3,7,0,0,6,8,5,0,0,2] [] [] t31420 = true := by
  decide +kernel
def t31419 : CertTree := (.branch false t59318 [(3,t59319),(6,t59320),(8,t59321),(9,t59322)])
theorem t31419_ok : checkTreeNode 12 85 9 [1,3,7,0,8,6,0,5,0,0,2] [] [] t31419 = true := by
  dsimp only [t31419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59318_ok,t59319_ok,t59320_ok,t59321_ok,t59322_ok]
  decide +kernel
def t31418 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t31418_ok : checkTreeNode 12 85 9 [1,3,7,8,0,6,0,5,0,0,2] [] [] t31418 = true := by
  decide +kernel
def t31417 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t31417_ok : checkTreeNode 12 85 9 [1,3,7,0,0,6,0,5,0,0,2] [8] [] t31417 = true := by
  decide +kernel
def t31416 : CertTree := (.advance 9 11 t59317)
theorem t31416_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,5,8,7,2] [] [] t31416 = true := by
  dsimp only [t31416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59317_ok]
  decide +kernel
def t31415 : CertTree := (.advance 9 11 t59316)
theorem t31415_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,8,5,0,7,2] [] [] t31415 = true := by
  dsimp only [t31415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59316_ok]
  decide +kernel
def t31414 : CertTree := (.advance 9 11 t59315)
theorem t31414_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,0,5,0,7,2] [] [] t31414 = true := by
  dsimp only [t31414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59315_ok]
  decide +kernel
def t31413 : CertTree := (.advance 9 11 t59314)
theorem t31413_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,0,5,0,7,2] [] [] t31413 = true := by
  dsimp only [t31413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59314_ok]
  decide +kernel
def t31412 : CertTree := (.advance 9 11 t59313)
theorem t31412_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,0,5,0,7,2] [] [] t31412 = true := by
  dsimp only [t31412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59313_ok]
  decide +kernel
def t31411 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t31411_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,5,0,7,2] [8] [] t31411 = true := by
  decide +kernel
def t15648 : CertTree := (.branch false t31429 [(2,t31430),(3,t31431),(6,t31432),(8,t31433),(9,t31434)])
theorem t15648_ok : checkTreeNode 12 85 8 [1,3,0,0,7,6,0,5,0,0,2] [] [] t15648 = true := by
  dsimp only [t15648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31429_ok,t31430_ok,t31431_ok,t31432_ok,t31433_ok,t31434_ok]
  decide +kernel
def t15647 : CertTree := (.branch false t31423 [(2,t31424),(4,t31425),(6,t31426),(8,t31427),(9,t31428)])
theorem t15647_ok : checkTreeNode 12 85 8 [1,3,0,7,0,6,0,5,0,0,2] [] [] t15647 = true := by
  dsimp only [t15647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31423_ok,t31424_ok,t31425_ok,t31426_ok,t31427_ok,t31428_ok]
  decide +kernel
def t15646 : CertTree := (.branch false t31417 [(3,t31418),(4,t31419),(6,t31420),(8,t31421),(9,t31422)])
theorem t15646_ok : checkTreeNode 12 85 8 [1,3,7,0,0,6,0,5,0,0,2] [] [] t15646 = true := by
  dsimp only [t15646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31417_ok,t31418_ok,t31419_ok,t31420_ok,t31421_ok,t31422_ok]
  decide +kernel
def t15645 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t15645_ok : checkTreeNode 12 85 8 [1,3,0,0,0,6,0,5,0,0,2] [7] [] t15645 = true := by
  decide +kernel
def t15644 : CertTree := (.branch false t31411 [(2,t31412),(3,t31413),(5,t31414),(6,t31415),(8,t31416)])
theorem t15644_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,0,5,0,7,2] [] [] t15644 = true := by
  dsimp only [t15644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31411_ok,t31412_ok,t31413_ok,t31414_ok,t31415_ok,t31416_ok]
  decide +kernel
end Pure12L85
