import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208038 : CertTree := (.conflictDup 0 3 8 10)
theorem t208038_ok : checkTreeNode 12 85 15 [4,6,7,0,1,8,12,11,14,3,2] [] [] t208038 = true := by
  decide +kernel
def t208037 : CertTree := (.conflictDup 3 6 6 8)
theorem t208037_ok : checkTreeNode 12 85 15 [4,6,7,14,1,8,12,11,0,3,2] [] [] t208037 = true := by
  decide +kernel
def t208036 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208036_ok : checkTreeNode 12 85 15 [4,6,7,0,1,8,12,11,0,3,2] [14] [] t208036 = true := by
  decide +kernel
def t201411 : CertTree := (.conflictDup 3 6 7 9)
theorem t201411_ok : checkTreeNode 12 85 14 [4,6,0,11,1,8,0,7,13,3,2] [] [] t201411 = true := by
  decide +kernel
def t201410 : CertTree := (.conflictDup 3 6 6 8)
theorem t201410_ok : checkTreeNode 12 85 14 [4,6,0,11,1,8,13,7,0,3,2] [] [] t201410 = true := by
  decide +kernel
def t201409 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t201409_ok : checkTreeNode 12 85 14 [4,6,13,11,1,8,0,7,0,3,2] [] [] t201409 = true := by
  decide +kernel
def t201408 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201408_ok : checkTreeNode 12 85 14 [4,6,0,11,1,8,0,7,0,3,2] [13] [] t201408 = true := by
  decide +kernel
def t201407 : CertTree := (.conflictDup 0 3 8 11)
theorem t201407_ok : checkTreeNode 12 85 14 [4,6,8,0,1,11,9,7,13,3,2] [] [] t201407 = true := by
  decide +kernel
def t201406 : CertTree := (.conflictDup 1 4 5 8)
theorem t201406_ok : checkTreeNode 12 85 14 [4,6,8,13,1,11,9,7,0,3,2] [] [] t201406 = true := by
  decide +kernel
def t201405 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201405_ok : checkTreeNode 12 85 14 [4,6,8,0,1,11,9,7,0,3,2] [13] [] t201405 = true := by
  decide +kernel
def t201404 : CertTree := (.branch false t208036 [(3,t208037),(8,t208038)])
theorem t201404_ok : checkTreeNode 12 85 14 [4,6,7,0,1,8,12,11,0,3,2] [] [] t201404 = true := by
  dsimp only [t201404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208036_ok,t208037_ok,t208038_ok]
  decide +kernel
def t186104 : CertTree := (.conflictDup 5 7 7 9)
theorem t186104_ok : checkTreeNode 12 85 13 [4,6,0,0,1,8,11,7,12,3,2] [] [] t186104 = true := by
  decide +kernel
def t186103 : CertTree := (.dual 10005 [(667,p 0x172d2816938b4985a4a3c618830c2),(1333,p 0x18c6)] [])
theorem t186103_ok : checkTreeNode 12 85 13 [4,6,0,12,1,8,11,7,0,3,2] [] [] t186103 = true := by
  decide +kernel
def t186102 : CertTree := (.conflictDup 1 3 6 8)
theorem t186102_ok : checkTreeNode 12 85 13 [4,6,12,0,1,8,11,7,0,3,2] [] [] t186102 = true := by
  decide +kernel
def t186101 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t186101_ok : checkTreeNode 12 85 13 [4,6,0,0,1,8,11,7,0,3,2] [12] [] t186101 = true := by
  decide +kernel
def t186100 : CertTree := (.branch false t201408 [(2,t201409),(6,t201410),(8,t201411)])
theorem t186100_ok : checkTreeNode 12 85 13 [4,6,0,11,1,8,0,7,0,3,2] [] [] t186100 = true := by
  dsimp only [t186100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201408_ok,t201409_ok,t201410_ok,t201411_ok]
  decide +kernel
def t186099 : CertTree := (.conflictDup 1 3 8 11)
theorem t186099_ok : checkTreeNode 12 85 13 [4,6,11,0,1,8,0,7,12,3,2] [] [] t186099 = true := by
  decide +kernel
def t186098 : CertTree := (.conflictDup 0 3 4 7)
theorem t186098_ok : checkTreeNode 12 85 13 [4,6,11,0,1,8,12,7,0,3,2] [] [] t186098 = true := by
  decide +kernel
def t186097 : CertTree := (.conflictDup 0 3 3 6)
theorem t186097_ok : checkTreeNode 12 85 13 [4,6,11,12,1,8,0,7,0,3,2] [] [] t186097 = true := by
  decide +kernel
def t186096 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186096_ok : checkTreeNode 12 85 13 [4,6,11,0,1,8,0,7,0,3,2] [12] [] t186096 = true := by
  decide +kernel
def t186095 : CertTree := (.branch false t201405 [(3,t201406),(8,t201407)])
theorem t186095_ok : checkTreeNode 12 85 13 [4,6,8,0,1,11,9,7,0,3,2] [] [] t186095 = true := by
  dsimp only [t186095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201405_ok,t201406_ok,t201407_ok]
  decide +kernel
def t186094 : CertTree := (.dual 5 [(1,p 0xd2c318818c2)] [])
theorem t186094_ok : checkTreeNode 12 85 13 [4,6,0,0,1,7,11,9,12,3,2] [] [] t186094 = true := by
  decide +kernel
def t186093 : CertTree := (.conflictDup 3 6 6 8)
theorem t186093_ok : checkTreeNode 12 85 13 [4,6,0,12,1,7,11,9,0,3,2] [] [] t186093 = true := by
  decide +kernel
def t186092 : CertTree := (.conflictDup 1 3 5 7)
theorem t186092_ok : checkTreeNode 12 85 13 [4,6,12,0,1,7,11,9,0,3,2] [] [] t186092 = true := by
  decide +kernel
def t186091 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t186091_ok : checkTreeNode 12 85 13 [4,6,0,0,1,7,11,9,0,3,2] [12] [] t186091 = true := by
  decide +kernel
def t186090 : CertTree := (.conflictDup 1 3 8 11)
theorem t186090_ok : checkTreeNode 12 85 13 [4,6,11,0,1,7,0,9,12,3,2] [] [] t186090 = true := by
  decide +kernel
def t186089 : CertTree := (.conflictDup 0 3 6 8)
theorem t186089_ok : checkTreeNode 12 85 13 [4,6,11,0,1,7,12,9,0,3,2] [] [] t186089 = true := by
  decide +kernel
def t186088 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186088_ok : checkTreeNode 12 85 13 [4,6,11,12,1,7,0,9,0,3,2] [] [] t186088 = true := by
  decide +kernel
def t186087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186087_ok : checkTreeNode 12 85 13 [4,6,11,0,1,7,0,9,0,3,2] [12] [] t186087 = true := by
  decide +kernel
def t186086 : CertTree := (.conflictDup 1 3 8 10)
theorem t186086_ok : checkTreeNode 12 85 13 [4,6,9,0,1,7,0,11,12,3,2] [] [] t186086 = true := by
  decide +kernel
def t186085 : CertTree := (.conflictDup 0 3 5 7)
theorem t186085_ok : checkTreeNode 12 85 13 [4,6,9,0,1,7,12,11,0,3,2] [] [] t186085 = true := by
  decide +kernel
def t186084 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t186084_ok : checkTreeNode 12 85 13 [4,6,9,12,1,7,0,11,0,3,2] [] [] t186084 = true := by
  decide +kernel
def t186083 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186083_ok : checkTreeNode 12 85 13 [4,6,9,0,1,7,0,11,0,3,2] [12] [] t186083 = true := by
  decide +kernel
def t186082 : CertTree := (.conflictDup 0 3 8 11)
theorem t186082_ok : checkTreeNode 12 85 13 [4,6,7,0,1,8,0,11,12,3,2] [] [] t186082 = true := by
  decide +kernel
def t186081 : CertTree := (.advance 1 3 t201404)
theorem t186081_ok : checkTreeNode 12 85 13 [4,6,7,0,1,8,12,11,0,3,2] [] [] t186081 = true := by
  dsimp only [t186081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201404_ok]
  decide +kernel
def t186080 : CertTree := (.conflictDup 1 3 3 5)
theorem t186080_ok : checkTreeNode 12 85 13 [4,6,7,12,1,8,0,11,0,3,2] [] [] t186080 = true := by
  decide +kernel
def t186079 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186079_ok : checkTreeNode 12 85 13 [4,6,7,0,1,8,0,11,0,3,2] [12] [] t186079 = true := by
  decide +kernel
def t157260 : CertTree := (.dual 8 [(1,p 0x111ce60e728d2c318818c2),(1,p 0x111ce60e728d1c318818c2)] [])
theorem t157260_ok : checkTreeNode 12 85 12 [4,6,0,0,1,8,0,7,11,3,2] [] [] t157260 = true := by
  decide +kernel
def t157259 : CertTree := (.branch false t186101 [(2,t186102),(3,t186103),(8,t186104)])
theorem t157259_ok : checkTreeNode 12 85 12 [4,6,0,0,1,8,11,7,0,3,2] [] [] t157259 = true := by
  dsimp only [t157259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186101_ok,t186102_ok,t186103_ok,t186104_ok]
  decide +kernel
def t157258 : CertTree := (.advance 3 5 t186100)
theorem t157258_ok : checkTreeNode 12 85 12 [4,6,0,11,1,8,0,7,0,3,2] [] [] t157258 = true := by
  dsimp only [t157258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186100_ok]
  decide +kernel
def t157257 : CertTree := (.branch false t186096 [(3,t186097),(6,t186098),(8,t186099)])
theorem t157257_ok : checkTreeNode 12 85 12 [4,6,11,0,1,8,0,7,0,3,2] [] [] t157257 = true := by
  dsimp only [t157257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186096_ok,t186097_ok,t186098_ok,t186099_ok]
  decide +kernel
def t157256 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157256_ok : checkTreeNode 12 85 12 [4,6,0,0,1,8,0,7,0,3,2] [11] [] t157256 = true := by
  decide +kernel
def t157255 : CertTree := (.conflictDup 6 8 8 11)
theorem t157255_ok : checkTreeNode 12 85 12 [4,6,8,0,1,0,9,7,11,3,2] [] [] t157255 = true := by
  decide +kernel
def t157254 : CertTree := (.advance 4 6 t186095)
theorem t157254_ok : checkTreeNode 12 85 12 [4,6,8,0,1,11,9,7,0,3,2] [] [] t157254 = true := by
  dsimp only [t157254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186095_ok]
  decide +kernel
def t157253 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t157253_ok : checkTreeNode 12 85 12 [4,6,8,11,1,0,9,7,0,3,2] [] [] t157253 = true := by
  decide +kernel
def t157252 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157252_ok : checkTreeNode 12 85 12 [4,6,8,0,1,0,9,7,0,3,2] [11] [] t157252 = true := by
  decide +kernel
def t157251 : CertTree := (.conflictDup 6 8 8 11)
theorem t157251_ok : checkTreeNode 12 85 12 [4,6,8,0,1,0,7,9,11,3,2] [] [] t157251 = true := by
  decide +kernel
def t157250 : CertTree := (.conflictDup 0 3 5 7)
theorem t157250_ok : checkTreeNode 12 85 12 [4,6,8,0,1,11,7,9,0,3,2] [] [] t157250 = true := by
  decide +kernel
def t157249 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t157249_ok : checkTreeNode 12 85 12 [4,6,8,11,1,0,7,9,0,3,2] [] [] t157249 = true := by
  decide +kernel
def t157248 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157248_ok : checkTreeNode 12 85 12 [4,6,8,0,1,0,7,9,0,3,2] [11] [] t157248 = true := by
  decide +kernel
def t157247 : CertTree := (.dual 8 [(1,p 0x111ce60e728d2c318818c2),(1,p 0x111ce60e728d1c318818c2)] [])
theorem t157247_ok : checkTreeNode 12 85 12 [4,6,0,0,1,7,0,9,11,3,2] [] [] t157247 = true := by
  decide +kernel
def t157246 : CertTree := (.branch false t186091 [(2,t186092),(3,t186093),(8,t186094)])
theorem t157246_ok : checkTreeNode 12 85 12 [4,6,0,0,1,7,11,9,0,3,2] [] [] t157246 = true := by
  dsimp only [t157246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186091_ok,t186092_ok,t186093_ok,t186094_ok]
  decide +kernel
def t157245 : CertTree := (.dual 1 [(1,p 0x12948739c18c6)] [])
theorem t157245_ok : checkTreeNode 12 85 12 [4,6,0,11,1,7,0,9,0,3,2] [] [] t157245 = true := by
  decide +kernel
def t157244 : CertTree := (.branch false t186087 [(3,t186088),(6,t186089),(8,t186090)])
theorem t157244_ok : checkTreeNode 12 85 12 [4,6,11,0,1,7,0,9,0,3,2] [] [] t157244 = true := by
  dsimp only [t157244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186087_ok,t186088_ok,t186089_ok,t186090_ok]
  decide +kernel
def t157243 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157243_ok : checkTreeNode 12 85 12 [4,6,0,0,1,7,0,9,0,3,2] [11] [] t157243 = true := by
  decide +kernel
def t157242 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t157242_ok : checkTreeNode 12 85 12 [4,6,9,0,1,7,0,0,11,3,2] [] [] t157242 = true := by
  decide +kernel
def t157241 : CertTree := (.branch false t186083 [(3,t186084),(6,t186085),(8,t186086)])
theorem t157241_ok : checkTreeNode 12 85 12 [4,6,9,0,1,7,0,11,0,3,2] [] [] t157241 = true := by
  dsimp only [t157241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186083_ok,t186084_ok,t186085_ok,t186086_ok]
  decide +kernel
def t157240 : CertTree := (.conflictDup 0 3 4 7)
theorem t157240_ok : checkTreeNode 12 85 12 [4,6,9,0,1,7,11,0,0,3,2] [] [] t157240 = true := by
  decide +kernel
def t157239 : CertTree := (.conflictDup 0 3 3 6)
theorem t157239_ok : checkTreeNode 12 85 12 [4,6,9,11,1,7,0,0,0,3,2] [] [] t157239 = true := by
  decide +kernel
def t157238 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t157238_ok : checkTreeNode 12 85 12 [4,6,9,0,1,7,0,0,0,3,2] [11] [] t157238 = true := by
  decide +kernel
def t157237 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t157237_ok : checkTreeNode 12 85 12 [4,6,7,0,1,8,0,0,11,3,2] [] [] t157237 = true := by
  decide +kernel
def t157236 : CertTree := (.branch false t186079 [(3,t186080),(6,t186081),(8,t186082)])
theorem t157236_ok : checkTreeNode 12 85 12 [4,6,7,0,1,8,0,11,0,3,2] [] [] t157236 = true := by
  dsimp only [t157236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186079_ok,t186080_ok,t186081_ok,t186082_ok]
  decide +kernel
def t157235 : CertTree := (.dual 9 [(1,p 0x5d121071a2906),(2,p 0x5c84202908)] [])
theorem t157235_ok : checkTreeNode 12 85 12 [4,6,7,0,1,8,11,0,0,3,2] [] [] t157235 = true := by
  decide +kernel
def t157234 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t157234_ok : checkTreeNode 12 85 12 [4,6,7,11,1,8,0,0,0,3,2] [] [] t157234 = true := by
  decide +kernel
def t157233 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t157233_ok : checkTreeNode 12 85 12 [4,6,7,0,1,8,0,0,0,3,2] [11] [] t157233 = true := by
  decide +kernel
def t117307 : CertTree := (.branch false t157256 [(2,t157257),(3,t157258),(6,t157259),(8,t157260)])
theorem t117307_ok : checkTreeNode 12 85 11 [4,6,0,0,1,8,0,7,0,3,2] [] [] t117307 = true := by
  dsimp only [t117307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157256_ok,t157257_ok,t157258_ok,t157259_ok,t157260_ok]
  decide +kernel
def t117306 : CertTree := (.branch false t157252 [(3,t157253),(5,t157254),(8,t157255)])
theorem t117306_ok : checkTreeNode 12 85 11 [4,6,8,0,1,0,9,7,0,3,2] [] [] t117306 = true := by
  dsimp only [t117306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157252_ok,t157253_ok,t157254_ok,t157255_ok]
  decide +kernel
def t117305 : CertTree := (.branch false t157248 [(3,t157249),(5,t157250),(8,t157251)])
theorem t117305_ok : checkTreeNode 12 85 11 [4,6,8,0,1,0,7,9,0,3,2] [] [] t117305 = true := by
  dsimp only [t117305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157248_ok,t157249_ok,t157250_ok,t157251_ok]
  decide +kernel
def t117304 : CertTree := (.branch false t157243 [(2,t157244),(3,t157245),(6,t157246),(8,t157247)])
theorem t117304_ok : checkTreeNode 12 85 11 [4,6,0,0,1,7,0,9,0,3,2] [] [] t117304 = true := by
  dsimp only [t117304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157243_ok,t157244_ok,t157245_ok,t157246_ok,t157247_ok]
  decide +kernel
def t117303 : CertTree := (.branch false t157238 [(3,t157239),(6,t157240),(7,t157241),(8,t157242)])
theorem t117303_ok : checkTreeNode 12 85 11 [4,6,9,0,1,7,0,0,0,3,2] [] [] t117303 = true := by
  dsimp only [t117303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157238_ok,t157239_ok,t157240_ok,t157241_ok,t157242_ok]
  decide +kernel
def t117302 : CertTree := (.branch false t157233 [(3,t157234),(6,t157235),(7,t157236),(8,t157237)])
theorem t117302_ok : checkTreeNode 12 85 11 [4,6,7,0,1,8,0,0,0,3,2] [] [] t117302 = true := by
  dsimp only [t117302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157233_ok,t157234_ok,t157235_ok,t157236_ok,t157237_ok]
  decide +kernel
def t78391 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78391_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,8,7,9,3,2] [] [] t78391 = true := by
  decide +kernel
def t78390 : CertTree := (.conflictDup 0 2 4 6)
theorem t78390_ok : checkTreeNode 12 85 10 [4,6,0,0,1,9,8,7,0,3,2] [] [] t78390 = true := by
  decide +kernel
def t78389 : CertTree := (.conflictDup 0 2 3 5)
theorem t78389_ok : checkTreeNode 12 85 10 [4,6,0,9,1,0,8,7,0,3,2] [] [] t78389 = true := by
  decide +kernel
def t78388 : CertTree := (.conflictDup 1 3 6 8)
theorem t78388_ok : checkTreeNode 12 85 10 [4,6,9,0,1,0,8,7,0,3,2] [] [] t78388 = true := by
  decide +kernel
def t78387 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78387_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,8,7,0,3,2] [9] [] t78387 = true := by
  decide +kernel
def t78386 : CertTree := (.advance 0 2 t117307)
theorem t78386_ok : checkTreeNode 12 85 10 [4,6,0,0,1,8,0,7,0,3,2] [] [] t78386 = true := by
  dsimp only [t78386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117307_ok]
  decide +kernel
def t78385 : CertTree := (.conflictDup 1 3 8 11)
theorem t78385_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,0,7,9,3,2] [] [] t78385 = true := by
  decide +kernel
def t78384 : CertTree := (.advance 0 2 t117306)
theorem t78384_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,9,7,0,3,2] [] [] t78384 = true := by
  dsimp only [t78384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117306_ok]
  decide +kernel
def t78383 : CertTree := (.conflictDup 0 2 4 6)
theorem t78383_ok : checkTreeNode 12 85 10 [4,6,8,0,1,9,0,7,0,3,2] [] [] t78383 = true := by
  decide +kernel
def t78382 : CertTree := (.conflictDup 0 2 3 5)
theorem t78382_ok : checkTreeNode 12 85 10 [4,6,8,9,1,0,0,7,0,3,2] [] [] t78382 = true := by
  decide +kernel
def t78381 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78381_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,0,7,0,3,2] [9] [] t78381 = true := by
  decide +kernel
def t78380 : CertTree := (.dual 10000 [(625,p 0x890628f2c518828c2),(1250,p 0x78c628b1c318818c2),(208,p 0x68c628b1c318818c2),(417,p 0x3463142908)] [])
theorem t78380_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,7,9,8,3,2] [] [] t78380 = true := by
  decide +kernel
def t78379 : CertTree := (.conflictDup 0 2 4 6)
theorem t78379_ok : checkTreeNode 12 85 10 [4,6,0,0,1,9,7,0,8,3,2] [] [] t78379 = true := by
  decide +kernel
def t78378 : CertTree := (.conflictDup 0 2 3 5)
theorem t78378_ok : checkTreeNode 12 85 10 [4,6,0,9,1,0,7,0,8,3,2] [] [] t78378 = true := by
  decide +kernel
def t78377 : CertTree := (.dual 10001 [(1667,p 0xb90838f1cc5162906),(1666,p 0x42103463142908)] [])
theorem t78377_ok : checkTreeNode 12 85 10 [4,6,9,0,1,0,7,0,8,3,2] [] [] t78377 = true := by
  decide +kernel
def t78376 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78376_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,7,0,8,3,2] [9] [] t78376 = true := by
  decide +kernel
def t78375 : CertTree := (.dual 10000 [(625,p 0x890628f2c518828c2),(1250,p 0x78c628b1c318818c2),(208,p 0x68c628b1c318818c2),(417,p 0x3463142908)] [])
theorem t78375_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,7,8,9,3,2] [] [] t78375 = true := by
  decide +kernel
def t78374 : CertTree := (.conflictDup 0 2 4 6)
theorem t78374_ok : checkTreeNode 12 85 10 [4,6,0,0,1,9,7,8,0,3,2] [] [] t78374 = true := by
  decide +kernel
def t78373 : CertTree := (.conflictDup 0 2 3 5)
theorem t78373_ok : checkTreeNode 12 85 10 [4,6,0,9,1,0,7,8,0,3,2] [] [] t78373 = true := by
  decide +kernel
def t78372 : CertTree := (.conflictDup 1 3 6 8)
theorem t78372_ok : checkTreeNode 12 85 10 [4,6,9,0,1,0,7,8,0,3,2] [] [] t78372 = true := by
  decide +kernel
def t78371 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78371_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,7,8,0,3,2] [9] [] t78371 = true := by
  decide +kernel
def t78370 : CertTree := (.conflictDup 1 3 8 11)
theorem t78370_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,7,0,9,3,2] [] [] t78370 = true := by
  decide +kernel
def t78369 : CertTree := (.advance 0 2 t117305)
theorem t78369_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,7,9,0,3,2] [] [] t78369 = true := by
  dsimp only [t78369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117305_ok]
  decide +kernel
def t78368 : CertTree := (.conflictDup 0 2 4 6)
theorem t78368_ok : checkTreeNode 12 85 10 [4,6,8,0,1,9,7,0,0,3,2] [] [] t78368 = true := by
  decide +kernel
def t78367 : CertTree := (.conflictDup 0 2 3 5)
theorem t78367_ok : checkTreeNode 12 85 10 [4,6,8,9,1,0,7,0,0,3,2] [] [] t78367 = true := by
  decide +kernel
def t78366 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78366_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,7,0,0,3,2] [9] [] t78366 = true := by
  decide +kernel
def t78365 : CertTree := (.dual 5 [(1,p 0x4d11ce60e728d1c318818c2),(1,p 0x44739c58e18c4)] [])
theorem t78365_ok : checkTreeNode 12 85 10 [4,6,0,0,1,7,0,0,9,3,2] [] [] t78365 = true := by
  decide +kernel
def t78364 : CertTree := (.advance 0 2 t117304)
theorem t78364_ok : checkTreeNode 12 85 10 [4,6,0,0,1,7,0,9,0,3,2] [] [] t78364 = true := by
  dsimp only [t78364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117304_ok]
  decide +kernel
def t78363 : CertTree := (.dual 9997 [(370,p 0xbae5a0e2d061682913c618830c2),(1482,p 0x2e890838d1c318818c2),(741,p 0x842018c6)] [])
theorem t78363_ok : checkTreeNode 12 85 10 [4,6,0,0,1,7,9,0,0,3,2] [] [] t78363 = true := by
  decide +kernel
def t78362 : CertTree := (.conflictDup 0 2 3 5)
theorem t78362_ok : checkTreeNode 12 85 10 [4,6,0,9,1,7,0,0,0,3,2] [] [] t78362 = true := by
  decide +kernel
def t78361 : CertTree := (.advance 0 2 t117303)
theorem t78361_ok : checkTreeNode 12 85 10 [4,6,9,0,1,7,0,0,0,3,2] [] [] t78361 = true := by
  dsimp only [t78361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117303_ok]
  decide +kernel
def t78360 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t78360_ok : checkTreeNode 12 85 10 [4,6,0,0,1,7,0,0,0,3,2] [9] [] t78360 = true := by
  decide +kernel
def t78359 : CertTree := (.conflictDup 0 3 7 9)
theorem t78359_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,0,8,9,3,2] [] [] t78359 = true := by
  decide +kernel
def t78358 : CertTree := (.conflictDup 0 3 6 8)
theorem t78358_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,9,8,0,3,2] [] [] t78358 = true := by
  decide +kernel
def t78357 : CertTree := (.conflictDup 0 2 4 6)
theorem t78357_ok : checkTreeNode 12 85 10 [4,6,7,0,1,9,0,8,0,3,2] [] [] t78357 = true := by
  decide +kernel
def t78356 : CertTree := (.conflictDup 0 2 3 5)
theorem t78356_ok : checkTreeNode 12 85 10 [4,6,7,9,1,0,0,8,0,3,2] [] [] t78356 = true := by
  decide +kernel
def t78355 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78355_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,0,8,0,3,2] [9] [] t78355 = true := by
  decide +kernel
def t78354 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t78354_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,8,0,9,3,2] [] [] t78354 = true := by
  decide +kernel
def t78353 : CertTree := (.conflictDup 0 3 6 8)
theorem t78353_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,8,9,0,3,2] [] [] t78353 = true := by
  decide +kernel
def t78352 : CertTree := (.conflictDup 0 3 5 7)
theorem t78352_ok : checkTreeNode 12 85 10 [4,6,7,0,1,9,8,0,0,3,2] [] [] t78352 = true := by
  decide +kernel
def t78351 : CertTree := (.conflictDup 0 2 3 5)
theorem t78351_ok : checkTreeNode 12 85 10 [4,6,7,9,1,0,8,0,0,3,2] [] [] t78351 = true := by
  decide +kernel
def t78350 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78350_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,8,0,0,3,2] [9] [] t78350 = true := by
  decide +kernel
def t78349 : CertTree := (.advance 0 2 t117302)
theorem t78349_ok : checkTreeNode 12 85 10 [4,6,7,0,1,8,0,0,0,3,2] [] [] t78349 = true := by
  dsimp only [t78349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117302_ok]
  decide +kernel
def t42584 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42584_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,0,7,8,3,2] [] [] t42584 = true := by
  decide +kernel
def t42583 : CertTree := (.branch false t78387 [(2,t78388),(3,t78389),(5,t78390),(8,t78391)])
theorem t42583_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,8,7,0,3,2] [] [] t42583 = true := by
  dsimp only [t42583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78387_ok,t78388_ok,t78389_ok,t78390_ok,t78391_ok]
  decide +kernel
def t42582 : CertTree := (.advance 4 6 t78386)
theorem t42582_ok : checkTreeNode 12 85 9 [4,6,0,0,1,8,0,7,0,3,2] [] [] t42582 = true := by
  dsimp only [t42582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78386_ok]
  decide +kernel
def t42581 : CertTree := (.dual 9998 [(980,p 0xb969417448314398834518828c2),(196,p 0xb92940f34631418c6),(393,p 0x25291a318a)] [])
theorem t42581_ok : checkTreeNode 12 85 9 [4,6,0,8,1,0,0,7,0,3,2] [] [] t42581 = true := by
  decide +kernel
def t42580 : CertTree := (.branch false t78381 [(3,t78382),(5,t78383),(6,t78384),(8,t78385)])
theorem t42580_ok : checkTreeNode 12 85 9 [4,6,8,0,1,0,0,7,0,3,2] [] [] t42580 = true := by
  dsimp only [t42580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78381_ok,t78382_ok,t78383_ok,t78384_ok,t78385_ok]
  decide +kernel
def t42579 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42579_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,0,7,0,3,2] [8] [] t42579 = true := by
  decide +kernel
def t42578 : CertTree := (.branch false t78376 [(2,t78377),(3,t78378),(5,t78379),(7,t78380)])
theorem t42578_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,7,0,8,3,2] [] [] t42578 = true := by
  dsimp only [t42578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78376_ok,t78377_ok,t78378_ok,t78379_ok,t78380_ok]
  decide +kernel
def t42577 : CertTree := (.branch false t78371 [(2,t78372),(3,t78373),(5,t78374),(8,t78375)])
theorem t42577_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,7,8,0,3,2] [] [] t42577 = true := by
  dsimp only [t42577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78371_ok,t78372_ok,t78373_ok,t78374_ok,t78375_ok]
  decide +kernel
def t42576 : CertTree := (.dual 9999 [(476,p 0xbae5a0e2d061682913c718838c2),(953,p 0x2e890838b1c318818c2)] [])
theorem t42576_ok : checkTreeNode 12 85 9 [4,6,0,0,1,8,7,0,0,3,2] [] [] t42576 = true := by
  decide +kernel
def t42575 : CertTree := (.dual 10004 [(938,p 0xbae5a0e448314398834518828c2),(78,p 0xba2420e3c731431882c318818c2),(234,p 0x1744841c78e628631018c6),(625,p 0x4a52)] [])
theorem t42575_ok : checkTreeNode 12 85 9 [4,6,0,8,1,0,7,0,0,3,2] [] [] t42575 = true := by
  decide +kernel
def t42574 : CertTree := (.branch false t78366 [(3,t78367),(5,t78368),(7,t78369),(8,t78370)])
theorem t42574_ok : checkTreeNode 12 85 9 [4,6,8,0,1,0,7,0,0,3,2] [] [] t42574 = true := by
  dsimp only [t42574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78366_ok,t78367_ok,t78368_ok,t78369_ok,t78370_ok]
  decide +kernel
def t42573 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42573_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,7,0,0,3,2] [8] [] t42573 = true := by
  decide +kernel
def t42572 : CertTree := (.branch false t78360 [(2,t78361),(3,t78362),(6,t78363),(7,t78364),(8,t78365)])
theorem t42572_ok : checkTreeNode 12 85 9 [4,6,0,0,1,7,0,0,0,3,2] [] [] t42572 = true := by
  dsimp only [t42572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78360_ok,t78361_ok,t78362_ok,t78363_ok,t78364_ok,t78365_ok]
  decide +kernel
def t42571 : CertTree := (.conflictDup 1 3 8 11)
theorem t42571_ok : checkTreeNode 12 85 9 [4,6,7,0,1,0,0,0,8,3,2] [] [] t42571 = true := by
  decide +kernel
def t42570 : CertTree := (.branch false t78355 [(3,t78356),(5,t78357),(6,t78358),(8,t78359)])
theorem t42570_ok : checkTreeNode 12 85 9 [4,6,7,0,1,0,0,8,0,3,2] [] [] t42570 = true := by
  dsimp only [t42570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78355_ok,t78356_ok,t78357_ok,t78358_ok,t78359_ok]
  decide +kernel
def t42569 : CertTree := (.branch false t78350 [(3,t78351),(5,t78352),(7,t78353),(8,t78354)])
theorem t42569_ok : checkTreeNode 12 85 9 [4,6,7,0,1,0,8,0,0,3,2] [] [] t42569 = true := by
  dsimp only [t42569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78350_ok,t78351_ok,t78352_ok,t78353_ok,t78354_ok]
  decide +kernel
def t42568 : CertTree := (.advance 4 6 t78349)
theorem t42568_ok : checkTreeNode 12 85 9 [4,6,7,0,1,8,0,0,0,3,2] [] [] t42568 = true := by
  dsimp only [t42568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78349_ok]
  decide +kernel
def t42567 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t42567_ok : checkTreeNode 12 85 9 [4,6,7,8,1,0,0,0,0,3,2] [] [] t42567 = true := by
  decide +kernel
def t42566 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t42566_ok : checkTreeNode 12 85 9 [4,6,7,0,1,0,0,0,0,3,2] [8] [] t42566 = true := by
  decide +kernel
def t21345 : CertTree := (.conflictDup 0 2 8 10)
theorem t21345_ok : checkTreeNode 12 85 8 [4,6,0,0,1,0,0,0,7,3,2] [] [] t21345 = true := by
  decide +kernel
def t21344 : CertTree := (.branch false t42579 [(2,t42580),(3,t42581),(5,t42582),(6,t42583),(8,t42584)])
theorem t21344_ok : checkTreeNode 12 85 8 [4,6,0,0,1,0,0,7,0,3,2] [] [] t21344 = true := by
  dsimp only [t21344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42579_ok,t42580_ok,t42581_ok,t42582_ok,t42583_ok,t42584_ok]
  decide +kernel
def t21343 : CertTree := (.branch false t42573 [(2,t42574),(3,t42575),(5,t42576),(7,t42577),(8,t42578)])
theorem t21343_ok : checkTreeNode 12 85 8 [4,6,0,0,1,0,7,0,0,3,2] [] [] t21343 = true := by
  dsimp only [t21343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42573_ok,t42574_ok,t42575_ok,t42576_ok,t42577_ok,t42578_ok]
  decide +kernel
def t21342 : CertTree := (.advance 4 6 t42572)
theorem t21342_ok : checkTreeNode 12 85 8 [4,6,0,0,1,7,0,0,0,3,2] [] [] t21342 = true := by
  dsimp only [t21342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42572_ok]
  decide +kernel
def t21341 : CertTree := (.dual 20 [(2,p 0x175d5448314398834518828c2),(1,p 0xaa279a318a),(1,p 0x9a239ce)] [])
theorem t21341_ok : checkTreeNode 12 85 8 [4,6,0,7,1,0,0,0,0,3,2] [] [] t21341 = true := by
  decide +kernel
def t21340 : CertTree := (.branch false t42566 [(3,t42567),(5,t42568),(6,t42569),(7,t42570),(8,t42571)])
theorem t21340_ok : checkTreeNode 12 85 8 [4,6,7,0,1,0,0,0,0,3,2] [] [] t21340 = true := by
  dsimp only [t21340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42566_ok,t42567_ok,t42568_ok,t42569_ok,t42570_ok,t42571_ok]
  decide +kernel
def t21339 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21339_ok : checkTreeNode 12 85 8 [4,6,0,0,1,0,0,0,0,3,2] [7] [] t21339 = true := by
  decide +kernel
def t10222 : CertTree := (.branch false t21339 [(2,t21340),(3,t21341),(5,t21342),(6,t21343),(7,t21344),(8,t21345)])
theorem t10222_ok : checkTreeNode 12 85 7 [4,6,0,0,1,0,0,0,0,3,2] [] [] t10222 = true := by
  dsimp only [t10222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21339_ok,t21340_ok,t21341_ok,t21342_ok,t21343_ok,t21344_ok,t21345_ok]
  decide +kernel
end Pure12L85
