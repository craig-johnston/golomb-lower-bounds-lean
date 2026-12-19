import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t147199 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t147199_ok : checkTreeNode 12 85 12 [2,1,9,0,4,0,6,11,7,8,5] [] [] t147199 = true := by
  decide +kernel
def t147198 : CertTree := (.conflictDup 4 6 8 10)
theorem t147198_ok : checkTreeNode 12 85 12 [2,1,9,0,4,11,6,0,7,8,5] [] [] t147198 = true := by
  decide +kernel
def t147197 : CertTree := (.conflictDup 2 4 8 11)
theorem t147197_ok : checkTreeNode 12 85 12 [2,1,9,11,4,0,6,0,7,8,5] [] [] t147197 = true := by
  decide +kernel
def t147196 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t147196_ok : checkTreeNode 12 85 12 [2,1,9,0,4,0,6,0,7,8,5] [11] [] t147196 = true := by
  decide +kernel
def t147195 : CertTree := (.conflictDup 6 8 8 11)
theorem t147195_ok : checkTreeNode 12 85 12 [2,1,0,0,4,6,11,9,8,7,5] [] [] t147195 = true := by
  decide +kernel
def t147194 : CertTree := (.conflictDup 3 5 8 10)
theorem t147194_ok : checkTreeNode 12 85 12 [2,1,0,11,4,6,0,9,8,7,5] [] [] t147194 = true := by
  decide +kernel
def t147193 : CertTree := (.conflictDup 1 3 9 11)
theorem t147193_ok : checkTreeNode 12 85 12 [2,1,11,0,4,6,0,9,8,7,5] [] [] t147193 = true := by
  decide +kernel
def t147192 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147192_ok : checkTreeNode 12 85 12 [2,1,0,0,4,6,0,9,8,7,5] [11] [] t147192 = true := by
  decide +kernel
def t147191 : CertTree := (.conflictDup 4 7 8 11)
theorem t147191_ok : checkTreeNode 12 85 12 [2,1,0,0,4,6,11,8,9,7,5] [] [] t147191 = true := by
  decide +kernel
def t147190 : CertTree := (.conflictDup 3 6 8 11)
theorem t147190_ok : checkTreeNode 12 85 12 [2,1,0,11,4,6,0,8,9,7,5] [] [] t147190 = true := by
  decide +kernel
def t147189 : CertTree := (.conflictDup 1 3 9 11)
theorem t147189_ok : checkTreeNode 12 85 12 [2,1,11,0,4,6,0,8,9,7,5] [] [] t147189 = true := by
  decide +kernel
def t147188 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147188_ok : checkTreeNode 12 85 12 [2,1,0,0,4,6,0,8,9,7,5] [11] [] t147188 = true := by
  decide +kernel
def t147187 : CertTree := (.conflictDup 6 8 8 11)
theorem t147187_ok : checkTreeNode 12 85 12 [2,1,0,0,4,6,11,9,7,8,5] [] [] t147187 = true := by
  decide +kernel
def t147186 : CertTree := (.conflictDup 3 5 8 10)
theorem t147186_ok : checkTreeNode 12 85 12 [2,1,0,11,4,6,0,9,7,8,5] [] [] t147186 = true := by
  decide +kernel
def t147185 : CertTree := (.dual 9 [(1,p 0x990730739468a41852082902),(3,p 0x39ce)] [])
theorem t147185_ok : checkTreeNode 12 85 12 [2,1,11,0,4,6,0,9,7,8,5] [] [] t147185 = true := by
  decide +kernel
def t147184 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147184_ok : checkTreeNode 12 85 12 [2,1,0,0,4,6,0,9,7,8,5] [11] [] t147184 = true := by
  decide +kernel
def t147183 : CertTree := (.conflictDup 5 7 8 10)
theorem t147183_ok : checkTreeNode 12 85 12 [2,1,0,0,4,6,11,7,9,8,5] [] [] t147183 = true := by
  decide +kernel
def t147182 : CertTree := (.dual 9998 [(417,p 0xb94730939441c834618830c2),(416,p 0xa92730839439c834618830c2)] [])
theorem t147182_ok : checkTreeNode 12 85 12 [2,1,0,11,4,6,0,7,9,8,5] [] [] t147182 = true := by
  decide +kernel
def t147181 : CertTree := (.dual 9998 [(714,p 0x992730839468c41862083102),(1429,p 0x739c2108),(2857,p 0x39ce)] [])
theorem t147181_ok : checkTreeNode 12 85 12 [2,1,11,0,4,6,0,7,9,8,5] [] [] t147181 = true := by
  decide +kernel
def t147180 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147180_ok : checkTreeNode 12 85 12 [2,1,0,0,4,6,0,7,9,8,5] [11] [] t147180 = true := by
  decide +kernel
def t107403 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t107403_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,10,6,8,7,5] [] [] t107403 = true := by
  decide +kernel
def t107402 : CertTree := (.conflictDup 3 5 7 9)
theorem t107402_ok : checkTreeNode 12 85 11 [2,1,0,10,4,9,0,6,8,7,5] [] [] t107402 = true := by
  decide +kernel
def t107401 : CertTree := (.conflictDup 0 3 4 6)
theorem t107401_ok : checkTreeNode 12 85 11 [2,1,10,0,4,9,0,6,8,7,5] [] [] t107401 = true := by
  decide +kernel
def t107400 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107400_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,0,6,8,7,5] [10] [] t107400 = true := by
  decide +kernel
def t107399 : CertTree := (.dual 10000 [(313,p 0x4c931439882c518828c2),(312,p 0x4c831431882c518828c2),(312,p 0x4c831431882c418820c2),(313,p 0x44731431882c418820c2)] [])
theorem t107399_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,10,6,8,7,5] [] [] t107399 = true := by
  decide +kernel
def t107398 : CertTree := (.conflictDup 4 6 7 9)
theorem t107398_ok : checkTreeNode 12 85 11 [2,1,0,9,4,10,0,6,8,7,5] [] [] t107398 = true := by
  decide +kernel
def t107397 : CertTree := (.conflictDup 1 4 8 11)
theorem t107397_ok : checkTreeNode 12 85 11 [2,1,10,9,4,0,0,6,8,7,5] [] [] t107397 = true := by
  decide +kernel
def t107396 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107396_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,0,6,8,7,5] [10] [] t107396 = true := by
  decide +kernel
def t107395 : CertTree := (.conflictDup 5 7 8 10)
theorem t107395_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,8,6,10,7,5] [] [] t107395 = true := by
  decide +kernel
def t107394 : CertTree := (.conflictDup 3 5 6 8)
theorem t107394_ok : checkTreeNode 12 85 11 [2,1,0,10,4,9,8,6,0,7,5] [] [] t107394 = true := by
  decide +kernel
def t107393 : CertTree := (.conflictDup 0 3 4 6)
theorem t107393_ok : checkTreeNode 12 85 11 [2,1,10,0,4,9,8,6,0,7,5] [] [] t107393 = true := by
  decide +kernel
def t107392 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107392_ok : checkTreeNode 12 85 11 [2,1,0,0,4,9,8,6,0,7,5] [10] [] t107392 = true := by
  decide +kernel
def t107391 : CertTree := (.conflictDup 5 7 8 10)
theorem t107391_ok : checkTreeNode 12 85 11 [2,1,0,0,4,7,10,6,9,8,5] [] [] t107391 = true := by
  decide +kernel
def t107390 : CertTree := (.dual 9998 [(417,p 0xb94730939441c834618830c2),(416,p 0xa92730839439c834618830c2)] [])
theorem t107390_ok : checkTreeNode 12 85 11 [2,1,0,10,4,7,0,6,9,8,5] [] [] t107390 = true := by
  decide +kernel
def t107389 : CertTree := (.conflictDup 0 3 9 11)
theorem t107389_ok : checkTreeNode 12 85 11 [2,1,10,0,4,7,0,6,9,8,5] [] [] t107389 = true := by
  decide +kernel
def t107388 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107388_ok : checkTreeNode 12 85 11 [2,1,0,0,4,7,0,6,9,8,5] [10] [] t107388 = true := by
  decide +kernel
def t107387 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t107387_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,6,10,8,7,5] [] [] t107387 = true := by
  decide +kernel
def t107386 : CertTree := (.conflictDup 4 7 8 11)
theorem t107386_ok : checkTreeNode 12 85 11 [2,1,0,9,4,10,6,0,8,7,5] [] [] t107386 = true := by
  decide +kernel
def t107385 : CertTree := (.conflictDup 1 4 8 11)
theorem t107385_ok : checkTreeNode 12 85 11 [2,1,10,9,4,0,6,0,8,7,5] [] [] t107385 = true := by
  decide +kernel
def t107384 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107384_ok : checkTreeNode 12 85 11 [2,1,0,9,4,0,6,0,8,7,5] [10] [] t107384 = true := by
  decide +kernel
def t107383 : CertTree := (.branch false t147196 [(3,t147197),(5,t147198),(7,t147199)])
theorem t107383_ok : checkTreeNode 12 85 11 [2,1,9,0,4,0,6,0,7,8,5] [] [] t107383 = true := by
  dsimp only [t107383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147196_ok,t147197_ok,t147198_ok,t147199_ok]
  decide +kernel
def t107382 : CertTree := (.branch false t147192 [(2,t147193),(3,t147194),(6,t147195)])
theorem t107382_ok : checkTreeNode 12 85 11 [2,1,0,0,4,6,0,9,8,7,5] [] [] t107382 = true := by
  dsimp only [t107382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147192_ok,t147193_ok,t147194_ok,t147195_ok]
  decide +kernel
def t107381 : CertTree := (.branch false t147188 [(2,t147189),(3,t147190),(6,t147191)])
theorem t107381_ok : checkTreeNode 12 85 11 [2,1,0,0,4,6,0,8,9,7,5] [] [] t107381 = true := by
  dsimp only [t107381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147188_ok,t147189_ok,t147190_ok,t147191_ok]
  decide +kernel
def t107380 : CertTree := (.branch false t147184 [(2,t147185),(3,t147186),(6,t147187)])
theorem t107380_ok : checkTreeNode 12 85 11 [2,1,0,0,4,6,0,9,7,8,5] [] [] t107380 = true := by
  dsimp only [t107380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147184_ok,t147185_ok,t147186_ok,t147187_ok]
  decide +kernel
def t107379 : CertTree := (.branch false t147180 [(2,t147181),(3,t147182),(6,t147183)])
theorem t107379_ok : checkTreeNode 12 85 11 [2,1,0,0,4,6,0,7,9,8,5] [] [] t107379 = true := by
  dsimp only [t107379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147180_ok,t147181_ok,t147182_ok,t147183_ok]
  decide +kernel
def t69345 : CertTree := (.conflictDup 6 8 8 10)
theorem t69345_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,9,6,8,7,5] [] [] t69345 = true := by
  decide +kernel
def t69344 : CertTree := (.branch false t107400 [(2,t107401),(3,t107402),(6,t107403)])
theorem t69344_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,0,6,8,7,5] [] [] t69344 = true := by
  dsimp only [t69344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107400_ok,t107401_ok,t107402_ok,t107403_ok]
  decide +kernel
def t69343 : CertTree := (.branch false t107396 [(2,t107397),(5,t107398),(6,t107399)])
theorem t69343_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,0,6,8,7,5] [] [] t69343 = true := by
  dsimp only [t69343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107396_ok,t107397_ok,t107398_ok,t107399_ok]
  decide +kernel
def t69342 : CertTree := (.conflictDup 0 3 9 11)
theorem t69342_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,0,6,8,7,5] [] [] t69342 = true := by
  decide +kernel
def t69341 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69341_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,0,6,8,7,5] [9] [] t69341 = true := by
  decide +kernel
def t69340 : CertTree := (.dual 9 [(1,p 0x992628d2c518828c2)] [])
theorem t69340_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,6,9,7,5] [] [] t69340 = true := by
  decide +kernel
def t69339 : CertTree := (.branch false t107392 [(2,t107393),(3,t107394),(8,t107395)])
theorem t69339_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,8,6,0,7,5] [] [] t69339 = true := by
  dsimp only [t69339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107392_ok,t107393_ok,t107394_ok,t107395_ok]
  decide +kernel
def t69338 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69338_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,8,6,0,7,5] [] [] t69338 = true := by
  decide +kernel
def t69337 : CertTree := (.conflictDup 0 3 9 11)
theorem t69337_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,8,6,0,7,5] [] [] t69337 = true := by
  decide +kernel
def t69336 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69336_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,8,6,0,7,5] [9] [] t69336 = true := by
  decide +kernel
def t69335 : CertTree := (.branch false t107388 [(2,t107389),(3,t107390),(6,t107391)])
theorem t69335_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,0,6,9,8,5] [] [] t69335 = true := by
  dsimp only [t69335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107388_ok,t107389_ok,t107390_ok,t107391_ok]
  decide +kernel
def t69334 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t69334_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,9,6,0,8,5] [] [] t69334 = true := by
  decide +kernel
def t69333 : CertTree := (.conflictDup 3 5 9 11)
theorem t69333_ok : checkTreeNode 12 85 10 [2,1,0,9,4,7,0,6,0,8,5] [] [] t69333 = true := by
  decide +kernel
def t69332 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t69332_ok : checkTreeNode 12 85 10 [2,1,9,0,4,7,0,6,0,8,5] [] [] t69332 = true := by
  decide +kernel
def t69331 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69331_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,0,6,0,8,5] [9] [] t69331 = true := by
  decide +kernel
def t69330 : CertTree := (.conflictDup 7 9 9 11)
theorem t69330_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,0,6,8,9,5] [] [] t69330 = true := by
  decide +kernel
def t69329 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t69329_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,9,6,8,0,5] [] [] t69329 = true := by
  decide +kernel
def t69328 : CertTree := (.dual 17 [(1,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2)] [])
theorem t69328_ok : checkTreeNode 12 85 10 [2,1,0,9,4,7,0,6,8,0,5] [] [] t69328 = true := by
  decide +kernel
def t69327 : CertTree := (.dual 11 [(1,p 0xb96a48b520992730839468c41852082902),(1,p 0xb94a48739c2108),(2,p 0xa52839ce)] [])
theorem t69327_ok : checkTreeNode 12 85 10 [2,1,9,0,4,7,0,6,8,0,5] [] [] t69327 = true := by
  decide +kernel
def t69326 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t69326_ok : checkTreeNode 12 85 10 [2,1,0,0,4,7,0,6,8,0,5] [9] [] t69326 = true := by
  decide +kernel
def t69325 : CertTree := (.conflictDup 6 8 8 10)
theorem t69325_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,6,9,8,7,5] [] [] t69325 = true := by
  decide +kernel
def t69324 : CertTree := (.conflictDup 5 7 8 10)
theorem t69324_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,6,0,8,7,5] [] [] t69324 = true := by
  decide +kernel
def t69323 : CertTree := (.branch false t107384 [(2,t107385),(5,t107386),(7,t107387)])
theorem t69323_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,6,0,8,7,5] [] [] t69323 = true := by
  dsimp only [t69323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107384_ok,t107385_ok,t107386_ok,t107387_ok]
  decide +kernel
def t69322 : CertTree := (.conflictDup 0 3 9 11)
theorem t69322_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,6,0,8,7,5] [] [] t69322 = true := by
  decide +kernel
def t69321 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69321_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,6,0,8,7,5] [9] [] t69321 = true := by
  decide +kernel
def t69320 : CertTree := (.dual 9 [(1,p 0x992628d2c518828c2)] [])
theorem t69320_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,6,8,9,7,5] [] [] t69320 = true := by
  decide +kernel
def t69319 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t69319_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,6,8,0,7,5] [] [] t69319 = true := by
  decide +kernel
def t69318 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69318_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,6,8,0,7,5] [] [] t69318 = true := by
  decide +kernel
def t69317 : CertTree := (.conflictDup 0 3 9 11)
theorem t69317_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,6,8,0,7,5] [] [] t69317 = true := by
  decide +kernel
def t69316 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69316_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,6,8,0,7,5] [9] [] t69316 = true := by
  decide +kernel
def t69315 : CertTree := (.conflictDup 6 8 8 10)
theorem t69315_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,6,9,7,8,5] [] [] t69315 = true := by
  decide +kernel
def t69314 : CertTree := (.conflictDup 4 6 9 11)
theorem t69314_ok : checkTreeNode 12 85 10 [2,1,0,0,4,9,6,0,7,8,5] [] [] t69314 = true := by
  decide +kernel
def t69313 : CertTree := (.conflictDup 3 5 9 11)
theorem t69313_ok : checkTreeNode 12 85 10 [2,1,0,9,4,0,6,0,7,8,5] [] [] t69313 = true := by
  decide +kernel
def t69312 : CertTree := (.advance 1 3 t107383)
theorem t69312_ok : checkTreeNode 12 85 10 [2,1,9,0,4,0,6,0,7,8,5] [] [] t69312 = true := by
  dsimp only [t69312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107383_ok]
  decide +kernel
def t69311 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69311_ok : checkTreeNode 12 85 10 [2,1,0,0,4,0,6,0,7,8,5] [9] [] t69311 = true := by
  decide +kernel
def t69310 : CertTree := (.advance 4 6 t107382)
theorem t69310_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,0,9,8,7,5] [] [] t69310 = true := by
  dsimp only [t69310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107382_ok]
  decide +kernel
def t69309 : CertTree := (.conflictDup 5 7 8 10)
theorem t69309_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,9,0,8,7,5] [] [] t69309 = true := by
  decide +kernel
def t69308 : CertTree := (.dual 9998 [(833,p 0x2e990730839439c834618830c2),(3334,p 0x2239ce)] [])
theorem t69308_ok : checkTreeNode 12 85 10 [2,1,0,9,4,6,0,0,8,7,5] [] [] t69308 = true := by
  decide +kernel
def t69307 : CertTree := (.conflictDup 0 3 9 11)
theorem t69307_ok : checkTreeNode 12 85 10 [2,1,9,0,4,6,0,0,8,7,5] [] [] t69307 = true := by
  decide +kernel
def t69306 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t69306_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,0,0,8,7,5] [9] [] t69306 = true := by
  decide +kernel
def t69305 : CertTree := (.advance 4 6 t107381)
theorem t69305_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,0,8,9,7,5] [] [] t69305 = true := by
  dsimp only [t69305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107381_ok]
  decide +kernel
def t69304 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e2d2614929134618830c2),(1111,p 0x14948b1c318818c2)] [])
theorem t69304_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,9,8,0,7,5] [] [] t69304 = true := by
  decide +kernel
def t69303 : CertTree := (.dual 12 [(1,p 0x5cb4a0b92730839441c834618830c2)] [])
theorem t69303_ok : checkTreeNode 12 85 10 [2,1,0,9,4,6,0,8,0,7,5] [] [] t69303 = true := by
  decide +kernel
def t69302 : CertTree := (.conflictDup 0 3 9 11)
theorem t69302_ok : checkTreeNode 12 85 10 [2,1,9,0,4,6,0,8,0,7,5] [] [] t69302 = true := by
  decide +kernel
def t69301 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69301_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,0,8,0,7,5] [9] [] t69301 = true := by
  decide +kernel
def t69300 : CertTree := (.advance 4 6 t107380)
theorem t69300_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,0,9,7,8,5] [] [] t69300 = true := by
  dsimp only [t69300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107380_ok]
  decide +kernel
def t69299 : CertTree := (.conflictDup 5 7 8 10)
theorem t69299_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,9,0,7,8,5] [] [] t69299 = true := by
  decide +kernel
def t69298 : CertTree := (.conflictDup 3 5 9 11)
theorem t69298_ok : checkTreeNode 12 85 10 [2,1,0,9,4,6,0,0,7,8,5] [] [] t69298 = true := by
  decide +kernel
def t69297 : CertTree := (.conflictDup 1 3 4 6)
theorem t69297_ok : checkTreeNode 12 85 10 [2,1,9,0,4,6,0,0,7,8,5] [] [] t69297 = true := by
  decide +kernel
def t69296 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t69296_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,0,0,7,8,5] [9] [] t69296 = true := by
  decide +kernel
def t69295 : CertTree := (.advance 4 6 t107379)
theorem t69295_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,0,7,9,8,5] [] [] t69295 = true := by
  dsimp only [t69295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107379_ok]
  decide +kernel
def t69294 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e2d2614929134618830c2),(1111,p 0x14948b1c318818c2)] [])
theorem t69294_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,9,7,0,8,5] [] [] t69294 = true := by
  decide +kernel
def t69293 : CertTree := (.conflictDup 3 5 9 11)
theorem t69293_ok : checkTreeNode 12 85 10 [2,1,0,9,4,6,0,7,0,8,5] [] [] t69293 = true := by
  decide +kernel
def t69292 : CertTree := (.conflictDup 1 3 4 6)
theorem t69292_ok : checkTreeNode 12 85 10 [2,1,9,0,4,6,0,7,0,8,5] [] [] t69292 = true := by
  decide +kernel
def t69291 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69291_ok : checkTreeNode 12 85 10 [2,1,0,0,4,6,0,7,0,8,5] [9] [] t69291 = true := by
  decide +kernel
def t37131 : CertTree := (.branch false t69341 [(2,t69342),(3,t69343),(5,t69344),(6,t69345)])
theorem t37131_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,6,8,7,5] [] [] t37131 = true := by
  dsimp only [t37131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69341_ok,t69342_ok,t69343_ok,t69344_ok,t69345_ok]
  decide +kernel
def t37130 : CertTree := (.branch false t69336 [(2,t69337),(3,t69338),(5,t69339),(8,t69340)])
theorem t37130_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,8,6,0,7,5] [] [] t37130 = true := by
  dsimp only [t37130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69336_ok,t69337_ok,t69338_ok,t69339_ok,t69340_ok]
  decide +kernel
def t37129 : CertTree := (.conflictDup 4 6 9 11)
theorem t37129_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,0,6,0,7,5] [] [] t37129 = true := by
  decide +kernel
def t37128 : CertTree := (.conflictDup 3 5 9 11)
theorem t37128_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,0,6,0,7,5] [] [] t37128 = true := by
  decide +kernel
def t37127 : CertTree := (.dual 9998 [(119,p 0xb9694154c831468c41862083102),(833,p 0xb9694154c831468a41852082902),(119,p 0xb96941344831468a41852082902),(596,p 0x94a479a318a)] [])
theorem t37127_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,0,6,0,7,5] [] [] t37127 = true := by
  decide +kernel
def t37126 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37126_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,6,0,7,5] [8] [] t37126 = true := by
  decide +kernel
def t37125 : CertTree := (.conflictDup 7 9 9 11)
theorem t37125_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,6,7,8,5] [] [] t37125 = true := by
  decide +kernel
def t37124 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t37124_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,8,6,7,0,5] [] [] t37124 = true := by
  decide +kernel
def t37123 : CertTree := (.dual 9 [(1,p 0x172d4916a41524e610728d2c518828c2)] [])
theorem t37123_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,0,6,7,0,5] [] [] t37123 = true := by
  decide +kernel
def t37122 : CertTree := (.dual 17 [(1,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2)] [])
theorem t37122_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,0,6,7,0,5] [] [] t37122 = true := by
  decide +kernel
def t37121 : CertTree := (.dual 9 [(1,p 0x172d4916a41344731468a41852082902),(3,p 0x294a1e318c)] [])
theorem t37121_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,0,6,7,0,5] [] [] t37121 = true := by
  decide +kernel
def t37120 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t37120_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,0,6,7,0,5] [8] [] t37120 = true := by
  decide +kernel
def t37119 : CertTree := (.branch false t69331 [(2,t69332),(3,t69333),(6,t69334),(8,t69335)])
theorem t37119_ok : checkTreeNode 12 85 9 [2,1,0,0,4,7,0,6,0,8,5] [] [] t37119 = true := by
  dsimp only [t37119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69331_ok,t69332_ok,t69333_ok,t69334_ok,t69335_ok]
  decide +kernel
def t37118 : CertTree := (.branch false t69326 [(2,t69327),(3,t69328),(6,t69329),(9,t69330)])
theorem t37118_ok : checkTreeNode 12 85 9 [2,1,0,0,4,7,0,6,8,0,5] [] [] t37118 = true := by
  dsimp only [t37118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69326_ok,t69327_ok,t69328_ok,t69329_ok,t69330_ok]
  decide +kernel
def t37117 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t37117_ok : checkTreeNode 12 85 9 [2,1,0,0,4,7,8,6,0,0,5] [] [] t37117 = true := by
  decide +kernel
def t37116 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t37116_ok : checkTreeNode 12 85 9 [2,1,0,8,4,7,0,6,0,0,5] [] [] t37116 = true := by
  decide +kernel
def t37115 : CertTree := (.conflictDup 0 3 4 6)
theorem t37115_ok : checkTreeNode 12 85 9 [2,1,8,0,4,7,0,6,0,0,5] [] [] t37115 = true := by
  decide +kernel
def t37114 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t37114_ok : checkTreeNode 12 85 9 [2,1,0,0,4,7,0,6,0,0,5] [8] [] t37114 = true := by
  decide +kernel
def t37113 : CertTree := (.branch false t69321 [(2,t69322),(3,t69323),(5,t69324),(7,t69325)])
theorem t37113_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,6,0,8,7,5] [] [] t37113 = true := by
  dsimp only [t37113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69321_ok,t69322_ok,t69323_ok,t69324_ok,t69325_ok]
  decide +kernel
def t37112 : CertTree := (.branch false t69316 [(2,t69317),(3,t69318),(5,t69319),(8,t69320)])
theorem t37112_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,6,8,0,7,5] [] [] t37112 = true := by
  dsimp only [t37112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69316_ok,t69317_ok,t69318_ok,t69319_ok,t69320_ok]
  decide +kernel
def t37111 : CertTree := (.conflictDup 4 6 9 11)
theorem t37111_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,6,0,0,7,5] [] [] t37111 = true := by
  decide +kernel
def t37110 : CertTree := (.conflictDup 3 5 9 11)
theorem t37110_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,6,0,0,7,5] [] [] t37110 = true := by
  decide +kernel
def t37109 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t37109_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,6,0,0,7,5] [] [] t37109 = true := by
  decide +kernel
def t37108 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37108_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,6,0,0,7,5] [8] [] t37108 = true := by
  decide +kernel
def t37107 : CertTree := (.branch false t69311 [(2,t69312),(3,t69313),(5,t69314),(7,t69315)])
theorem t37107_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,6,0,7,8,5] [] [] t37107 = true := by
  dsimp only [t37107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69311_ok,t69312_ok,t69313_ok,t69314_ok,t69315_ok]
  decide +kernel
def t37106 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t37106_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,6,8,7,0,5] [] [] t37106 = true := by
  decide +kernel
def t37105 : CertTree := (.dual 10003 [(115,p 0x172d492e5a0e2d061682933c718838c2),(345,p 0x172d492e5a0e29061282913c718838c2),(1034,p 0x5cb524990838b1c318818c2)] [])
theorem t37105_ok : checkTreeNode 12 85 9 [2,1,0,0,4,8,6,0,7,0,5] [] [] t37105 = true := by
  decide +kernel
def t37104 : CertTree := (.dual 10003 [(769,p 0x172d492e5a0e4c8314398834518828c2),(257,p 0x172d492a4a0e44731439882c518828c2),(512,p 0xa528318c)] [])
theorem t37104_ok : checkTreeNode 12 85 9 [2,1,0,8,4,0,6,0,7,0,5] [] [] t37104 = true := by
  decide +kernel
def t37103 : CertTree := (.dual 8 [(1,p 0x172d492a4a0e44731458a41852082902),(2,p 0x14a508420318c),(1,p 0xa528318c)] [])
theorem t37103_ok : checkTreeNode 12 85 9 [2,1,8,0,4,0,6,0,7,0,5] [] [] t37103 = true := by
  decide +kernel
def t37102 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t37102_ok : checkTreeNode 12 85 9 [2,1,0,0,4,0,6,0,7,0,5] [8] [] t37102 = true := by
  decide +kernel
def t37101 : CertTree := (.branch false t69306 [(2,t69307),(3,t69308),(6,t69309),(7,t69310)])
theorem t37101_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,0,0,8,7,5] [] [] t37101 = true := by
  dsimp only [t37101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69306_ok,t69307_ok,t69308_ok,t69309_ok,t69310_ok]
  decide +kernel
def t37100 : CertTree := (.branch false t69301 [(2,t69302),(3,t69303),(6,t69304),(8,t69305)])
theorem t37100_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,0,8,0,7,5] [] [] t37100 = true := by
  dsimp only [t37100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69301_ok,t69302_ok,t69303_ok,t69304_ok,t69305_ok]
  decide +kernel
def t37099 : CertTree := (.dual 10006 [(556,p 0xbae5a0e290612829134618830c2),(1111,p 0x2e890838b1c318818c2)] [])
theorem t37099_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,8,0,0,7,5] [] [] t37099 = true := by
  decide +kernel
def t37098 : CertTree := (.conflictDup 3 5 9 11)
theorem t37098_ok : checkTreeNode 12 85 9 [2,1,0,8,4,6,0,0,0,7,5] [] [] t37098 = true := by
  decide +kernel
def t37097 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t37097_ok : checkTreeNode 12 85 9 [2,1,8,0,4,6,0,0,0,7,5] [] [] t37097 = true := by
  decide +kernel
def t37096 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t37096_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,0,0,0,7,5] [8] [] t37096 = true := by
  decide +kernel
def t37095 : CertTree := (.branch false t69296 [(2,t69297),(3,t69298),(6,t69299),(7,t69300)])
theorem t37095_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,0,0,7,8,5] [] [] t37095 = true := by
  dsimp only [t37095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69296_ok,t69297_ok,t69298_ok,t69299_ok,t69300_ok]
  decide +kernel
def t37094 : CertTree := (.dual 10003 [(741,p 0x172d4916a41728e612728f34618830c2),(370,p 0x1729490e73891c318818c2)] [])
theorem t37094_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,0,8,7,0,5] [] [] t37094 = true := by
  decide +kernel
def t37093 : CertTree := (.dual 10003 [(115,p 0x172d492e5a0e2d061682933c718838c2),(345,p 0x172d492e5a0e29061282913c718838c2),(1034,p 0x5cb524990838b1c318818c2)] [])
theorem t37093_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,8,0,7,0,5] [] [] t37093 = true := by
  decide +kernel
def t37092 : CertTree := (.dual 10005 [(312,p 0x172d492eb92730839439c834618830c2),(313,p 0x172d492eb92730839439c834518828c2),(313,p 0x172d492ea92730839439c834518828c2)] [])
theorem t37092_ok : checkTreeNode 12 85 9 [2,1,0,8,4,6,0,0,7,0,5] [] [] t37092 = true := by
  decide +kernel
def t37091 : CertTree := (.dual 9998 [(294,p 0x172d492eb94730a39488e41862083102),(294,p 0x172d492ea92730939478c41862083102),(294,p 0x172d492688e73073943108),(294,p 0x172d492678e73073943108),(883,p 0xb5284210),(882,p 0x5294)] [])
theorem t37091_ok : checkTreeNode 12 85 9 [2,1,8,0,4,6,0,0,7,0,5] [] [] t37091 = true := by
  decide +kernel
def t37090 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t37090_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,0,0,7,0,5] [8] [] t37090 = true := by
  decide +kernel
def t37089 : CertTree := (.branch false t69291 [(2,t69292),(3,t69293),(6,t69294),(8,t69295)])
theorem t37089_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,0,7,0,8,5] [] [] t37089 = true := by
  dsimp only [t37089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69291_ok,t69292_ok,t69293_ok,t69294_ok,t69295_ok]
  decide +kernel
def t37088 : CertTree := (.dual 10003 [(741,p 0x172d4916a41728e612728f34618830c2),(370,p 0x1729490e73891c318818c2)] [])
theorem t37088_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,0,7,8,0,5] [] [] t37088 = true := by
  decide +kernel
def t37087 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t37087_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,8,7,0,0,5] [] [] t37087 = true := by
  decide +kernel
def t37086 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t37086_ok : checkTreeNode 12 85 9 [2,1,0,8,4,6,0,7,0,0,5] [] [] t37086 = true := by
  decide +kernel
def t37085 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t37085_ok : checkTreeNode 12 85 9 [2,1,8,0,4,6,0,7,0,0,5] [] [] t37085 = true := by
  decide +kernel
def t37084 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t37084_ok : checkTreeNode 12 85 9 [2,1,0,0,4,6,0,7,0,0,5] [8] [] t37084 = true := by
  decide +kernel
def t18692 : CertTree := (.branch false t37126 [(2,t37127),(3,t37128),(5,t37129),(6,t37130),(8,t37131)])
theorem t18692_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,6,0,7,5] [] [] t18692 = true := by
  dsimp only [t18692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37126_ok,t37127_ok,t37128_ok,t37129_ok,t37130_ok,t37131_ok]
  decide +kernel
def t18691 : CertTree := (.branch false t37120 [(2,t37121),(3,t37122),(5,t37123),(6,t37124),(9,t37125)])
theorem t18691_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,6,7,0,5] [] [] t18691 = true := by
  dsimp only [t18691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37120_ok,t37121_ok,t37122_ok,t37123_ok,t37124_ok,t37125_ok]
  decide +kernel
def t18690 : CertTree := (.dual 10000 [(185,p 0x2eb96940b49c992628f2c518828c2),(371,p 0x2eb96940a49c990628f2c518828c2),(370,p 0x2eb96940a49c890628d2c518828c2),(555,p 0x175494a078e628b1c318818c2)] [])
theorem t18690_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,7,6,0,0,5] [] [] t18690 = true := by
  decide +kernel
def t18689 : CertTree := (.branch false t37114 [(2,t37115),(3,t37116),(6,t37117),(8,t37118),(9,t37119)])
theorem t18689_ok : checkTreeNode 12 85 8 [2,1,0,0,4,7,0,6,0,0,5] [] [] t18689 = true := by
  dsimp only [t18689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37114_ok,t37115_ok,t37116_ok,t37117_ok,t37118_ok,t37119_ok]
  decide +kernel
def t18688 : CertTree := (.dual 10002 [(67,p 0x2eb9694174c8314398834618830c2),(671,p 0x2eb9694174c8314398834518828c2),(67,p 0x2eb9694154c8314398834518828c2),(202,p 0x2eb96941344731431882c518828c2),(604,p 0x5494a4318c)] [])
theorem t18688_ok : checkTreeNode 12 85 8 [2,1,0,7,4,0,0,6,0,0,5] [] [] t18688 = true := by
  decide +kernel
def t18687 : CertTree := (.dual 10 [(1,p 0x2eb96941344831468a41852082902),(1,p 0x2e4a523c63182108),(2,p 0x1525291e318c)] [])
theorem t18687_ok : checkTreeNode 12 85 8 [2,1,7,0,4,0,0,6,0,0,5] [] [] t18687 = true := by
  decide +kernel
def t18686 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t18686_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,0,6,0,0,5] [7] [] t18686 = true := by
  decide +kernel
def t18685 : CertTree := (.branch false t37108 [(2,t37109),(3,t37110),(5,t37111),(7,t37112),(8,t37113)])
theorem t18685_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,6,0,0,7,5] [] [] t18685 = true := by
  dsimp only [t18685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37108_ok,t37109_ok,t37110_ok,t37111_ok,t37112_ok,t37113_ok]
  decide +kernel
def t18684 : CertTree := (.branch false t37102 [(2,t37103),(3,t37104),(5,t37105),(7,t37106),(9,t37107)])
theorem t18684_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,6,0,7,0,5] [] [] t18684 = true := by
  dsimp only [t18684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37102_ok,t37103_ok,t37104_ok,t37105_ok,t37106_ok,t37107_ok]
  decide +kernel
def t18683 : CertTree := (.dual 10000 [(185,p 0x2eb96940b49c992628f2c518828c2),(371,p 0x2eb96940a49c990628f2c518828c2),(370,p 0x2eb96940a49c890628d2c518828c2),(555,p 0x175494a078e628b1c318818c2)] [])
theorem t18683_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,6,7,0,0,5] [] [] t18683 = true := by
  decide +kernel
def t18682 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t18682_ok : checkTreeNode 12 85 8 [2,1,0,0,4,7,6,0,0,0,5] [] [] t18682 = true := by
  decide +kernel
def t18681 : CertTree := (.dual 10003 [(769,p 0x2ebae5a0e4c8314398834518828c2),(257,p 0x2ebaa4a0e44731439882c518828c2),(512,p 0x5494a4318c)] [])
theorem t18681_ok : checkTreeNode 12 85 8 [2,1,0,7,4,0,6,0,0,0,5] [] [] t18681 = true := by
  decide +kernel
def t18680 : CertTree := (.dual 9999 [(345,p 0x2ebae5a0e4c831478c41852082902),(689,p 0x2ebaa4a0e44831468a41852082902),(863,p 0x5d321081a318a),(517,p 0xba64210),(1034,p 0x2a4a52)] [])
theorem t18680_ok : checkTreeNode 12 85 8 [2,1,7,0,4,0,6,0,0,0,5] [] [] t18680 = true := by
  decide +kernel
def t18679 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t18679_ok : checkTreeNode 12 85 8 [2,1,0,0,4,0,6,0,0,0,5] [7] [] t18679 = true := by
  decide +kernel
def t18678 : CertTree := (.branch false t37096 [(2,t37097),(3,t37098),(6,t37099),(7,t37100),(8,t37101)])
theorem t18678_ok : checkTreeNode 12 85 8 [2,1,0,0,4,6,0,0,0,7,5] [] [] t18678 = true := by
  dsimp only [t18678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37096_ok,t37097_ok,t37098_ok,t37099_ok,t37100_ok,t37101_ok]
  decide +kernel
def t18677 : CertTree := (.branch false t37090 [(2,t37091),(3,t37092),(6,t37093),(7,t37094),(9,t37095)])
theorem t18677_ok : checkTreeNode 12 85 8 [2,1,0,0,4,6,0,0,7,0,5] [] [] t18677 = true := by
  dsimp only [t18677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37090_ok,t37091_ok,t37092_ok,t37093_ok,t37094_ok,t37095_ok]
  decide +kernel
def t18676 : CertTree := (.branch false t37084 [(2,t37085),(3,t37086),(6,t37087),(8,t37088),(9,t37089)])
theorem t18676_ok : checkTreeNode 12 85 8 [2,1,0,0,4,6,0,7,0,0,5] [] [] t18676 = true := by
  dsimp only [t18676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37084_ok,t37085_ok,t37086_ok,t37087_ok,t37088_ok,t37089_ok]
  decide +kernel
def t18675 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t18675_ok : checkTreeNode 12 85 8 [2,1,0,0,4,6,7,0,0,0,5] [] [] t18675 = true := by
  decide +kernel
def t18674 : CertTree := (.dual 10001 [(455,p 0x2ebae992730839441c834618830c2),(454,p 0x2ebae990730739439c834518828c2),(2273,p 0x2e9a239ce)] [])
theorem t18674_ok : checkTreeNode 12 85 8 [2,1,0,7,4,6,0,0,0,0,5] [] [] t18674 = true := by
  decide +kernel
def t18673 : CertTree := (.conflictDup 0 3 4 6)
theorem t18673_ok : checkTreeNode 12 85 8 [2,1,7,0,4,6,0,0,0,0,5] [] [] t18673 = true := by
  decide +kernel
def t18672 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t18672_ok : checkTreeNode 12 85 8 [2,1,0,0,4,6,0,0,0,0,5] [7] [] t18672 = true := by
  decide +kernel
def t8697 : CertTree := (.branch false t18686 [(2,t18687),(3,t18688),(5,t18689),(6,t18690),(8,t18691),(9,t18692)])
theorem t8697_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,6,0,0,5] [] [] t8697 = true := by
  dsimp only [t8697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18686_ok,t18687_ok,t18688_ok,t18689_ok,t18690_ok,t18691_ok,t18692_ok]
  decide +kernel
def t8696 : CertTree := (.branch false t18679 [(2,t18680),(3,t18681),(5,t18682),(7,t18683),(8,t18684),(9,t18685)])
theorem t8696_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,6,0,0,0,5] [] [] t8696 = true := by
  dsimp only [t8696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18679_ok,t18680_ok,t18681_ok,t18682_ok,t18683_ok,t18684_ok,t18685_ok]
  decide +kernel
def t8695 : CertTree := (.branch false t18672 [(2,t18673),(3,t18674),(6,t18675),(7,t18676),(8,t18677),(9,t18678)])
theorem t8695_ok : checkTreeNode 12 85 7 [2,1,0,0,4,6,0,0,0,0,5] [] [] t8695 = true := by
  dsimp only [t8695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18672_ok,t18673_ok,t18674_ok,t18675_ok,t18676_ok,t18677_ok,t18678_ok]
  decide +kernel
end Pure12L85
