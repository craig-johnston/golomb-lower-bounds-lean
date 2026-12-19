import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229764 : CertTree := (.conflictDup 2 4 6 10)
theorem t229764_ok : checkTreeNode 11 72 17 [3,2,16,9,1,14,8,4,7,6] [] [] t229764 = true := by
  decide +kernel
def t229763 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229763_ok : checkTreeNode 11 72 17 [3,2,0,9,1,14,8,4,7,6] [16] [] t229763 = true := by
  decide +kernel
def t228335 : CertTree := (.branch false t229763 [(2,t229764)])
theorem t228335_ok : checkTreeNode 11 72 16 [3,2,0,9,1,14,8,4,7,6] [] [] t228335 = true := by
  dsimp only [t228335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229763_ok,t229764_ok]
  decide +kernel
def t228334 : CertTree := (.conflictDup 1 3 7 10)
theorem t228334_ok : checkTreeNode 11 72 16 [3,2,15,11,1,8,14,4,6,7] [] [] t228334 = true := by
  decide +kernel
def t228333 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228333_ok : checkTreeNode 11 72 16 [3,2,0,11,1,8,14,4,6,7] [15] [] t228333 = true := by
  decide +kernel
def t228332 : CertTree := (.conflictDup 2 4 6 9)
theorem t228332_ok : checkTreeNode 11 72 16 [3,2,14,11,1,8,15,4,6,7] [] [] t228332 = true := by
  decide +kernel
def t228331 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228331_ok : checkTreeNode 11 72 16 [3,2,14,11,1,8,0,4,6,7] [15] [] t228331 = true := by
  decide +kernel
def t228330 : CertTree := (.conflictDup 1 3 7 10)
theorem t228330_ok : checkTreeNode 11 72 16 [3,2,15,8,1,11,14,4,6,7] [] [] t228330 = true := by
  decide +kernel
def t228329 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228329_ok : checkTreeNode 11 72 16 [3,2,0,8,1,11,14,4,6,7] [15] [] t228329 = true := by
  decide +kernel
def t228328 : CertTree := (.conflictDup 1 5 6 9)
theorem t228328_ok : checkTreeNode 11 72 16 [3,2,14,8,1,11,15,4,6,7] [] [] t228328 = true := by
  decide +kernel
def t228327 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228327_ok : checkTreeNode 11 72 16 [3,2,14,8,1,11,0,4,6,7] [15] [] t228327 = true := by
  decide +kernel
def t225485 : CertTree := (.advance 4 6 t228335)
theorem t225485_ok : checkTreeNode 11 72 15 [3,2,0,9,1,14,8,4,7,6] [] [] t225485 = true := by
  dsimp only [t225485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228335_ok]
  decide +kernel
def t225484 : CertTree := (.conflictDup 1 4 6 10)
theorem t225484_ok : checkTreeNode 11 72 15 [3,2,14,9,1,0,8,4,7,6] [] [] t225484 = true := by
  decide +kernel
def t225483 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225483_ok : checkTreeNode 11 72 15 [3,2,0,9,1,0,8,4,7,6] [14] [] t225483 = true := by
  decide +kernel
def t225482 : CertTree := (.branch false t228333 [(2,t228334)])
theorem t225482_ok : checkTreeNode 11 72 15 [3,2,0,11,1,8,14,4,6,7] [] [] t225482 = true := by
  dsimp only [t225482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228333_ok,t228334_ok]
  decide +kernel
def t225481 : CertTree := (.branch false t228331 [(6,t228332)])
theorem t225481_ok : checkTreeNode 11 72 15 [3,2,14,11,1,8,0,4,6,7] [] [] t225481 = true := by
  dsimp only [t225481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228331_ok,t228332_ok]
  decide +kernel
def t225480 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t225480_ok : checkTreeNode 11 72 15 [3,2,0,11,1,8,0,4,6,7] [14] [] t225480 = true := by
  decide +kernel
def t225479 : CertTree := (.branch false t228329 [(2,t228330)])
theorem t225479_ok : checkTreeNode 11 72 15 [3,2,0,8,1,11,14,4,6,7] [] [] t225479 = true := by
  dsimp only [t225479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228329_ok,t228330_ok]
  decide +kernel
def t225478 : CertTree := (.branch false t228327 [(6,t228328)])
theorem t225478_ok : checkTreeNode 11 72 15 [3,2,14,8,1,11,0,4,6,7] [] [] t225478 = true := by
  dsimp only [t225478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228327_ok,t228328_ok]
  decide +kernel
def t225477 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t225477_ok : checkTreeNode 11 72 15 [3,2,0,8,1,11,0,4,6,7] [14] [] t225477 = true := by
  decide +kernel
def t219544 : CertTree := (.branch false t225483 [(2,t225484),(5,t225485)])
theorem t219544_ok : checkTreeNode 11 72 14 [3,2,0,9,1,0,8,4,7,6] [] [] t219544 = true := by
  dsimp only [t219544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225483_ok,t225484_ok,t225485_ok]
  decide +kernel
def t219543 : CertTree := (.conflictDup 4 6 8 10)
theorem t219543_ok : checkTreeNode 11 72 14 [3,2,0,9,1,13,7,4,8,6] [] [] t219543 = true := by
  decide +kernel
def t219542 : CertTree := (.conflictDup 0 3 7 10)
theorem t219542_ok : checkTreeNode 11 72 14 [3,2,13,9,1,0,7,4,8,6] [] [] t219542 = true := by
  decide +kernel
def t219541 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219541_ok : checkTreeNode 11 72 14 [3,2,0,9,1,0,7,4,8,6] [13] [] t219541 = true := by
  decide +kernel
def t219540 : CertTree := (.branch false t225480 [(2,t225481),(6,t225482)])
theorem t219540_ok : checkTreeNode 11 72 14 [3,2,0,11,1,8,0,4,6,7] [] [] t219540 = true := by
  dsimp only [t219540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225480_ok,t225481_ok,t225482_ok]
  decide +kernel
def t219539 : CertTree := (.branch false t225477 [(2,t225478),(6,t225479)])
theorem t219539_ok : checkTreeNode 11 72 14 [3,2,0,8,1,11,0,4,6,7] [] [] t219539 = true := by
  dsimp only [t219539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225477_ok,t225478_ok,t225479_ok]
  decide +kernel
def t206391 : CertTree := (.advance 8 10 t219544)
theorem t206391_ok : checkTreeNode 11 72 13 [3,2,0,9,1,0,8,4,7,6] [] [] t206391 = true := by
  dsimp only [t206391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219544_ok]
  decide +kernel
def t206390 : CertTree := (.conflictDup 4 6 8 10)
theorem t206390_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,10,4,7,6] [] [] t206390 = true := by
  decide +kernel
def t206389 : CertTree := (.conflictDup 0 3 7 10)
theorem t206389_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,10,4,7,6] [] [] t206389 = true := by
  decide +kernel
def t206388 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206388_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,10,4,7,6] [12] [] t206388 = true := by
  decide +kernel
def t206387 : CertTree := (.branch false t219541 [(2,t219542),(5,t219543)])
theorem t206387_ok : checkTreeNode 11 72 13 [3,2,0,9,1,0,7,4,8,6] [] [] t206387 = true := by
  dsimp only [t206387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219541_ok,t219542_ok,t219543_ok]
  decide +kernel
def t206386 : CertTree := (.advance 8 10 t219540)
theorem t206386_ok : checkTreeNode 11 72 13 [3,2,0,11,1,8,0,4,6,7] [] [] t206386 = true := by
  dsimp only [t206386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219540_ok]
  decide +kernel
def t206385 : CertTree := (.conflictDup 4 6 8 10)
theorem t206385_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,11,4,6,7] [] [] t206385 = true := by
  decide +kernel
def t206384 : CertTree := (.conflictDup 0 3 7 10)
theorem t206384_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,11,4,6,7] [] [] t206384 = true := by
  decide +kernel
def t206383 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206383_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,11,4,6,7] [12] [] t206383 = true := by
  decide +kernel
def t206382 : CertTree := (.advance 8 10 t219539)
theorem t206382_ok : checkTreeNode 11 72 13 [3,2,0,8,1,11,0,4,6,7] [] [] t206382 = true := by
  dsimp only [t206382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219539_ok]
  decide +kernel
def t206381 : CertTree := (.conflictDup 5 7 7 9)
theorem t206381_ok : checkTreeNode 11 72 13 [3,2,8,0,1,12,4,7,9,6] [] [] t206381 = true := by
  decide +kernel
def t206380 : CertTree := (.conflictDup 1 4 7 10)
theorem t206380_ok : checkTreeNode 11 72 13 [3,2,8,12,1,0,4,7,9,6] [] [] t206380 = true := by
  decide +kernel
def t206379 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206379_ok : checkTreeNode 11 72 13 [3,2,8,0,1,0,4,7,9,6] [12] [] t206379 = true := by
  decide +kernel
def t181675 : CertTree := (.advance 6 8 t206391)
theorem t181675_ok : checkTreeNode 11 72 12 [3,2,0,9,1,0,8,4,7,6] [] [] t181675 = true := by
  dsimp only [t181675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206391_ok]
  decide +kernel
def t181674 : CertTree := (.branch false t206388 [(2,t206389),(5,t206390)])
theorem t181674_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,10,4,7,6] [] [] t181674 = true := by
  dsimp only [t181674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206388_ok,t206389_ok,t206390_ok]
  decide +kernel
def t181673 : CertTree := (.advance 7 9 t206387)
theorem t181673_ok : checkTreeNode 11 72 12 [3,2,0,9,1,0,7,4,8,6] [] [] t181673 = true := by
  dsimp only [t181673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206387_ok]
  decide +kernel
def t181672 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t181672_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,11,4,6,7] [] [] t181672 = true := by
  decide +kernel
def t181671 : CertTree := (.advance 3 5 t206386)
theorem t181671_ok : checkTreeNode 11 72 12 [3,2,0,11,1,8,0,4,6,7] [] [] t181671 = true := by
  dsimp only [t181671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206386_ok]
  decide +kernel
def t181670 : CertTree := (.conflictDup 1 3 8 10)
theorem t181670_ok : checkTreeNode 11 72 12 [3,2,11,0,1,8,0,4,6,7] [] [] t181670 = true := by
  decide +kernel
def t181669 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181669_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,0,4,6,7] [11] [] t181669 = true := by
  decide +kernel
def t181668 : CertTree := (.branch false t206383 [(2,t206384),(5,t206385)])
theorem t181668_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,11,4,6,7] [] [] t181668 = true := by
  dsimp only [t181668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206383_ok,t206384_ok,t206385_ok]
  decide +kernel
def t181667 : CertTree := (.advance 4 6 t206382)
theorem t181667_ok : checkTreeNode 11 72 12 [3,2,0,8,1,11,0,4,6,7] [] [] t181667 = true := by
  dsimp only [t181667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206382_ok]
  decide +kernel
def t181666 : CertTree := (.conflictDup 1 3 8 10)
theorem t181666_ok : checkTreeNode 11 72 12 [3,2,11,8,1,0,0,4,6,7] [] [] t181666 = true := by
  decide +kernel
def t181665 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t181665_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,0,4,6,7] [11] [] t181665 = true := by
  decide +kernel
def t181664 : CertTree := (.conflictDup 3 6 7 10)
theorem t181664_ok : checkTreeNode 11 72 12 [3,2,0,9,1,11,4,8,7,6] [] [] t181664 = true := by
  decide +kernel
def t181663 : CertTree := (.conflictDup 1 3 8 10)
theorem t181663_ok : checkTreeNode 11 72 12 [3,2,11,9,1,0,4,8,7,6] [] [] t181663 = true := by
  decide +kernel
def t181662 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181662_ok : checkTreeNode 11 72 12 [3,2,0,9,1,0,4,8,7,6] [11] [] t181662 = true := by
  decide +kernel
def t181661 : CertTree := (.branch false t206379 [(3,t206380),(5,t206381)])
theorem t181661_ok : checkTreeNode 11 72 12 [3,2,8,0,1,0,4,7,9,6] [] [] t181661 = true := by
  dsimp only [t181661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206379_ok,t206380_ok,t206381_ok]
  decide +kernel
def t148298 : CertTree := (.advance 7 9 t181675)
theorem t148298_ok : checkTreeNode 11 72 11 [3,2,0,9,1,0,8,4,7,6] [] [] t148298 = true := by
  dsimp only [t148298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181675_ok]
  decide +kernel
def t148297 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t148297_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,10,4,7,6] [] [] t148297 = true := by
  decide +kernel
def t148296 : CertTree := (.conflictDup 3 5 7 9)
theorem t148296_ok : checkTreeNode 11 72 11 [3,2,0,10,1,8,0,4,7,6] [] [] t148296 = true := by
  decide +kernel
def t148295 : CertTree := (.dual 2 [(1,p 0x839c2908)] [])
theorem t148295_ok : checkTreeNode 11 72 11 [3,2,10,0,1,8,0,4,7,6] [] [] t148295 = true := by
  decide +kernel
def t148294 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148294_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,0,4,7,6] [10] [] t148294 = true := by
  decide +kernel
def t148293 : CertTree := (.advance 7 9 t181674)
theorem t148293_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,10,4,7,6] [] [] t148293 = true := by
  dsimp only [t148293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181674_ok]
  decide +kernel
def t148292 : CertTree := (.conflictDup 4 6 7 9)
theorem t148292_ok : checkTreeNode 11 72 11 [3,2,0,8,1,10,0,4,7,6] [] [] t148292 = true := by
  decide +kernel
def t148291 : CertTree := (.dual 10000 [(3333,p 0x79a318a),(3334,p 0x1e318c)] [])
theorem t148291_ok : checkTreeNode 11 72 11 [3,2,10,8,1,0,0,4,7,6] [] [] t148291 = true := by
  decide +kernel
def t148290 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148290_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,0,4,7,6] [10] [] t148290 = true := by
  decide +kernel
def t148289 : CertTree := (.advance 6 8 t181673)
theorem t148289_ok : checkTreeNode 11 72 11 [3,2,0,9,1,0,7,4,8,6] [] [] t148289 = true := by
  dsimp only [t148289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181673_ok]
  decide +kernel
def t148288 : CertTree := (.dual 10005 [(556,p 0xf34618830c2),(555,p 0xd1c318818c2),(556,p 0xb1c318818c2)] [])
theorem t148288_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,10,4,9,6] [] [] t148288 = true := by
  decide +kernel
def t148287 : CertTree := (.dual 12 [(1,p 0xa92730939441c834618830c2)] [])
theorem t148287_ok : checkTreeNode 11 72 11 [3,2,0,10,1,7,0,4,9,6] [] [] t148287 = true := by
  decide +kernel
def t148286 : CertTree := (.conflictDup 0 3 8 10)
theorem t148286_ok : checkTreeNode 11 72 11 [3,2,10,0,1,7,0,4,9,6] [] [] t148286 = true := by
  decide +kernel
def t148285 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148285_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,0,4,9,6] [10] [] t148285 = true := by
  decide +kernel
def t148284 : CertTree := (.conflictDup 0 3 7 9)
theorem t148284_ok : checkTreeNode 11 72 11 [3,2,9,0,1,7,0,4,10,6] [] [] t148284 = true := by
  decide +kernel
def t148283 : CertTree := (.conflictDup 0 3 6 8)
theorem t148283_ok : checkTreeNode 11 72 11 [3,2,9,0,1,7,10,4,0,6] [] [] t148283 = true := by
  decide +kernel
def t148282 : CertTree := (.conflictDup 1 3 3 5)
theorem t148282_ok : checkTreeNode 11 72 11 [3,2,9,10,1,7,0,4,0,6] [] [] t148282 = true := by
  decide +kernel
def t148281 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148281_ok : checkTreeNode 11 72 11 [3,2,9,0,1,7,0,4,0,6] [10] [] t148281 = true := by
  decide +kernel
def t148280 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t148280_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,10,4,9,6] [] [] t148280 = true := by
  decide +kernel
def t148279 : CertTree := (.dual 12 [(1,p 0xa92730939441c834618830c2)] [])
theorem t148279_ok : checkTreeNode 11 72 11 [3,2,0,7,1,10,0,4,9,6] [] [] t148279 = true := by
  decide +kernel
def t148278 : CertTree := (.conflictDup 0 3 8 10)
theorem t148278_ok : checkTreeNode 11 72 11 [3,2,10,7,1,0,0,4,9,6] [] [] t148278 = true := by
  decide +kernel
def t148277 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148277_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,0,4,9,6] [10] [] t148277 = true := by
  decide +kernel
def t148276 : CertTree := (.branch false t181669 [(2,t181670),(3,t181671),(6,t181672)])
theorem t148276_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,0,4,6,7] [] [] t148276 = true := by
  dsimp only [t148276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181669_ok,t181670_ok,t181671_ok,t181672_ok]
  decide +kernel
def t148275 : CertTree := (.branch false t181665 [(2,t181666),(5,t181667),(6,t181668)])
theorem t148275_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,0,4,6,7] [] [] t148275 = true := by
  dsimp only [t148275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181665_ok,t181666_ok,t181667_ok,t181668_ok]
  decide +kernel
def t148274 : CertTree := (.branch false t181662 [(2,t181663),(5,t181664)])
theorem t148274_ok : checkTreeNode 11 72 11 [3,2,0,9,1,0,4,8,7,6] [] [] t148274 = true := by
  dsimp only [t148274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181662_ok,t181663_ok,t181664_ok]
  decide +kernel
def t148273 : CertTree := (.conflictDup 4 7 7 9)
theorem t148273_ok : checkTreeNode 11 72 11 [3,2,9,0,1,10,4,8,7,6] [] [] t148273 = true := by
  decide +kernel
def t148272 : CertTree := (.conflictDup 1 4 7 10)
theorem t148272_ok : checkTreeNode 11 72 11 [3,2,9,10,1,0,4,8,7,6] [] [] t148272 = true := by
  decide +kernel
def t148271 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t148271_ok : checkTreeNode 11 72 11 [3,2,9,0,1,0,4,8,7,6] [10] [] t148271 = true := by
  decide +kernel
def t148270 : CertTree := (.advance 6 8 t181661)
theorem t148270_ok : checkTreeNode 11 72 11 [3,2,8,0,1,0,4,7,9,6] [] [] t148270 = true := by
  dsimp only [t148270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181661_ok]
  decide +kernel
def t148269 : CertTree := (.conflictDup 6 8 8 10)
theorem t148269_ok : checkTreeNode 11 72 11 [3,2,7,0,1,0,4,10,8,6] [] [] t148269 = true := by
  decide +kernel
def t148268 : CertTree := (.conflictDup 5 7 8 10)
theorem t148268_ok : checkTreeNode 11 72 11 [3,2,7,0,1,10,4,0,8,6] [] [] t148268 = true := by
  decide +kernel
def t148267 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t148267_ok : checkTreeNode 11 72 11 [3,2,7,10,1,0,4,0,8,6] [] [] t148267 = true := by
  decide +kernel
def t148266 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148266_ok : checkTreeNode 11 72 11 [3,2,7,0,1,0,4,0,8,6] [10] [] t148266 = true := by
  decide +kernel
def t108979 : CertTree := (.conflictDup 5 7 7 10)
theorem t108979_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,8,4,7,6] [] [] t108979 = true := by
  decide +kernel
def t108978 : CertTree := (.advance 3 5 t148298)
theorem t108978_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,8,4,7,6] [] [] t108978 = true := by
  dsimp only [t108978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148298_ok]
  decide +kernel
def t108977 : CertTree := (.conflictDup 1 3 7 9)
theorem t108977_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,8,4,7,6] [] [] t108977 = true := by
  decide +kernel
def t108976 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108976_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,8,4,7,6] [9] [] t108976 = true := by
  decide +kernel
def t108975 : CertTree := (.branch false t148294 [(2,t148295),(3,t148296),(6,t148297)])
theorem t108975_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,0,4,7,6] [] [] t108975 = true := by
  dsimp only [t108975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148294_ok,t148295_ok,t148296_ok,t148297_ok]
  decide +kernel
def t108974 : CertTree := (.branch false t148290 [(2,t148291),(5,t148292),(6,t148293)])
theorem t108974_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,0,4,7,6] [] [] t108974 = true := by
  dsimp only [t108974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148290_ok,t148291_ok,t148292_ok,t148293_ok]
  decide +kernel
def t108973 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t108973_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,7,4,8,6] [] [] t108973 = true := by
  decide +kernel
def t108972 : CertTree := (.advance 3 5 t148289)
theorem t108972_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,7,4,8,6] [] [] t108972 = true := by
  dsimp only [t108972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148289_ok]
  decide +kernel
def t108971 : CertTree := (.conflictDup 0 3 8 10)
theorem t108971_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,7,4,8,6] [] [] t108971 = true := by
  decide +kernel
def t108970 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108970_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,7,4,8,6] [9] [] t108970 = true := by
  decide +kernel
def t108969 : CertTree := (.conflictDup 0 3 7 9)
theorem t108969_ok : checkTreeNode 11 72 10 [3,2,8,0,1,0,7,4,9,6] [] [] t108969 = true := by
  decide +kernel
def t108968 : CertTree := (.conflictDup 1 3 4 6)
theorem t108968_ok : checkTreeNode 11 72 10 [3,2,8,0,1,9,7,4,0,6] [] [] t108968 = true := by
  decide +kernel
def t108967 : CertTree := (.conflictDup 1 3 3 5)
theorem t108967_ok : checkTreeNode 11 72 10 [3,2,8,9,1,0,7,4,0,6] [] [] t108967 = true := by
  decide +kernel
def t108966 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108966_ok : checkTreeNode 11 72 10 [3,2,8,0,1,0,7,4,0,6] [9] [] t108966 = true := by
  decide +kernel
def t108965 : CertTree := (.branch false t148285 [(2,t148286),(3,t148287),(6,t148288)])
theorem t108965_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,0,4,9,6] [] [] t108965 = true := by
  dsimp only [t108965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148285_ok,t148286_ok,t148287_ok,t148288_ok]
  decide +kernel
def t108964 : CertTree := (.dual 9998 [(571,p 0x54a4a0524e292614928f34618830c2),(858,p 0xa94940d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t108964_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,9,4,0,6] [] [] t108964 = true := by
  decide +kernel
def t108963 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t108963_ok : checkTreeNode 11 72 10 [3,2,0,9,1,7,0,4,0,6] [] [] t108963 = true := by
  decide +kernel
def t108962 : CertTree := (.branch false t148281 [(3,t148282),(6,t148283),(8,t148284)])
theorem t108962_ok : checkTreeNode 11 72 10 [3,2,9,0,1,7,0,4,0,6] [] [] t108962 = true := by
  dsimp only [t108962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148281_ok,t148282_ok,t148283_ok,t148284_ok]
  decide +kernel
def t108961 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t108961_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,0,4,0,6] [9] [] t108961 = true := by
  decide +kernel
def t108960 : CertTree := (.branch false t148277 [(2,t148278),(5,t148279),(6,t148280)])
theorem t108960_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,0,4,9,6] [] [] t108960 = true := by
  dsimp only [t108960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148277_ok,t148278_ok,t148279_ok,t148280_ok]
  decide +kernel
def t108959 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t108959_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,9,4,0,6] [] [] t108959 = true := by
  decide +kernel
def t108958 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t108958_ok : checkTreeNode 11 72 10 [3,2,0,7,1,9,0,4,0,6] [] [] t108958 = true := by
  decide +kernel
def t108957 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t108957_ok : checkTreeNode 11 72 10 [3,2,9,7,1,0,0,4,0,6] [] [] t108957 = true := by
  decide +kernel
def t108956 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t108956_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,0,4,0,6] [9] [] t108956 = true := by
  decide +kernel
def t108955 : CertTree := (.conflictDup 5 7 7 10)
theorem t108955_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,8,4,6,7] [] [] t108955 = true := by
  decide +kernel
def t108954 : CertTree := (.conflictDup 3 5 7 9)
theorem t108954_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,8,4,6,7] [] [] t108954 = true := by
  decide +kernel
def t108953 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t108953_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,8,4,6,7] [] [] t108953 = true := by
  decide +kernel
def t108952 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108952_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,8,4,6,7] [9] [] t108952 = true := by
  decide +kernel
def t108951 : CertTree := (.advance 7 9 t148276)
theorem t108951_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,0,4,6,7] [] [] t108951 = true := by
  dsimp only [t108951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148276_ok]
  decide +kernel
def t108950 : CertTree := (.advance 7 9 t148275)
theorem t108950_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,0,4,6,7] [] [] t108950 = true := by
  dsimp only [t108950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148275_ok]
  decide +kernel
def t108949 : CertTree := (.conflictDup 5 7 8 10)
theorem t108949_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,4,8,7,6] [] [] t108949 = true := by
  decide +kernel
def t108948 : CertTree := (.advance 3 5 t148274)
theorem t108948_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,4,8,7,6] [] [] t108948 = true := by
  dsimp only [t108948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148274_ok]
  decide +kernel
def t108947 : CertTree := (.branch false t148271 [(3,t148272),(5,t148273)])
theorem t108947_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,4,8,7,6] [] [] t108947 = true := by
  dsimp only [t108947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148271_ok,t148272_ok,t148273_ok]
  decide +kernel
def t108946 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108946_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,4,8,7,6] [9] [] t108946 = true := by
  decide +kernel
def t108945 : CertTree := (.conflictDup 4 7 8 10)
theorem t108945_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,4,7,8,6] [] [] t108945 = true := by
  decide +kernel
def t108944 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t108944_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,4,7,8,6] [] [] t108944 = true := by
  decide +kernel
def t108943 : CertTree := (.conflictDup 0 3 8 10)
theorem t108943_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,4,7,8,6] [] [] t108943 = true := by
  decide +kernel
def t108942 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108942_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,4,7,8,6] [9] [] t108942 = true := by
  decide +kernel
def t108941 : CertTree := (.advance 1 3 t148270)
theorem t108941_ok : checkTreeNode 11 72 10 [3,2,8,0,1,0,4,7,9,6] [] [] t108941 = true := by
  dsimp only [t108941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148270_ok]
  decide +kernel
def t108940 : CertTree := (.conflictDup 0 3 5 7)
theorem t108940_ok : checkTreeNode 11 72 10 [3,2,8,0,1,9,4,7,0,6] [] [] t108940 = true := by
  decide +kernel
def t108939 : CertTree := (.conflictDup 1 3 3 5)
theorem t108939_ok : checkTreeNode 11 72 10 [3,2,8,9,1,0,4,7,0,6] [] [] t108939 = true := by
  decide +kernel
def t108938 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108938_ok : checkTreeNode 11 72 10 [3,2,8,0,1,0,4,7,0,6] [9] [] t108938 = true := by
  decide +kernel
def t108937 : CertTree := (.branch false t148266 [(3,t148267),(5,t148268),(7,t148269)])
theorem t108937_ok : checkTreeNode 11 72 10 [3,2,7,0,1,0,4,0,8,6] [] [] t108937 = true := by
  dsimp only [t108937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148266_ok,t148267_ok,t148268_ok,t148269_ok]
  decide +kernel
def t108936 : CertTree := (.conflictDup 5 7 8 10)
theorem t108936_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,4,8,6,7] [] [] t108936 = true := by
  decide +kernel
def t108935 : CertTree := (.dual 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] [])
theorem t108935_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,4,8,6,7] [] [] t108935 = true := by
  decide +kernel
def t108934 : CertTree := (.conflictDup 0 3 7 9)
theorem t108934_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,4,8,6,7] [] [] t108934 = true := by
  decide +kernel
def t108933 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108933_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,4,8,6,7] [9] [] t108933 = true := by
  decide +kernel
def t69435 : CertTree := (.branch false t108976 [(2,t108977),(3,t108978),(5,t108979)])
theorem t69435_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,8,4,7,6] [] [] t69435 = true := by
  dsimp only [t69435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108976_ok,t108977_ok,t108978_ok,t108979_ok]
  decide +kernel
def t69434 : CertTree := (.advance 4 6 t108975)
theorem t69434_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,0,4,7,6] [] [] t69434 = true := by
  dsimp only [t69434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108975_ok]
  decide +kernel
def t69433 : CertTree := (.advance 3 5 t108974)
theorem t69433_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,0,4,7,6] [] [] t69433 = true := by
  dsimp only [t69433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108974_ok]
  decide +kernel
def t69432 : CertTree := (.conflictDup 0 3 8 10)
theorem t69432_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,0,4,7,6] [] [] t69432 = true := by
  decide +kernel
def t69431 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69431_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,0,4,7,6] [8] [] t69431 = true := by
  decide +kernel
def t69430 : CertTree := (.branch false t108970 [(2,t108971),(3,t108972),(5,t108973)])
theorem t69430_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,7,4,8,6] [] [] t69430 = true := by
  dsimp only [t69430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108970_ok,t108971_ok,t108972_ok,t108973_ok]
  decide +kernel
def t69429 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614929134518828c2),(715,p 0xa94940b1c318818c2)] [])
theorem t69429_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,7,4,0,6] [] [] t69429 = true := by
  decide +kernel
def t69428 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69428_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,7,4,0,6] [] [] t69428 = true := by
  decide +kernel
def t69427 : CertTree := (.branch false t108966 [(3,t108967),(5,t108968),(8,t108969)])
theorem t69427_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,7,4,0,6] [] [] t69427 = true := by
  dsimp only [t69427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108966_ok,t108967_ok,t108968_ok,t108969_ok]
  decide +kernel
def t69426 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69426_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,7,4,0,6] [8] [] t69426 = true := by
  decide +kernel
def t69425 : CertTree := (.branch false t108961 [(2,t108962),(3,t108963),(6,t108964),(8,t108965)])
theorem t69425_ok : checkTreeNode 11 72 9 [3,2,0,0,1,7,0,4,0,6] [] [] t69425 = true := by
  dsimp only [t69425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108961_ok,t108962_ok,t108963_ok,t108964_ok,t108965_ok]
  decide +kernel
def t69424 : CertTree := (.branch false t108956 [(2,t108957),(5,t108958),(6,t108959),(8,t108960)])
theorem t69424_ok : checkTreeNode 11 72 9 [3,2,0,7,1,0,0,4,0,6] [] [] t69424 = true := by
  dsimp only [t69424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108956_ok,t108957_ok,t108958_ok,t108959_ok,t108960_ok]
  decide +kernel
def t69423 : CertTree := (.conflictDup 0 3 7 9)
theorem t69423_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,0,4,8,6] [] [] t69423 = true := by
  decide +kernel
def t69422 : CertTree := (.conflictDup 0 3 6 8)
theorem t69422_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,8,4,0,6] [] [] t69422 = true := by
  decide +kernel
def t69421 : CertTree := (.conflictDup 1 3 4 6)
theorem t69421_ok : checkTreeNode 11 72 9 [3,2,7,0,1,8,0,4,0,6] [] [] t69421 = true := by
  decide +kernel
def t69420 : CertTree := (.conflictDup 1 3 3 5)
theorem t69420_ok : checkTreeNode 11 72 9 [3,2,7,8,1,0,0,4,0,6] [] [] t69420 = true := by
  decide +kernel
def t69419 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69419_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,0,4,0,6] [8] [] t69419 = true := by
  decide +kernel
def t69418 : CertTree := (.branch false t108952 [(2,t108953),(3,t108954),(5,t108955)])
theorem t69418_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,8,4,6,7] [] [] t69418 = true := by
  dsimp only [t69418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108952_ok,t108953_ok,t108954_ok,t108955_ok]
  decide +kernel
def t69417 : CertTree := (.advance 4 6 t108951)
theorem t69417_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,0,4,6,7] [] [] t69417 = true := by
  dsimp only [t69417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108951_ok]
  decide +kernel
def t69416 : CertTree := (.advance 3 5 t108950)
theorem t69416_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,0,4,6,7] [] [] t69416 = true := by
  dsimp only [t69416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108950_ok]
  decide +kernel
def t69415 : CertTree := (.conflictDup 0 3 8 10)
theorem t69415_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,0,4,6,7] [] [] t69415 = true := by
  decide +kernel
def t69414 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69414_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,0,4,6,7] [8] [] t69414 = true := by
  decide +kernel
def t69413 : CertTree := (.branch false t108946 [(2,t108947),(3,t108948),(5,t108949)])
theorem t69413_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,4,8,7,6] [] [] t69413 = true := by
  dsimp only [t69413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108946_ok,t108947_ok,t108948_ok,t108949_ok]
  decide +kernel
def t69412 : CertTree := (.conflictDup 4 7 8 10)
theorem t69412_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,4,0,7,6] [] [] t69412 = true := by
  decide +kernel
def t69411 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t69411_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,4,0,7,6] [] [] t69411 = true := by
  decide +kernel
def t69410 : CertTree := (.conflictDup 0 3 8 10)
theorem t69410_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,4,0,7,6] [] [] t69410 = true := by
  decide +kernel
def t69409 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69409_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,4,0,7,6] [8] [] t69409 = true := by
  decide +kernel
def t69408 : CertTree := (.branch false t108942 [(2,t108943),(3,t108944),(5,t108945)])
theorem t69408_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,4,7,8,6] [] [] t69408 = true := by
  dsimp only [t69408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108942_ok,t108943_ok,t108944_ok,t108945_ok]
  decide +kernel
def t69407 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t69407_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,4,7,0,6] [] [] t69407 = true := by
  decide +kernel
def t69406 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69406_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,4,7,0,6] [] [] t69406 = true := by
  decide +kernel
def t69405 : CertTree := (.branch false t108938 [(3,t108939),(5,t108940),(8,t108941)])
theorem t69405_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,4,7,0,6] [] [] t69405 = true := by
  dsimp only [t69405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108938_ok,t108939_ok,t108940_ok,t108941_ok]
  decide +kernel
def t69404 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69404_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,4,7,0,6] [8] [] t69404 = true := by
  decide +kernel
def t69403 : CertTree := (.advance 1 3 t108937)
theorem t69403_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,4,0,8,6] [] [] t69403 = true := by
  dsimp only [t69403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108937_ok]
  decide +kernel
def t69402 : CertTree := (.conflictDup 0 3 6 8)
theorem t69402_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,4,8,0,6] [] [] t69402 = true := by
  decide +kernel
def t69401 : CertTree := (.conflictDup 0 3 5 7)
theorem t69401_ok : checkTreeNode 11 72 9 [3,2,7,0,1,8,4,0,0,6] [] [] t69401 = true := by
  decide +kernel
def t69400 : CertTree := (.conflictDup 1 3 3 5)
theorem t69400_ok : checkTreeNode 11 72 9 [3,2,7,8,1,0,4,0,0,6] [] [] t69400 = true := by
  decide +kernel
def t69399 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69399_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,4,0,0,6] [8] [] t69399 = true := by
  decide +kernel
def t69398 : CertTree := (.branch false t108933 [(2,t108934),(3,t108935),(5,t108936)])
theorem t69398_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,4,8,6,7] [] [] t69398 = true := by
  dsimp only [t69398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108933_ok,t108934_ok,t108935_ok,t108936_ok]
  decide +kernel
def t69397 : CertTree := (.conflictDup 4 7 8 10)
theorem t69397_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,4,0,6,7] [] [] t69397 = true := by
  decide +kernel
def t69396 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t69396_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,4,0,6,7] [] [] t69396 = true := by
  decide +kernel
def t69395 : CertTree := (.conflictDup 0 3 8 10)
theorem t69395_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,4,0,6,7] [] [] t69395 = true := by
  decide +kernel
def t69394 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69394_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,4,0,6,7] [8] [] t69394 = true := by
  decide +kernel
def t37619 : CertTree := (.branch false t69431 [(2,t69432),(3,t69433),(5,t69434),(6,t69435)])
theorem t37619_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,4,7,6] [] [] t37619 = true := by
  dsimp only [t37619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69431_ok,t69432_ok,t69433_ok,t69434_ok,t69435_ok]
  decide +kernel
def t37618 : CertTree := (.branch false t69426 [(2,t69427),(3,t69428),(5,t69429),(8,t69430)])
theorem t37618_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,7,4,0,6] [] [] t37618 = true := by
  dsimp only [t37618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69426_ok,t69427_ok,t69428_ok,t69429_ok,t69430_ok]
  decide +kernel
def t37617 : CertTree := (.advance 4 6 t69425)
theorem t37617_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,0,4,0,6] [] [] t37617 = true := by
  dsimp only [t37617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69425_ok]
  decide +kernel
def t37616 : CertTree := (.advance 3 5 t69424)
theorem t37616_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,0,4,0,6] [] [] t37616 = true := by
  dsimp only [t37616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69424_ok]
  decide +kernel
def t37615 : CertTree := (.branch false t69419 [(3,t69420),(5,t69421),(6,t69422),(8,t69423)])
theorem t37615_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,0,4,0,6] [] [] t37615 = true := by
  dsimp only [t37615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69419_ok,t69420_ok,t69421_ok,t69422_ok,t69423_ok]
  decide +kernel
def t37614 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t37614_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,4,0,6] [7] [] t37614 = true := by
  decide +kernel
def t37613 : CertTree := (.branch false t69414 [(2,t69415),(3,t69416),(5,t69417),(6,t69418)])
theorem t37613_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,4,6,7] [] [] t37613 = true := by
  dsimp only [t37613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69414_ok,t69415_ok,t69416_ok,t69417_ok,t69418_ok]
  decide +kernel
def t37612 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t37612_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,7,4,6,0] [] [] t37612 = true := by
  decide +kernel
def t37611 : CertTree := (.dual 10 [(1,p 0x15294914a41524e612728d34518828c2),(6,p 0x5294)] [])
theorem t37611_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,0,4,6,0] [] [] t37611 = true := by
  decide +kernel
def t37610 : CertTree := (.dual 3333 [(272,p 0x15294914a4154c9314398834518828c2),(68,p 0x15294914a4133c731431882c518828c2),(2041,p 0x5294)] [])
theorem t37610_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,0,4,6,0] [] [] t37610 = true := by
  decide +kernel
def t37609 : CertTree := (.dual 10001 [(667,p 0x15294914a41544831468a41852082902),(666,p 0xa94a48a52099e398a2c520c2904),(1334,p 0x54a52479a318a),(666,p 0x5294)] [])
theorem t37609_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,0,4,6,0] [] [] t37609 = true := by
  decide +kernel
def t37608 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t37608_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,4,6,0] [7] [] t37608 = true := by
  decide +kernel
def t37607 : CertTree := (.branch false t69409 [(2,t69410),(3,t69411),(5,t69412),(7,t69413)])
theorem t37607_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,4,0,7,6] [] [] t37607 = true := by
  dsimp only [t37607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69409_ok,t69410_ok,t69411_ok,t69412_ok,t69413_ok]
  decide +kernel
def t37606 : CertTree := (.branch false t69404 [(2,t69405),(3,t69406),(5,t69407),(8,t69408)])
theorem t37606_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,4,7,0,6] [] [] t37606 = true := by
  dsimp only [t37606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69404_ok,t69405_ok,t69406_ok,t69407_ok,t69408_ok]
  decide +kernel
def t37605 : CertTree := (.dual 9998 [(526,p 0xaaa520e29061482913c618830c2),(1053,p 0x2a990838b1c318818c2),(1579,p 0x4a52)] [])
theorem t37605_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,4,0,0,6] [] [] t37605 = true := by
  decide +kernel
def t37604 : CertTree := (.dual 9999 [(370,p 0xaaa520e4c931441882c518828c2),(741,p 0xaaa520e44831439882c518828c2),(2593,p 0x4a52)] [])
theorem t37604_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,4,0,0,6] [] [] t37604 = true := by
  decide +kernel
def t37603 : CertTree := (.branch false t69399 [(3,t69400),(5,t69401),(7,t69402),(8,t69403)])
theorem t37603_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,4,0,0,6] [] [] t37603 = true := by
  dsimp only [t37603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69399_ok,t69400_ok,t69401_ok,t69402_ok,t69403_ok]
  decide +kernel
def t37602 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t37602_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,4,0,0,6] [7] [] t37602 = true := by
  decide +kernel
def t37601 : CertTree := (.branch false t69394 [(2,t69395),(3,t69396),(5,t69397),(7,t69398)])
theorem t37601_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,4,0,6,7] [] [] t37601 = true := by
  dsimp only [t37601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69394_ok,t69395_ok,t69396_ok,t69397_ok,t69398_ok]
  decide +kernel
def t37600 : CertTree := (.dual 10001 [(714,p 0x15294914a40a51c992628f2c518828c2),(715,p 0x15294914a40a51c78e628b2c318818c2)] [])
theorem t37600_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,4,7,6,0] [] [] t37600 = true := by
  decide +kernel
def t37599 : CertTree := (.dual 10000 [(909,p 0x1529492a520e250612828f34518828c2),(303,p 0x15294926420e1c318818c2),(5758,p 0x5294)] [])
theorem t37599_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,4,0,6,0] [] [] t37599 = true := by
  decide +kernel
def t37598 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2),(5778,p 0x5294)] [])
theorem t37598_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,4,0,6,0] [] [] t37598 = true := by
  decide +kernel
def t37597 : CertTree := (.dual 11 [(1,p 0x1529492a520e44831468a41852082902),(1,p 0x15294926420e3c73142908)] [])
theorem t37597_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,4,0,6,0] [] [] t37597 = true := by
  decide +kernel
def t37596 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37596_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,4,0,6,0] [7] [] t37596 = true := by
  decide +kernel
def t17654 : CertTree := (.branch false t37614 [(2,t37615),(3,t37616),(5,t37617),(6,t37618),(8,t37619)])
theorem t17654_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,0,4,0,6] [] [] t17654 = true := by
  dsimp only [t17654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37614_ok,t37615_ok,t37616_ok,t37617_ok,t37618_ok,t37619_ok]
  decide +kernel
def t17653 : CertTree := (.branch false t37608 [(2,t37609),(3,t37610),(5,t37611),(6,t37612),(9,t37613)])
theorem t17653_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,0,4,6,0] [] [] t17653 = true := by
  dsimp only [t17653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37608_ok,t37609_ok,t37610_ok,t37611_ok,t37612_ok,t37613_ok]
  decide +kernel
def t17652 : CertTree := (.dual 16 [(1,p 0x2aa94940a49c992628f2c518828c2),(1,p 0x2aa94940a49c890628b2c518818c2),(2,p 0x2a4a52)] [])
theorem t17652_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,6,4,0,0] [] [] t17652 = true := by
  decide +kernel
def t17651 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729134618830c2),(1429,p 0x5494a418c6),(4286,p 0x5294)] [])
theorem t17651_ok : checkTreeNode 11 72 7 [3,2,0,0,1,6,0,4,0,0] [] [] t17651 = true := by
  decide +kernel
def t17650 : CertTree := (.dual 10002 [(526,p 0x2aa9494154c8314418834618830c2),(527,p 0x2aa94941544731431882c418820c2),(3158,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t17650_ok : checkTreeNode 11 72 7 [3,2,0,6,1,0,0,4,0,0] [] [] t17650 = true := by
  decide +kernel
def t17649 : CertTree := (.dual 10000 [(769,p 0x2aa94941544831468a41852082902),(1539,p 0x2aa9294113463142908),(769,p 0x5494a479a318a)] [])
theorem t17649_ok : checkTreeNode 11 72 7 [3,2,6,0,1,0,0,4,0,0] [] [] t17649 = true := by
  decide +kernel
def t17648 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t17648_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,0,4,0,0] [6] [] t17648 = true := by
  decide +kernel
def t17647 : CertTree := (.branch false t37602 [(2,t37603),(3,t37604),(5,t37605),(7,t37606),(8,t37607)])
theorem t17647_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,4,0,0,6] [] [] t17647 = true := by
  dsimp only [t17647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37602_ok,t37603_ok,t37604_ok,t37605_ok,t37606_ok,t37607_ok]
  decide +kernel
def t17646 : CertTree := (.branch false t37596 [(2,t37597),(3,t37598),(5,t37599),(7,t37600),(9,t37601)])
theorem t17646_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,4,0,6,0] [] [] t17646 = true := by
  dsimp only [t17646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37596_ok,t37597_ok,t37598_ok,t37599_ok,t37600_ok,t37601_ok]
  decide +kernel
def t17645 : CertTree := (.dual 16 [(1,p 0x2aa94940a49c992628f2c518828c2),(1,p 0x2aa94940a49c890628b2c518818c2),(2,p 0x2a4a52)] [])
theorem t17645_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,4,6,0,0] [] [] t17645 = true := by
  decide +kernel
def t17644 : CertTree := (.dual 9999 [(588,p 0x2aaaa520e29061482913c718838c2),(392,p 0x2aaa2420e1c318818c2),(589,p 0x2a9a2420e),(392,p 0xaa64210),(4706,p 0x5294)] [])
theorem t17644_ok : checkTreeNode 11 72 7 [3,2,0,0,1,6,4,0,0,0] [] [] t17644 = true := by
  decide +kernel
def t17643 : CertTree := (.dual 9999 [(667,p 0x2aaaa520e4c731439882c518820c2),(666,p 0x2aaaa520e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t17643_ok : checkTreeNode 11 72 7 [3,2,0,6,1,0,4,0,0,0] [] [] t17643 = true := by
  decide +kernel
def t17642 : CertTree := (.dual 11 [(1,p 0x2aaaa520e44831468a41852082902),(1,p 0x2aaa6420e3c73142908),(2,p 0x2a4a52)] [])
theorem t17642_ok : checkTreeNode 11 72 7 [3,2,6,0,1,0,4,0,0,0] [] [] t17642 = true := by
  decide +kernel
def t17641 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t17641_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,4,0,0,0] [6] [] t17641 = true := by
  decide +kernel
def t6255 : CertTree := (.branch false t17648 [(2,t17649),(3,t17650),(5,t17651),(6,t17652),(8,t17653),(9,t17654)])
theorem t6255_ok : checkTreeNode 11 72 6 [3,2,0,0,1,0,0,4,0,0] [] [] t6255 = true := by
  dsimp only [t6255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17648_ok,t17649_ok,t17650_ok,t17651_ok,t17652_ok,t17653_ok,t17654_ok]
  decide +kernel
def t6254 : CertTree := (.branch false t17641 [(2,t17642),(3,t17643),(5,t17644),(7,t17645),(8,t17646),(9,t17647)])
theorem t6254_ok : checkTreeNode 11 72 6 [3,2,0,0,1,0,4,0,0,0] [] [] t6254 = true := by
  dsimp only [t6254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17641_ok,t17642_ok,t17643_ok,t17644_ok,t17645_ok,t17646_ok,t17647_ok]
  decide +kernel
def t1738 : CertTree := (.advance 0 2 t6255)
theorem t1738_ok : checkTreeNode 11 72 5 [3,2,0,0,1,0,0,4,0,0] [] [] t1738 = true := by
  dsimp only [t1738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6255_ok]
  decide +kernel
def t1737 : CertTree := (.advance 0 2 t6254)
theorem t1737_ok : checkTreeNode 11 72 5 [3,2,0,0,1,0,4,0,0,0] [] [] t1737 = true := by
  dsimp only [t1737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6254_ok]
  decide +kernel
end Pure11L72
