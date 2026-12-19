import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189007 : CertTree := (.conflictDup 6 8 8 11)
theorem t189007_ok : checkTreeNode 12 85 14 [1,7,12,11,3,0,2,13,6,4,5] [] [] t189007 = true := by
  decide +kernel
def t189006 : CertTree := (.conflictDup 5 7 8 11)
theorem t189006_ok : checkTreeNode 12 85 14 [1,7,12,11,3,13,2,0,6,4,5] [] [] t189006 = true := by
  decide +kernel
def t189005 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t189005_ok : checkTreeNode 12 85 14 [1,7,12,11,3,0,2,0,6,4,5] [13] [] t189005 = true := by
  decide +kernel
def t162405 : CertTree := (.conflictDup 3 5 6 8)
theorem t162405_ok : checkTreeNode 12 85 13 [1,7,0,11,3,0,2,12,6,4,5] [] [] t162405 = true := by
  decide +kernel
def t162404 : CertTree := (.conflictDup 4 6 8 11)
theorem t162404_ok : checkTreeNode 12 85 13 [1,7,0,11,3,12,2,0,6,4,5] [] [] t162404 = true := by
  decide +kernel
def t162403 : CertTree := (.branch false t189005 [(5,t189006),(7,t189007)])
theorem t162403_ok : checkTreeNode 12 85 13 [1,7,12,11,3,0,2,0,6,4,5] [] [] t162403 = true := by
  dsimp only [t162403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189005_ok,t189006_ok,t189007_ok]
  decide +kernel
def t162402 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162402_ok : checkTreeNode 12 85 13 [1,7,0,11,3,0,2,0,6,4,5] [12] [] t162402 = true := by
  decide +kernel
def t162401 : CertTree := (.conflictDup 1 3 7 9)
theorem t162401_ok : checkTreeNode 12 85 13 [1,7,11,0,3,0,2,12,6,4,5] [] [] t162401 = true := by
  decide +kernel
def t162400 : CertTree := (.conflictDup 4 6 8 11)
theorem t162400_ok : checkTreeNode 12 85 13 [1,7,11,0,3,12,2,0,6,4,5] [] [] t162400 = true := by
  decide +kernel
def t162399 : CertTree := (.conflictDup 3 5 8 11)
theorem t162399_ok : checkTreeNode 12 85 13 [1,7,11,12,3,0,2,0,6,4,5] [] [] t162399 = true := by
  decide +kernel
def t162398 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t162398_ok : checkTreeNode 12 85 13 [1,7,11,0,3,0,2,0,6,4,5] [12] [] t162398 = true := by
  decide +kernel
def t124434 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124434_ok : checkTreeNode 12 85 12 [1,7,0,0,3,0,2,11,6,4,5] [] [] t124434 = true := by
  decide +kernel
def t124433 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t124433_ok : checkTreeNode 12 85 12 [1,7,0,0,3,11,2,0,6,4,5] [] [] t124433 = true := by
  decide +kernel
def t124432 : CertTree := (.branch false t162402 [(2,t162403),(5,t162404),(7,t162405)])
theorem t124432_ok : checkTreeNode 12 85 12 [1,7,0,11,3,0,2,0,6,4,5] [] [] t124432 = true := by
  dsimp only [t124432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162402_ok,t162403_ok,t162404_ok,t162405_ok]
  decide +kernel
def t124431 : CertTree := (.branch false t162398 [(3,t162399),(5,t162400),(7,t162401)])
theorem t124431_ok : checkTreeNode 12 85 12 [1,7,11,0,3,0,2,0,6,4,5] [] [] t124431 = true := by
  dsimp only [t124431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162398_ok,t162399_ok,t162400_ok,t162401_ok]
  decide +kernel
def t124430 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t124430_ok : checkTreeNode 12 85 12 [1,7,0,0,3,0,2,0,6,4,5] [11] [] t124430 = true := by
  decide +kernel
def t124429 : CertTree := (.conflictDup 3 5 6 8)
theorem t124429_ok : checkTreeNode 12 85 12 [1,6,0,10,3,0,2,11,8,4,5] [] [] t124429 = true := by
  decide +kernel
def t124428 : CertTree := (.conflictDup 3 5 5 7)
theorem t124428_ok : checkTreeNode 12 85 12 [1,6,0,10,3,11,2,0,8,4,5] [] [] t124428 = true := by
  decide +kernel
def t124427 : CertTree := (.conflictDup 1 3 8 11)
theorem t124427_ok : checkTreeNode 12 85 12 [1,6,11,10,3,0,2,0,8,4,5] [] [] t124427 = true := by
  decide +kernel
def t124426 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124426_ok : checkTreeNode 12 85 12 [1,6,0,10,3,0,2,0,8,4,5] [11] [] t124426 = true := by
  decide +kernel
def t124425 : CertTree := (.conflictDup 0 3 8 10)
theorem t124425_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,2,10,11,4,5] [] [] t124425 = true := by
  decide +kernel
def t124424 : CertTree := (.conflictDup 1 3 4 6)
theorem t124424_ok : checkTreeNode 12 85 12 [1,6,8,0,3,11,2,10,0,4,5] [] [] t124424 = true := by
  decide +kernel
def t124423 : CertTree := (.conflictDup 1 3 3 5)
theorem t124423_ok : checkTreeNode 12 85 12 [1,6,8,11,3,0,2,10,0,4,5] [] [] t124423 = true := by
  decide +kernel
def t124422 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t124422_ok : checkTreeNode 12 85 12 [1,6,8,0,3,0,2,10,0,4,5] [11] [] t124422 = true := by
  decide +kernel
def t87447 : CertTree := (.branch false t124430 [(2,t124431),(3,t124432),(5,t124433),(7,t124434)])
theorem t87447_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,2,0,6,4,5] [] [] t87447 = true := by
  dsimp only [t87447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124430_ok,t124431_ok,t124432_ok,t124433_ok,t124434_ok]
  decide +kernel
def t87446 : CertTree := (.conflictDup 0 3 8 10)
theorem t87446_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,2,0,10,4,5] [] [] t87446 = true := by
  decide +kernel
def t87445 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e44831478a41852082902),(91,p 0x172d2814939120c5162906),(545,p 0x52523c73142108)] [])
theorem t87445_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,2,10,0,4,5] [] [] t87445 = true := by
  decide +kernel
def t87444 : CertTree := (.conflictDup 1 3 4 6)
theorem t87444_ok : checkTreeNode 12 85 11 [1,7,6,0,3,10,2,0,0,4,5] [] [] t87444 = true := by
  decide +kernel
def t87443 : CertTree := (.conflictDup 1 3 3 5)
theorem t87443_ok : checkTreeNode 12 85 11 [1,7,6,10,3,0,2,0,0,4,5] [] [] t87443 = true := by
  decide +kernel
def t87442 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87442_ok : checkTreeNode 12 85 11 [1,7,6,0,3,0,2,0,0,4,5] [10] [] t87442 = true := by
  decide +kernel
def t87441 : CertTree := (.conflictDup 6 8 8 10)
theorem t87441_ok : checkTreeNode 12 85 11 [1,6,0,0,3,0,2,10,8,4,5] [] [] t87441 = true := by
  decide +kernel
def t87440 : CertTree := (.conflictDup 5 7 8 10)
theorem t87440_ok : checkTreeNode 12 85 11 [1,6,0,0,3,10,2,0,8,4,5] [] [] t87440 = true := by
  decide +kernel
def t87439 : CertTree := (.branch false t124426 [(2,t124427),(5,t124428),(7,t124429)])
theorem t87439_ok : checkTreeNode 12 85 11 [1,6,0,10,3,0,2,0,8,4,5] [] [] t87439 = true := by
  dsimp only [t87439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124426_ok,t124427_ok,t124428_ok,t124429_ok]
  decide +kernel
def t87438 : CertTree := (.conflictDup 0 3 8 11)
theorem t87438_ok : checkTreeNode 12 85 11 [1,6,10,0,3,0,2,0,8,4,5] [] [] t87438 = true := by
  decide +kernel
def t87437 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t87437_ok : checkTreeNode 12 85 11 [1,6,0,0,3,0,2,0,8,4,5] [10] [] t87437 = true := by
  decide +kernel
def t87436 : CertTree := (.conflictDup 1 3 8 10)
theorem t87436_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,2,0,10,4,5] [] [] t87436 = true := by
  decide +kernel
def t87435 : CertTree := (.branch false t124422 [(3,t124423),(5,t124424),(8,t124425)])
theorem t87435_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,2,10,0,4,5] [] [] t87435 = true := by
  dsimp only [t87435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124422_ok,t124423_ok,t124424_ok,t124425_ok]
  decide +kernel
def t87434 : CertTree := (.conflictDup 0 3 4 7)
theorem t87434_ok : checkTreeNode 12 85 11 [1,6,8,0,3,10,2,0,0,4,5] [] [] t87434 = true := by
  decide +kernel
def t87433 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t87433_ok : checkTreeNode 12 85 11 [1,6,8,10,3,0,2,0,0,4,5] [] [] t87433 = true := by
  decide +kernel
def t87432 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87432_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,2,0,0,4,5] [10] [] t87432 = true := by
  decide +kernel
def t51530 : CertTree := (.advance 8 10 t87447)
theorem t51530_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,2,0,6,4,5] [] [] t51530 = true := by
  dsimp only [t51530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87447_ok]
  decide +kernel
def t51529 : CertTree := (.branch false t87442 [(3,t87443),(5,t87444),(7,t87445),(8,t87446)])
theorem t51529_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,2,0,0,4,5] [] [] t51529 = true := by
  dsimp only [t51529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87442_ok,t87443_ok,t87444_ok,t87445_ok,t87446_ok]
  decide +kernel
def t51528 : CertTree := (.branch false t87437 [(2,t87438),(3,t87439),(5,t87440),(7,t87441)])
theorem t51528_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,2,0,8,4,5] [] [] t51528 = true := by
  dsimp only [t51528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87437_ok,t87438_ok,t87439_ok,t87440_ok,t87441_ok]
  decide +kernel
def t51527 : CertTree := (.branch false t87432 [(3,t87433),(5,t87434),(7,t87435),(8,t87436)])
theorem t51527_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,2,0,0,4,5] [] [] t51527 = true := by
  dsimp only [t51527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87432_ok,t87433_ok,t87434_ok,t87435_ok,t87436_ok]
  decide +kernel
def t27032 : CertTree := (.advance 9 11 t51530)
theorem t27032_ok : checkTreeNode 12 85 9 [1,7,0,0,3,0,2,0,6,4,5] [] [] t27032 = true := by
  dsimp only [t27032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51530_ok]
  decide +kernel
def t27031 : CertTree := (.advance 9 11 t51529)
theorem t27031_ok : checkTreeNode 12 85 9 [1,7,6,0,3,0,2,0,0,4,5] [] [] t27031 = true := by
  dsimp only [t27031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51529_ok]
  decide +kernel
def t27030 : CertTree := (.advance 9 11 t51528)
theorem t27030_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,2,0,8,4,5] [] [] t27030 = true := by
  dsimp only [t27030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51528_ok]
  decide +kernel
def t27029 : CertTree := (.dual 10000 [(34,p 0xb96940b49cb9462913c718838c2),(894,p 0xb96940b49c990628f2c518828c2),(103,p 0xa4a488e62891c318818c2),(378,p 0x25290e63091c318818c2)] [])
theorem t27029_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,2,8,0,4,5] [] [] t27029 = true := by
  decide +kernel
def t27028 : CertTree := (.dual 10007 [(455,p 0xbae5a0e2d061482913c718838c2),(303,p 0x5d3210710830b1c318818c2),(757,p 0x2e890838b1c318818c2),(152,p 0x94a42108)] [])
theorem t27028_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,2,0,0,4,5] [] [] t27028 = true := by
  decide +kernel
def t27027 : CertTree := (.dual 10001 [(182,p 0xbae5a0e54a31441883c718838c2),(727,p 0xbae5a0e448314398834518828c2),(1091,p 0x4a52)] [])
theorem t27027_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,2,0,0,4,5] [] [] t27027 = true := by
  decide +kernel
def t27026 : CertTree := (.advance 9 11 t51527)
theorem t27026_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,2,0,0,4,5] [] [] t27026 = true := by
  dsimp only [t27026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51527_ok]
  decide +kernel
def t27025 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t27025_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,2,0,0,4,5] [8] [] t27025 = true := by
  decide +kernel
def t13501 : CertTree := (.conflictDup 6 8 9 11)
theorem t13501_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,2,7,6,4,5] [] [] t13501 = true := by
  decide +kernel
def t13500 : CertTree := (.conflictDup 5 7 9 11)
theorem t13500_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,2,0,6,4,5] [] [] t13500 = true := by
  decide +kernel
def t13499 : CertTree := (.conflictDup 3 5 8 10)
theorem t13499_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,2,0,6,4,5] [] [] t13499 = true := by
  decide +kernel
def t13498 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13498_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,2,0,6,4,5] [] [] t13498 = true := by
  decide +kernel
def t13497 : CertTree := (.advance 0 2 t27032)
theorem t13497_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,2,0,6,4,5] [] [] t13497 = true := by
  dsimp only [t13497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27032_ok]
  decide +kernel
def t13496 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13496_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,2,0,6,4,5] [7] [] t13496 = true := by
  decide +kernel
def t13495 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13495_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,2,0,7,4,5] [] [] t13495 = true := by
  decide +kernel
def t13494 : CertTree := (.conflictDup 6 8 9 11)
theorem t13494_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,2,7,0,4,5] [] [] t13494 = true := by
  decide +kernel
def t13493 : CertTree := (.conflictDup 5 7 9 11)
theorem t13493_ok : checkTreeNode 12 85 8 [1,0,6,0,3,7,2,0,0,4,5] [] [] t13493 = true := by
  decide +kernel
def t13492 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t13492_ok : checkTreeNode 12 85 8 [1,0,6,7,3,0,2,0,0,4,5] [] [] t13492 = true := by
  decide +kernel
def t13491 : CertTree := (.advance 0 2 t27031)
theorem t13491_ok : checkTreeNode 12 85 8 [1,7,6,0,3,0,2,0,0,4,5] [] [] t13491 = true := by
  dsimp only [t13491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27031_ok]
  decide +kernel
def t13490 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13490_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,2,0,0,4,5] [7] [] t13490 = true := by
  decide +kernel
def t13489 : CertTree := (.branch false t27025 [(2,t27026),(3,t27027),(5,t27028),(7,t27029),(8,t27030)])
theorem t13489_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,2,0,0,4,5] [] [] t13489 = true := by
  dsimp only [t13489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27025_ok,t27026_ok,t27027_ok,t27028_ok,t27029_ok,t27030_ok]
  decide +kernel
def t6027 : CertTree := (.branch false t13496 [(1,t13497),(2,t13498),(3,t13499),(5,t13500),(7,t13501)])
theorem t6027_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,2,0,6,4,5] [] [] t6027 = true := by
  dsimp only [t6027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13496_ok,t13497_ok,t13498_ok,t13499_ok,t13500_ok,t13501_ok]
  decide +kernel
def t6026 : CertTree := (.dual 10003 [(888,p 0x172d2816939320c51e6962882),(117,p 0x172d2816939120c51638e1882),(70,p 0x4a5244831438e1882)] [])
theorem t6026_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,2,6,0,4,5] [] [] t6026 = true := by
  decide +kernel
def t6025 : CertTree := (.conflictDup 4 6 9 11)
theorem t6025_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,2,0,0,4,5] [] [] t6025 = true := by
  decide +kernel
def t6024 : CertTree := (.conflictDup 3 5 9 11)
theorem t6024_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,2,0,0,4,5] [] [] t6024 = true := by
  decide +kernel
def t6023 : CertTree := (.branch false t13490 [(1,t13491),(3,t13492),(5,t13493),(7,t13494),(8,t13495)])
theorem t6023_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,2,0,0,4,5] [] [] t6023 = true := by
  dsimp only [t6023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13490_ok,t13491_ok,t13492_ok,t13493_ok,t13494_ok,t13495_ok]
  decide +kernel
def t6022 : CertTree := (.advance 0 2 t13489)
theorem t6022_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,2,0,0,4,5] [] [] t6022 = true := by
  dsimp only [t6022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13489_ok]
  decide +kernel
def t6021 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t6021_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,2,0,0,4,5] [6] [] t6021 = true := by
  decide +kernel
def t2233 : CertTree := (.branch false t6021 [(1,t6022),(2,t6023),(3,t6024),(5,t6025),(7,t6026),(8,t6027)])
theorem t2233_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,2,0,0,4,5] [] [] t2233 = true := by
  dsimp only [t2233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6021_ok,t6022_ok,t6023_ok,t6024_ok,t6025_ok,t6026_ok,t6027_ok]
  decide +kernel
def t2232 : CertTree := (.dual 9999 [(288,p 0xb96b50b5a4b96839320c51e6962882),(385,p 0xb96b50b5a4b9683931cc51e5962882),(385,p 0xb96b50b5a4992838f1cc51648e1882),(480,p 0xb96b50b5a4990838f1cc51648e1882),(193,p 0x172d6a16b48f18c51638a1082),(384,p 0x2d6b0a1082)] [])
theorem t2232_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,2,0,5,4,0] [] [] t2232 = true := by
  decide +kernel
def t2231 : CertTree := (.dual 9999 [(165,p 0xb96b5172d2816939520c5226962882),(331,p 0xb96b5172d2816939120c51e5962882),(578,p 0xb96b5172d2816939120c51a5922082),(83,p 0x2e5ad41cc61238e1082),(579,p 0x2e5ad418c61238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t2231_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,2,5,0,4,0] [] [] t2231 = true := by
  decide +kernel
def t2230 : CertTree := (.dual 10005 [(333,p 0xb96b5175cb41c5a0c21051e7962882),(223,p 0xb96b5175cb41c520c21051e6922082),(1000,p 0x5cb5a8ba2420e21061648e1882),(555,p 0x2e5ad425291238a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t2230_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,2,0,0,4,0] [] [] t2230 = true := by
  decide +kernel
def t2229 : CertTree := (.dual 10002 [(531,p 0xb96b5175cb41c99062873106962882),(439,p 0xb96b5175c941c88e62873106962882),(151,p 0x2e5ad45ca42068c628631048a1082),(19,p 0xb96b51725081a318a18c40a1082),(15,p 0xb96b51525081a318a18c40a1082),(19,p 0xb96b51521081a318a18c40a1082),(351,p 0x172d6a2a421018c60a1082),(195,p 0x5cb5a8421018c60a1082),(20,p 0x2e5ad418c60a1082),(351,p 0x172d6a0a1082)] [])
theorem t2229_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,2,0,0,4,0] [] [] t2229 = true := by
  decide +kernel
def t2228 : CertTree := (.dual 10002 [(349,p 0xb96b5175cb41c990628f1883162882),(349,p 0xb96b5175cb41c890628d1483162882),(116,p 0xb96b51754a41c88e628b1483122082),(698,p 0xb96b51744841c78e628b10830e1882),(232,p 0x2e5ad455121071e318a10840e1882)] [])
theorem t2228_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,2,0,0,4,0] [] [] t2228 = true := by
  decide +kernel
def t2227 : CertTree := (.dual 25 [(1,p 0xb96b5175cb41c990628f2c518828c2),(1,p 0xb96b5175ca41c890628f2c518828c2),(1,p 0xb96b5174c841c78e628b24318818c2),(1,p 0xb96b51744841c78e628b1c318818c2),(2,p 0x5ad6)] [])
theorem t2227_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,2,0,0,4,0] [] [] t2227 = true := by
  decide +kernel
def t2226 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839320c51e6962882),(1,p 0x172d6a2eb9283911cc51a5922082),(2,p 0x172d6a2eb9083911cc51a4922082),(3,p 0x172d6a2e890838f18c51638e1882),(1,p 0xb96b508420318c10840a1082),(15,p 0x5ad6)] [])
theorem t2226_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,2,0,0,4,0] [5] [] t2226 = true := by
  decide +kernel
def t664 : CertTree := (.dual 48 [(2,p 0x2e5ad45d72d072689e6962882),(1,p 0x2e5ad45d725072279a5922082),(2,p 0x2e5ad45d721072279a4922082),(3,p 0x2e5ad45d121071e69638e1882),(1,p 0x5cb5a8421034b10840a1082),(15,p 0x5ad6)] [])
theorem t664_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,0,0,3,0] [4] [] t664 = true := by
  decide +kernel
def t662 : CertTree := (.dual 10001 [(143,p 0x172d6a16b4972d072e99e7962882),(143,p 0x172d6a16b4972d072e79e7962882),(285,p 0x172d6a16b4972d072679e5922082),(143,p 0x172d6a16b49529071e7965922082),(429,p 0x172d6a16b49529071e79658e1882),(1714,p 0x2e5ad42d691a59238a1082)] [])
theorem t662_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,0,3,4,0] [] [] t662 = true := by
  decide +kernel
def t661 : CertTree := (.dual 48 [(2,p 0x175cb5245a902d472689e6962882),(1,p 0xbae5a922d482279a5922082),(2,p 0xbae5a922d482279a4922082),(3,p 0x5d72d491e69638e1882),(1,p 0x2e5a9434b10840a1082),(15,p 0x5ad6)] [])
theorem t661_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,4,3,0,0] [] [] t661 = true := by
  decide +kernel
def t660 : CertTree := (.dual 10002 [(6,p 0x175cb524b96838b418a9e79a3082),(177,p 0x175cb524b96838b41899e79a3082),(6,p 0x175cb524b96838b41899e6922082),(865,p 0x175cb524a92838941879e4922082),(384,p 0xbae5a924c841c79248e1882),(143,p 0x2eb96a48842079238e1882),(418,p 0x175cb52459238a1082)] [])
theorem t660_ok : checkTreeNode 12 85 5 [1,0,0,0,0,4,2,0,3,0,0] [] [] t660 = true := by
  decide +kernel
def t659 : CertTree := (.dual 10003 [(523,p 0x175cb524b96839320c51e6962882),(117,p 0x175cb524b9683911cc51e5962882),(581,p 0x175cb524992838f1cc51648e1882),(291,p 0x175cb524990838f1cc51648e1882),(232,p 0xbae5a921cc61638a1082),(465,p 0x17294a0a1082)] [])
theorem t659_ok : checkTreeNode 12 85 5 [1,0,0,0,4,0,2,0,3,0,0] [] [] t659 = true := by
  decide +kernel
def t658 : CertTree := (.dual 10003 [(952,p 0x175cb524b9483913c72905922082),(477,p 0x175cb52499283913c72905922082),(1428,p 0x5ca5281084)] [])
theorem t658_ok : checkTreeNode 12 85 5 [1,0,0,4,0,0,2,0,3,0,0] [] [] t658 = true := by
  decide +kernel
def t657 : CertTree := (.dual 10003 [(481,p 0x175cb524b96839344f1c83162882),(192,p 0x175cb524a94838f3cb1483122082),(289,p 0x175cb524990838f3cb14830e1882),(865,p 0x175cb524990838f34910830e1882),(96,p 0x5d72d4910840f2c910830e1882)] [])
theorem t657_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,2,0,3,0,0] [] [] t657 = true := by
  decide +kernel
def t656 : CertTree := (.dual 80 [(4,p 0x175cb524b9683933cf2c518828c2),(1,p 0x175cb524a9483933cf2c518828c2),(1,p 0x175cb524a9483933cf2c418820c2),(6,p 0x175cb524992838f3cb24318818c2),(4,p 0x5d729491e59218c6),(28,p 0x5ad6)] [])
theorem t656_ok : checkTreeNode 12 85 5 [1,4,0,0,0,0,2,0,3,0,0] [] [] t656 = true := by
  decide +kernel
def t655 : CertTree := (.dual 48 [(2,p 0x2eb96a4972d072689e6962882),(1,p 0x2eb96a49725072279a5922082),(2,p 0x2eb96a49721072279a4922082),(3,p 0x2eb96a49121071e69638e1882),(1,p 0x5cb528421034b10840a1082),(15,p 0x5ad6)] [])
theorem t655_ok : checkTreeNode 12 85 5 [1,0,0,0,0,0,2,0,3,0,0] [4] [] t655 = true := by
  decide +kernel
def t644 : CertTree := (.branch false t2226 [(1,t2227),(2,t2228),(3,t2229),(5,t2230),(7,t2231),(8,t2232),(10,t2233)])
theorem t644_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,2,0,0,4,0] [] [] t644 = true := by
  dsimp only [t644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2226_ok,t2227_ok,t2228_ok,t2229_ok,t2230_ok,t2231_ok,t2232_ok,t2233_ok]
  decide +kernel
end Pure12L85
