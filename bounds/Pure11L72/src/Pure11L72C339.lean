import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228339 : CertTree := (.conflictDup 1 3 7 10)
theorem t228339_ok : checkTreeNode 11 72 16 [3,2,15,13,1,8,12,7,4,6] [] [] t228339 = true := by
  decide +kernel
def t228338 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228338_ok : checkTreeNode 11 72 16 [3,2,0,13,1,8,12,7,4,6] [15] [] t228338 = true := by
  decide +kernel
def t228337 : CertTree := (.conflictDup 1 3 7 10)
theorem t228337_ok : checkTreeNode 11 72 16 [3,2,15,8,1,13,12,7,4,6] [] [] t228337 = true := by
  decide +kernel
def t228336 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228336_ok : checkTreeNode 11 72 16 [3,2,0,8,1,13,12,7,4,6] [15] [] t228336 = true := by
  decide +kernel
def t225493 : CertTree := (.branch false t228338 [(2,t228339)])
theorem t225493_ok : checkTreeNode 11 72 15 [3,2,0,13,1,8,12,7,4,6] [] [] t225493 = true := by
  dsimp only [t225493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228338_ok,t228339_ok]
  decide +kernel
def t225492 : CertTree := (.conflictDup 1 4 6 10)
theorem t225492_ok : checkTreeNode 11 72 15 [3,2,13,14,1,8,12,7,4,6] [] [] t225492 = true := by
  decide +kernel
def t225491 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225491_ok : checkTreeNode 11 72 15 [3,2,13,0,1,8,12,7,4,6] [14] [] t225491 = true := by
  decide +kernel
def t225490 : CertTree := (.branch false t228336 [(2,t228337)])
theorem t225490_ok : checkTreeNode 11 72 15 [3,2,0,8,1,13,12,7,4,6] [] [] t225490 = true := by
  dsimp only [t225490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228336_ok,t228337_ok]
  decide +kernel
def t225489 : CertTree := (.conflictDup 2 4 7 10)
theorem t225489_ok : checkTreeNode 11 72 15 [3,2,13,11,1,7,9,14,4,6] [] [] t225489 = true := by
  decide +kernel
def t225488 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225488_ok : checkTreeNode 11 72 15 [3,2,13,11,1,7,9,0,4,6] [14] [] t225488 = true := by
  decide +kernel
def t225487 : CertTree := (.conflictDup 1 4 7 10)
theorem t225487_ok : checkTreeNode 11 72 15 [3,2,14,7,1,11,9,13,4,6] [] [] t225487 = true := by
  decide +kernel
def t225486 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225486_ok : checkTreeNode 11 72 15 [3,2,0,7,1,11,9,13,4,6] [14] [] t225486 = true := by
  decide +kernel
def t219574 : CertTree := (.advance 3 5 t225493)
theorem t219574_ok : checkTreeNode 11 72 14 [3,2,0,13,1,8,12,7,4,6] [] [] t219574 = true := by
  dsimp only [t219574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225493_ok]
  decide +kernel
def t219573 : CertTree := (.branch false t225491 [(3,t225492)])
theorem t219573_ok : checkTreeNode 11 72 14 [3,2,13,0,1,8,12,7,4,6] [] [] t219573 = true := by
  dsimp only [t219573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225491_ok,t225492_ok]
  decide +kernel
def t219572 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219572_ok : checkTreeNode 11 72 14 [3,2,0,0,1,8,12,7,4,6] [13] [] t219572 = true := by
  decide +kernel
def t219571 : CertTree := (.advance 4 6 t225490)
theorem t219571_ok : checkTreeNode 11 72 14 [3,2,0,8,1,13,12,7,4,6] [] [] t219571 = true := by
  dsimp only [t219571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225490_ok]
  decide +kernel
def t219570 : CertTree := (.conflictDup 1 4 6 9)
theorem t219570_ok : checkTreeNode 11 72 14 [3,2,13,8,1,0,12,7,4,6] [] [] t219570 = true := by
  decide +kernel
def t219569 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219569_ok : checkTreeNode 11 72 14 [3,2,0,8,1,0,12,7,4,6] [13] [] t219569 = true := by
  decide +kernel
def t219568 : CertTree := (.conflictDup 3 6 6 8)
theorem t219568_ok : checkTreeNode 11 72 14 [3,2,0,11,1,8,7,13,4,6] [] [] t219568 = true := by
  decide +kernel
def t219567 : CertTree := (.conflictDup 1 3 5 7)
theorem t219567_ok : checkTreeNode 11 72 14 [3,2,13,11,1,8,7,0,4,6] [] [] t219567 = true := by
  decide +kernel
def t219566 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219566_ok : checkTreeNode 11 72 14 [3,2,0,11,1,8,7,0,4,6] [13] [] t219566 = true := by
  decide +kernel
def t219565 : CertTree := (.conflictDup 3 6 6 8)
theorem t219565_ok : checkTreeNode 11 72 14 [3,2,0,8,1,11,7,13,4,6] [] [] t219565 = true := by
  decide +kernel
def t219564 : CertTree := (.conflictDup 0 3 5 7)
theorem t219564_ok : checkTreeNode 11 72 14 [3,2,13,8,1,11,7,0,4,6] [] [] t219564 = true := by
  decide +kernel
def t219563 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219563_ok : checkTreeNode 11 72 14 [3,2,0,8,1,11,7,0,4,6] [13] [] t219563 = true := by
  decide +kernel
def t219562 : CertTree := (.conflictDup 4 7 7 9)
theorem t219562_ok : checkTreeNode 11 72 14 [3,2,0,11,1,7,9,13,4,6] [] [] t219562 = true := by
  decide +kernel
def t219561 : CertTree := (.branch false t225488 [(7,t225489)])
theorem t219561_ok : checkTreeNode 11 72 14 [3,2,13,11,1,7,9,0,4,6] [] [] t219561 = true := by
  dsimp only [t219561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225488_ok,t225489_ok]
  decide +kernel
def t219560 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219560_ok : checkTreeNode 11 72 14 [3,2,0,11,1,7,9,0,4,6] [13] [] t219560 = true := by
  decide +kernel
def t219559 : CertTree := (.branch false t225486 [(2,t225487)])
theorem t219559_ok : checkTreeNode 11 72 14 [3,2,0,7,1,11,9,13,4,6] [] [] t219559 = true := by
  dsimp only [t219559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225486_ok,t225487_ok]
  decide +kernel
def t219558 : CertTree := (.conflictDup 2 4 5 7)
theorem t219558_ok : checkTreeNode 11 72 14 [3,2,13,7,1,11,9,0,4,6] [] [] t219558 = true := by
  decide +kernel
def t219557 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219557_ok : checkTreeNode 11 72 14 [3,2,0,7,1,11,9,0,4,6] [13] [] t219557 = true := by
  decide +kernel
def t219556 : CertTree := (.conflictDup 5 7 7 10)
theorem t219556_ok : checkTreeNode 11 72 14 [3,2,7,0,1,13,8,11,4,6] [] [] t219556 = true := by
  decide +kernel
def t219555 : CertTree := (.conflictDup 2 5 7 10)
theorem t219555_ok : checkTreeNode 11 72 14 [3,2,7,13,1,0,8,11,4,6] [] [] t219555 = true := by
  decide +kernel
def t219554 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219554_ok : checkTreeNode 11 72 14 [3,2,7,0,1,0,8,11,4,6] [13] [] t219554 = true := by
  decide +kernel
def t219553 : CertTree := (.conflictDup 3 6 6 9)
theorem t219553_ok : checkTreeNode 11 72 14 [3,2,0,13,1,8,12,6,4,7] [] [] t219553 = true := by
  decide +kernel
def t219552 : CertTree := (.conflictDup 0 3 6 8)
theorem t219552_ok : checkTreeNode 11 72 14 [3,2,13,0,1,8,12,6,4,7] [] [] t219552 = true := by
  decide +kernel
def t219551 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219551_ok : checkTreeNode 11 72 14 [3,2,0,0,1,8,12,6,4,7] [13] [] t219551 = true := by
  decide +kernel
def t219550 : CertTree := (.conflictDup 3 6 6 9)
theorem t219550_ok : checkTreeNode 11 72 14 [3,2,0,8,1,13,12,6,4,7] [] [] t219550 = true := by
  decide +kernel
def t219549 : CertTree := (.conflictDup 2 5 6 9)
theorem t219549_ok : checkTreeNode 11 72 14 [3,2,13,8,1,0,12,6,4,7] [] [] t219549 = true := by
  decide +kernel
def t219548 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219548_ok : checkTreeNode 11 72 14 [3,2,0,8,1,0,12,6,4,7] [13] [] t219548 = true := by
  decide +kernel
def t219547 : CertTree := (.conflictDup 5 7 7 10)
theorem t219547_ok : checkTreeNode 11 72 14 [3,2,0,9,1,13,6,8,4,7] [] [] t219547 = true := by
  decide +kernel
def t219546 : CertTree := (.conflictDup 1 5 6 10)
theorem t219546_ok : checkTreeNode 11 72 14 [3,2,13,9,1,0,6,8,4,7] [] [] t219546 = true := by
  decide +kernel
def t219545 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219545_ok : checkTreeNode 11 72 14 [3,2,0,9,1,0,6,8,4,7] [13] [] t219545 = true := by
  decide +kernel
def t206428 : CertTree := (.branch false t219572 [(2,t219573),(3,t219574)])
theorem t206428_ok : checkTreeNode 11 72 13 [3,2,0,0,1,8,12,7,4,6] [] [] t206428 = true := by
  dsimp only [t206428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219572_ok,t219573_ok,t219574_ok]
  decide +kernel
def t206427 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t206427_ok : checkTreeNode 11 72 13 [3,2,0,12,1,8,0,7,4,6] [] [] t206427 = true := by
  decide +kernel
def t206426 : CertTree := (.conflictDup 0 3 7 10)
theorem t206426_ok : checkTreeNode 11 72 13 [3,2,12,0,1,8,0,7,4,6] [] [] t206426 = true := by
  decide +kernel
def t206425 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t206425_ok : checkTreeNode 11 72 13 [3,2,0,0,1,8,0,7,4,6] [12] [] t206425 = true := by
  decide +kernel
def t206424 : CertTree := (.branch false t219569 [(2,t219570),(5,t219571)])
theorem t206424_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,12,7,4,6] [] [] t206424 = true := by
  dsimp only [t206424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219569_ok,t219570_ok,t219571_ok]
  decide +kernel
def t206423 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t206423_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,0,7,4,6] [] [] t206423 = true := by
  decide +kernel
def t206422 : CertTree := (.conflictDup 0 3 7 10)
theorem t206422_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,0,7,4,6] [] [] t206422 = true := by
  decide +kernel
def t206421 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t206421_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,0,7,4,6] [12] [] t206421 = true := by
  decide +kernel
def t206420 : CertTree := (.branch false t219566 [(2,t219567),(7,t219568)])
theorem t206420_ok : checkTreeNode 11 72 13 [3,2,0,11,1,8,7,0,4,6] [] [] t206420 = true := by
  dsimp only [t206420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219566_ok,t219567_ok,t219568_ok]
  decide +kernel
def t206419 : CertTree := (.conflictDup 3 6 7 10)
theorem t206419_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,7,11,4,6] [] [] t206419 = true := by
  decide +kernel
def t206418 : CertTree := (.conflictDup 2 5 7 10)
theorem t206418_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,7,11,4,6] [] [] t206418 = true := by
  decide +kernel
def t206417 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206417_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,7,11,4,6] [12] [] t206417 = true := by
  decide +kernel
def t206416 : CertTree := (.branch false t219563 [(2,t219564),(7,t219565)])
theorem t206416_ok : checkTreeNode 11 72 13 [3,2,0,8,1,11,7,0,4,6] [] [] t206416 = true := by
  dsimp only [t206416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219563_ok,t219564_ok,t219565_ok]
  decide +kernel
def t206415 : CertTree := (.conflictDup 3 6 6 8)
theorem t206415_ok : checkTreeNode 11 72 13 [3,2,0,12,1,7,9,11,4,6] [] [] t206415 = true := by
  decide +kernel
def t206414 : CertTree := (.conflictDup 0 3 4 7)
theorem t206414_ok : checkTreeNode 11 72 13 [3,2,12,0,1,7,9,11,4,6] [] [] t206414 = true := by
  decide +kernel
def t206413 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206413_ok : checkTreeNode 11 72 13 [3,2,0,0,1,7,9,11,4,6] [12] [] t206413 = true := by
  decide +kernel
def t206412 : CertTree := (.branch false t219560 [(2,t219561),(7,t219562)])
theorem t206412_ok : checkTreeNode 11 72 13 [3,2,0,11,1,7,9,0,4,6] [] [] t206412 = true := by
  dsimp only [t206412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219560_ok,t219561_ok,t219562_ok]
  decide +kernel
def t206411 : CertTree := (.conflictDup 4 6 7 9)
theorem t206411_ok : checkTreeNode 11 72 13 [3,2,0,7,1,12,11,9,4,6] [] [] t206411 = true := by
  decide +kernel
def t206410 : CertTree := (.conflictDup 2 4 7 10)
theorem t206410_ok : checkTreeNode 11 72 13 [3,2,12,7,1,0,11,9,4,6] [] [] t206410 = true := by
  decide +kernel
def t206409 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206409_ok : checkTreeNode 11 72 13 [3,2,0,7,1,0,11,9,4,6] [12] [] t206409 = true := by
  decide +kernel
def t206408 : CertTree := (.conflictDup 5 7 7 10)
theorem t206408_ok : checkTreeNode 11 72 13 [3,2,0,7,1,12,9,11,4,6] [] [] t206408 = true := by
  decide +kernel
def t206407 : CertTree := (.conflictDup 1 4 7 10)
theorem t206407_ok : checkTreeNode 11 72 13 [3,2,12,7,1,0,9,11,4,6] [] [] t206407 = true := by
  decide +kernel
def t206406 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206406_ok : checkTreeNode 11 72 13 [3,2,0,7,1,0,9,11,4,6] [12] [] t206406 = true := by
  decide +kernel
def t206405 : CertTree := (.branch false t219557 [(2,t219558),(7,t219559)])
theorem t206405_ok : checkTreeNode 11 72 13 [3,2,0,7,1,11,9,0,4,6] [] [] t206405 = true := by
  dsimp only [t206405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219557_ok,t219558_ok,t219559_ok]
  decide +kernel
def t206404 : CertTree := (.branch false t219554 [(3,t219555),(5,t219556)])
theorem t206404_ok : checkTreeNode 11 72 13 [3,2,7,0,1,0,8,11,4,6] [] [] t206404 = true := by
  dsimp only [t206404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219554_ok,t219555_ok,t219556_ok]
  decide +kernel
def t206403 : CertTree := (.branch false t219551 [(2,t219552),(3,t219553)])
theorem t206403_ok : checkTreeNode 11 72 13 [3,2,0,0,1,8,12,6,4,7] [] [] t206403 = true := by
  dsimp only [t206403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219551_ok,t219552_ok,t219553_ok]
  decide +kernel
def t206402 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t206402_ok : checkTreeNode 11 72 13 [3,2,0,12,1,8,0,6,4,7] [] [] t206402 = true := by
  decide +kernel
def t206401 : CertTree := (.conflictDup 0 3 7 10)
theorem t206401_ok : checkTreeNode 11 72 13 [3,2,12,0,1,8,0,6,4,7] [] [] t206401 = true := by
  decide +kernel
def t206400 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t206400_ok : checkTreeNode 11 72 13 [3,2,0,0,1,8,0,6,4,7] [12] [] t206400 = true := by
  decide +kernel
def t206399 : CertTree := (.branch false t219548 [(2,t219549),(5,t219550)])
theorem t206399_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,12,6,4,7] [] [] t206399 = true := by
  dsimp only [t206399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219548_ok,t219549_ok,t219550_ok]
  decide +kernel
def t206398 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t206398_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,0,6,4,7] [] [] t206398 = true := by
  decide +kernel
def t206397 : CertTree := (.conflictDup 0 3 7 10)
theorem t206397_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,0,6,4,7] [] [] t206397 = true := by
  decide +kernel
def t206396 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t206396_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,0,6,4,7] [12] [] t206396 = true := by
  decide +kernel
def t206395 : CertTree := (.branch false t219545 [(2,t219546),(5,t219547)])
theorem t206395_ok : checkTreeNode 11 72 13 [3,2,0,9,1,0,6,8,4,7] [] [] t206395 = true := by
  dsimp only [t206395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219545_ok,t219546_ok,t219547_ok]
  decide +kernel
def t206394 : CertTree := (.conflictDup 3 6 7 10)
theorem t206394_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,6,10,4,7] [] [] t206394 = true := by
  decide +kernel
def t206393 : CertTree := (.conflictDup 2 5 7 10)
theorem t206393_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,6,10,4,7] [] [] t206393 = true := by
  decide +kernel
def t206392 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206392_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,6,10,4,7] [12] [] t206392 = true := by
  decide +kernel
def t181709 : CertTree := (.branch false t206425 [(2,t206426),(3,t206427),(6,t206428)])
theorem t181709_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,0,7,4,6] [] [] t181709 = true := by
  dsimp only [t181709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206425_ok,t206426_ok,t206427_ok,t206428_ok]
  decide +kernel
def t181708 : CertTree := (.branch false t206421 [(2,t206422),(5,t206423),(6,t206424)])
theorem t181708_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,0,7,4,6] [] [] t181708 = true := by
  dsimp only [t181708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206421_ok,t206422_ok,t206423_ok,t206424_ok]
  decide +kernel
def t181707 : CertTree := (.conflictDup 5 7 7 9)
theorem t181707_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,7,11,4,6] [] [] t181707 = true := by
  decide +kernel
def t181706 : CertTree := (.advance 3 5 t206420)
theorem t181706_ok : checkTreeNode 11 72 12 [3,2,0,11,1,8,7,0,4,6] [] [] t181706 = true := by
  dsimp only [t181706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206420_ok]
  decide +kernel
def t181705 : CertTree := (.conflictDup 0 3 4 7)
theorem t181705_ok : checkTreeNode 11 72 12 [3,2,11,0,1,8,7,0,4,6] [] [] t181705 = true := by
  decide +kernel
def t181704 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t181704_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,7,0,4,6] [11] [] t181704 = true := by
  decide +kernel
def t181703 : CertTree := (.branch false t206417 [(2,t206418),(5,t206419)])
theorem t181703_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,7,11,4,6] [] [] t181703 = true := by
  dsimp only [t181703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206417_ok,t206418_ok,t206419_ok]
  decide +kernel
def t181702 : CertTree := (.advance 4 6 t206416)
theorem t181702_ok : checkTreeNode 11 72 12 [3,2,0,8,1,11,7,0,4,6] [] [] t181702 = true := by
  dsimp only [t181702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206416_ok]
  decide +kernel
def t181701 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181701_ok : checkTreeNode 11 72 12 [3,2,11,8,1,0,7,0,4,6] [] [] t181701 = true := by
  decide +kernel
def t181700 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t181700_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,7,0,4,6] [11] [] t181700 = true := by
  decide +kernel
def t181699 : CertTree := (.conflictDup 4 7 7 10)
theorem t181699_ok : checkTreeNode 11 72 12 [3,2,0,0,1,7,11,9,4,6] [] [] t181699 = true := by
  decide +kernel
def t181698 : CertTree := (.conflictDup 3 6 7 10)
theorem t181698_ok : checkTreeNode 11 72 12 [3,2,0,11,1,7,0,9,4,6] [] [] t181698 = true := by
  decide +kernel
def t181697 : CertTree := (.conflictDup 1 3 7 9)
theorem t181697_ok : checkTreeNode 11 72 12 [3,2,11,0,1,7,0,9,4,6] [] [] t181697 = true := by
  decide +kernel
def t181696 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181696_ok : checkTreeNode 11 72 12 [3,2,0,0,1,7,0,9,4,6] [11] [] t181696 = true := by
  decide +kernel
def t181695 : CertTree := (.branch false t206413 [(2,t206414),(3,t206415)])
theorem t181695_ok : checkTreeNode 11 72 12 [3,2,0,0,1,7,9,11,4,6] [] [] t181695 = true := by
  dsimp only [t181695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206413_ok,t206414_ok,t206415_ok]
  decide +kernel
def t181694 : CertTree := (.advance 3 5 t206412)
theorem t181694_ok : checkTreeNode 11 72 12 [3,2,0,11,1,7,9,0,4,6] [] [] t181694 = true := by
  dsimp only [t181694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206412_ok]
  decide +kernel
def t181693 : CertTree := (.conflictDup 0 3 5 7)
theorem t181693_ok : checkTreeNode 11 72 12 [3,2,11,0,1,7,9,0,4,6] [] [] t181693 = true := by
  decide +kernel
def t181692 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t181692_ok : checkTreeNode 11 72 12 [3,2,0,0,1,7,9,0,4,6] [11] [] t181692 = true := by
  decide +kernel
def t181691 : CertTree := (.branch false t206409 [(2,t206410),(5,t206411)])
theorem t181691_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,11,9,4,6] [] [] t181691 = true := by
  dsimp only [t181691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206409_ok,t206410_ok,t206411_ok]
  decide +kernel
def t181690 : CertTree := (.conflictDup 3 6 7 10)
theorem t181690_ok : checkTreeNode 11 72 12 [3,2,0,7,1,11,0,9,4,6] [] [] t181690 = true := by
  decide +kernel
def t181689 : CertTree := (.conflictDup 2 5 7 10)
theorem t181689_ok : checkTreeNode 11 72 12 [3,2,11,7,1,0,0,9,4,6] [] [] t181689 = true := by
  decide +kernel
def t181688 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t181688_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,0,9,4,6] [11] [] t181688 = true := by
  decide +kernel
def t181687 : CertTree := (.branch false t206406 [(2,t206407),(5,t206408)])
theorem t181687_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,9,11,4,6] [] [] t181687 = true := by
  dsimp only [t181687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206406_ok,t206407_ok,t206408_ok]
  decide +kernel
def t181686 : CertTree := (.advance 4 6 t206405)
theorem t181686_ok : checkTreeNode 11 72 12 [3,2,0,7,1,11,9,0,4,6] [] [] t181686 = true := by
  dsimp only [t181686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206405_ok]
  decide +kernel
def t181685 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181685_ok : checkTreeNode 11 72 12 [3,2,11,7,1,0,9,0,4,6] [] [] t181685 = true := by
  decide +kernel
def t181684 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t181684_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,9,0,4,6] [11] [] t181684 = true := by
  decide +kernel
def t181683 : CertTree := (.advance 0 3 t206404)
theorem t181683_ok : checkTreeNode 11 72 12 [3,2,7,0,1,0,8,11,4,6] [] [] t181683 = true := by
  dsimp only [t181683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206404_ok]
  decide +kernel
def t181682 : CertTree := (.conflictDup 0 3 4 6)
theorem t181682_ok : checkTreeNode 11 72 12 [3,2,7,0,1,11,8,0,4,6] [] [] t181682 = true := by
  decide +kernel
def t181681 : CertTree := (.conflictDup 0 3 3 5)
theorem t181681_ok : checkTreeNode 11 72 12 [3,2,7,11,1,0,8,0,4,6] [] [] t181681 = true := by
  decide +kernel
def t181680 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t181680_ok : checkTreeNode 11 72 12 [3,2,7,0,1,0,8,0,4,6] [11] [] t181680 = true := by
  decide +kernel
def t181679 : CertTree := (.branch false t206400 [(2,t206401),(3,t206402),(6,t206403)])
theorem t181679_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,0,6,4,7] [] [] t181679 = true := by
  dsimp only [t181679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206400_ok,t206401_ok,t206402_ok,t206403_ok]
  decide +kernel
def t181678 : CertTree := (.branch false t206396 [(2,t206397),(5,t206398),(6,t206399)])
theorem t181678_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,0,6,4,7] [] [] t181678 = true := by
  dsimp only [t181678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206396_ok,t206397_ok,t206398_ok,t206399_ok]
  decide +kernel
def t181677 : CertTree := (.advance 7 9 t206395)
theorem t181677_ok : checkTreeNode 11 72 12 [3,2,0,9,1,0,6,8,4,7] [] [] t181677 = true := by
  dsimp only [t181677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206395_ok]
  decide +kernel
def t181676 : CertTree := (.branch false t206392 [(2,t206393),(5,t206394)])
theorem t181676_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,6,10,4,7] [] [] t181676 = true := by
  dsimp only [t181676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206392_ok,t206393_ok,t206394_ok]
  decide +kernel
def t148322 : CertTree := (.advance 7 9 t181709)
theorem t148322_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,0,7,4,6] [] [] t148322 = true := by
  dsimp only [t148322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181709_ok]
  decide +kernel
def t148321 : CertTree := (.advance 7 9 t181708)
theorem t148321_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,0,7,4,6] [] [] t148321 = true := by
  dsimp only [t148321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181708_ok]
  decide +kernel
def t148320 : CertTree := (.branch false t181704 [(2,t181705),(3,t181706),(7,t181707)])
theorem t148320_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,7,0,4,6] [] [] t148320 = true := by
  dsimp only [t148320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181704_ok,t181705_ok,t181706_ok,t181707_ok]
  decide +kernel
def t148319 : CertTree := (.branch false t181700 [(2,t181701),(5,t181702),(7,t181703)])
theorem t148319_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,7,0,4,6] [] [] t148319 = true := by
  dsimp only [t148319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181700_ok,t181701_ok,t181702_ok,t181703_ok]
  decide +kernel
def t148318 : CertTree := (.branch false t181696 [(2,t181697),(3,t181698),(6,t181699)])
theorem t148318_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,0,9,4,6] [] [] t148318 = true := by
  dsimp only [t148318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181696_ok,t181697_ok,t181698_ok,t181699_ok]
  decide +kernel
def t148317 : CertTree := (.branch false t181692 [(2,t181693),(3,t181694),(7,t181695)])
theorem t148317_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,9,0,4,6] [] [] t148317 = true := by
  dsimp only [t148317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181692_ok,t181693_ok,t181694_ok,t181695_ok]
  decide +kernel
def t148316 : CertTree := (.branch false t181688 [(2,t181689),(5,t181690),(6,t181691)])
theorem t148316_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,0,9,4,6] [] [] t148316 = true := by
  dsimp only [t148316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181688_ok,t181689_ok,t181690_ok,t181691_ok]
  decide +kernel
def t148315 : CertTree := (.branch false t181684 [(2,t181685),(5,t181686),(7,t181687)])
theorem t148315_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,9,0,4,6] [] [] t148315 = true := by
  dsimp only [t148315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181684_ok,t181685_ok,t181686_ok,t181687_ok]
  decide +kernel
def t148314 : CertTree := (.branch false t181680 [(3,t181681),(5,t181682),(7,t181683)])
theorem t148314_ok : checkTreeNode 11 72 11 [3,2,7,0,1,0,8,0,4,6] [] [] t148314 = true := by
  dsimp only [t148314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181680_ok,t181681_ok,t181682_ok,t181683_ok]
  decide +kernel
def t148313 : CertTree := (.advance 8 10 t181679)
theorem t148313_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,0,6,4,7] [] [] t148313 = true := by
  dsimp only [t148313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181679_ok]
  decide +kernel
def t148312 : CertTree := (.advance 8 10 t181678)
theorem t148312_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,0,6,4,7] [] [] t148312 = true := by
  dsimp only [t148312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181678_ok]
  decide +kernel
def t148311 : CertTree := (.advance 8 10 t181677)
theorem t148311_ok : checkTreeNode 11 72 11 [3,2,0,9,1,0,6,8,4,7] [] [] t148311 = true := by
  dsimp only [t148311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181677_ok]
  decide +kernel
def t148310 : CertTree := (.conflictDup 5 7 7 9)
theorem t148310_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,6,10,4,7] [] [] t148310 = true := by
  decide +kernel
def t148309 : CertTree := (.conflictDup 3 5 8 10)
theorem t148309_ok : checkTreeNode 11 72 11 [3,2,0,10,1,8,6,0,4,7] [] [] t148309 = true := by
  decide +kernel
def t148308 : CertTree := (.conflictDup 0 3 4 7)
theorem t148308_ok : checkTreeNode 11 72 11 [3,2,10,0,1,8,6,0,4,7] [] [] t148308 = true := by
  decide +kernel
def t148307 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t148307_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,6,0,4,7] [10] [] t148307 = true := by
  decide +kernel
def t148306 : CertTree := (.advance 8 10 t181676)
theorem t148306_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,6,10,4,7] [] [] t148306 = true := by
  dsimp only [t148306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181676_ok]
  decide +kernel
def t148305 : CertTree := (.conflictDup 4 6 8 10)
theorem t148305_ok : checkTreeNode 11 72 11 [3,2,0,8,1,10,6,0,4,7] [] [] t148305 = true := by
  decide +kernel
def t148304 : CertTree := (.dual 10003 [(556,p 0x2a520e4483143988),(1111,p 0x1525071e398a)] [])
theorem t148304_ok : checkTreeNode 11 72 11 [3,2,10,8,1,0,6,0,4,7] [] [] t148304 = true := by
  decide +kernel
def t148303 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t148303_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,6,0,4,7] [10] [] t148303 = true := by
  decide +kernel
def t148302 : CertTree := (.dual 9997 [(571,p 0xf34618830c2),(858,p 0xd1c318818c2),(285,p 0xe18c4)] [])
theorem t148302_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,10,9,4,8] [] [] t148302 = true := by
  decide +kernel
def t148301 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t148301_ok : checkTreeNode 11 72 11 [3,2,0,10,1,6,0,9,4,8] [] [] t148301 = true := by
  decide +kernel
def t148300 : CertTree := (.conflictDup 1 3 8 10)
theorem t148300_ok : checkTreeNode 11 72 11 [3,2,10,0,1,6,0,9,4,8] [] [] t148300 = true := by
  decide +kernel
def t148299 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148299_ok : checkTreeNode 11 72 11 [3,2,0,0,1,6,0,9,4,8] [10] [] t148299 = true := by
  decide +kernel
def t109023 : CertTree := (.conflictDup 4 6 8 10)
theorem t109023_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,8,7,4,6] [] [] t109023 = true := by
  decide +kernel
def t109022 : CertTree := (.conflictDup 3 5 8 10)
theorem t109022_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,8,7,4,6] [] [] t109022 = true := by
  decide +kernel
def t109021 : CertTree := (.conflictDup 1 3 7 9)
theorem t109021_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,8,7,4,6] [] [] t109021 = true := by
  decide +kernel
def t109020 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109020_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,8,7,4,6] [9] [] t109020 = true := by
  decide +kernel
def t109019 : CertTree := (.advance 8 10 t148322)
theorem t109019_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,0,7,4,6] [] [] t109019 = true := by
  dsimp only [t109019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148322_ok]
  decide +kernel
def t109018 : CertTree := (.advance 8 10 t148321)
theorem t109018_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,0,7,4,6] [] [] t109018 = true := by
  dsimp only [t109018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148321_ok]
  decide +kernel
def t109017 : CertTree := (.conflictDup 4 6 8 10)
theorem t109017_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,7,8,4,6] [] [] t109017 = true := by
  decide +kernel
def t109016 : CertTree := (.conflictDup 3 5 8 10)
theorem t109016_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,7,8,4,6] [] [] t109016 = true := by
  decide +kernel
def t109015 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t109015_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,7,8,4,6] [] [] t109015 = true := by
  decide +kernel
def t109014 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109014_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,7,8,4,6] [9] [] t109014 = true := by
  decide +kernel
def t109013 : CertTree := (.advance 8 10 t148320)
theorem t109013_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,7,0,4,6] [] [] t109013 = true := by
  dsimp only [t109013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148320_ok]
  decide +kernel
def t109012 : CertTree := (.advance 8 10 t148319)
theorem t109012_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,7,0,4,6] [] [] t109012 = true := by
  dsimp only [t109012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148319_ok]
  decide +kernel
def t109011 : CertTree := (.advance 8 10 t148318)
theorem t109011_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,0,9,4,6] [] [] t109011 = true := by
  dsimp only [t109011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148318_ok]
  decide +kernel
def t109010 : CertTree := (.advance 8 10 t148317)
theorem t109010_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,9,0,4,6] [] [] t109010 = true := by
  dsimp only [t109010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148317_ok]
  decide +kernel
def t109009 : CertTree := (.conflictDup 3 5 8 10)
theorem t109009_ok : checkTreeNode 11 72 10 [3,2,0,9,1,7,0,0,4,6] [] [] t109009 = true := by
  decide +kernel
def t109008 : CertTree := (.dual 2 [(1,p 0x44739c2908),(1,p 0x2239ce)] [])
theorem t109008_ok : checkTreeNode 11 72 10 [3,2,9,0,1,7,0,0,4,6] [] [] t109008 = true := by
  decide +kernel
def t109007 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109007_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,0,0,4,6] [9] [] t109007 = true := by
  decide +kernel
def t109006 : CertTree := (.advance 8 10 t148316)
theorem t109006_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,0,9,4,6] [] [] t109006 = true := by
  dsimp only [t109006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148316_ok]
  decide +kernel
def t109005 : CertTree := (.advance 8 10 t148315)
theorem t109005_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,9,0,4,6] [] [] t109005 = true := by
  dsimp only [t109005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148315_ok]
  decide +kernel
def t109004 : CertTree := (.conflictDup 4 6 8 10)
theorem t109004_ok : checkTreeNode 11 72 10 [3,2,0,7,1,9,0,0,4,6] [] [] t109004 = true := by
  decide +kernel
def t109003 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t109003_ok : checkTreeNode 11 72 10 [3,2,9,7,1,0,0,0,4,6] [] [] t109003 = true := by
  decide +kernel
def t109002 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109002_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,0,0,4,6] [9] [] t109002 = true := by
  decide +kernel
def t109001 : CertTree := (.advance 8 10 t148314)
theorem t109001_ok : checkTreeNode 11 72 10 [3,2,7,0,1,0,8,0,4,6] [] [] t109001 = true := by
  dsimp only [t109001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148314_ok]
  decide +kernel
def t109000 : CertTree := (.conflictDup 5 7 7 10)
theorem t109000_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,8,6,4,7] [] [] t109000 = true := by
  decide +kernel
def t108999 : CertTree := (.conflictDup 3 5 7 9)
theorem t108999_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,8,6,4,7] [] [] t108999 = true := by
  decide +kernel
def t108998 : CertTree := (.conflictDup 1 3 8 10)
theorem t108998_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,8,6,4,7] [] [] t108998 = true := by
  decide +kernel
def t108997 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108997_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,8,6,4,7] [9] [] t108997 = true := by
  decide +kernel
def t108996 : CertTree := (.advance 7 9 t148313)
theorem t108996_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,0,6,4,7] [] [] t108996 = true := by
  dsimp only [t108996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148313_ok]
  decide +kernel
def t108995 : CertTree := (.advance 7 9 t148312)
theorem t108995_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,0,6,4,7] [] [] t108995 = true := by
  dsimp only [t108995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148312_ok]
  decide +kernel
def t108994 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t108994_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,6,8,4,7] [] [] t108994 = true := by
  decide +kernel
def t108993 : CertTree := (.advance 3 5 t148311)
theorem t108993_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,6,8,4,7] [] [] t108993 = true := by
  dsimp only [t108993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148311_ok]
  decide +kernel
def t108992 : CertTree := (.conflictDup 1 3 8 10)
theorem t108992_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,6,8,4,7] [] [] t108992 = true := by
  decide +kernel
def t108991 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108991_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,6,8,4,7] [9] [] t108991 = true := by
  decide +kernel
def t108990 : CertTree := (.branch false t148307 [(2,t148308),(3,t148309),(7,t148310)])
theorem t108990_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,6,0,4,7] [] [] t108990 = true := by
  dsimp only [t108990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148307_ok,t148308_ok,t148309_ok,t148310_ok]
  decide +kernel
def t108989 : CertTree := (.branch false t148303 [(2,t148304),(5,t148305),(7,t148306)])
theorem t108989_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,6,0,4,7] [] [] t108989 = true := by
  dsimp only [t108989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148303_ok,t148304_ok,t148305_ok,t148306_ok]
  decide +kernel
def t108988 : CertTree := (.conflictDup 0 3 7 9)
theorem t108988_ok : checkTreeNode 11 72 10 [3,2,8,0,1,0,6,9,4,7] [] [] t108988 = true := by
  decide +kernel
def t108987 : CertTree := (.conflictDup 1 3 4 6)
theorem t108987_ok : checkTreeNode 11 72 10 [3,2,8,0,1,9,6,0,4,7] [] [] t108987 = true := by
  decide +kernel
def t108986 : CertTree := (.conflictDup 1 3 3 5)
theorem t108986_ok : checkTreeNode 11 72 10 [3,2,8,9,1,0,6,0,4,7] [] [] t108986 = true := by
  decide +kernel
def t108985 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t108985_ok : checkTreeNode 11 72 10 [3,2,8,0,1,0,6,0,4,7] [9] [] t108985 = true := by
  decide +kernel
def t108984 : CertTree := (.branch false t148299 [(2,t148300),(3,t148301),(6,t148302)])
theorem t108984_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,0,9,4,8] [] [] t108984 = true := by
  dsimp only [t108984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148299_ok,t148300_ok,t148301_ok,t148302_ok]
  decide +kernel
def t108983 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t108983_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,9,0,4,8] [] [] t108983 = true := by
  decide +kernel
def t108982 : CertTree := (.dual 12 [(1,p 0x2aa92730939441c834618830c2)] [])
theorem t108982_ok : checkTreeNode 11 72 10 [3,2,0,9,1,6,0,0,4,8] [] [] t108982 = true := by
  decide +kernel
def t108981 : CertTree := (.dual 9999 [(588,p 0x2aa92730939478c41862083102),(1177,p 0x2678e73073942908)] [])
theorem t108981_ok : checkTreeNode 11 72 10 [3,2,9,0,1,6,0,0,4,8] [] [] t108981 = true := by
  decide +kernel
def t108980 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108980_ok : checkTreeNode 11 72 10 [3,2,0,0,1,6,0,0,4,8] [9] [] t108980 = true := by
  decide +kernel
def t69473 : CertTree := (.branch false t109020 [(2,t109021),(3,t109022),(5,t109023)])
theorem t69473_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,8,7,4,6] [] [] t69473 = true := by
  dsimp only [t69473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109020_ok,t109021_ok,t109022_ok,t109023_ok]
  decide +kernel
def t69472 : CertTree := (.advance 4 6 t109019)
theorem t69472_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,0,7,4,6] [] [] t69472 = true := by
  dsimp only [t69472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109019_ok]
  decide +kernel
def t69471 : CertTree := (.advance 3 5 t109018)
theorem t69471_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,0,7,4,6] [] [] t69471 = true := by
  dsimp only [t69471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109018_ok]
  decide +kernel
def t69470 : CertTree := (.conflictDup 1 3 8 10)
theorem t69470_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,0,7,4,6] [] [] t69470 = true := by
  decide +kernel
def t69469 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69469_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,0,7,4,6] [8] [] t69469 = true := by
  decide +kernel
def t69468 : CertTree := (.branch false t109014 [(2,t109015),(3,t109016),(5,t109017)])
theorem t69468_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,7,8,4,6] [] [] t69468 = true := by
  dsimp only [t69468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109014_ok,t109015_ok,t109016_ok,t109017_ok]
  decide +kernel
def t69467 : CertTree := (.advance 4 6 t109013)
theorem t69467_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,7,0,4,6] [] [] t69467 = true := by
  dsimp only [t69467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109013_ok]
  decide +kernel
def t69466 : CertTree := (.advance 3 5 t109012)
theorem t69466_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,7,0,4,6] [] [] t69466 = true := by
  dsimp only [t69466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109012_ok]
  decide +kernel
def t69465 : CertTree := (.conflictDup 1 3 8 10)
theorem t69465_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,7,0,4,6] [] [] t69465 = true := by
  decide +kernel
def t69464 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69464_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,7,0,4,6] [8] [] t69464 = true := by
  decide +kernel
def t69463 : CertTree := (.branch false t109007 [(2,t109008),(3,t109009),(6,t109010),(7,t109011)])
theorem t69463_ok : checkTreeNode 11 72 9 [3,2,0,0,1,7,0,0,4,6] [] [] t69463 = true := by
  dsimp only [t69463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109007_ok,t109008_ok,t109009_ok,t109010_ok,t109011_ok]
  decide +kernel
def t69462 : CertTree := (.branch false t109002 [(2,t109003),(5,t109004),(6,t109005),(7,t109006)])
theorem t69462_ok : checkTreeNode 11 72 9 [3,2,0,7,1,0,0,0,4,6] [] [] t69462 = true := by
  dsimp only [t69462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109002_ok,t109003_ok,t109004_ok,t109005_ok,t109006_ok]
  decide +kernel
def t69461 : CertTree := (.conflictDup 0 3 7 9)
theorem t69461_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,0,8,4,6] [] [] t69461 = true := by
  decide +kernel
def t69460 : CertTree := (.advance 1 3 t109001)
theorem t69460_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,8,0,4,6] [] [] t69460 = true := by
  dsimp only [t69460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109001_ok]
  decide +kernel
def t69459 : CertTree := (.conflictDup 1 3 4 6)
theorem t69459_ok : checkTreeNode 11 72 9 [3,2,7,0,1,8,0,0,4,6] [] [] t69459 = true := by
  decide +kernel
def t69458 : CertTree := (.conflictDup 1 3 3 5)
theorem t69458_ok : checkTreeNode 11 72 9 [3,2,7,8,1,0,0,0,4,6] [] [] t69458 = true := by
  decide +kernel
def t69457 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t69457_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,0,0,4,6] [8] [] t69457 = true := by
  decide +kernel
def t69456 : CertTree := (.branch false t108997 [(2,t108998),(3,t108999),(5,t109000)])
theorem t69456_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,8,6,4,7] [] [] t69456 = true := by
  dsimp only [t69456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108997_ok,t108998_ok,t108999_ok,t109000_ok]
  decide +kernel
def t69455 : CertTree := (.advance 4 6 t108996)
theorem t69455_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,0,6,4,7] [] [] t69455 = true := by
  dsimp only [t69455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108996_ok]
  decide +kernel
def t69454 : CertTree := (.advance 3 5 t108995)
theorem t69454_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,0,6,4,7] [] [] t69454 = true := by
  dsimp only [t69454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108995_ok]
  decide +kernel
def t69453 : CertTree := (.conflictDup 1 3 7 9)
theorem t69453_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,0,6,4,7] [] [] t69453 = true := by
  decide +kernel
def t69452 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69452_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,0,6,4,7] [8] [] t69452 = true := by
  decide +kernel
def t69451 : CertTree := (.branch false t108991 [(2,t108992),(3,t108993),(5,t108994)])
theorem t69451_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,6,8,4,7] [] [] t69451 = true := by
  dsimp only [t69451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108991_ok,t108992_ok,t108993_ok,t108994_ok]
  decide +kernel
def t69450 : CertTree := (.advance 4 6 t108990)
theorem t69450_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,6,0,4,7] [] [] t69450 = true := by
  dsimp only [t69450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108990_ok]
  decide +kernel
def t69449 : CertTree := (.advance 3 5 t108989)
theorem t69449_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,6,0,4,7] [] [] t69449 = true := by
  dsimp only [t69449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108989_ok]
  decide +kernel
def t69448 : CertTree := (.branch false t108985 [(3,t108986),(5,t108987),(7,t108988)])
theorem t69448_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,6,0,4,7] [] [] t69448 = true := by
  dsimp only [t69448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108985_ok,t108986_ok,t108987_ok,t108988_ok]
  decide +kernel
def t69447 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69447_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,6,0,4,7] [8] [] t69447 = true := by
  decide +kernel
def t69446 : CertTree := (.conflictDup 0 3 8 10)
theorem t69446_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,6,0,4,8] [] [] t69446 = true := by
  decide +kernel
def t69445 : CertTree := (.conflictDup 0 3 7 9)
theorem t69445_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,6,8,4,0] [] [] t69445 = true := by
  decide +kernel
def t69444 : CertTree := (.conflictDup 1 3 4 6)
theorem t69444_ok : checkTreeNode 11 72 9 [3,2,7,0,1,8,6,0,4,0] [] [] t69444 = true := by
  decide +kernel
def t69443 : CertTree := (.conflictDup 1 3 3 5)
theorem t69443_ok : checkTreeNode 11 72 9 [3,2,7,8,1,0,6,0,4,0] [] [] t69443 = true := by
  decide +kernel
def t69442 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t69442_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,6,0,4,0] [8] [] t69442 = true := by
  decide +kernel
def t69441 : CertTree := (.branch false t108980 [(2,t108981),(3,t108982),(6,t108983),(7,t108984)])
theorem t69441_ok : checkTreeNode 11 72 9 [3,2,0,0,1,6,0,0,4,8] [] [] t69441 = true := by
  dsimp only [t69441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108980_ok,t108981_ok,t108982_ok,t108983_ok,t108984_ok]
  decide +kernel
def t69440 : CertTree := (.dual 10005 [(556,p 0x15294914a41528e614728f34618830c2),(555,p 0x15294914a40f1ce60e728d1c318818c2),(556,p 0xa94a48a52078e730b1c318818c2),(3333,p 0x5294)] [])
theorem t69440_ok : checkTreeNode 11 72 9 [3,2,0,0,1,6,0,8,4,0] [] [] t69440 = true := by
  decide +kernel
def t69439 : CertTree := (.dual 10006 [(556,p 0x1529492a520e290614829134618830c2),(555,p 0x54a524990838b1c318818c2),(556,p 0x15294912840b1c318818c2)] [])
theorem t69439_ok : checkTreeNode 11 72 9 [3,2,0,0,1,6,8,0,4,0] [] [] t69439 = true := by
  decide +kernel
def t69438 : CertTree := (.dual 9997 [(571,p 0x1529492aa94730a39439c834618830c2),(858,p 0xa94a4953c739839ca1c318818c2),(285,p 0x2a529221080e18c4),(286,p 0xa5284210),(2857,p 0x5294)] [])
theorem t69438_ok : checkTreeNode 11 72 9 [3,2,0,8,1,6,0,0,4,0] [] [] t69438 = true := by
  decide +kernel
def t69437 : CertTree := (.dual 9997 [(370,p 0x1529492aa92730939478c41862083102),(1111,p 0x1529492688e73073942908),(1482,p 0x2a52924c739c2908)] [])
theorem t69437_ok : checkTreeNode 11 72 9 [3,2,8,0,1,6,0,0,4,0] [] [] t69437 = true := by
  decide +kernel
def t69436 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t69436_ok : checkTreeNode 11 72 9 [3,2,0,0,1,6,0,0,4,0] [8] [] t69436 = true := by
  decide +kernel
def t37638 : CertTree := (.branch false t69469 [(2,t69470),(3,t69471),(5,t69472),(6,t69473)])
theorem t37638_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,7,4,6] [] [] t37638 = true := by
  dsimp only [t37638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69469_ok,t69470_ok,t69471_ok,t69472_ok,t69473_ok]
  decide +kernel
def t37637 : CertTree := (.branch false t69464 [(2,t69465),(3,t69466),(5,t69467),(7,t69468)])
theorem t37637_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,7,0,4,6] [] [] t37637 = true := by
  dsimp only [t37637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69464_ok,t69465_ok,t69466_ok,t69467_ok,t69468_ok]
  decide +kernel
def t37636 : CertTree := (.advance 4 6 t69463)
theorem t37636_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,0,0,4,6] [] [] t37636 = true := by
  dsimp only [t37636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69463_ok]
  decide +kernel
def t37635 : CertTree := (.advance 3 5 t69462)
theorem t37635_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,0,0,4,6] [] [] t37635 = true := by
  dsimp only [t37635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69462_ok]
  decide +kernel
def t37634 : CertTree := (.branch false t69457 [(3,t69458),(5,t69459),(6,t69460),(7,t69461)])
theorem t37634_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,0,0,4,6] [] [] t37634 = true := by
  dsimp only [t37634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69457_ok,t69458_ok,t69459_ok,t69460_ok,t69461_ok]
  decide +kernel
def t37633 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37633_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,0,4,6] [7] [] t37633 = true := by
  decide +kernel
def t37632 : CertTree := (.branch false t69452 [(2,t69453),(3,t69454),(5,t69455),(6,t69456)])
theorem t37632_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,6,4,7] [] [] t37632 = true := by
  dsimp only [t37632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69452_ok,t69453_ok,t69454_ok,t69455_ok,t69456_ok]
  decide +kernel
def t37631 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t37631_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,7,6,4,0] [] [] t37631 = true := by
  decide +kernel
def t37630 : CertTree := (.dual 10000 [(714,p 0x15294914a41524e612728f34618828c2),(357,p 0x15294914a4131ce60e728b1c318818c2),(358,p 0x1529490e738b1c318818c2),(5357,p 0x5294)] [])
theorem t37630_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,0,6,4,0] [] [] t37630 = true := by
  decide +kernel
def t37629 : CertTree := (.dual 3333 [(272,p 0x15294914a4154c9314398834518828c2),(68,p 0x15294914a4133c731431882c518828c2),(2041,p 0x5294)] [])
theorem t37629_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,0,6,4,0] [] [] t37629 = true := by
  decide +kernel
def t37628 : CertTree := (.dual 10001 [(667,p 0x15294914a41544831468a41852082902),(666,p 0xa94a48a52099e398a2c520c2904),(1334,p 0x54a52479a318a),(666,p 0x5294)] [])
theorem t37628_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,0,6,4,0] [] [] t37628 = true := by
  decide +kernel
def t37627 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t37627_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,6,4,0] [7] [] t37627 = true := by
  decide +kernel
def t37626 : CertTree := (.branch false t69447 [(2,t69448),(3,t69449),(5,t69450),(7,t69451)])
theorem t37626_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,6,0,4,7] [] [] t37626 = true := by
  dsimp only [t37626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69447_ok,t69448_ok,t69449_ok,t69450_ok,t69451_ok]
  decide +kernel
def t37625 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t37625_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,6,7,4,0] [] [] t37625 = true := by
  decide +kernel
def t37624 : CertTree := (.dual 10000 [(909,p 0x1529492a520e250612828f34518828c2),(303,p 0x15294926420e1c318818c2),(5758,p 0x5294)] [])
theorem t37624_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,6,0,4,0] [] [] t37624 = true := by
  decide +kernel
def t37623 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2),(5778,p 0x5294)] [])
theorem t37623_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,6,0,4,0] [] [] t37623 = true := by
  decide +kernel
def t37622 : CertTree := (.branch false t69442 [(3,t69443),(5,t69444),(7,t69445),(9,t69446)])
theorem t37622_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,6,0,4,0] [] [] t37622 = true := by
  dsimp only [t37622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69442_ok,t69443_ok,t69444_ok,t69445_ok,t69446_ok]
  decide +kernel
def t37621 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37621_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,6,0,4,0] [7] [] t37621 = true := by
  decide +kernel
def t37620 : CertTree := (.branch false t69436 [(2,t69437),(3,t69438),(6,t69439),(7,t69440),(9,t69441)])
theorem t37620_ok : checkTreeNode 11 72 8 [3,2,0,0,1,6,0,0,4,0] [] [] t37620 = true := by
  dsimp only [t37620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69436_ok,t69437_ok,t69438_ok,t69439_ok,t69440_ok,t69441_ok]
  decide +kernel
def t17661 : CertTree := (.branch false t37633 [(2,t37634),(3,t37635),(5,t37636),(6,t37637),(7,t37638)])
theorem t17661_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,0,0,4,6] [] [] t17661 = true := by
  dsimp only [t17661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37633_ok,t37634_ok,t37635_ok,t37636_ok,t37637_ok,t37638_ok]
  decide +kernel
def t17660 : CertTree := (.branch false t37627 [(2,t37628),(3,t37629),(5,t37630),(6,t37631),(9,t37632)])
theorem t17660_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,0,6,4,0] [] [] t17660 = true := by
  dsimp only [t17660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37627_ok,t37628_ok,t37629_ok,t37630_ok,t37631_ok,t37632_ok]
  decide +kernel
def t17659 : CertTree := (.branch false t37621 [(2,t37622),(3,t37623),(5,t37624),(7,t37625),(9,t37626)])
theorem t17659_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,6,0,4,0] [] [] t17659 = true := by
  dsimp only [t17659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37621_ok,t37622_ok,t37623_ok,t37624_ok,t37625_ok,t37626_ok]
  decide +kernel
def t17658 : CertTree := (.advance 4 6 t37620)
theorem t17658_ok : checkTreeNode 11 72 7 [3,2,0,0,1,6,0,0,4,0] [] [] t17658 = true := by
  dsimp only [t17658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37620_ok]
  decide +kernel
def t17657 : CertTree := (.dual 9999 [(833,p 0x2a529255544831439882c518828c2),(278,p 0x2a52925533c731439882c518828c2),(833,p 0x1529492679a318a),(278,p 0xa5284210),(3889,p 0x5294)] [])
theorem t17657_ok : checkTreeNode 11 72 7 [3,2,0,6,1,0,0,0,4,0] [] [] t17657 = true := by
  decide +kernel
def t17656 : CertTree := (.dual 10000 [(1111,p 0x2a52925533c731468a41852082902),(2222,p 0x1529492679a318a),(2223,p 0xa52839ce)] [])
theorem t17656_ok : checkTreeNode 11 72 7 [3,2,6,0,1,0,0,0,4,0] [] [] t17656 = true := by
  decide +kernel
def t17655 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t17655_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,0,0,4,0] [6] [] t17655 = true := by
  decide +kernel
def t6256 : CertTree := (.branch false t17655 [(2,t17656),(3,t17657),(5,t17658),(6,t17659),(7,t17660),(9,t17661)])
theorem t6256_ok : checkTreeNode 11 72 6 [3,2,0,0,1,0,0,0,4,0] [] [] t6256 = true := by
  dsimp only [t6256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17655_ok,t17656_ok,t17657_ok,t17658_ok,t17659_ok,t17660_ok,t17661_ok]
  decide +kernel
def t1765 : CertTree := (.dual 30 [(1,p 0x55555520c51e68a310b),(2,p 0x5555511cc51a5883109),(2,p 0x5553cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t1765_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,0,0,0,3] [4] [] t1765 = true := by
  decide +kernel
def t1739 : CertTree := (.advance 0 2 t6256)
theorem t1739_ok : checkTreeNode 11 72 5 [3,2,0,0,1,0,0,0,4,0] [] [] t1739 = true := by
  dsimp only [t1739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6256_ok]
  decide +kernel
end Pure11L72
