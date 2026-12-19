import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229284 : CertTree := (.conflictDup 2 5 7 10)
theorem t229284_ok : checkTreeNode 11 72 17 [1,14,11,8,4,6,3,16,5,2] [] [] t229284 = true := by
  decide +kernel
def t229283 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229283_ok : checkTreeNode 11 72 17 [1,14,11,8,4,6,3,0,5,2] [16] [] t229283 = true := by
  decide +kernel
def t227258 : CertTree := (.branch false t229283 [(7,t229284)])
theorem t227258_ok : checkTreeNode 11 72 16 [1,14,11,8,4,6,3,0,5,2] [] [] t227258 = true := by
  dsimp only [t227258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229283_ok,t229284_ok]
  decide +kernel
def t227257 : CertTree := (.conflictDup 2 4 7 10)
theorem t227257_ok : checkTreeNode 11 72 16 [1,11,8,14,4,6,3,15,5,2] [] [] t227257 = true := by
  decide +kernel
def t227256 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t227256_ok : checkTreeNode 11 72 16 [1,11,8,14,4,6,3,0,5,2] [15] [] t227256 = true := by
  decide +kernel
def t223434 : CertTree := (.conflictDup 3 7 7 10)
theorem t223434_ok : checkTreeNode 11 72 15 [1,0,11,8,4,6,3,14,5,2] [] [] t223434 = true := by
  decide +kernel
def t223433 : CertTree := (.advance 0 2 t227258)
theorem t223433_ok : checkTreeNode 11 72 15 [1,14,11,8,4,6,3,0,5,2] [] [] t223433 = true := by
  dsimp only [t223433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227258_ok]
  decide +kernel
def t223432 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t223432_ok : checkTreeNode 11 72 15 [1,0,11,8,4,6,3,0,5,2] [14] [] t223432 = true := by
  decide +kernel
def t223431 : CertTree := (.conflictDup 1 3 7 9)
theorem t223431_ok : checkTreeNode 11 72 15 [1,11,8,0,4,6,3,14,5,2] [] [] t223431 = true := by
  decide +kernel
def t223430 : CertTree := (.branch false t227256 [(7,t227257)])
theorem t223430_ok : checkTreeNode 11 72 15 [1,11,8,14,4,6,3,0,5,2] [] [] t223430 = true := by
  dsimp only [t223430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227256_ok,t227257_ok]
  decide +kernel
def t223429 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t223429_ok : checkTreeNode 11 72 15 [1,11,8,0,4,6,3,0,5,2] [14] [] t223429 = true := by
  decide +kernel
def t214414 : CertTree := (.branch false t223432 [(1,t223433),(7,t223434)])
theorem t214414_ok : checkTreeNode 11 72 14 [1,0,11,8,4,6,3,0,5,2] [] [] t214414 = true := by
  dsimp only [t214414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223432_ok,t223433_ok,t223434_ok]
  decide +kernel
def t214413 : CertTree := (.branch false t223429 [(3,t223430),(7,t223431)])
theorem t214413_ok : checkTreeNode 11 72 14 [1,11,8,0,4,6,3,0,5,2] [] [] t214413 = true := by
  dsimp only [t214413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223429_ok,t223430_ok,t223431_ok]
  decide +kernel
def t214412 : CertTree := (.conflictDup 5 7 7 9)
theorem t214412_ok : checkTreeNode 11 72 14 [1,8,0,6,4,13,3,11,5,2] [12] [] t214412 = true := by
  decide +kernel
def t214411 : CertTree := (.conflictDup 1 3 6 10)
theorem t214411_ok : checkTreeNode 11 72 14 [1,8,13,6,4,0,3,11,5,2] [12] [] t214411 = true := by
  decide +kernel
def t214410 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214410_ok : checkTreeNode 11 72 14 [1,8,0,6,4,0,3,11,5,2] [13,12] [] t214410 = true := by
  decide +kernel
def t214409 : CertTree := (.conflictDup 4 7 7 9)
theorem t214409_ok : checkTreeNode 11 72 14 [1,8,0,6,4,11,3,13,5,2] [12] [] t214409 = true := by
  decide +kernel
def t214408 : CertTree := (.conflictDup 1 3 3 6)
theorem t214408_ok : checkTreeNode 11 72 14 [1,8,13,6,4,11,3,0,5,2] [12] [] t214408 = true := by
  decide +kernel
def t214407 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214407_ok : checkTreeNode 11 72 14 [1,8,0,6,4,11,3,0,5,2] [13,12] [] t214407 = true := by
  decide +kernel
def t196151 : CertTree := (.advance 4 7 t214414)
theorem t196151_ok : checkTreeNode 11 72 13 [1,0,11,8,4,6,3,0,5,2] [] [] t196151 = true := by
  dsimp only [t196151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214414_ok]
  decide +kernel
def t196150 : CertTree := (.conflictDup 2 4 7 10)
theorem t196150_ok : checkTreeNode 11 72 13 [1,0,8,11,4,6,3,12,5,2] [] [] t196150 = true := by
  decide +kernel
def t196149 : CertTree := (.conflictDup 0 2 4 7)
theorem t196149_ok : checkTreeNode 11 72 13 [1,12,8,11,4,6,3,0,5,2] [] [] t196149 = true := by
  decide +kernel
def t196148 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t196148_ok : checkTreeNode 11 72 13 [1,0,8,11,4,6,3,0,5,2] [12] [] t196148 = true := by
  decide +kernel
def t196147 : CertTree := (.advance 4 7 t214413)
theorem t196147_ok : checkTreeNode 11 72 13 [1,11,8,0,4,6,3,0,5,2] [] [] t196147 = true := by
  dsimp only [t196147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214413_ok]
  decide +kernel
def t196146 : CertTree := (.conflictDup 4 6 7 9)
theorem t196146_ok : checkTreeNode 11 72 13 [1,8,0,6,4,12,3,11,5,2] [] [] t196146 = true := by
  decide +kernel
def t196145 : CertTree := (.conflictDup 2 4 7 10)
theorem t196145_ok : checkTreeNode 11 72 13 [1,8,12,6,4,0,3,11,5,2] [] [] t196145 = true := by
  decide +kernel
def t196144 : CertTree := (.branch false t214410 [(2,t214411),(5,t214412)])
theorem t196144_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,3,11,5,2] [12] [] t196144 = true := by
  dsimp only [t196144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214410_ok,t214411_ok,t214412_ok]
  decide +kernel
def t196143 : CertTree := (.conflictDup 4 6 6 8)
theorem t196143_ok : checkTreeNode 11 72 13 [1,8,0,6,4,11,3,12,5,2] [] [] t196143 = true := by
  decide +kernel
def t196142 : CertTree := (.conflictDup 2 4 4 7)
theorem t196142_ok : checkTreeNode 11 72 13 [1,8,12,6,4,11,3,0,5,2] [] [] t196142 = true := by
  decide +kernel
def t196141 : CertTree := (.branch false t214407 [(2,t214408),(7,t214409)])
theorem t196141_ok : checkTreeNode 11 72 13 [1,8,0,6,4,11,3,0,5,2] [12] [] t196141 = true := by
  dsimp only [t196141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214407_ok,t214408_ok,t214409_ok]
  decide +kernel
def t196140 : CertTree := (.conflictDup 1 3 7 10)
theorem t196140_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,3,12,5,2] [] [] t196140 = true := by
  decide +kernel
def t196139 : CertTree := (.conflictDup 1 3 4 7)
theorem t196139_ok : checkTreeNode 11 72 13 [1,8,11,6,4,12,3,0,5,2] [] [] t196139 = true := by
  decide +kernel
def t196138 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t196138_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,3,0,5,2] [12] [] t196138 = true := by
  decide +kernel
def t167517 : CertTree := (.conflictDup 3 6 7 10)
theorem t167517_ok : checkTreeNode 11 72 12 [1,0,0,8,4,6,3,11,5,2] [] [] t167517 = true := by
  decide +kernel
def t167516 : CertTree := (.advance 3 5 t196151)
theorem t167516_ok : checkTreeNode 11 72 12 [1,0,11,8,4,6,3,0,5,2] [] [] t167516 = true := by
  dsimp only [t167516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196151_ok]
  decide +kernel
def t167515 : CertTree := (.conflictDup 0 2 3 5)
theorem t167515_ok : checkTreeNode 11 72 12 [1,11,0,8,4,6,3,0,5,2] [] [] t167515 = true := by
  decide +kernel
def t167514 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t167514_ok : checkTreeNode 11 72 12 [1,0,0,8,4,6,3,0,5,2] [11] [] t167514 = true := by
  decide +kernel
def t167513 : CertTree := (.dual 10000 [(833,p 0xf18830e1882),(3334,p 0x10840a1082)] [])
theorem t167513_ok : checkTreeNode 11 72 12 [1,0,8,0,4,6,3,11,5,2] [] [] t167513 = true := by
  decide +kernel
def t167512 : CertTree := (.branch false t196148 [(1,t196149),(7,t196150)])
theorem t167512_ok : checkTreeNode 11 72 12 [1,0,8,11,4,6,3,0,5,2] [] [] t167512 = true := by
  dsimp only [t167512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196148_ok,t196149_ok,t196150_ok]
  decide +kernel
def t167511 : CertTree := (.advance 0 2 t196147)
theorem t167511_ok : checkTreeNode 11 72 12 [1,11,8,0,4,6,3,0,5,2] [] [] t167511 = true := by
  dsimp only [t167511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196147_ok]
  decide +kernel
def t167510 : CertTree := (.dual 10000 [(833,p 0x2a520e290614828f18830e1882),(3334,p 0x10840a1082)] [])
theorem t167510_ok : checkTreeNode 11 72 12 [1,0,8,0,4,6,3,0,5,2] [11] [] t167510 = true := by
  decide +kernel
def t167509 : CertTree := (.conflictDup 2 5 7 10)
theorem t167509_ok : checkTreeNode 11 72 12 [1,0,8,6,4,9,3,11,5,2] [] [] t167509 = true := by
  decide +kernel
def t167508 : CertTree := (.conflictDup 0 2 5 7)
theorem t167508_ok : checkTreeNode 11 72 12 [1,11,8,6,4,9,3,0,5,2] [] [] t167508 = true := by
  decide +kernel
def t167507 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t167507_ok : checkTreeNode 11 72 12 [1,0,8,6,4,9,3,0,5,2] [11] [] t167507 = true := by
  decide +kernel
def t167506 : CertTree := (.branch false t196144 [(2,t196145),(5,t196146)])
theorem t167506_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,3,11,5,2] [] [] t167506 = true := by
  dsimp only [t167506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196144_ok,t196145_ok,t196146_ok]
  decide +kernel
def t167505 : CertTree := (.branch false t196141 [(2,t196142),(7,t196143)])
theorem t167505_ok : checkTreeNode 11 72 12 [1,8,0,6,4,11,3,0,5,2] [] [] t167505 = true := by
  dsimp only [t167505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196141_ok,t196142_ok,t196143_ok]
  decide +kernel
def t167504 : CertTree := (.branch false t196138 [(5,t196139),(7,t196140)])
theorem t167504_ok : checkTreeNode 11 72 12 [1,8,11,6,4,0,3,0,5,2] [] [] t167504 = true := by
  dsimp only [t167504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196138_ok,t196139_ok,t196140_ok]
  decide +kernel
def t167503 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t167503_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,3,0,5,2] [11] [] t167503 = true := by
  decide +kernel
def t167502 : CertTree := (.conflictDup 2 5 7 10)
theorem t167502_ok : checkTreeNode 11 72 12 [1,9,6,8,4,0,3,11,5,2] [] [] t167502 = true := by
  decide +kernel
def t167501 : CertTree := (.conflictDup 2 4 5 7)
theorem t167501_ok : checkTreeNode 11 72 12 [1,9,6,8,4,11,3,0,5,2] [] [] t167501 = true := by
  decide +kernel
def t167500 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t167500_ok : checkTreeNode 11 72 12 [1,9,6,8,4,0,3,0,5,2] [11] [] t167500 = true := by
  decide +kernel
def t167499 : CertTree := (.conflictDup 1 3 6 8)
theorem t167499_ok : checkTreeNode 11 72 12 [1,8,6,0,4,0,3,11,5,2] [10] [] t167499 = true := by
  decide +kernel
def t167498 : CertTree := (.conflictDup 1 3 5 7)
theorem t167498_ok : checkTreeNode 11 72 12 [1,8,6,0,4,11,3,0,5,2] [10] [] t167498 = true := by
  decide +kernel
def t167497 : CertTree := (.conflictDup 0 3 3 5)
theorem t167497_ok : checkTreeNode 11 72 12 [1,8,6,11,4,0,3,0,5,2] [10] [] t167497 = true := by
  decide +kernel
def t167496 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t167496_ok : checkTreeNode 11 72 12 [1,8,6,0,4,0,3,0,5,2] [11,10] [] t167496 = true := by
  decide +kernel
def t167495 : CertTree := (.conflictDup 4 6 8 10)
theorem t167495_ok : checkTreeNode 11 72 12 [1,6,0,10,4,9,3,5,11,2] [] [] t167495 = true := by
  decide +kernel
def t167494 : CertTree := (.conflictDup 1 3 5 8)
theorem t167494_ok : checkTreeNode 11 72 12 [1,6,11,10,4,9,3,5,0,2] [] [] t167494 = true := by
  decide +kernel
def t167493 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167493_ok : checkTreeNode 11 72 12 [1,6,0,10,4,9,3,5,0,2] [11] [] t167493 = true := by
  decide +kernel
def t167492 : CertTree := (.conflictDup 4 6 7 9)
theorem t167492_ok : checkTreeNode 11 72 12 [1,6,0,9,4,11,3,5,10,2] [] [] t167492 = true := by
  decide +kernel
def t167491 : CertTree := (.conflictDup 1 3 7 10)
theorem t167491_ok : checkTreeNode 11 72 12 [1,6,11,9,4,0,3,5,10,2] [] [] t167491 = true := by
  decide +kernel
def t167490 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t167490_ok : checkTreeNode 11 72 12 [1,6,0,9,4,0,3,5,10,2] [11] [] t167490 = true := by
  decide +kernel
def t167489 : CertTree := (.conflictDup 3 5 8 10)
theorem t167489_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,3,5,11,2] [] [] t167489 = true := by
  decide +kernel
def t167488 : CertTree := (.conflictDup 2 4 5 8)
theorem t167488_ok : checkTreeNode 11 72 12 [1,6,10,9,4,11,3,5,0,2] [] [] t167488 = true := by
  decide +kernel
def t167487 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167487_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,3,5,0,2] [11] [] t167487 = true := by
  decide +kernel
def t167486 : CertTree := (.conflictDup 5 7 8 10)
theorem t167486_ok : checkTreeNode 11 72 12 [1,6,9,0,4,10,3,5,11,2] [] [] t167486 = true := by
  decide +kernel
def t167485 : CertTree := (.conflictDup 1 3 3 5)
theorem t167485_ok : checkTreeNode 11 72 12 [1,6,9,11,4,10,3,5,0,2] [] [] t167485 = true := by
  decide +kernel
def t167484 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t167484_ok : checkTreeNode 11 72 12 [1,6,9,0,4,10,3,5,0,2] [11] [] t167484 = true := by
  decide +kernel
def t167483 : CertTree := (.conflictDup 0 3 7 9)
theorem t167483_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,3,5,11,2] [] [] t167483 = true := by
  decide +kernel
def t167482 : CertTree := (.conflictDup 2 4 5 8)
theorem t167482_ok : checkTreeNode 11 72 12 [1,6,9,10,4,11,3,5,0,2] [] [] t167482 = true := by
  decide +kernel
def t167481 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167481_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,3,5,0,2] [11] [] t167481 = true := by
  decide +kernel
def t167480 : CertTree := (.conflictDup 6 8 8 10)
theorem t167480_ok : checkTreeNode 11 72 12 [1,6,0,0,4,5,3,10,11,2] [] [] t167480 = true := by
  decide +kernel
def t167479 : CertTree := (.dual 4 [(1,p 0x52521c318818c2),(1,p 0xa4a418c6)] [])
theorem t167479_ok : checkTreeNode 11 72 12 [1,6,0,11,4,5,3,10,0,2] [] [] t167479 = true := by
  decide +kernel
def t167478 : CertTree := (.conflictDup 0 3 5 8)
theorem t167478_ok : checkTreeNode 11 72 12 [1,6,11,0,4,5,3,10,0,2] [] [] t167478 = true := by
  decide +kernel
def t167477 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t167477_ok : checkTreeNode 11 72 12 [1,6,0,0,4,5,3,10,0,2] [11] [] t167477 = true := by
  decide +kernel
def t167476 : CertTree := (.dual 2 [(1,p 0x44841c18c6),(1,p 0x18c6)] [])
theorem t167476_ok : checkTreeNode 11 72 12 [1,6,0,10,4,5,3,0,11,2] [] [] t167476 = true := by
  decide +kernel
def t167475 : CertTree := (.conflictDup 3 5 6 8)
theorem t167475_ok : checkTreeNode 11 72 12 [1,6,0,10,4,5,3,11,0,2] [] [] t167475 = true := by
  decide +kernel
def t167474 : CertTree := (.dual 2 [(1,p 0xaa2420e)] [])
theorem t167474_ok : checkTreeNode 11 72 12 [1,6,11,10,4,5,3,0,0,2] [] [] t167474 = true := by
  decide +kernel
def t167473 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t167473_ok : checkTreeNode 11 72 12 [1,6,0,10,4,5,3,0,0,2] [11] [] t167473 = true := by
  decide +kernel
def t130911 : CertTree := (.branch false t167514 [(1,t167515),(2,t167516),(7,t167517)])
theorem t130911_ok : checkTreeNode 11 72 11 [1,0,0,8,4,6,3,0,5,2] [] [] t130911 = true := by
  dsimp only [t130911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167514_ok,t167515_ok,t167516_ok,t167517_ok]
  decide +kernel
def t130910 : CertTree := (.branch false t167510 [(1,t167511),(3,t167512),(7,t167513)])
theorem t130910_ok : checkTreeNode 11 72 11 [1,0,8,0,4,6,3,0,5,2] [] [] t130910 = true := by
  dsimp only [t130910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167510_ok,t167511_ok,t167512_ok,t167513_ok]
  decide +kernel
def t130909 : CertTree := (.branch false t167507 [(1,t167508),(7,t167509)])
theorem t130909_ok : checkTreeNode 11 72 11 [1,0,8,6,4,9,3,0,5,2] [] [] t130909 = true := by
  dsimp only [t130909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167507_ok,t167508_ok,t167509_ok]
  decide +kernel
def t130908 : CertTree := (.branch false t167503 [(2,t167504),(5,t167505),(7,t167506)])
theorem t130908_ok : checkTreeNode 11 72 11 [1,8,0,6,4,0,3,0,5,2] [] [] t130908 = true := by
  dsimp only [t130908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167503_ok,t167504_ok,t167505_ok,t167506_ok]
  decide +kernel
def t130907 : CertTree := (.branch false t167500 [(5,t167501),(7,t167502)])
theorem t130907_ok : checkTreeNode 11 72 11 [1,9,6,8,4,0,3,0,5,2] [] [] t130907 = true := by
  dsimp only [t130907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167500_ok,t167501_ok,t167502_ok]
  decide +kernel
def t130906 : CertTree := (.conflictDup 0 3 7 9)
theorem t130906_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,3,10,5,2] [] [] t130906 = true := by
  decide +kernel
def t130905 : CertTree := (.conflictDup 1 3 4 6)
theorem t130905_ok : checkTreeNode 11 72 11 [1,8,6,0,4,10,3,0,5,2] [] [] t130905 = true := by
  decide +kernel
def t130904 : CertTree := (.conflictDup 1 3 3 5)
theorem t130904_ok : checkTreeNode 11 72 11 [1,8,6,10,4,0,3,0,5,2] [] [] t130904 = true := by
  decide +kernel
def t130903 : CertTree := (.branch false t167496 [(3,t167497),(5,t167498),(7,t167499)])
theorem t130903_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,3,0,5,2] [10] [] t130903 = true := by
  dsimp only [t130903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167496_ok,t167497_ok,t167498_ok,t167499_ok]
  decide +kernel
def t130902 : CertTree := (.conflictDup 4 6 7 9)
theorem t130902_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,3,5,9,2] [] [] t130902 = true := by
  decide +kernel
def t130901 : CertTree := (.conflictDup 3 5 7 9)
theorem t130901_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,3,5,9,2] [] [] t130901 = true := by
  decide +kernel
def t130900 : CertTree := (.conflictDup 1 3 7 10)
theorem t130900_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,3,5,9,2] [] [] t130900 = true := by
  decide +kernel
def t130899 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t130899_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,3,5,9,2] [10] [] t130899 = true := by
  decide +kernel
def t130898 : CertTree := (.conflictDup 5 7 8 10)
theorem t130898_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,3,5,10,2] [] [] t130898 = true := by
  decide +kernel
def t130897 : CertTree := (.branch false t167493 [(2,t167494),(8,t167495)])
theorem t130897_ok : checkTreeNode 11 72 11 [1,6,0,10,4,9,3,5,0,2] [] [] t130897 = true := by
  dsimp only [t130897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167493_ok,t167494_ok,t167495_ok]
  decide +kernel
def t130896 : CertTree := (.conflictDup 0 3 5 8)
theorem t130896_ok : checkTreeNode 11 72 11 [1,6,10,0,4,9,3,5,0,2] [] [] t130896 = true := by
  decide +kernel
def t130895 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t130895_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,3,5,0,2] [10] [] t130895 = true := by
  decide +kernel
def t130894 : CertTree := (.branch false t167490 [(2,t167491),(5,t167492)])
theorem t130894_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,3,5,10,2] [] [] t130894 = true := by
  dsimp only [t130894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167490_ok,t167491_ok,t167492_ok]
  decide +kernel
def t130893 : CertTree := (.conflictDup 3 5 5 7)
theorem t130893_ok : checkTreeNode 11 72 11 [1,6,0,9,4,10,3,5,0,2] [] [] t130893 = true := by
  decide +kernel
def t130892 : CertTree := (.branch false t167487 [(5,t167488),(8,t167489)])
theorem t130892_ok : checkTreeNode 11 72 11 [1,6,10,9,4,0,3,5,0,2] [] [] t130892 = true := by
  dsimp only [t130892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167487_ok,t167488_ok,t167489_ok]
  decide +kernel
def t130891 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t130891_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,3,5,0,2] [10] [] t130891 = true := by
  decide +kernel
def t130890 : CertTree := (.conflictDup 1 3 7 9)
theorem t130890_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,3,5,10,2] [] [] t130890 = true := by
  decide +kernel
def t130889 : CertTree := (.branch false t167484 [(3,t167485),(8,t167486)])
theorem t130889_ok : checkTreeNode 11 72 11 [1,6,9,0,4,10,3,5,0,2] [] [] t130889 = true := by
  dsimp only [t130889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167484_ok,t167485_ok,t167486_ok]
  decide +kernel
def t130888 : CertTree := (.branch false t167481 [(5,t167482),(8,t167483)])
theorem t130888_ok : checkTreeNode 11 72 11 [1,6,9,10,4,0,3,5,0,2] [] [] t130888 = true := by
  dsimp only [t130888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167481_ok,t167482_ok,t167483_ok]
  decide +kernel
def t130887 : CertTree := (.dual 9997 [(247,p 0x54a4a0524e4c831468a41852082902),(185,p 0x54a4a0524e4c831458a41852082902),(617,p 0x54a4a0524e4c831458a41842082102),(247,p 0x54a4a0524e44831458a41842082102),(185,p 0x54a4a0524e44731458a41842082102),(62,p 0x4a52)] [])
theorem t130887_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,3,5,0,2] [10] [] t130887 = true := by
  decide +kernel
def t130886 : CertTree := (.conflictDup 4 7 8 10)
theorem t130886_ok : checkTreeNode 11 72 11 [1,6,0,0,4,5,3,0,10,2] [] [] t130886 = true := by
  decide +kernel
def t130885 : CertTree := (.branch false t167477 [(2,t167478),(3,t167479),(8,t167480)])
theorem t130885_ok : checkTreeNode 11 72 11 [1,6,0,0,4,5,3,10,0,2] [] [] t130885 = true := by
  dsimp only [t130885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167477_ok,t167478_ok,t167479_ok,t167480_ok]
  decide +kernel
def t130884 : CertTree := (.branch false t167473 [(2,t167474),(7,t167475),(8,t167476)])
theorem t130884_ok : checkTreeNode 11 72 11 [1,6,0,10,4,5,3,0,0,2] [] [] t130884 = true := by
  dsimp only [t130884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167473_ok,t167474_ok,t167475_ok,t167476_ok]
  decide +kernel
def t130883 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t130883_ok : checkTreeNode 11 72 11 [1,6,10,0,4,5,3,0,0,2] [] [] t130883 = true := by
  decide +kernel
def t130882 : CertTree := (.dual 9998 [(571,p 0xaaa520e290614828f34618830c2),(858,p 0xa94840d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t130882_ok : checkTreeNode 11 72 11 [1,6,0,0,4,5,3,0,0,2] [10] [] t130882 = true := by
  decide +kernel
def t91249 : CertTree := (.advance 4 6 t130911)
theorem t91249_ok : checkTreeNode 11 72 10 [1,0,0,8,4,6,3,0,5,2] [] [] t91249 = true := by
  dsimp only [t91249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130911_ok]
  decide +kernel
def t91248 : CertTree := (.advance 4 6 t130910)
theorem t91248_ok : checkTreeNode 11 72 10 [1,0,8,0,4,6,3,0,5,2] [] [] t91248 = true := by
  dsimp only [t91248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130910_ok]
  decide +kernel
def t91247 : CertTree := (.conflictDup 4 6 7 9)
theorem t91247_ok : checkTreeNode 11 72 10 [1,0,0,6,4,9,3,8,5,2] [] [] t91247 = true := by
  decide +kernel
def t91246 : CertTree := (.conflictDup 2 4 7 10)
theorem t91246_ok : checkTreeNode 11 72 10 [1,0,9,6,4,0,3,8,5,2] [] [] t91246 = true := by
  decide +kernel
def t91245 : CertTree := (.conflictDup 0 2 3 5)
theorem t91245_ok : checkTreeNode 11 72 10 [1,9,0,6,4,0,3,8,5,2] [] [] t91245 = true := by
  decide +kernel
def t91244 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t91244_ok : checkTreeNode 11 72 10 [1,0,0,6,4,0,3,8,5,2] [9] [] t91244 = true := by
  decide +kernel
def t91243 : CertTree := (.conflictDup 4 6 6 8)
theorem t91243_ok : checkTreeNode 11 72 10 [1,0,0,6,4,8,3,9,5,2] [] [] t91243 = true := by
  decide +kernel
def t91242 : CertTree := (.conflictDup 2 4 4 7)
theorem t91242_ok : checkTreeNode 11 72 10 [1,0,9,6,4,8,3,0,5,2] [] [] t91242 = true := by
  decide +kernel
def t91241 : CertTree := (.conflictDup 0 2 3 5)
theorem t91241_ok : checkTreeNode 11 72 10 [1,9,0,6,4,8,3,0,5,2] [] [] t91241 = true := by
  decide +kernel
def t91240 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t91240_ok : checkTreeNode 11 72 10 [1,0,0,6,4,8,3,0,5,2] [9] [] t91240 = true := by
  decide +kernel
def t91239 : CertTree := (.conflictDup 2 4 7 9)
theorem t91239_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,3,9,5,2] [] [] t91239 = true := by
  decide +kernel
def t91238 : CertTree := (.advance 3 5 t130909)
theorem t91238_ok : checkTreeNode 11 72 10 [1,0,8,6,4,9,3,0,5,2] [] [] t91238 = true := by
  dsimp only [t91238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130909_ok]
  decide +kernel
def t91237 : CertTree := (.conflictDup 0 2 3 5)
theorem t91237_ok : checkTreeNode 11 72 10 [1,9,8,6,4,0,3,0,5,2] [] [] t91237 = true := by
  decide +kernel
def t91236 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91236_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,3,0,5,2] [9] [] t91236 = true := by
  decide +kernel
def t91235 : CertTree := (.advance 3 5 t130908)
theorem t91235_ok : checkTreeNode 11 72 10 [1,8,0,6,4,0,3,0,5,2] [] [] t91235 = true := by
  dsimp only [t91235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130908_ok]
  decide +kernel
def t91234 : CertTree := (.conflictDup 4 6 7 9)
theorem t91234_ok : checkTreeNode 11 72 10 [1,0,6,0,4,9,3,8,5,2] [] [] t91234 = true := by
  decide +kernel
def t91233 : CertTree := (.conflictDup 2 4 7 10)
theorem t91233_ok : checkTreeNode 11 72 10 [1,0,6,9,4,0,3,8,5,2] [] [] t91233 = true := by
  decide +kernel
def t91232 : CertTree := (.conflictDup 1 3 7 10)
theorem t91232_ok : checkTreeNode 11 72 10 [1,9,6,0,4,0,3,8,5,2] [] [] t91232 = true := by
  decide +kernel
def t91231 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91231_ok : checkTreeNode 11 72 10 [1,0,6,0,4,0,3,8,5,2] [9] [] t91231 = true := by
  decide +kernel
def t91230 : CertTree := (.conflictDup 4 6 6 8)
theorem t91230_ok : checkTreeNode 11 72 10 [1,0,6,0,4,8,3,9,5,2] [] [] t91230 = true := by
  decide +kernel
def t91229 : CertTree := (.conflictDup 2 4 4 7)
theorem t91229_ok : checkTreeNode 11 72 10 [1,0,6,9,4,8,3,0,5,2] [] [] t91229 = true := by
  decide +kernel
def t91228 : CertTree := (.conflictDup 1 3 4 7)
theorem t91228_ok : checkTreeNode 11 72 10 [1,9,6,0,4,8,3,0,5,2] [] [] t91228 = true := by
  decide +kernel
def t91227 : CertTree := (.dual 80 [(3,p 0x2a520e290610828f1c83162882),(2,p 0x15290710830b14830e1882),(12,p 0x990838b10830e1882)] [])
theorem t91227_ok : checkTreeNode 11 72 10 [1,0,6,0,4,8,3,0,5,2] [9] [] t91227 = true := by
  decide +kernel
def t91226 : CertTree := (.conflictDup 2 4 7 9)
theorem t91226_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,3,9,5,2] [] [] t91226 = true := by
  decide +kernel
def t91225 : CertTree := (.conflictDup 3 5 5 7)
theorem t91225_ok : checkTreeNode 11 72 10 [1,0,6,8,4,9,3,0,5,2] [] [] t91225 = true := by
  decide +kernel
def t91224 : CertTree := (.advance 0 2 t130907)
theorem t91224_ok : checkTreeNode 11 72 10 [1,9,6,8,4,0,3,0,5,2] [] [] t91224 = true := by
  dsimp only [t91224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130907_ok]
  decide +kernel
def t91223 : CertTree := (.dual 10002 [(833,p 0x1529071e398a1cc4122082),(834,p 0x1529071e398a18c40e1882),(833,p 0x18c60a1082)] [])
theorem t91223_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,3,0,5,2] [9] [] t91223 = true := by
  decide +kernel
def t91222 : CertTree := (.branch false t130903 [(3,t130904),(5,t130905),(7,t130906)])
theorem t91222_ok : checkTreeNode 11 72 10 [1,8,6,0,4,0,3,0,5,2] [] [] t91222 = true := by
  dsimp only [t91222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130903_ok,t130904_ok,t130905_ok,t130906_ok]
  decide +kernel
def t91221 : CertTree := (.conflictDup 2 5 6 9)
theorem t91221_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,3,5,9,2] [] [] t91221 = true := by
  decide +kernel
def t91220 : CertTree := (.conflictDup 2 5 5 8)
theorem t91220_ok : checkTreeNode 11 72 10 [1,0,7,6,4,9,3,5,0,2] [] [] t91220 = true := by
  decide +kernel
def t91219 : CertTree := (.conflictDup 0 2 3 5)
theorem t91219_ok : checkTreeNode 11 72 10 [1,9,7,6,4,0,3,5,0,2] [] [] t91219 = true := by
  decide +kernel
def t91218 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91218_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,3,5,0,2] [9] [] t91218 = true := by
  decide +kernel
def t91217 : CertTree := (.conflictDup 3 5 8 10)
theorem t91217_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,3,5,9,2] [] [] t91217 = true := by
  decide +kernel
def t91216 : CertTree := (.conflictDup 2 5 5 8)
theorem t91216_ok : checkTreeNode 11 72 10 [1,0,6,7,4,9,3,5,0,2] [] [] t91216 = true := by
  decide +kernel
def t91215 : CertTree := (.dual 10002 [(1111,p 0x54a4a0524e4483143188),(556,p 0x2a5250292722318a)] [])
theorem t91215_ok : checkTreeNode 11 72 10 [1,9,6,7,4,0,3,5,0,2] [] [] t91215 = true := by
  decide +kernel
def t91214 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91214_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,3,5,0,2] [9] [] t91214 = true := by
  decide +kernel
def t91213 : CertTree := (.branch false t130899 [(2,t130900),(3,t130901),(5,t130902)])
theorem t91213_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,3,5,9,2] [] [] t91213 = true := by
  dsimp only [t91213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130899_ok,t130900_ok,t130901_ok,t130902_ok]
  decide +kernel
def t91212 : CertTree := (.branch false t130895 [(2,t130896),(3,t130897),(8,t130898)])
theorem t91212_ok : checkTreeNode 11 72 10 [1,6,0,0,4,9,3,5,0,2] [] [] t91212 = true := by
  dsimp only [t91212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130895_ok,t130896_ok,t130897_ok,t130898_ok]
  decide +kernel
def t91211 : CertTree := (.branch false t130891 [(2,t130892),(5,t130893),(8,t130894)])
theorem t91211_ok : checkTreeNode 11 72 10 [1,6,0,9,4,0,3,5,0,2] [] [] t91211 = true := by
  dsimp only [t91211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130891_ok,t130892_ok,t130893_ok,t130894_ok]
  decide +kernel
def t91210 : CertTree := (.branch false t130887 [(3,t130888),(5,t130889),(8,t130890)])
theorem t91210_ok : checkTreeNode 11 72 10 [1,6,9,0,4,0,3,5,0,2] [] [] t91210 = true := by
  dsimp only [t91210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130887_ok,t130888_ok,t130889_ok,t130890_ok]
  decide +kernel
def t91209 : CertTree := (.dual 10002 [(333,p 0xa94940a49c890628d2c418820c2),(1000,p 0xa94940a49c88e628d2c418820c2),(334,p 0x54a4a0524e44731458e18c4)] [])
theorem t91209_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,3,5,0,2] [9] [] t91209 = true := by
  decide +kernel
def t91208 : CertTree := (.branch false t130882 [(2,t130883),(3,t130884),(7,t130885),(8,t130886)])
theorem t91208_ok : checkTreeNode 11 72 10 [1,6,0,0,4,5,3,0,0,2] [] [] t91208 = true := by
  dsimp only [t91208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130882_ok,t130883_ok,t130884_ok,t130885_ok,t130886_ok]
  decide +kernel
def t55106 : CertTree := (.conflictDup 4 7 7 9)
theorem t55106_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,3,8,5,2] [] [] t55106 = true := by
  decide +kernel
def t55105 : CertTree := (.advance 5 7 t91249)
theorem t55105_ok : checkTreeNode 11 72 9 [1,0,0,8,4,6,3,0,5,2] [] [] t55105 = true := by
  dsimp only [t55105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91249_ok]
  decide +kernel
def t55104 : CertTree := (.advance 5 7 t91248)
theorem t55104_ok : checkTreeNode 11 72 9 [1,0,8,0,4,6,3,0,5,2] [] [] t55104 = true := by
  dsimp only [t55104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91248_ok]
  decide +kernel
def t55103 : CertTree := (.conflictDup 0 2 5 7)
theorem t55103_ok : checkTreeNode 11 72 9 [1,8,0,0,4,6,3,0,5,2] [] [] t55103 = true := by
  decide +kernel
def t55102 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t55102_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,3,0,5,2] [8] [] t55102 = true := by
  decide +kernel
def t55101 : CertTree := (.branch false t91244 [(1,t91245),(2,t91246),(5,t91247)])
theorem t55101_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,3,8,5,2] [] [] t55101 = true := by
  dsimp only [t55101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91244_ok,t91245_ok,t91246_ok,t91247_ok]
  decide +kernel
def t55100 : CertTree := (.branch false t91240 [(1,t91241),(2,t91242),(7,t91243)])
theorem t55100_ok : checkTreeNode 11 72 9 [1,0,0,6,4,8,3,0,5,2] [] [] t55100 = true := by
  dsimp only [t55100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91240_ok,t91241_ok,t91242_ok,t91243_ok]
  decide +kernel
def t55099 : CertTree := (.branch false t91236 [(1,t91237),(5,t91238),(7,t91239)])
theorem t55099_ok : checkTreeNode 11 72 9 [1,0,8,6,4,0,3,0,5,2] [] [] t55099 = true := by
  dsimp only [t55099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91236_ok,t91237_ok,t91238_ok,t91239_ok]
  decide +kernel
def t55098 : CertTree := (.advance 0 2 t91235)
theorem t55098_ok : checkTreeNode 11 72 9 [1,8,0,6,4,0,3,0,5,2] [] [] t55098 = true := by
  dsimp only [t55098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91235_ok]
  decide +kernel
def t55097 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t55097_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,3,0,5,2] [8] [] t55097 = true := by
  decide +kernel
def t55096 : CertTree := (.branch false t91231 [(1,t91232),(3,t91233),(5,t91234)])
theorem t55096_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,3,8,5,2] [] [] t55096 = true := by
  dsimp only [t55096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91231_ok,t91232_ok,t91233_ok,t91234_ok]
  decide +kernel
def t55095 : CertTree := (.branch false t91227 [(1,t91228),(3,t91229),(7,t91230)])
theorem t55095_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,3,0,5,2] [] [] t55095 = true := by
  dsimp only [t55095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91227_ok,t91228_ok,t91229_ok,t91230_ok]
  decide +kernel
def t55094 : CertTree := (.branch false t91223 [(1,t91224),(5,t91225),(7,t91226)])
theorem t55094_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,3,0,5,2] [] [] t55094 = true := by
  dsimp only [t55094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91223_ok,t91224_ok,t91225_ok,t91226_ok]
  decide +kernel
def t55093 : CertTree := (.advance 0 2 t91222)
theorem t55093_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,3,0,5,2] [] [] t55093 = true := by
  dsimp only [t55093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91222_ok]
  decide +kernel
def t55092 : CertTree := (.dual 10000 [(833,p 0x54a41c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t55092_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,3,0,5,2] [8] [] t55092 = true := by
  decide +kernel
def t55091 : CertTree := (.branch false t91218 [(1,t91219),(5,t91220),(8,t91221)])
theorem t55091_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,3,5,0,2] [] [] t55091 = true := by
  dsimp only [t55091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91218_ok,t91219_ok,t91220_ok,t91221_ok]
  decide +kernel
def t55090 : CertTree := (.branch false t91214 [(1,t91215),(5,t91216),(8,t91217)])
theorem t55090_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,3,5,0,2] [] [] t55090 = true := by
  dsimp only [t55090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91214_ok,t91215_ok,t91216_ok,t91217_ok]
  decide +kernel
def t55089 : CertTree := (.branch false t91209 [(2,t91210),(3,t91211),(5,t91212),(8,t91213)])
theorem t55089_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,3,5,0,2] [] [] t55089 = true := by
  dsimp only [t55089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91209_ok,t91210_ok,t91211_ok,t91212_ok,t91213_ok]
  decide +kernel
def t55088 : CertTree := (.advance 4 6 t91208)
theorem t55088_ok : checkTreeNode 11 72 9 [1,6,0,0,4,5,3,0,0,2] [] [] t55088 = true := by
  dsimp only [t55088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91208_ok]
  decide +kernel
def t28438 : CertTree := (.branch false t55102 [(1,t55103),(2,t55104),(3,t55105),(7,t55106)])
theorem t28438_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,3,0,5,2] [] [] t28438 = true := by
  dsimp only [t28438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55102_ok,t55103_ok,t55104_ok,t55105_ok,t55106_ok]
  decide +kernel
def t28437 : CertTree := (.branch false t55097 [(1,t55098),(2,t55099),(5,t55100),(7,t55101)])
theorem t28437_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,3,0,5,2] [] [] t28437 = true := by
  dsimp only [t28437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55097_ok,t55098_ok,t55099_ok,t55100_ok,t55101_ok]
  decide +kernel
def t28436 : CertTree := (.branch false t55092 [(1,t55093),(3,t55094),(5,t55095),(7,t55096)])
theorem t28436_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,3,0,5,2] [] [] t28436 = true := by
  dsimp only [t28436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55092_ok,t55093_ok,t55094_ok,t55095_ok,t55096_ok]
  decide +kernel
def t28435 : CertTree := (.dual 10000 [(3333,p 0x3c631448a1082),(1667,p 0x48a1082)] [])
theorem t28435_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,3,5,7,2] [] [] t28435 = true := by
  decide +kernel
def t28434 : CertTree := (.conflictDup 3 5 5 7)
theorem t28434_ok : checkTreeNode 11 72 8 [1,0,0,6,4,7,3,5,0,2] [] [] t28434 = true := by
  decide +kernel
def t28433 : CertTree := (.advance 6 8 t55091)
theorem t28433_ok : checkTreeNode 11 72 8 [1,0,7,6,4,0,3,5,0,2] [] [] t28433 = true := by
  dsimp only [t28433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55091_ok]
  decide +kernel
def t28432 : CertTree := (.conflictDup 0 2 6 8)
theorem t28432_ok : checkTreeNode 11 72 8 [1,7,0,6,4,0,3,5,0,2] [] [] t28432 = true := by
  decide +kernel
def t28431 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t28431_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,3,5,0,2] [7] [] t28431 = true := by
  decide +kernel
def t28430 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t28430_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,3,5,7,2] [] [] t28430 = true := by
  decide +kernel
def t28429 : CertTree := (.dual 10000 [(595,p 0x54a4a0524e29261492911c83162882),(476,p 0x15292812938b10830e1882),(834,p 0x525210840e1882)] [])
theorem t28429_ok : checkTreeNode 11 72 8 [1,0,6,0,4,7,3,5,0,2] [] [] t28429 = true := by
  decide +kernel
def t28428 : CertTree := (.advance 6 8 t55090)
theorem t28428_ok : checkTreeNode 11 72 8 [1,0,6,7,4,0,3,5,0,2] [] [] t28428 = true := by
  dsimp only [t28428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55090_ok]
  decide +kernel
def t28427 : CertTree := (.conflictDup 0 2 6 8)
theorem t28427_ok : checkTreeNode 11 72 8 [1,7,6,0,4,0,3,5,0,2] [] [] t28427 = true := by
  decide +kernel
def t28426 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t28426_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,3,5,0,2] [7] [] t28426 = true := by
  decide +kernel
def t28425 : CertTree := (.advance 6 8 t55089)
theorem t28425_ok : checkTreeNode 11 72 8 [1,6,0,0,4,0,3,5,0,2] [] [] t28425 = true := by
  dsimp only [t28425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55089_ok]
  decide +kernel
def t28424 : CertTree := (.conflictDup 4 6 8 10)
theorem t28424_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,3,0,7,2] [] [] t28424 = true := by
  decide +kernel
def t28423 : CertTree := (.dual 10000 [(595,p 0x54a4a0524e29261492911c83162882),(476,p 0x15292812938b10830e1882),(834,p 0x525210840e1882)] [])
theorem t28423_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,3,7,0,2] [] [] t28423 = true := by
  decide +kernel
def t28422 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t28422_ok : checkTreeNode 11 72 8 [1,0,6,7,4,5,3,0,0,2] [] [] t28422 = true := by
  decide +kernel
def t28421 : CertTree := (.conflictDup 0 2 5 7)
theorem t28421_ok : checkTreeNode 11 72 8 [1,7,6,0,4,5,3,0,0,2] [] [] t28421 = true := by
  decide +kernel
def t28420 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t28420_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,3,0,0,2] [7] [] t28420 = true := by
  decide +kernel
def t28419 : CertTree := (.advance 5 7 t55088)
theorem t28419_ok : checkTreeNode 11 72 8 [1,6,0,0,4,5,3,0,0,2] [] [] t28419 = true := by
  dsimp only [t28419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55088_ok]
  decide +kernel
def t11831 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(1666,p 0x18c61638a1082)] [])
theorem t11831_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,3,6,5,2] [] [] t11831 = true := by
  decide +kernel
def t11830 : CertTree := (.advance 8 10 t28438)
theorem t11830_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,3,0,5,2] [] [] t11830 = true := by
  dsimp only [t11830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28438_ok]
  decide +kernel
def t11829 : CertTree := (.advance 8 10 t28437)
theorem t11829_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,3,0,5,2] [] [] t11829 = true := by
  dsimp only [t11829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28437_ok]
  decide +kernel
def t11828 : CertTree := (.advance 8 10 t28436)
theorem t11828_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,3,0,5,2] [] [] t11828 = true := by
  dsimp only [t11828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28436_ok]
  decide +kernel
def t11827 : CertTree := (.conflictDup 0 2 8 10)
theorem t11827_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,3,0,5,2] [] [] t11827 = true := by
  decide +kernel
def t11826 : CertTree := (.dual 10002 [(476,p 0xa94839320c51e6962882),(953,p 0xa94838f1cc51a58e1882),(476,p 0x631838a1082),(714,p 0xa1082)] [])
theorem t11826_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,3,0,5,2] [6] [] t11826 = true := by
  decide +kernel
def t11825 : CertTree := (.conflictDup 6 8 8 10)
theorem t11825_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,3,5,6,2] [] [] t11825 = true := by
  decide +kernel
def t11824 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11824_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,3,5,0,2] [] [] t11824 = true := by
  decide +kernel
def t11823 : CertTree := (.branch false t28431 [(1,t28432),(2,t28433),(5,t28434),(8,t28435)])
theorem t11823_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,3,5,0,2] [] [] t11823 = true := by
  dsimp only [t11823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28431_ok,t28432_ok,t28433_ok,t28434_ok,t28435_ok]
  decide +kernel
def t11822 : CertTree := (.branch false t28426 [(1,t28427),(3,t28428),(5,t28429),(8,t28430)])
theorem t11822_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,3,5,0,2] [] [] t11822 = true := by
  dsimp only [t11822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28426_ok,t28427_ok,t28428_ok,t28429_ok,t28430_ok]
  decide +kernel
def t11821 : CertTree := (.advance 0 2 t28425)
theorem t11821_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,3,5,0,2] [] [] t11821 = true := by
  dsimp only [t11821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28425_ok]
  decide +kernel
def t11820 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t11820_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,3,5,0,2] [6] [] t11820 = true := by
  decide +kernel
def t11819 : CertTree := (.conflictDup 5 7 8 10)
theorem t11819_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,3,0,6,2] [] [] t11819 = true := by
  decide +kernel
def t11818 : CertTree := (.conflictDup 4 6 6 8)
theorem t11818_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,3,6,0,2] [] [] t11818 = true := by
  decide +kernel
def t11817 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11817_ok : checkTreeNode 11 72 7 [1,0,0,6,4,5,3,0,0,2] [] [] t11817 = true := by
  decide +kernel
def t11816 : CertTree := (.branch false t28420 [(1,t28421),(3,t28422),(7,t28423),(8,t28424)])
theorem t11816_ok : checkTreeNode 11 72 7 [1,0,6,0,4,5,3,0,0,2] [] [] t11816 = true := by
  dsimp only [t11816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28420_ok,t28421_ok,t28422_ok,t28423_ok,t28424_ok]
  decide +kernel
def t11815 : CertTree := (.advance 0 2 t28419)
theorem t11815_ok : checkTreeNode 11 72 7 [1,6,0,0,4,5,3,0,0,2] [] [] t11815 = true := by
  dsimp only [t11815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28419_ok]
  decide +kernel
def t11814 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e6962882),(2,p 0xaaa520e21061a5922082),(2,p 0x1529081638e1882),(1,p 0x525210840a1082)] [])
theorem t11814_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,3,0,0,2] [6] [] t11814 = true := by
  decide +kernel
def t3732 : CertTree := (.dual 10002 [(1364,p 0x2aa94838841879a5922082),(454,p 0x54842069238a1082),(455,p 0x525214a50a1082)] [])
theorem t3732_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,3,0,0,2] [5] [] t3732 = true := by
  decide +kernel
def t3731 : CertTree := (.branch false t11826 [(1,t11827),(2,t11828),(3,t11829),(5,t11830),(7,t11831)])
theorem t3731_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,3,0,5,2] [] [] t3731 = true := by
  dsimp only [t3731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11826_ok,t11827_ok,t11828_ok,t11829_ok,t11830_ok,t11831_ok]
  decide +kernel
def t3730 : CertTree := (.branch false t11820 [(1,t11821),(2,t11822),(3,t11823),(5,t11824),(8,t11825)])
theorem t3730_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,3,5,0,2] [] [] t3730 = true := by
  dsimp only [t3730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11820_ok,t11821_ok,t11822_ok,t11823_ok,t11824_ok,t11825_ok]
  decide +kernel
def t3729 : CertTree := (.branch false t11814 [(1,t11815),(2,t11816),(3,t11817),(7,t11818),(8,t11819)])
theorem t3729_ok : checkTreeNode 11 72 6 [1,0,0,0,4,5,3,0,0,2] [] [] t3729 = true := by
  dsimp only [t3729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11814_ok,t11815_ok,t11816_ok,t11817_ok,t11818_ok,t11819_ok]
  decide +kernel
end Pure11L72
