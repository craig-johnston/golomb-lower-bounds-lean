import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230572 : CertTree := (.conflictDup 3 7 7 10)
theorem t230572_ok : checkTreeNode 11 72 20 [1,6,8,3,13,10,2,19,5,4] [] [] t230572 = true := by
  decide +kernel
def t230571 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t230571_ok : checkTreeNode 11 72 20 [1,6,8,3,13,10,2,0,5,4] [19] [] t230571 = true := by
  decide +kernel
def t230394 : CertTree := (.branch false t230571 [(7,t230572)])
theorem t230394_ok : checkTreeNode 11 72 19 [1,6,8,3,13,10,2,0,5,4] [] [] t230394 = true := by
  dsimp only [t230394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230571_ok,t230572_ok]
  decide +kernel
def t229931 : CertTree := (.advance 0 4 t230394)
theorem t229931_ok : checkTreeNode 11 72 18 [1,6,8,3,13,10,2,0,5,4] [] [] t229931 = true := by
  dsimp only [t229931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230394_ok]
  decide +kernel
def t228780 : CertTree := (.conflictDup 4 6 7 9)
theorem t228780_ok : checkTreeNode 11 72 17 [1,5,8,12,10,9,2,16,3,4] [15] [] t228780 = true := by
  decide +kernel
def t228779 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228779_ok : checkTreeNode 11 72 17 [1,5,8,12,10,9,2,0,3,4] [16,15] [] t228779 = true := by
  decide +kernel
def t228762 : CertTree := (.advance 1 4 t229931)
theorem t228762_ok : checkTreeNode 11 72 17 [1,6,8,3,13,10,2,0,5,4] [] [] t228762 = true := by
  dsimp only [t228762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229931_ok]
  decide +kernel
def t226350 : CertTree := (.conflictDup 1 3 6 10)
theorem t226350_ok : checkTreeNode 11 72 16 [1,5,15,8,9,10,2,11,3,4] [] [] t226350 = true := by
  decide +kernel
def t226349 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226349_ok : checkTreeNode 11 72 16 [1,5,0,8,9,10,2,11,3,4] [15] [] t226349 = true := by
  decide +kernel
def t226348 : CertTree := (.conflictDup 3 5 7 10)
theorem t226348_ok : checkTreeNode 11 72 16 [1,5,8,12,10,9,2,15,3,4] [] [] t226348 = true := by
  decide +kernel
def t226347 : CertTree := (.branch false t228779 [(7,t228780)])
theorem t226347_ok : checkTreeNode 11 72 16 [1,5,8,12,10,9,2,0,3,4] [15] [] t226347 = true := by
  dsimp only [t226347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228779_ok,t228780_ok]
  decide +kernel
def t226323 : CertTree := (.advance 3 5 t228762)
theorem t226323_ok : checkTreeNode 11 72 16 [1,6,8,3,13,10,2,0,5,4] [] [] t226323 = true := by
  dsimp only [t226323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228762_ok]
  decide +kernel
def t221487 : CertTree := (.conflictDup 4 6 7 9)
theorem t221487_ok : checkTreeNode 11 72 15 [1,5,10,12,8,9,2,14,3,4] [13] [] t221487 = true := by
  decide +kernel
def t221486 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221486_ok : checkTreeNode 11 72 15 [1,5,10,12,8,9,2,0,3,4] [14,13] [] t221486 = true := by
  decide +kernel
def t221485 : CertTree := (.branch false t226349 [(2,t226350)])
theorem t221485_ok : checkTreeNode 11 72 15 [1,5,0,8,9,10,2,11,3,4] [] [] t221485 = true := by
  dsimp only [t221485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226349_ok,t226350_ok]
  decide +kernel
def t221484 : CertTree := (.conflictDup 3 5 7 9)
theorem t221484_ok : checkTreeNode 11 72 15 [1,5,10,8,9,11,2,14,3,4] [12] [] t221484 = true := by
  decide +kernel
def t221483 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221483_ok : checkTreeNode 11 72 15 [1,5,10,8,9,11,2,0,3,4] [14,12] [] t221483 = true := by
  decide +kernel
def t221482 : CertTree := (.branch false t226347 [(7,t226348)])
theorem t221482_ok : checkTreeNode 11 72 15 [1,5,8,12,10,9,2,0,3,4] [] [] t221482 = true := by
  dsimp only [t221482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226347_ok,t226348_ok]
  decide +kernel
def t221433 : CertTree := (.advance 0 3 t226323)
theorem t221433_ok : checkTreeNode 11 72 15 [1,6,8,3,13,10,2,0,5,4] [] [] t221433 = true := by
  dsimp only [t221433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226323_ok]
  decide +kernel
def t210280 : CertTree := (.conflictDup 3 5 6 9)
theorem t210280_ok : checkTreeNode 11 72 14 [1,5,0,10,8,9,2,13,3,4] [12] [] t210280 = true := by
  decide +kernel
def t210279 : CertTree := (.conflictDup 0 3 4 7)
theorem t210279_ok : checkTreeNode 11 72 14 [1,5,13,10,8,9,2,0,3,4] [12] [] t210279 = true := by
  decide +kernel
def t210278 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210278_ok : checkTreeNode 11 72 14 [1,5,0,10,8,9,2,0,3,4] [13,12] [] t210278 = true := by
  decide +kernel
def t210277 : CertTree := (.conflictDup 3 5 7 10)
theorem t210277_ok : checkTreeNode 11 72 14 [1,5,10,12,8,9,2,13,3,4] [] [] t210277 = true := by
  decide +kernel
def t210276 : CertTree := (.branch false t221486 [(7,t221487)])
theorem t210276_ok : checkTreeNode 11 72 14 [1,5,10,12,8,9,2,0,3,4] [13] [] t210276 = true := by
  dsimp only [t210276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221486_ok,t221487_ok]
  decide +kernel
def t210275 : CertTree := (.advance 7 9 t221485)
theorem t210275_ok : checkTreeNode 11 72 14 [1,5,0,8,9,10,2,11,3,4] [] [] t210275 = true := by
  dsimp only [t210275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221485_ok]
  decide +kernel
def t210274 : CertTree := (.branch false t221483 [(7,t221484)])
theorem t210274_ok : checkTreeNode 11 72 14 [1,5,10,8,9,11,2,0,3,4] [12] [] t210274 = true := by
  dsimp only [t210274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221483_ok,t221484_ok]
  decide +kernel
def t210273 : CertTree := (.advance 0 3 t221482)
theorem t210273_ok : checkTreeNode 11 72 14 [1,5,8,12,10,9,2,0,3,4] [] [] t210273 = true := by
  dsimp only [t210273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221482_ok]
  decide +kernel
def t210187 : CertTree := (.conflictDup 0 4 7 10)
theorem t210187_ok : checkTreeNode 11 72 14 [1,11,7,3,0,6,2,13,5,4] [] [] t210187 = true := by
  decide +kernel
def t210186 : CertTree := (.conflictDup 1 4 4 7)
theorem t210186_ok : checkTreeNode 11 72 14 [1,11,7,3,13,6,2,0,5,4] [] [] t210186 = true := by
  decide +kernel
def t210185 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t210185_ok : checkTreeNode 11 72 14 [1,11,7,3,0,6,2,0,5,4] [13] [] t210185 = true := by
  decide +kernel
def t210184 : CertTree := (.conflictDup 5 7 7 9)
theorem t210184_ok : checkTreeNode 11 72 14 [1,6,0,3,8,13,2,10,5,4] [] [] t210184 = true := by
  decide +kernel
def t210183 : CertTree := (.conflictDup 1 3 7 10)
theorem t210183_ok : checkTreeNode 11 72 14 [1,6,13,3,8,0,2,10,5,4] [] [] t210183 = true := by
  decide +kernel
def t210182 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t210182_ok : checkTreeNode 11 72 14 [1,6,0,3,8,0,2,10,5,4] [13] [] t210182 = true := by
  decide +kernel
def t210181 : CertTree := (.conflictDup 4 6 7 9)
theorem t210181_ok : checkTreeNode 11 72 14 [1,6,0,3,8,10,2,13,5,4] [] [] t210181 = true := by
  decide +kernel
def t210180 : CertTree := (.conflictDup 0 3 4 7)
theorem t210180_ok : checkTreeNode 11 72 14 [1,6,13,3,8,10,2,0,5,4] [] [] t210180 = true := by
  decide +kernel
def t210179 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t210179_ok : checkTreeNode 11 72 14 [1,6,0,3,8,10,2,0,5,4] [13] [] t210179 = true := by
  decide +kernel
def t210178 : CertTree := (.conflictDup 0 4 7 9)
theorem t210178_ok : checkTreeNode 11 72 14 [1,6,8,3,0,10,2,13,5,4] [] [] t210178 = true := by
  decide +kernel
def t210177 : CertTree := (.advance 1 3 t221433)
theorem t210177_ok : checkTreeNode 11 72 14 [1,6,8,3,13,10,2,0,5,4] [] [] t210177 = true := by
  dsimp only [t210177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221433_ok]
  decide +kernel
def t210176 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210176_ok : checkTreeNode 11 72 14 [1,6,8,3,0,10,2,0,5,4] [13] [] t210176 = true := by
  decide +kernel
def t188486 : CertTree := (.conflictDup 4 7 7 10)
theorem t188486_ok : checkTreeNode 11 72 13 [1,5,0,11,9,8,2,12,3,4] [] [] t188486 = true := by
  decide +kernel
def t188485 : CertTree := (.conflictDup 1 3 4 6)
theorem t188485_ok : checkTreeNode 11 72 13 [1,5,12,11,9,8,2,0,3,4] [] [] t188485 = true := by
  decide +kernel
def t188484 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t188484_ok : checkTreeNode 11 72 13 [1,5,0,11,9,8,2,0,3,4] [12] [] t188484 = true := by
  decide +kernel
def t188483 : CertTree := (.conflictDup 4 6 6 10)
theorem t188483_ok : checkTreeNode 11 72 13 [1,5,0,9,12,8,2,11,3,4] [] [] t188483 = true := by
  decide +kernel
def t188482 : CertTree := (.conflictDup 0 3 7 10)
theorem t188482_ok : checkTreeNode 11 72 13 [1,5,12,9,0,8,2,11,3,4] [] [] t188482 = true := by
  decide +kernel
def t188481 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188481_ok : checkTreeNode 11 72 13 [1,5,0,9,0,8,2,11,3,4] [12] [] t188481 = true := by
  decide +kernel
def t188480 : CertTree := (.conflictDup 4 6 7 10)
theorem t188480_ok : checkTreeNode 11 72 13 [1,5,0,9,11,8,2,12,3,4] [] [] t188480 = true := by
  decide +kernel
def t188479 : CertTree := (.conflictDup 2 4 4 7)
theorem t188479_ok : checkTreeNode 11 72 13 [1,5,12,9,11,8,2,0,3,4] [] [] t188479 = true := by
  decide +kernel
def t188478 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t188478_ok : checkTreeNode 11 72 13 [1,5,0,9,11,8,2,0,3,4] [12] [] t188478 = true := by
  decide +kernel
def t188477 : CertTree := (.conflictDup 0 3 6 9)
theorem t188477_ok : checkTreeNode 11 72 13 [1,5,11,9,0,8,2,12,3,4] [] [] t188477 = true := by
  decide +kernel
def t188476 : CertTree := (.conflictDup 2 4 4 6)
theorem t188476_ok : checkTreeNode 11 72 13 [1,5,11,9,12,8,2,0,3,4] [] [] t188476 = true := by
  decide +kernel
def t188475 : CertTree := (.dual 8 [(1,p 0x2a520e25061e3948),(2,p 0x294a)] [])
theorem t188475_ok : checkTreeNode 11 72 13 [1,5,11,9,0,8,2,0,3,4] [12] [] t188475 = true := by
  decide +kernel
def t188474 : CertTree := (.conflictDup 4 6 7 10)
theorem t188474_ok : checkTreeNode 11 72 13 [1,5,9,0,11,8,2,12,3,4] [] [] t188474 = true := by
  decide +kernel
def t188473 : CertTree := (.conflictDup 2 4 4 7)
theorem t188473_ok : checkTreeNode 11 72 13 [1,5,9,12,11,8,2,0,3,4] [] [] t188473 = true := by
  decide +kernel
def t188472 : CertTree := (.dual 6 [(1,p 0x152907162106)] [])
theorem t188472_ok : checkTreeNode 11 72 13 [1,5,9,0,11,8,2,0,3,4] [12] [] t188472 = true := by
  decide +kernel
def t188471 : CertTree := (.conflictDup 0 3 7 9)
theorem t188471_ok : checkTreeNode 11 72 13 [1,5,9,11,0,8,2,12,3,4] [] [] t188471 = true := by
  decide +kernel
def t188470 : CertTree := (.conflictDup 2 4 4 6)
theorem t188470_ok : checkTreeNode 11 72 13 [1,5,9,11,12,8,2,0,3,4] [] [] t188470 = true := by
  decide +kernel
def t188469 : CertTree := (.dual 10000 [(3333,p 0x4c841c294a),(6667,p 0x294a)] [])
theorem t188469_ok : checkTreeNode 11 72 13 [1,5,9,11,0,8,2,0,3,4] [12] [] t188469 = true := by
  decide +kernel
def t188468 : CertTree := (.conflictDup 4 7 7 10)
theorem t188468_ok : checkTreeNode 11 72 13 [1,5,0,10,8,9,2,12,3,4] [] [] t188468 = true := by
  decide +kernel
def t188467 : CertTree := (.conflictDup 1 3 4 6)
theorem t188467_ok : checkTreeNode 11 72 13 [1,5,12,10,8,9,2,0,3,4] [] [] t188467 = true := by
  decide +kernel
def t188466 : CertTree := (.branch false t210278 [(2,t210279),(7,t210280)])
theorem t188466_ok : checkTreeNode 11 72 13 [1,5,0,10,8,9,2,0,3,4] [12] [] t188466 = true := by
  dsimp only [t188466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210278_ok,t210279_ok,t210280_ok]
  decide +kernel
def t188465 : CertTree := (.conflictDup 4 7 7 10)
theorem t188465_ok : checkTreeNode 11 72 13 [1,5,10,0,8,9,2,12,3,4] [] [] t188465 = true := by
  decide +kernel
def t188464 : CertTree := (.branch false t210276 [(7,t210277)])
theorem t188464_ok : checkTreeNode 11 72 13 [1,5,10,12,8,9,2,0,3,4] [] [] t188464 = true := by
  dsimp only [t188464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210276_ok,t210277_ok]
  decide +kernel
def t188463 : CertTree := (.dual 6 [(1,p 0x152907162106)] [])
theorem t188463_ok : checkTreeNode 11 72 13 [1,5,10,0,8,9,2,0,3,4] [12] [] t188463 = true := by
  decide +kernel
def t188462 : CertTree := (.conflictDup 4 6 7 10)
theorem t188462_ok : checkTreeNode 11 72 13 [1,5,0,8,10,9,2,12,3,4] [] [] t188462 = true := by
  decide +kernel
def t188461 : CertTree := (.conflictDup 0 3 3 5)
theorem t188461_ok : checkTreeNode 11 72 13 [1,5,12,8,10,9,2,0,3,4] [] [] t188461 = true := by
  decide +kernel
def t188460 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t188460_ok : checkTreeNode 11 72 13 [1,5,0,8,10,9,2,0,3,4] [12] [] t188460 = true := by
  decide +kernel
def t188459 : CertTree := (.conflictDup 1 3 7 9)
theorem t188459_ok : checkTreeNode 11 72 13 [1,5,10,8,0,9,2,12,3,4] [] [] t188459 = true := by
  decide +kernel
def t188458 : CertTree := (.conflictDup 1 4 4 7)
theorem t188458_ok : checkTreeNode 11 72 13 [1,5,10,8,12,9,2,0,3,4] [] [] t188458 = true := by
  decide +kernel
def t188457 : CertTree := (.dual 8 [(1,p 0x2a520e25061e3948),(2,p 0x294a)] [])
theorem t188457_ok : checkTreeNode 11 72 13 [1,5,10,8,0,9,2,0,3,4] [12] [] t188457 = true := by
  decide +kernel
def t188456 : CertTree := (.advance 6 8 t210275)
theorem t188456_ok : checkTreeNode 11 72 13 [1,5,0,8,9,10,2,11,3,4] [] [] t188456 = true := by
  dsimp only [t188456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210275_ok]
  decide +kernel
def t188455 : CertTree := (.conflictDup 1 3 7 9)
theorem t188455_ok : checkTreeNode 11 72 13 [1,5,10,8,9,11,2,12,3,4] [] [] t188455 = true := by
  decide +kernel
def t188454 : CertTree := (.advance 5 7 t210274)
theorem t188454_ok : checkTreeNode 11 72 13 [1,5,10,8,9,11,2,0,3,4] [12] [] t188454 = true := by
  dsimp only [t188454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210274_ok]
  decide +kernel
def t188453 : CertTree := (.conflictDup 4 6 7 10)
theorem t188453_ok : checkTreeNode 11 72 13 [1,5,8,0,10,9,2,12,3,4] [] [] t188453 = true := by
  decide +kernel
def t188452 : CertTree := (.advance 1 3 t210273)
theorem t188452_ok : checkTreeNode 11 72 13 [1,5,8,12,10,9,2,0,3,4] [] [] t188452 = true := by
  dsimp only [t188452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210273_ok]
  decide +kernel
def t188451 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t188451_ok : checkTreeNode 11 72 13 [1,5,8,0,10,9,2,0,3,4] [12] [] t188451 = true := by
  decide +kernel
def t188450 : CertTree := (.conflictDup 0 3 6 8)
theorem t188450_ok : checkTreeNode 11 72 13 [1,5,8,10,0,9,2,12,3,4] [] [] t188450 = true := by
  decide +kernel
def t188449 : CertTree := (.conflictDup 1 4 4 7)
theorem t188449_ok : checkTreeNode 11 72 13 [1,5,8,10,12,9,2,0,3,4] [] [] t188449 = true := by
  decide +kernel
def t188448 : CertTree := (.dual 6 [(1,p 0x1529071a2948)] [])
theorem t188448_ok : checkTreeNode 11 72 13 [1,5,8,10,0,9,2,0,3,4] [12] [] t188448 = true := by
  decide +kernel
def t188231 : CertTree := (.branch false t210185 [(4,t210186),(7,t210187)])
theorem t188231_ok : checkTreeNode 11 72 13 [1,11,7,3,0,6,2,0,5,4] [] [] t188231 = true := by
  dsimp only [t188231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210185_ok,t210186_ok,t210187_ok]
  decide +kernel
def t188230 : CertTree := (.conflictDup 3 5 5 7)
theorem t188230_ok : checkTreeNode 11 72 13 [1,6,0,3,11,12,2,8,5,4] [] [] t188230 = true := by
  decide +kernel
def t188229 : CertTree := (.conflictDup 0 3 6 10)
theorem t188229_ok : checkTreeNode 11 72 13 [1,6,12,3,11,0,2,8,5,4] [] [] t188229 = true := by
  decide +kernel
def t188228 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188228_ok : checkTreeNode 11 72 13 [1,6,0,3,11,0,2,8,5,4] [12] [] t188228 = true := by
  decide +kernel
def t188227 : CertTree := (.conflictDup 4 6 7 10)
theorem t188227_ok : checkTreeNode 11 72 13 [1,6,0,3,12,8,2,11,5,4] [] [] t188227 = true := by
  decide +kernel
def t188226 : CertTree := (.conflictDup 0 4 6 10)
theorem t188226_ok : checkTreeNode 11 72 13 [1,6,12,3,0,8,2,11,5,4] [] [] t188226 = true := by
  decide +kernel
def t188225 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188225_ok : checkTreeNode 11 72 13 [1,6,0,3,0,8,2,11,5,4] [12] [] t188225 = true := by
  decide +kernel
def t188224 : CertTree := (.conflictDup 4 7 7 10)
theorem t188224_ok : checkTreeNode 11 72 13 [1,6,0,3,11,8,2,12,5,4] [] [] t188224 = true := by
  decide +kernel
def t188223 : CertTree := (.conflictDup 1 4 4 7)
theorem t188223_ok : checkTreeNode 11 72 13 [1,6,12,3,11,8,2,0,5,4] [] [] t188223 = true := by
  decide +kernel
def t188222 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t188222_ok : checkTreeNode 11 72 13 [1,6,0,3,11,8,2,0,5,4] [12] [] t188222 = true := by
  decide +kernel
def t188221 : CertTree := (.conflictDup 0 4 7 10)
theorem t188221_ok : checkTreeNode 11 72 13 [1,6,11,3,0,8,2,12,5,4] [] [] t188221 = true := by
  decide +kernel
def t188220 : CertTree := (.conflictDup 1 4 4 6)
theorem t188220_ok : checkTreeNode 11 72 13 [1,6,11,3,12,8,2,0,5,4] [] [] t188220 = true := by
  decide +kernel
def t188219 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188219_ok : checkTreeNode 11 72 13 [1,6,11,3,0,8,2,0,5,4] [12] [] t188219 = true := by
  decide +kernel
def t188218 : CertTree := (.branch false t210182 [(2,t210183),(5,t210184)])
theorem t188218_ok : checkTreeNode 11 72 13 [1,6,0,3,8,0,2,10,5,4] [] [] t188218 = true := by
  dsimp only [t188218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210182_ok,t210183_ok,t210184_ok]
  decide +kernel
def t188217 : CertTree := (.branch false t210179 [(2,t210180),(7,t210181)])
theorem t188217_ok : checkTreeNode 11 72 13 [1,6,0,3,8,10,2,0,5,4] [] [] t188217 = true := by
  dsimp only [t188217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210179_ok,t210180_ok,t210181_ok]
  decide +kernel
def t188216 : CertTree := (.conflictDup 2 5 7 10)
theorem t188216_ok : checkTreeNode 11 72 13 [1,6,10,3,8,0,2,12,5,4] [] [] t188216 = true := by
  decide +kernel
def t188215 : CertTree := (.conflictDup 0 4 4 6)
theorem t188215_ok : checkTreeNode 11 72 13 [1,6,10,3,8,12,2,0,5,4] [] [] t188215 = true := by
  decide +kernel
def t188214 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188214_ok : checkTreeNode 11 72 13 [1,6,10,3,8,0,2,0,5,4] [12] [] t188214 = true := by
  decide +kernel
def t188213 : CertTree := (.branch false t210176 [(4,t210177),(7,t210178)])
theorem t188213_ok : checkTreeNode 11 72 13 [1,6,8,3,0,10,2,0,5,4] [] [] t188213 = true := by
  dsimp only [t188213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210176_ok,t210177_ok,t210178_ok]
  decide +kernel
def t188212 : CertTree := (.conflictDup 2 5 7 10)
theorem t188212_ok : checkTreeNode 11 72 13 [1,6,8,3,10,0,2,12,5,4] [] [] t188212 = true := by
  decide +kernel
def t188211 : CertTree := (.conflictDup 1 3 5 7)
theorem t188211_ok : checkTreeNode 11 72 13 [1,6,8,3,10,12,2,0,5,4] [] [] t188211 = true := by
  decide +kernel
def t188210 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188210_ok : checkTreeNode 11 72 13 [1,6,8,3,10,0,2,0,5,4] [12] [] t188210 = true := by
  decide +kernel
def t158026 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t158026_ok : checkTreeNode 11 72 12 [1,5,0,0,9,8,2,11,3,4] [] [] t158026 = true := by
  decide +kernel
def t158025 : CertTree := (.branch false t188484 [(2,t188485),(7,t188486)])
theorem t158025_ok : checkTreeNode 11 72 12 [1,5,0,11,9,8,2,0,3,4] [] [] t158025 = true := by
  dsimp only [t158025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188484_ok,t188485_ok,t188486_ok]
  decide +kernel
def t158024 : CertTree := (.conflictDup 0 3 4 6)
theorem t158024_ok : checkTreeNode 11 72 12 [1,5,11,0,9,8,2,0,3,4] [] [] t158024 = true := by
  decide +kernel
def t158023 : CertTree := (.dual 4 [(1,p 0x992838b1c318818c2)] [])
theorem t158023_ok : checkTreeNode 11 72 12 [1,5,0,0,9,8,2,0,3,4] [11] [] t158023 = true := by
  decide +kernel
def t158022 : CertTree := (.branch false t188481 [(2,t188482),(4,t188483)])
theorem t158022_ok : checkTreeNode 11 72 12 [1,5,0,9,0,8,2,11,3,4] [] [] t158022 = true := by
  dsimp only [t158022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188481_ok,t188482_ok,t188483_ok]
  decide +kernel
def t158021 : CertTree := (.branch false t188478 [(2,t188479),(7,t188480)])
theorem t158021_ok : checkTreeNode 11 72 12 [1,5,0,9,11,8,2,0,3,4] [] [] t158021 = true := by
  dsimp only [t158021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188478_ok,t188479_ok,t188480_ok]
  decide +kernel
def t158020 : CertTree := (.branch false t188475 [(4,t188476),(7,t188477)])
theorem t158020_ok : checkTreeNode 11 72 12 [1,5,11,9,0,8,2,0,3,4] [] [] t158020 = true := by
  dsimp only [t158020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188475_ok,t188476_ok,t188477_ok]
  decide +kernel
def t158019 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t158019_ok : checkTreeNode 11 72 12 [1,5,0,9,0,8,2,0,3,4] [11] [] t158019 = true := by
  decide +kernel
def t158018 : CertTree := (.conflictDup 1 3 7 9)
theorem t158018_ok : checkTreeNode 11 72 12 [1,5,9,0,0,8,2,11,3,4] [] [] t158018 = true := by
  decide +kernel
def t158017 : CertTree := (.branch false t188472 [(3,t188473),(7,t188474)])
theorem t158017_ok : checkTreeNode 11 72 12 [1,5,9,0,11,8,2,0,3,4] [] [] t158017 = true := by
  dsimp only [t158017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188472_ok,t188473_ok,t188474_ok]
  decide +kernel
def t158016 : CertTree := (.branch false t188469 [(4,t188470),(7,t188471)])
theorem t158016_ok : checkTreeNode 11 72 12 [1,5,9,11,0,8,2,0,3,4] [] [] t158016 = true := by
  dsimp only [t158016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188469_ok,t188470_ok,t188471_ok]
  decide +kernel
def t158015 : CertTree := (.dual 10000 [(3333,p 0x132107162108),(6667,p 0x162108)] [])
theorem t158015_ok : checkTreeNode 11 72 12 [1,5,9,0,0,8,2,0,3,4] [11] [] t158015 = true := by
  decide +kernel
def t158014 : CertTree := (.branch false t188466 [(2,t188467),(7,t188468)])
theorem t158014_ok : checkTreeNode 11 72 12 [1,5,0,10,8,9,2,0,3,4] [] [] t158014 = true := by
  dsimp only [t158014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188466_ok,t188467_ok,t188468_ok]
  decide +kernel
def t158013 : CertTree := (.branch false t188463 [(3,t188464),(7,t188465)])
theorem t158013_ok : checkTreeNode 11 72 12 [1,5,10,0,8,9,2,0,3,4] [] [] t158013 = true := by
  dsimp only [t158013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188463_ok,t188464_ok,t188465_ok]
  decide +kernel
def t158012 : CertTree := (.conflictDup 4 6 7 10)
theorem t158012_ok : checkTreeNode 11 72 12 [1,5,0,9,8,10,2,11,3,4] [] [] t158012 = true := by
  decide +kernel
def t158011 : CertTree := (.conflictDup 2 4 4 7)
theorem t158011_ok : checkTreeNode 11 72 12 [1,5,11,9,8,10,2,0,3,4] [] [] t158011 = true := by
  decide +kernel
def t158010 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t158010_ok : checkTreeNode 11 72 12 [1,5,0,9,8,10,2,0,3,4] [11] [] t158010 = true := by
  decide +kernel
def t158009 : CertTree := (.conflictDup 0 3 6 9)
theorem t158009_ok : checkTreeNode 11 72 12 [1,5,10,9,8,0,2,11,3,4] [] [] t158009 = true := by
  decide +kernel
def t158008 : CertTree := (.conflictDup 2 4 4 6)
theorem t158008_ok : checkTreeNode 11 72 12 [1,5,10,9,8,11,2,0,3,4] [] [] t158008 = true := by
  decide +kernel
def t158007 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158007_ok : checkTreeNode 11 72 12 [1,5,10,9,8,0,2,0,3,4] [11] [] t158007 = true := by
  decide +kernel
def t158006 : CertTree := (.conflictDup 4 6 7 10)
theorem t158006_ok : checkTreeNode 11 72 12 [1,5,9,0,8,10,2,11,3,4] [] [] t158006 = true := by
  decide +kernel
def t158005 : CertTree := (.conflictDup 2 4 4 7)
theorem t158005_ok : checkTreeNode 11 72 12 [1,5,9,11,8,10,2,0,3,4] [] [] t158005 = true := by
  decide +kernel
def t158004 : CertTree := (.dual 10002 [(1667,p 0x152907162106),(5000,p 0x2108)] [])
theorem t158004_ok : checkTreeNode 11 72 12 [1,5,9,0,8,10,2,0,3,4] [11] [] t158004 = true := by
  decide +kernel
def t158003 : CertTree := (.conflictDup 3 5 7 10)
theorem t158003_ok : checkTreeNode 11 72 12 [1,5,9,10,8,0,2,11,3,4] [] [] t158003 = true := by
  decide +kernel
def t158002 : CertTree := (.conflictDup 2 4 4 6)
theorem t158002_ok : checkTreeNode 11 72 12 [1,5,9,10,8,11,2,0,3,4] [] [] t158002 = true := by
  decide +kernel
def t158001 : CertTree := (.dual 10001 [(476,p 0x2a520e3c73143188),(1429,p 0x1525071e398a)] [])
theorem t158001_ok : checkTreeNode 11 72 12 [1,5,9,10,8,0,2,0,3,4] [11] [] t158001 = true := by
  decide +kernel
def t158000 : CertTree := (.branch false t188460 [(2,t188461),(7,t188462)])
theorem t158000_ok : checkTreeNode 11 72 12 [1,5,0,8,10,9,2,0,3,4] [] [] t158000 = true := by
  dsimp only [t158000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188460_ok,t188461_ok,t188462_ok]
  decide +kernel
def t157999 : CertTree := (.branch false t188457 [(4,t188458),(7,t188459)])
theorem t157999_ok : checkTreeNode 11 72 12 [1,5,10,8,0,9,2,0,3,4] [] [] t157999 = true := by
  dsimp only [t157999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188457_ok,t188458_ok,t188459_ok]
  decide +kernel
def t157998 : CertTree := (.advance 5 7 t188456)
theorem t157998_ok : checkTreeNode 11 72 12 [1,5,0,8,9,10,2,11,3,4] [] [] t157998 = true := by
  dsimp only [t157998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188456_ok]
  decide +kernel
def t157997 : CertTree := (.conflictDup 2 4 4 6)
theorem t157997_ok : checkTreeNode 11 72 12 [1,5,11,8,9,10,2,0,3,4] [] [] t157997 = true := by
  decide +kernel
def t157996 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t157996_ok : checkTreeNode 11 72 12 [1,5,0,8,9,10,2,0,3,4] [11] [] t157996 = true := by
  decide +kernel
def t157995 : CertTree := (.conflictDup 2 4 7 10)
theorem t157995_ok : checkTreeNode 11 72 12 [1,5,10,8,9,0,2,11,3,4] [] [] t157995 = true := by
  decide +kernel
def t157994 : CertTree := (.branch false t188454 [(7,t188455)])
theorem t157994_ok : checkTreeNode 11 72 12 [1,5,10,8,9,11,2,0,3,4] [] [] t157994 = true := by
  dsimp only [t157994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188454_ok,t188455_ok]
  decide +kernel
def t157993 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t157993_ok : checkTreeNode 11 72 12 [1,5,10,8,9,0,2,0,3,4] [11] [] t157993 = true := by
  decide +kernel
def t157992 : CertTree := (.conflictDup 1 3 7 9)
theorem t157992_ok : checkTreeNode 11 72 12 [1,5,9,8,0,10,2,11,3,4] [] [] t157992 = true := by
  decide +kernel
def t157991 : CertTree := (.conflictDup 0 4 4 7)
theorem t157991_ok : checkTreeNode 11 72 12 [1,5,9,8,11,10,2,0,3,4] [] [] t157991 = true := by
  decide +kernel
def t157990 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t157990_ok : checkTreeNode 11 72 12 [1,5,9,8,0,10,2,0,3,4] [11] [] t157990 = true := by
  decide +kernel
def t157989 : CertTree := (.conflictDup 3 5 7 10)
theorem t157989_ok : checkTreeNode 11 72 12 [1,5,9,8,10,0,2,11,3,4] [] [] t157989 = true := by
  decide +kernel
def t157988 : CertTree := (.conflictDup 0 4 4 7)
theorem t157988_ok : checkTreeNode 11 72 12 [1,5,9,8,10,11,2,0,3,4] [] [] t157988 = true := by
  decide +kernel
def t157987 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t157987_ok : checkTreeNode 11 72 12 [1,5,9,8,10,0,2,0,3,4] [11] [] t157987 = true := by
  decide +kernel
def t157986 : CertTree := (.branch false t188451 [(3,t188452),(7,t188453)])
theorem t157986_ok : checkTreeNode 11 72 12 [1,5,8,0,10,9,2,0,3,4] [] [] t157986 = true := by
  dsimp only [t157986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188451_ok,t188452_ok,t188453_ok]
  decide +kernel
def t157985 : CertTree := (.branch false t188448 [(4,t188449),(7,t188450)])
theorem t157985_ok : checkTreeNode 11 72 12 [1,5,8,10,0,9,2,0,3,4] [] [] t157985 = true := by
  dsimp only [t157985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188448_ok,t188449_ok,t188450_ok]
  decide +kernel
def t157984 : CertTree := (.conflictDup 0 3 7 9)
theorem t157984_ok : checkTreeNode 11 72 12 [1,5,8,0,9,10,2,11,3,4] [] [] t157984 = true := by
  decide +kernel
def t157983 : CertTree := (.conflictDup 2 4 4 6)
theorem t157983_ok : checkTreeNode 11 72 12 [1,5,8,11,9,10,2,0,3,4] [] [] t157983 = true := by
  decide +kernel
def t157982 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t157982_ok : checkTreeNode 11 72 12 [1,5,8,0,9,10,2,0,3,4] [11] [] t157982 = true := by
  decide +kernel
def t157981 : CertTree := (.conflictDup 2 4 7 10)
theorem t157981_ok : checkTreeNode 11 72 12 [1,5,8,10,9,0,2,11,3,4] [] [] t157981 = true := by
  decide +kernel
def t157980 : CertTree := (.conflictDup 1 3 5 7)
theorem t157980_ok : checkTreeNode 11 72 12 [1,5,8,10,9,11,2,0,3,4] [] [] t157980 = true := by
  decide +kernel
def t157979 : CertTree := (.dual 5 [(1,p 0x1525071e398a),(1,p 0x318c)] [])
theorem t157979_ok : checkTreeNode 11 72 12 [1,5,8,10,9,0,2,0,3,4] [11] [] t157979 = true := by
  decide +kernel
def t157978 : CertTree := (.conflictDup 0 3 7 9)
theorem t157978_ok : checkTreeNode 11 72 12 [1,5,8,9,0,10,2,11,3,4] [] [] t157978 = true := by
  decide +kernel
def t157977 : CertTree := (.conflictDup 0 4 4 7)
theorem t157977_ok : checkTreeNode 11 72 12 [1,5,8,9,11,10,2,0,3,4] [] [] t157977 = true := by
  decide +kernel
def t157976 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t157976_ok : checkTreeNode 11 72 12 [1,5,8,9,0,10,2,0,3,4] [11] [] t157976 = true := by
  decide +kernel
def t157975 : CertTree := (.conflictDup 0 3 7 9)
theorem t157975_ok : checkTreeNode 11 72 12 [1,5,8,9,10,0,2,11,3,4] [] [] t157975 = true := by
  decide +kernel
def t157974 : CertTree := (.conflictDup 1 3 5 7)
theorem t157974_ok : checkTreeNode 11 72 12 [1,5,8,9,10,11,2,0,3,4] [] [] t157974 = true := by
  decide +kernel
def t157973 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t157973_ok : checkTreeNode 11 72 12 [1,5,8,9,10,0,2,0,3,4] [11] [] t157973 = true := by
  decide +kernel
def t157668 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t157668_ok : checkTreeNode 11 72 12 [1,0,7,3,0,6,2,11,5,4] [] [] t157668 = true := by
  decide +kernel
def t157667 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t157667_ok : checkTreeNode 11 72 12 [1,0,7,3,11,6,2,0,5,4] [] [] t157667 = true := by
  decide +kernel
def t157666 : CertTree := (.advance 0 2 t188231)
theorem t157666_ok : checkTreeNode 11 72 12 [1,11,7,3,0,6,2,0,5,4] [] [] t157666 = true := by
  dsimp only [t157666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188231_ok]
  decide +kernel
def t157665 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t157665_ok : checkTreeNode 11 72 12 [1,0,7,3,0,6,2,0,5,4] [11] [] t157665 = true := by
  decide +kernel
def t157664 : CertTree := (.conflictDup 5 7 7 9)
theorem t157664_ok : checkTreeNode 11 72 12 [1,6,0,3,0,11,2,8,5,4] [] [] t157664 = true := by
  decide +kernel
def t157663 : CertTree := (.branch false t188228 [(2,t188229),(5,t188230)])
theorem t157663_ok : checkTreeNode 11 72 12 [1,6,0,3,11,0,2,8,5,4] [] [] t157663 = true := by
  dsimp only [t157663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188228_ok,t188229_ok,t188230_ok]
  decide +kernel
def t157662 : CertTree := (.conflictDup 1 3 7 10)
theorem t157662_ok : checkTreeNode 11 72 12 [1,6,11,3,0,0,2,8,5,4] [] [] t157662 = true := by
  decide +kernel
def t157661 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t157661_ok : checkTreeNode 11 72 12 [1,6,0,3,0,0,2,8,5,4] [11] [] t157661 = true := by
  decide +kernel
def t157660 : CertTree := (.branch false t188225 [(2,t188226),(4,t188227)])
theorem t157660_ok : checkTreeNode 11 72 12 [1,6,0,3,0,8,2,11,5,4] [] [] t157660 = true := by
  dsimp only [t157660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188225_ok,t188226_ok,t188227_ok]
  decide +kernel
def t157659 : CertTree := (.branch false t188222 [(2,t188223),(7,t188224)])
theorem t157659_ok : checkTreeNode 11 72 12 [1,6,0,3,11,8,2,0,5,4] [] [] t157659 = true := by
  dsimp only [t157659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188222_ok,t188223_ok,t188224_ok]
  decide +kernel
def t157658 : CertTree := (.branch false t188219 [(4,t188220),(7,t188221)])
theorem t157658_ok : checkTreeNode 11 72 12 [1,6,11,3,0,8,2,0,5,4] [] [] t157658 = true := by
  dsimp only [t157658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188219_ok,t188220_ok,t188221_ok]
  decide +kernel
def t157657 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t157657_ok : checkTreeNode 11 72 12 [1,6,0,3,0,8,2,0,5,4] [11] [] t157657 = true := by
  decide +kernel
def t157656 : CertTree := (.advance 6 8 t188218)
theorem t157656_ok : checkTreeNode 11 72 12 [1,6,0,3,8,0,2,10,5,4] [] [] t157656 = true := by
  dsimp only [t157656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188218_ok]
  decide +kernel
def t157655 : CertTree := (.advance 5 7 t188217)
theorem t157655_ok : checkTreeNode 11 72 12 [1,6,0,3,8,10,2,0,5,4] [] [] t157655 = true := by
  dsimp only [t157655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188217_ok]
  decide +kernel
def t157654 : CertTree := (.branch false t188214 [(5,t188215),(7,t188216)])
theorem t157654_ok : checkTreeNode 11 72 12 [1,6,10,3,8,0,2,0,5,4] [] [] t157654 = true := by
  dsimp only [t157654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188214_ok,t188215_ok,t188216_ok]
  decide +kernel
def t157653 : CertTree := (.advance 5 7 t188213)
theorem t157653_ok : checkTreeNode 11 72 12 [1,6,8,3,0,10,2,0,5,4] [] [] t157653 = true := by
  dsimp only [t157653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188213_ok]
  decide +kernel
def t157652 : CertTree := (.branch false t188210 [(5,t188211),(7,t188212)])
theorem t157652_ok : checkTreeNode 11 72 12 [1,6,8,3,10,0,2,0,5,4] [] [] t157652 = true := by
  dsimp only [t157652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188210_ok,t188211_ok,t188212_ok]
  decide +kernel
def t121071 : CertTree := (.branch false t158023 [(2,t158024),(3,t158025),(7,t158026)])
theorem t121071_ok : checkTreeNode 11 72 11 [1,5,0,0,9,8,2,0,3,4] [] [] t121071 = true := by
  dsimp only [t121071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158023_ok,t158024_ok,t158025_ok,t158026_ok]
  decide +kernel
def t121070 : CertTree := (.branch false t158019 [(2,t158020),(4,t158021),(7,t158022)])
theorem t121070_ok : checkTreeNode 11 72 11 [1,5,0,9,0,8,2,0,3,4] [] [] t121070 = true := by
  dsimp only [t121070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158019_ok,t158020_ok,t158021_ok,t158022_ok]
  decide +kernel
def t121069 : CertTree := (.branch false t158015 [(3,t158016),(4,t158017),(7,t158018)])
theorem t121069_ok : checkTreeNode 11 72 11 [1,5,9,0,0,8,2,0,3,4] [] [] t121069 = true := by
  dsimp only [t121069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158015_ok,t158016_ok,t158017_ok,t158018_ok]
  decide +kernel
def t121068 : CertTree := (.conflictDup 4 6 7 10)
theorem t121068_ok : checkTreeNode 11 72 11 [1,5,0,0,8,9,2,10,3,4] [] [] t121068 = true := by
  decide +kernel
def t121067 : CertTree := (.advance 5 7 t158014)
theorem t121067_ok : checkTreeNode 11 72 11 [1,5,0,10,8,9,2,0,3,4] [] [] t121067 = true := by
  dsimp only [t121067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158014_ok]
  decide +kernel
def t121066 : CertTree := (.advance 5 7 t158013)
theorem t121066_ok : checkTreeNode 11 72 11 [1,5,10,0,8,9,2,0,3,4] [] [] t121066 = true := by
  dsimp only [t121066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158013_ok]
  decide +kernel
def t121065 : CertTree := (.dual 10002 [(1667,p 0xa94838b24318818c2),(3333,p 0x1218c6),(1667,p 0x2108)] [])
theorem t121065_ok : checkTreeNode 11 72 11 [1,5,0,0,8,9,2,0,3,4] [10] [] t121065 = true := by
  decide +kernel
def t121064 : CertTree := (.conflictDup 3 5 7 10)
theorem t121064_ok : checkTreeNode 11 72 11 [1,5,0,9,8,0,2,10,3,4] [] [] t121064 = true := by
  decide +kernel
def t121063 : CertTree := (.branch false t158010 [(2,t158011),(7,t158012)])
theorem t121063_ok : checkTreeNode 11 72 11 [1,5,0,9,8,10,2,0,3,4] [] [] t121063 = true := by
  dsimp only [t121063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158010_ok,t158011_ok,t158012_ok]
  decide +kernel
def t121062 : CertTree := (.branch false t158007 [(5,t158008),(7,t158009)])
theorem t121062_ok : checkTreeNode 11 72 11 [1,5,10,9,8,0,2,0,3,4] [] [] t121062 = true := by
  dsimp only [t121062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158007_ok,t158008_ok,t158009_ok]
  decide +kernel
def t121061 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t121061_ok : checkTreeNode 11 72 11 [1,5,0,9,8,0,2,0,3,4] [10] [] t121061 = true := by
  decide +kernel
def t121060 : CertTree := (.conflictDup 0 3 6 9)
theorem t121060_ok : checkTreeNode 11 72 11 [1,5,9,0,8,0,2,10,3,4] [] [] t121060 = true := by
  decide +kernel
def t121059 : CertTree := (.branch false t158004 [(3,t158005),(7,t158006)])
theorem t121059_ok : checkTreeNode 11 72 11 [1,5,9,0,8,10,2,0,3,4] [] [] t121059 = true := by
  dsimp only [t121059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158004_ok,t158005_ok,t158006_ok]
  decide +kernel
def t121058 : CertTree := (.branch false t158001 [(5,t158002),(7,t158003)])
theorem t121058_ok : checkTreeNode 11 72 11 [1,5,9,10,8,0,2,0,3,4] [] [] t121058 = true := by
  dsimp only [t121058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158001_ok,t158002_ok,t158003_ok]
  decide +kernel
def t121057 : CertTree := (.dual 11 [(1,p 0x2a520e3c731458841842082102),(1,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t121057_ok : checkTreeNode 11 72 11 [1,5,9,0,8,0,2,0,3,4] [10] [] t121057 = true := by
  decide +kernel
def t121056 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t121056_ok : checkTreeNode 11 72 11 [1,5,0,8,0,9,2,10,3,4] [] [] t121056 = true := by
  decide +kernel
def t121055 : CertTree := (.advance 5 7 t158000)
theorem t121055_ok : checkTreeNode 11 72 11 [1,5,0,8,10,9,2,0,3,4] [] [] t121055 = true := by
  dsimp only [t121055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158000_ok]
  decide +kernel
def t121054 : CertTree := (.advance 5 7 t157999)
theorem t121054_ok : checkTreeNode 11 72 11 [1,5,10,8,0,9,2,0,3,4] [] [] t121054 = true := by
  dsimp only [t121054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157999_ok]
  decide +kernel
def t121053 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t121053_ok : checkTreeNode 11 72 11 [1,5,0,8,0,9,2,0,3,4] [10] [] t121053 = true := by
  decide +kernel
def t121052 : CertTree := (.conflictDup 3 5 7 10)
theorem t121052_ok : checkTreeNode 11 72 11 [1,5,0,8,9,0,2,10,3,4] [] [] t121052 = true := by
  decide +kernel
def t121051 : CertTree := (.branch false t157996 [(2,t157997),(7,t157998)])
theorem t121051_ok : checkTreeNode 11 72 11 [1,5,0,8,9,10,2,0,3,4] [] [] t121051 = true := by
  dsimp only [t121051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157996_ok,t157997_ok,t157998_ok]
  decide +kernel
def t121050 : CertTree := (.branch false t157993 [(5,t157994),(7,t157995)])
theorem t121050_ok : checkTreeNode 11 72 11 [1,5,10,8,9,0,2,0,3,4] [] [] t121050 = true := by
  dsimp only [t121050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157993_ok,t157994_ok,t157995_ok]
  decide +kernel
def t121049 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t121049_ok : checkTreeNode 11 72 11 [1,5,0,8,9,0,2,0,3,4] [10] [] t121049 = true := by
  decide +kernel
def t121048 : CertTree := (.conflictDup 2 4 7 10)
theorem t121048_ok : checkTreeNode 11 72 11 [1,5,9,8,0,0,2,10,3,4] [] [] t121048 = true := by
  decide +kernel
def t121047 : CertTree := (.branch false t157990 [(4,t157991),(7,t157992)])
theorem t121047_ok : checkTreeNode 11 72 11 [1,5,9,8,0,10,2,0,3,4] [] [] t121047 = true := by
  dsimp only [t121047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157990_ok,t157991_ok,t157992_ok]
  decide +kernel
def t121046 : CertTree := (.branch false t157987 [(5,t157988),(7,t157989)])
theorem t121046_ok : checkTreeNode 11 72 11 [1,5,9,8,10,0,2,0,3,4] [] [] t121046 = true := by
  dsimp only [t121046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157987_ok,t157988_ok,t157989_ok]
  decide +kernel
def t121045 : CertTree := (.dual 9998 [(667,p 0x1529072678e520528c2944),(666,p 0xa9483913c72902946)] [])
theorem t121045_ok : checkTreeNode 11 72 11 [1,5,9,8,0,0,2,0,3,4] [10] [] t121045 = true := by
  decide +kernel
def t121044 : CertTree := (.conflictDup 1 3 7 9)
theorem t121044_ok : checkTreeNode 11 72 11 [1,5,8,0,0,9,2,10,3,4] [] [] t121044 = true := by
  decide +kernel
def t121043 : CertTree := (.advance 5 7 t157986)
theorem t121043_ok : checkTreeNode 11 72 11 [1,5,8,0,10,9,2,0,3,4] [] [] t121043 = true := by
  dsimp only [t121043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157986_ok]
  decide +kernel
def t121042 : CertTree := (.advance 5 7 t157985)
theorem t121042_ok : checkTreeNode 11 72 11 [1,5,8,10,0,9,2,0,3,4] [] [] t121042 = true := by
  dsimp only [t121042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157985_ok]
  decide +kernel
def t121041 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t121041_ok : checkTreeNode 11 72 11 [1,5,8,0,0,9,2,0,3,4] [10] [] t121041 = true := by
  decide +kernel
def t121040 : CertTree := (.conflictDup 1 3 7 9)
theorem t121040_ok : checkTreeNode 11 72 11 [1,5,8,0,9,0,2,10,3,4] [] [] t121040 = true := by
  decide +kernel
def t121039 : CertTree := (.branch false t157982 [(3,t157983),(7,t157984)])
theorem t121039_ok : checkTreeNode 11 72 11 [1,5,8,0,9,10,2,0,3,4] [] [] t121039 = true := by
  dsimp only [t121039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157982_ok,t157983_ok,t157984_ok]
  decide +kernel
def t121038 : CertTree := (.branch false t157979 [(5,t157980),(7,t157981)])
theorem t121038_ok : checkTreeNode 11 72 11 [1,5,8,10,9,0,2,0,3,4] [] [] t121038 = true := by
  dsimp only [t121038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157979_ok,t157980_ok,t157981_ok]
  decide +kernel
def t121037 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t121037_ok : checkTreeNode 11 72 11 [1,5,8,0,9,0,2,0,3,4] [10] [] t121037 = true := by
  decide +kernel
def t121036 : CertTree := (.conflictDup 2 4 7 10)
theorem t121036_ok : checkTreeNode 11 72 11 [1,5,8,9,0,0,2,10,3,4] [] [] t121036 = true := by
  decide +kernel
def t121035 : CertTree := (.branch false t157976 [(4,t157977),(7,t157978)])
theorem t121035_ok : checkTreeNode 11 72 11 [1,5,8,9,0,10,2,0,3,4] [] [] t121035 = true := by
  dsimp only [t121035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157976_ok,t157977_ok,t157978_ok]
  decide +kernel
def t121034 : CertTree := (.branch false t157973 [(5,t157974),(7,t157975)])
theorem t121034_ok : checkTreeNode 11 72 11 [1,5,8,9,10,0,2,0,3,4] [] [] t121034 = true := by
  dsimp only [t121034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157973_ok,t157974_ok,t157975_ok]
  decide +kernel
def t121033 : CertTree := (.dual 9998 [(667,p 0x1529072678e520528c2944),(666,p 0xa9483913c72902946)] [])
theorem t121033_ok : checkTreeNode 11 72 11 [1,5,8,9,0,0,2,0,3,4] [10] [] t121033 = true := by
  decide +kernel
def t120656 : CertTree := (.branch false t157665 [(1,t157666),(4,t157667),(7,t157668)])
theorem t120656_ok : checkTreeNode 11 72 11 [1,0,7,3,0,6,2,0,5,4] [] [] t120656 = true := by
  dsimp only [t120656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157665_ok,t157666_ok,t157667_ok,t157668_ok]
  decide +kernel
def t120655 : CertTree := (.branch false t157661 [(2,t157662),(4,t157663),(5,t157664)])
theorem t120655_ok : checkTreeNode 11 72 11 [1,6,0,3,0,0,2,8,5,4] [] [] t120655 = true := by
  dsimp only [t120655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157661_ok,t157662_ok,t157663_ok,t157664_ok]
  decide +kernel
def t120654 : CertTree := (.branch false t157657 [(2,t157658),(4,t157659),(7,t157660)])
theorem t120654_ok : checkTreeNode 11 72 11 [1,6,0,3,0,8,2,0,5,4] [] [] t120654 = true := by
  dsimp only [t120654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157657_ok,t157658_ok,t157659_ok,t157660_ok]
  decide +kernel
def t120653 : CertTree := (.advance 3 5 t157656)
theorem t120653_ok : checkTreeNode 11 72 11 [1,6,0,3,8,0,2,10,5,4] [] [] t120653 = true := by
  dsimp only [t120653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157656_ok]
  decide +kernel
def t120652 : CertTree := (.advance 3 5 t157655)
theorem t120652_ok : checkTreeNode 11 72 11 [1,6,0,3,8,10,2,0,5,4] [] [] t120652 = true := by
  dsimp only [t120652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157655_ok]
  decide +kernel
def t120651 : CertTree := (.advance 3 5 t157654)
theorem t120651_ok : checkTreeNode 11 72 11 [1,6,10,3,8,0,2,0,5,4] [] [] t120651 = true := by
  dsimp only [t120651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157654_ok]
  decide +kernel
def t120650 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t120650_ok : checkTreeNode 11 72 11 [1,6,0,3,8,0,2,0,5,4] [10] [] t120650 = true := by
  decide +kernel
def t120649 : CertTree := (.conflictDup 0 3 7 9)
theorem t120649_ok : checkTreeNode 11 72 11 [1,6,8,3,0,0,2,10,5,4] [] [] t120649 = true := by
  decide +kernel
def t120648 : CertTree := (.advance 2 4 t157653)
theorem t120648_ok : checkTreeNode 11 72 11 [1,6,8,3,0,10,2,0,5,4] [] [] t120648 = true := by
  dsimp only [t120648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157653_ok]
  decide +kernel
def t120647 : CertTree := (.advance 2 4 t157652)
theorem t120647_ok : checkTreeNode 11 72 11 [1,6,8,3,10,0,2,0,5,4] [] [] t120647 = true := by
  dsimp only [t120647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157652_ok]
  decide +kernel
def t120646 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t120646_ok : checkTreeNode 11 72 11 [1,6,8,3,0,0,2,0,5,4] [10] [] t120646 = true := by
  decide +kernel
def t82495 : CertTree := (.dual 4 [(1,p 0x34b1c318818c2),(1,p 0x59218c6)] [])
theorem t82495_ok : checkTreeNode 11 72 10 [1,5,0,0,0,8,2,9,3,4] [] [] t82495 = true := by
  decide +kernel
def t82494 : CertTree := (.advance 5 7 t121071)
theorem t82494_ok : checkTreeNode 11 72 10 [1,5,0,0,9,8,2,0,3,4] [] [] t82494 = true := by
  dsimp only [t82494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121071_ok]
  decide +kernel
def t82493 : CertTree := (.advance 5 7 t121070)
theorem t82493_ok : checkTreeNode 11 72 10 [1,5,0,9,0,8,2,0,3,4] [] [] t82493 = true := by
  dsimp only [t82493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121070_ok]
  decide +kernel
def t82492 : CertTree := (.advance 5 7 t121069)
theorem t82492_ok : checkTreeNode 11 72 10 [1,5,9,0,0,8,2,0,3,4] [] [] t82492 = true := by
  dsimp only [t82492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121069_ok]
  decide +kernel
def t82491 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t82491_ok : checkTreeNode 11 72 10 [1,5,0,0,0,8,2,0,3,4] [9] [] t82491 = true := by
  decide +kernel
def t82490 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t82490_ok : checkTreeNode 11 72 10 [1,5,0,0,8,0,2,9,3,4] [] [] t82490 = true := by
  decide +kernel
def t82489 : CertTree := (.branch false t121065 [(2,t121066),(3,t121067),(7,t121068)])
theorem t82489_ok : checkTreeNode 11 72 10 [1,5,0,0,8,9,2,0,3,4] [] [] t82489 = true := by
  dsimp only [t82489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121065_ok,t121066_ok,t121067_ok,t121068_ok]
  decide +kernel
def t82488 : CertTree := (.branch false t121061 [(2,t121062),(5,t121063),(7,t121064)])
theorem t82488_ok : checkTreeNode 11 72 10 [1,5,0,9,8,0,2,0,3,4] [] [] t82488 = true := by
  dsimp only [t82488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121061_ok,t121062_ok,t121063_ok,t121064_ok]
  decide +kernel
def t82487 : CertTree := (.branch false t121057 [(3,t121058),(5,t121059),(7,t121060)])
theorem t82487_ok : checkTreeNode 11 72 10 [1,5,9,0,8,0,2,0,3,4] [] [] t82487 = true := by
  dsimp only [t82487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121057_ok,t121058_ok,t121059_ok,t121060_ok]
  decide +kernel
def t82486 : CertTree := (.dual 10001 [(833,p 0x54a41c88e628d2c418820c2),(834,p 0x54941c78e628b24318818c2),(833,p 0x1cc61218c6)] [])
theorem t82486_ok : checkTreeNode 11 72 10 [1,5,0,0,8,0,2,0,3,4] [9] [] t82486 = true := by
  decide +kernel
def t82485 : CertTree := (.dual 4 [(1,p 0x79629481c318818c2),(1,p 0xf2c529018c6)] [])
theorem t82485_ok : checkTreeNode 11 72 10 [1,5,0,8,0,0,2,9,3,4] [] [] t82485 = true := by
  decide +kernel
def t82484 : CertTree := (.branch false t121053 [(2,t121054),(4,t121055),(7,t121056)])
theorem t82484_ok : checkTreeNode 11 72 10 [1,5,0,8,0,9,2,0,3,4] [] [] t82484 = true := by
  dsimp only [t82484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121053_ok,t121054_ok,t121055_ok,t121056_ok]
  decide +kernel
def t82483 : CertTree := (.branch false t121049 [(2,t121050),(5,t121051),(7,t121052)])
theorem t82483_ok : checkTreeNode 11 72 10 [1,5,0,8,9,0,2,0,3,4] [] [] t82483 = true := by
  dsimp only [t82483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121049_ok,t121050_ok,t121051_ok,t121052_ok]
  decide +kernel
def t82482 : CertTree := (.branch false t121045 [(4,t121046),(5,t121047),(7,t121048)])
theorem t82482_ok : checkTreeNode 11 72 10 [1,5,9,8,0,0,2,0,3,4] [] [] t82482 = true := by
  dsimp only [t82482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121045_ok,t121046_ok,t121047_ok,t121048_ok]
  decide +kernel
def t82481 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t82481_ok : checkTreeNode 11 72 10 [1,5,0,8,0,0,2,0,3,4] [9] [] t82481 = true := by
  decide +kernel
def t82480 : CertTree := (.conflictDup 0 3 6 9)
theorem t82480_ok : checkTreeNode 11 72 10 [1,5,8,0,0,0,2,9,3,4] [] [] t82480 = true := by
  decide +kernel
def t82479 : CertTree := (.branch false t121041 [(3,t121042),(4,t121043),(7,t121044)])
theorem t82479_ok : checkTreeNode 11 72 10 [1,5,8,0,0,9,2,0,3,4] [] [] t82479 = true := by
  dsimp only [t82479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121041_ok,t121042_ok,t121043_ok,t121044_ok]
  decide +kernel
def t82478 : CertTree := (.branch false t121037 [(3,t121038),(5,t121039),(7,t121040)])
theorem t82478_ok : checkTreeNode 11 72 10 [1,5,8,0,9,0,2,0,3,4] [] [] t82478 = true := by
  dsimp only [t82478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121037_ok,t121038_ok,t121039_ok,t121040_ok]
  decide +kernel
def t82477 : CertTree := (.branch false t121033 [(4,t121034),(5,t121035),(7,t121036)])
theorem t82477_ok : checkTreeNode 11 72 10 [1,5,8,9,0,0,2,0,3,4] [] [] t82477 = true := by
  dsimp only [t82477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121033_ok,t121034_ok,t121035_ok,t121036_ok]
  decide +kernel
def t82476 : CertTree := (.dual 7 [(1,p 0x54a41c89e68a41842082102)] [])
theorem t82476_ok : checkTreeNode 11 72 10 [1,5,8,0,0,0,2,0,3,4] [9] [] t82476 = true := by
  decide +kernel
def t82094 : CertTree := (.advance 2 4 t120656)
theorem t82094_ok : checkTreeNode 11 72 10 [1,0,7,3,0,6,2,0,5,4] [] [] t82094 = true := by
  dsimp only [t82094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120656_ok]
  decide +kernel
def t82093 : CertTree := (.advance 6 8 t120655)
theorem t82093_ok : checkTreeNode 11 72 10 [1,6,0,3,0,0,2,8,5,4] [] [] t82093 = true := by
  dsimp only [t82093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120655_ok]
  decide +kernel
def t82092 : CertTree := (.advance 5 7 t120654)
theorem t82092_ok : checkTreeNode 11 72 10 [1,6,0,3,0,8,2,0,5,4] [] [] t82092 = true := by
  dsimp only [t82092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120654_ok]
  decide +kernel
def t82091 : CertTree := (.branch false t120650 [(2,t120651),(5,t120652),(7,t120653)])
theorem t82091_ok : checkTreeNode 11 72 10 [1,6,0,3,8,0,2,0,5,4] [] [] t82091 = true := by
  dsimp only [t82091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120650_ok,t120651_ok,t120652_ok,t120653_ok]
  decide +kernel
def t82090 : CertTree := (.branch false t120646 [(4,t120647),(5,t120648),(7,t120649)])
theorem t82090_ok : checkTreeNode 11 72 10 [1,6,8,3,0,0,2,0,5,4] [] [] t82090 = true := by
  dsimp only [t82090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120646_ok,t120647_ok,t120648_ok,t120649_ok]
  decide +kernel
def t48638 : CertTree := (.dual 4 [(1,p 0x1134b24318818c2),(1,p 0x162108)] [])
theorem t48638_ok : checkTreeNode 11 72 9 [1,5,0,0,0,0,2,8,3,4] [] [] t48638 = true := by
  decide +kernel
def t48637 : CertTree := (.branch false t82491 [(2,t82492),(3,t82493),(4,t82494),(7,t82495)])
theorem t48637_ok : checkTreeNode 11 72 9 [1,5,0,0,0,8,2,0,3,4] [] [] t48637 = true := by
  dsimp only [t48637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82491_ok,t82492_ok,t82493_ok,t82494_ok,t82495_ok]
  decide +kernel
def t48636 : CertTree := (.branch false t82486 [(2,t82487),(3,t82488),(5,t82489),(7,t82490)])
theorem t48636_ok : checkTreeNode 11 72 9 [1,5,0,0,8,0,2,0,3,4] [] [] t48636 = true := by
  dsimp only [t48636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82486_ok,t82487_ok,t82488_ok,t82489_ok,t82490_ok]
  decide +kernel
def t48635 : CertTree := (.branch false t82481 [(2,t82482),(4,t82483),(5,t82484),(7,t82485)])
theorem t48635_ok : checkTreeNode 11 72 9 [1,5,0,8,0,0,2,0,3,4] [] [] t48635 = true := by
  dsimp only [t48635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82481_ok,t82482_ok,t82483_ok,t82484_ok,t82485_ok]
  decide +kernel
def t48634 : CertTree := (.branch false t82476 [(3,t82477),(4,t82478),(5,t82479),(7,t82480)])
theorem t48634_ok : checkTreeNode 11 72 9 [1,5,8,0,0,0,2,0,3,4] [] [] t48634 = true := by
  dsimp only [t48634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82476_ok,t82477_ok,t82478_ok,t82479_ok,t82480_ok]
  decide +kernel
def t48633 : CertTree := (.dual 7 [(1,p 0xa9483913cd2c418820c2)] [])
theorem t48633_ok : checkTreeNode 11 72 9 [1,5,0,0,0,0,2,0,3,4] [8] [] t48633 = true := by
  decide +kernel
def t48218 : CertTree := (.advance 8 10 t82094)
theorem t48218_ok : checkTreeNode 11 72 9 [1,0,7,3,0,6,2,0,5,4] [] [] t48218 = true := by
  dsimp only [t48218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82094_ok]
  decide +kernel
def t48217 : CertTree := (.advance 8 10 t82093)
theorem t48217_ok : checkTreeNode 11 72 9 [1,6,0,3,0,0,2,8,5,4] [] [] t48217 = true := by
  dsimp only [t48217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82093_ok]
  decide +kernel
def t48216 : CertTree := (.advance 8 10 t82092)
theorem t48216_ok : checkTreeNode 11 72 9 [1,6,0,3,0,8,2,0,5,4] [] [] t48216 = true := by
  dsimp only [t48216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82092_ok]
  decide +kernel
def t48215 : CertTree := (.advance 8 10 t82091)
theorem t48215_ok : checkTreeNode 11 72 9 [1,6,0,3,8,0,2,0,5,4] [] [] t48215 = true := by
  dsimp only [t48215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82091_ok]
  decide +kernel
def t48214 : CertTree := (.advance 8 10 t82090)
theorem t48214_ok : checkTreeNode 11 72 9 [1,6,8,3,0,0,2,0,5,4] [] [] t48214 = true := by
  dsimp only [t48214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82090_ok]
  decide +kernel
def t48213 : CertTree := (.dual 8 [(1,p 0x54a41c89e31482c418820c2),(1,p 0x10840d2c529018c6)] [])
theorem t48213_ok : checkTreeNode 11 72 9 [1,6,0,3,0,0,2,0,5,4] [8] [] t48213 = true := by
  decide +kernel
def t24588 : CertTree := (.branch false t48633 [(2,t48634),(3,t48635),(4,t48636),(5,t48637),(7,t48638)])
theorem t24588_ok : checkTreeNode 11 72 8 [1,5,0,0,0,0,2,0,3,4] [] [] t24588 = true := by
  dsimp only [t24588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48633_ok,t48634_ok,t48635_ok,t48636_ok,t48637_ok,t48638_ok]
  decide +kernel
def t24308 : CertTree := (.conflictDup 6 8 8 10)
theorem t24308_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,2,7,5,4] [] [] t24308 = true := by
  decide +kernel
def t24307 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t24307_ok : checkTreeNode 11 72 8 [1,0,0,3,7,6,2,0,5,4] [] [] t24307 = true := by
  decide +kernel
def t24306 : CertTree := (.advance 5 7 t48218)
theorem t24306_ok : checkTreeNode 11 72 8 [1,0,7,3,0,6,2,0,5,4] [] [] t24306 = true := by
  dsimp only [t24306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48218_ok]
  decide +kernel
def t24305 : CertTree := (.conflictDup 0 2 5 7)
theorem t24305_ok : checkTreeNode 11 72 8 [1,7,0,3,0,6,2,0,5,4] [] [] t24305 = true := by
  decide +kernel
def t24304 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t24304_ok : checkTreeNode 11 72 8 [1,0,0,3,0,6,2,0,5,4] [7] [] t24304 = true := by
  decide +kernel
def t24303 : CertTree := (.branch false t48213 [(2,t48214),(4,t48215),(5,t48216),(7,t48217)])
theorem t24303_ok : checkTreeNode 11 72 8 [1,6,0,3,0,0,2,0,5,4] [] [] t24303 = true := by
  dsimp only [t24303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48213_ok,t48214_ok,t48215_ok,t48216_ok,t48217_ok]
  decide +kernel
def t9866 : CertTree := (.advance 8 10 t24588)
theorem t9866_ok : checkTreeNode 11 72 7 [1,5,0,0,0,0,2,0,3,4] [] [] t9866 = true := by
  dsimp only [t9866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24588_ok]
  decide +kernel
def t9681 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t9681_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,2,6,5,4] [] [] t9681 = true := by
  decide +kernel
def t9680 : CertTree := (.branch false t24304 [(1,t24305),(2,t24306),(4,t24307),(7,t24308)])
theorem t9680_ok : checkTreeNode 11 72 7 [1,0,0,3,0,6,2,0,5,4] [] [] t9680 = true := by
  dsimp only [t9680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24304_ok,t24305_ok,t24306_ok,t24307_ok,t24308_ok]
  decide +kernel
def t9679 : CertTree := (.conflictDup 3 5 8 10)
theorem t9679_ok : checkTreeNode 11 72 7 [1,0,0,3,6,0,2,0,5,4] [] [] t9679 = true := by
  decide +kernel
def t9678 : CertTree := (.conflictDup 2 4 8 10)
theorem t9678_ok : checkTreeNode 11 72 7 [1,0,6,3,0,0,2,0,5,4] [] [] t9678 = true := by
  decide +kernel
def t9677 : CertTree := (.advance 0 2 t24303)
theorem t9677_ok : checkTreeNode 11 72 7 [1,6,0,3,0,0,2,0,5,4] [] [] t9677 = true := by
  dsimp only [t9677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24303_ok]
  decide +kernel
def t9676 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t9676_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,2,0,5,4] [6] [] t9676 = true := by
  decide +kernel
def t3055 : CertTree := (.advance 0 2 t9866)
theorem t3055_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,2,0,3,4] [] [] t3055 = true := by
  dsimp only [t3055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9866_ok]
  decide +kernel
def t3054 : CertTree := (.dual 30 [(1,p 0x1529072a89e6962882),(2,p 0x1529072279a5922082),(2,p 0x29081e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t3054_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,2,0,3,4] [5] [] t3054 = true := by
  decide +kernel
def t2984 : CertTree := (.branch false t9676 [(1,t9677),(2,t9678),(4,t9679),(5,t9680),(7,t9681)])
theorem t2984_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,2,0,5,4] [] [] t2984 = true := by
  dsimp only [t2984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9676_ok,t9677_ok,t9678_ok,t9679_ok,t9680_ok,t9681_ok]
  decide +kernel
end Pure11L72
