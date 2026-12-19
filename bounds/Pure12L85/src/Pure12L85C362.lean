import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t196459 : CertTree := (.conflictDup 3 6 7 9)
theorem t196459_ok : checkTreeNode 12 85 14 [1,10,0,7,5,4,0,3,13,6,2] [] [] t196459 = true := by
  decide +kernel
def t196458 : CertTree := (.conflictDup 3 6 6 8)
theorem t196458_ok : checkTreeNode 12 85 14 [1,10,0,7,5,4,13,3,0,6,2] [] [] t196458 = true := by
  decide +kernel
def t196457 : CertTree := (.dual 7 [(1,p 0x5cb4a0890730839439c8)] [])
theorem t196457_ok : checkTreeNode 12 85 14 [1,10,13,7,5,4,0,3,0,6,2] [] [] t196457 = true := by
  decide +kernel
def t196456 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t196456_ok : checkTreeNode 12 85 14 [1,10,0,7,5,4,0,3,0,6,2] [13] [] t196456 = true := by
  decide +kernel
def t196455 : CertTree := (.conflictDup 2 4 8 11)
theorem t196455_ok : checkTreeNode 12 85 14 [1,6,12,11,5,4,0,3,13,8,2] [] [] t196455 = true := by
  decide +kernel
def t196454 : CertTree := (.conflictDup 3 5 6 8)
theorem t196454_ok : checkTreeNode 12 85 14 [1,6,12,11,5,4,13,3,0,8,2] [] [] t196454 = true := by
  decide +kernel
def t196453 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196453_ok : checkTreeNode 12 85 14 [1,6,12,11,5,4,0,3,0,8,2] [13] [] t196453 = true := by
  decide +kernel
def t196452 : CertTree := (.conflictDup 4 7 8 11)
theorem t196452_ok : checkTreeNode 12 85 14 [1,6,11,0,5,4,13,3,12,8,2] [] [] t196452 = true := by
  decide +kernel
def t196451 : CertTree := (.conflictDup 3 6 8 11)
theorem t196451_ok : checkTreeNode 12 85 14 [1,6,11,13,5,4,0,3,12,8,2] [] [] t196451 = true := by
  decide +kernel
def t196450 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t196450_ok : checkTreeNode 12 85 14 [1,6,11,0,5,4,0,3,12,8,2] [13] [] t196450 = true := by
  decide +kernel
def t196449 : CertTree := (.conflictDup 4 7 8 10)
theorem t196449_ok : checkTreeNode 12 85 14 [1,6,11,0,5,4,12,3,13,8,2] [] [] t196449 = true := by
  decide +kernel
def t196448 : CertTree := (.conflictDup 2 4 4 8)
theorem t196448_ok : checkTreeNode 12 85 14 [1,6,11,13,5,4,12,3,0,8,2] [] [] t196448 = true := by
  decide +kernel
def t196447 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196447_ok : checkTreeNode 12 85 14 [1,6,11,0,5,4,12,3,0,8,2] [13] [] t196447 = true := by
  decide +kernel
def t196446 : CertTree := (.conflictDup 5 8 8 11)
theorem t196446_ok : checkTreeNode 12 85 14 [1,6,0,0,5,4,13,3,8,10,2] [] [] t196446 = true := by
  decide +kernel
def t196445 : CertTree := (.conflictDup 3 5 8 10)
theorem t196445_ok : checkTreeNode 12 85 14 [1,6,0,13,5,4,0,3,8,10,2] [] [] t196445 = true := by
  decide +kernel
def t196444 : CertTree := (.conflictDup 0 3 8 11)
theorem t196444_ok : checkTreeNode 12 85 14 [1,6,13,0,5,4,0,3,8,10,2] [] [] t196444 = true := by
  decide +kernel
def t196443 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t196443_ok : checkTreeNode 12 85 14 [1,6,0,0,5,4,0,3,8,10,2] [13] [] t196443 = true := by
  decide +kernel
def t196442 : CertTree := (.conflictDup 4 7 8 11)
theorem t196442_ok : checkTreeNode 12 85 14 [1,6,10,0,5,4,13,3,8,12,2] [] [] t196442 = true := by
  decide +kernel
def t196441 : CertTree := (.conflictDup 3 6 8 11)
theorem t196441_ok : checkTreeNode 12 85 14 [1,6,10,13,5,4,0,3,8,12,2] [] [] t196441 = true := by
  decide +kernel
def t196440 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t196440_ok : checkTreeNode 12 85 14 [1,6,10,0,5,4,0,3,8,12,2] [13] [] t196440 = true := by
  decide +kernel
def t196439 : CertTree := (.conflictDup 3 6 7 9)
theorem t196439_ok : checkTreeNode 12 85 14 [1,9,0,5,7,4,0,3,13,6,2] [] [] t196439 = true := by
  decide +kernel
def t196438 : CertTree := (.conflictDup 3 6 6 8)
theorem t196438_ok : checkTreeNode 12 85 14 [1,9,0,5,7,4,13,3,0,6,2] [] [] t196438 = true := by
  decide +kernel
def t196437 : CertTree := (.dual 7 [(1,p 0x5cb4a0890730839439c8)] [])
theorem t196437_ok : checkTreeNode 12 85 14 [1,9,13,5,7,4,0,3,0,6,2] [] [] t196437 = true := by
  decide +kernel
def t196436 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t196436_ok : checkTreeNode 12 85 14 [1,9,0,5,7,4,0,3,0,6,2] [13] [] t196436 = true := by
  decide +kernel
def t196435 : CertTree := (.conflictDup 1 4 8 11)
theorem t196435_ok : checkTreeNode 12 85 14 [1,9,7,5,0,4,11,3,13,6,2] [] [] t196435 = true := by
  decide +kernel
def t196434 : CertTree := (.conflictDup 3 5 5 8)
theorem t196434_ok : checkTreeNode 12 85 14 [1,9,7,5,13,4,11,3,0,6,2] [] [] t196434 = true := by
  decide +kernel
def t196433 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196433_ok : checkTreeNode 12 85 14 [1,9,7,5,0,4,11,3,0,6,2] [13] [] t196433 = true := by
  decide +kernel
def t176308 : CertTree := (.branch false t196456 [(2,t196457),(6,t196458),(8,t196459)])
theorem t176308_ok : checkTreeNode 12 85 13 [1,10,0,7,5,4,0,3,0,6,2] [] [] t176308 = true := by
  dsimp only [t176308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196456_ok,t196457_ok,t196458_ok,t196459_ok]
  decide +kernel
def t176307 : CertTree := (.conflictDup 0 3 8 10)
theorem t176307_ok : checkTreeNode 12 85 13 [1,10,7,0,5,4,0,3,12,6,2] [] [] t176307 = true := by
  decide +kernel
def t176306 : CertTree := (.dual 10004 [(556,p 0x2e5a502d2716930b49489041862083102),(277,p 0x172d281a2106)] [])
theorem t176306_ok : checkTreeNode 12 85 13 [1,10,7,0,5,4,12,3,0,6,2] [] [] t176306 = true := by
  decide +kernel
def t176305 : CertTree := (.conflictDup 1 3 3 5)
theorem t176305_ok : checkTreeNode 12 85 13 [1,10,7,12,5,4,0,3,0,6,2] [] [] t176305 = true := by
  decide +kernel
def t176304 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176304_ok : checkTreeNode 12 85 13 [1,10,7,0,5,4,0,3,0,6,2] [12] [] t176304 = true := by
  decide +kernel
def t176303 : CertTree := (.conflictDup 4 7 8 11)
theorem t176303_ok : checkTreeNode 12 85 13 [1,6,0,0,5,4,12,3,11,8,2] [] [] t176303 = true := by
  decide +kernel
def t176302 : CertTree := (.conflictDup 3 6 8 11)
theorem t176302_ok : checkTreeNode 12 85 13 [1,6,0,12,5,4,0,3,11,8,2] [] [] t176302 = true := by
  decide +kernel
def t176301 : CertTree := (.conflictDup 0 3 8 10)
theorem t176301_ok : checkTreeNode 12 85 13 [1,6,12,0,5,4,0,3,11,8,2] [] [] t176301 = true := by
  decide +kernel
def t176300 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t176300_ok : checkTreeNode 12 85 13 [1,6,0,0,5,4,0,3,11,8,2] [12] [] t176300 = true := by
  decide +kernel
def t176299 : CertTree := (.conflictDup 4 7 8 10)
theorem t176299_ok : checkTreeNode 12 85 13 [1,6,0,0,5,4,11,3,12,8,2] [] [] t176299 = true := by
  decide +kernel
def t176298 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t176298_ok : checkTreeNode 12 85 13 [1,6,0,12,5,4,11,3,0,8,2] [] [] t176298 = true := by
  decide +kernel
def t176297 : CertTree := (.conflictDup 1 3 5 8)
theorem t176297_ok : checkTreeNode 12 85 13 [1,6,12,0,5,4,11,3,0,8,2] [] [] t176297 = true := by
  decide +kernel
def t176296 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176296_ok : checkTreeNode 12 85 13 [1,6,0,0,5,4,11,3,0,8,2] [12] [] t176296 = true := by
  decide +kernel
def t176295 : CertTree := (.conflictDup 3 6 8 10)
theorem t176295_ok : checkTreeNode 12 85 13 [1,6,0,11,5,4,0,3,12,8,2] [] [] t176295 = true := by
  decide +kernel
def t176294 : CertTree := (.conflictDup 3 5 5 7)
theorem t176294_ok : checkTreeNode 12 85 13 [1,6,0,11,5,4,12,3,0,8,2] [] [] t176294 = true := by
  decide +kernel
def t176293 : CertTree := (.branch false t196453 [(6,t196454),(8,t196455)])
theorem t176293_ok : checkTreeNode 12 85 13 [1,6,12,11,5,4,0,3,0,8,2] [] [] t176293 = true := by
  dsimp only [t176293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196453_ok,t196454_ok,t196455_ok]
  decide +kernel
def t176292 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176292_ok : checkTreeNode 12 85 13 [1,6,0,11,5,4,0,3,0,8,2] [12] [] t176292 = true := by
  decide +kernel
def t176291 : CertTree := (.branch false t196450 [(3,t196451),(6,t196452)])
theorem t176291_ok : checkTreeNode 12 85 13 [1,6,11,0,5,4,0,3,12,8,2] [] [] t176291 = true := by
  dsimp only [t176291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196450_ok,t196451_ok,t196452_ok]
  decide +kernel
def t176290 : CertTree := (.branch false t196447 [(3,t196448),(8,t196449)])
theorem t176290_ok : checkTreeNode 12 85 13 [1,6,11,0,5,4,12,3,0,8,2] [] [] t176290 = true := by
  dsimp only [t176290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196447_ok,t196448_ok,t196449_ok]
  decide +kernel
def t176289 : CertTree := (.conflictDup 1 3 3 5)
theorem t176289_ok : checkTreeNode 12 85 13 [1,6,11,12,5,4,0,3,0,8,2] [] [] t176289 = true := by
  decide +kernel
def t176288 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176288_ok : checkTreeNode 12 85 13 [1,6,11,0,5,4,0,3,0,8,2] [12] [] t176288 = true := by
  decide +kernel
def t176287 : CertTree := (.branch false t196443 [(2,t196444),(3,t196445),(6,t196446)])
theorem t176287_ok : checkTreeNode 12 85 13 [1,6,0,0,5,4,0,3,8,10,2] [] [] t176287 = true := by
  dsimp only [t176287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196443_ok,t196444_ok,t196445_ok,t196446_ok]
  decide +kernel
def t176286 : CertTree := (.branch false t196440 [(3,t196441),(6,t196442)])
theorem t176286_ok : checkTreeNode 12 85 13 [1,6,10,0,5,4,0,3,8,12,2] [] [] t176286 = true := by
  dsimp only [t176286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196440_ok,t196441_ok,t196442_ok]
  decide +kernel
def t176285 : CertTree := (.conflictDup 1 3 5 7)
theorem t176285_ok : checkTreeNode 12 85 13 [1,6,10,0,5,4,12,3,8,0,2] [] [] t176285 = true := by
  decide +kernel
def t176284 : CertTree := (.conflictDup 0 3 3 5)
theorem t176284_ok : checkTreeNode 12 85 13 [1,6,10,12,5,4,0,3,8,0,2] [] [] t176284 = true := by
  decide +kernel
def t176283 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t176283_ok : checkTreeNode 12 85 13 [1,6,10,0,5,4,0,3,8,0,2] [12] [] t176283 = true := by
  decide +kernel
def t176282 : CertTree := (.branch false t196436 [(2,t196437),(6,t196438),(8,t196439)])
theorem t176282_ok : checkTreeNode 12 85 13 [1,9,0,5,7,4,0,3,0,6,2] [] [] t176282 = true := by
  dsimp only [t176282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196436_ok,t196437_ok,t196438_ok,t196439_ok]
  decide +kernel
def t176281 : CertTree := (.branch false t196433 [(4,t196434),(8,t196435)])
theorem t176281_ok : checkTreeNode 12 85 13 [1,9,7,5,0,4,11,3,0,6,2] [] [] t176281 = true := by
  dsimp only [t176281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196433_ok,t196434_ok,t196435_ok]
  decide +kernel
def t142884 : CertTree := (.advance 3 5 t176308)
theorem t142884_ok : checkTreeNode 12 85 12 [1,10,0,7,5,4,0,3,0,6,2] [] [] t142884 = true := by
  dsimp only [t142884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176308_ok]
  decide +kernel
def t142883 : CertTree := (.branch false t176304 [(3,t176305),(6,t176306),(8,t176307)])
theorem t142883_ok : checkTreeNode 12 85 12 [1,10,7,0,5,4,0,3,0,6,2] [] [] t142883 = true := by
  dsimp only [t142883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176304_ok,t176305_ok,t176306_ok,t176307_ok]
  decide +kernel
def t142882 : CertTree := (.conflictDup 0 3 7 9)
theorem t142882_ok : checkTreeNode 12 85 12 [1,7,6,0,5,4,0,3,11,10,2] [] [] t142882 = true := by
  decide +kernel
def t142881 : CertTree := (.conflictDup 0 3 6 8)
theorem t142881_ok : checkTreeNode 12 85 12 [1,7,6,0,5,4,11,3,0,10,2] [] [] t142881 = true := by
  decide +kernel
def t142880 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t142880_ok : checkTreeNode 12 85 12 [1,7,6,11,5,4,0,3,0,10,2] [] [] t142880 = true := by
  decide +kernel
def t142879 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142879_ok : checkTreeNode 12 85 12 [1,7,6,0,5,4,0,3,0,10,2] [11] [] t142879 = true := by
  decide +kernel
def t142878 : CertTree := (.branch false t176300 [(2,t176301),(3,t176302),(6,t176303)])
theorem t142878_ok : checkTreeNode 12 85 12 [1,6,0,0,5,4,0,3,11,8,2] [] [] t142878 = true := by
  dsimp only [t142878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176300_ok,t176301_ok,t176302_ok,t176303_ok]
  decide +kernel
def t142877 : CertTree := (.branch false t176296 [(2,t176297),(3,t176298),(8,t176299)])
theorem t142877_ok : checkTreeNode 12 85 12 [1,6,0,0,5,4,11,3,0,8,2] [] [] t142877 = true := by
  dsimp only [t142877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176296_ok,t176297_ok,t176298_ok,t176299_ok]
  decide +kernel
def t142876 : CertTree := (.branch false t176292 [(2,t176293),(6,t176294),(8,t176295)])
theorem t142876_ok : checkTreeNode 12 85 12 [1,6,0,11,5,4,0,3,0,8,2] [] [] t142876 = true := by
  dsimp only [t142876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176292_ok,t176293_ok,t176294_ok,t176295_ok]
  decide +kernel
def t142875 : CertTree := (.branch false t176288 [(3,t176289),(6,t176290),(8,t176291)])
theorem t142875_ok : checkTreeNode 12 85 12 [1,6,11,0,5,4,0,3,0,8,2] [] [] t142875 = true := by
  dsimp only [t142875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176288_ok,t176289_ok,t176290_ok,t176291_ok]
  decide +kernel
def t142874 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142874_ok : checkTreeNode 12 85 12 [1,6,0,0,5,4,0,3,0,8,2] [11] [] t142874 = true := by
  decide +kernel
def t142873 : CertTree := (.advance 9 11 t176287)
theorem t142873_ok : checkTreeNode 12 85 12 [1,6,0,0,5,4,0,3,8,10,2] [] [] t142873 = true := by
  dsimp only [t142873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176287_ok]
  decide +kernel
def t142872 : CertTree := (.branch false t176283 [(3,t176284),(6,t176285),(9,t176286)])
theorem t142872_ok : checkTreeNode 12 85 12 [1,6,10,0,5,4,0,3,8,0,2] [] [] t142872 = true := by
  dsimp only [t142872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176283_ok,t176284_ok,t176285_ok,t176286_ok]
  decide +kernel
def t142871 : CertTree := (.conflictDup 1 3 7 9)
theorem t142871_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,0,3,11,10,2] [] [] t142871 = true := by
  decide +kernel
def t142870 : CertTree := (.conflictDup 1 3 6 8)
theorem t142870_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,11,3,0,10,2] [] [] t142870 = true := by
  decide +kernel
def t142869 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142869_ok : checkTreeNode 12 85 12 [1,6,8,11,5,4,0,3,0,10,2] [] [] t142869 = true := by
  decide +kernel
def t142868 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142868_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,0,3,0,10,2] [11] [] t142868 = true := by
  decide +kernel
def t142867 : CertTree := (.conflictDup 7 9 9 11)
theorem t142867_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,0,3,10,11,2] [] [] t142867 = true := by
  decide +kernel
def t142866 : CertTree := (.conflictDup 1 3 6 8)
theorem t142866_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,11,3,10,0,2] [] [] t142866 = true := by
  decide +kernel
def t142865 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t142865_ok : checkTreeNode 12 85 12 [1,6,8,11,5,4,0,3,10,0,2] [] [] t142865 = true := by
  decide +kernel
def t142864 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t142864_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,0,3,10,0,2] [11] [] t142864 = true := by
  decide +kernel
def t142863 : CertTree := (.advance 3 5 t176282)
theorem t142863_ok : checkTreeNode 12 85 12 [1,9,0,5,7,4,0,3,0,6,2] [] [] t142863 = true := by
  dsimp only [t142863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176282_ok]
  decide +kernel
def t142862 : CertTree := (.conflictDup 0 3 8 10)
theorem t142862_ok : checkTreeNode 12 85 12 [1,9,7,5,0,4,0,3,11,6,2] [] [] t142862 = true := by
  decide +kernel
def t142861 : CertTree := (.advance 2 4 t176281)
theorem t142861_ok : checkTreeNode 12 85 12 [1,9,7,5,0,4,11,3,0,6,2] [] [] t142861 = true := by
  dsimp only [t142861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176281_ok]
  decide +kernel
def t142860 : CertTree := (.conflictDup 1 3 3 5)
theorem t142860_ok : checkTreeNode 12 85 12 [1,9,7,5,11,4,0,3,0,6,2] [] [] t142860 = true := by
  decide +kernel
def t142859 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142859_ok : checkTreeNode 12 85 12 [1,9,7,5,0,4,0,3,0,6,2] [11] [] t142859 = true := by
  decide +kernel
def t142858 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t142858_ok : checkTreeNode 12 85 12 [1,6,0,5,0,4,11,3,9,8,2] [] [] t142858 = true := by
  decide +kernel
def t142857 : CertTree := (.conflictDup 3 6 7 10)
theorem t142857_ok : checkTreeNode 12 85 12 [1,6,0,5,11,4,0,3,9,8,2] [] [] t142857 = true := by
  decide +kernel
def t142856 : CertTree := (.conflictDup 1 3 8 10)
theorem t142856_ok : checkTreeNode 12 85 12 [1,6,11,5,0,4,0,3,9,8,2] [] [] t142856 = true := by
  decide +kernel
def t142855 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142855_ok : checkTreeNode 12 85 12 [1,6,0,5,0,4,0,3,9,8,2] [11] [] t142855 = true := by
  decide +kernel
def t142854 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t142854_ok : checkTreeNode 12 85 12 [1,6,0,5,0,4,9,3,11,8,2] [] [] t142854 = true := by
  decide +kernel
def t142853 : CertTree := (.conflictDup 3 5 5 8)
theorem t142853_ok : checkTreeNode 12 85 12 [1,6,0,5,11,4,9,3,0,8,2] [] [] t142853 = true := by
  decide +kernel
def t142852 : CertTree := (.conflictDup 2 4 5 8)
theorem t142852_ok : checkTreeNode 12 85 12 [1,6,11,5,0,4,9,3,0,8,2] [] [] t142852 = true := by
  decide +kernel
def t142851 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142851_ok : checkTreeNode 12 85 12 [1,6,0,5,0,4,9,3,0,8,2] [11] [] t142851 = true := by
  decide +kernel
def t142850 : CertTree := (.conflictDup 3 5 7 9)
theorem t142850_ok : checkTreeNode 12 85 12 [1,6,0,5,9,4,0,3,11,8,2] [] [] t142850 = true := by
  decide +kernel
def t142849 : CertTree := (.conflictDup 3 5 6 8)
theorem t142849_ok : checkTreeNode 12 85 12 [1,6,0,5,9,4,11,3,0,8,2] [] [] t142849 = true := by
  decide +kernel
def t142848 : CertTree := (.conflictDup 0 3 3 6)
theorem t142848_ok : checkTreeNode 12 85 12 [1,6,11,5,9,4,0,3,0,8,2] [] [] t142848 = true := by
  decide +kernel
def t142847 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142847_ok : checkTreeNode 12 85 12 [1,6,0,5,9,4,0,3,0,8,2] [11] [] t142847 = true := by
  decide +kernel
def t142846 : CertTree := (.conflictDup 0 4 8 11)
theorem t142846_ok : checkTreeNode 12 85 12 [1,6,9,5,0,4,0,3,11,8,2] [] [] t142846 = true := by
  decide +kernel
def t142845 : CertTree := (.conflictDup 2 4 6 8)
theorem t142845_ok : checkTreeNode 12 85 12 [1,6,9,5,0,4,11,3,0,8,2] [] [] t142845 = true := by
  decide +kernel
def t142844 : CertTree := (.conflictDup 1 3 4 6)
theorem t142844_ok : checkTreeNode 12 85 12 [1,6,9,5,11,4,0,3,0,8,2] [] [] t142844 = true := by
  decide +kernel
def t142843 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142843_ok : checkTreeNode 12 85 12 [1,6,9,5,0,4,0,3,0,8,2] [11] [] t142843 = true := by
  decide +kernel
def t103746 : CertTree := (.conflictDup 3 6 8 10)
theorem t103746_ok : checkTreeNode 12 85 11 [1,0,0,7,5,4,0,3,10,6,2] [] [] t103746 = true := by
  decide +kernel
def t103745 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t103745_ok : checkTreeNode 12 85 11 [1,0,0,7,5,4,10,3,0,6,2] [] [] t103745 = true := by
  decide +kernel
def t103744 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t103744_ok : checkTreeNode 12 85 11 [1,0,10,7,5,4,0,3,0,6,2] [] [] t103744 = true := by
  decide +kernel
def t103743 : CertTree := (.advance 0 2 t142884)
theorem t103743_ok : checkTreeNode 12 85 11 [1,10,0,7,5,4,0,3,0,6,2] [] [] t103743 = true := by
  dsimp only [t103743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142884_ok]
  decide +kernel
def t103742 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t103742_ok : checkTreeNode 12 85 11 [1,0,0,7,5,4,0,3,0,6,2] [10] [] t103742 = true := by
  decide +kernel
def t103741 : CertTree := (.dual 10001 [(588,p 0x1320e610728d18830e1882),(588,p 0x1120e60e728d18830e1882),(589,p 0x1120e60e728d14830e1882)] [])
theorem t103741_ok : checkTreeNode 12 85 11 [1,0,7,0,5,4,0,3,10,6,2] [] [] t103741 = true := by
  decide +kernel
def t103740 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t103740_ok : checkTreeNode 12 85 11 [1,0,7,0,5,4,10,3,0,6,2] [] [] t103740 = true := by
  decide +kernel
def t103739 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t103739_ok : checkTreeNode 12 85 11 [1,0,7,10,5,4,0,3,0,6,2] [] [] t103739 = true := by
  decide +kernel
def t103738 : CertTree := (.advance 0 2 t142883)
theorem t103738_ok : checkTreeNode 12 85 11 [1,10,7,0,5,4,0,3,0,6,2] [] [] t103738 = true := by
  dsimp only [t103738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142883_ok]
  decide +kernel
def t103737 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103737_ok : checkTreeNode 12 85 11 [1,0,7,0,5,4,0,3,0,6,2] [10] [] t103737 = true := by
  decide +kernel
def t103736 : CertTree := (.branch false t142879 [(3,t142880),(6,t142881),(8,t142882)])
theorem t103736_ok : checkTreeNode 12 85 11 [1,7,6,0,5,4,0,3,0,10,2] [] [] t103736 = true := by
  dsimp only [t103736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142879_ok,t142880_ok,t142881_ok,t142882_ok]
  decide +kernel
def t103735 : CertTree := (.conflictDup 1 3 7 9)
theorem t103735_ok : checkTreeNode 12 85 11 [1,7,6,0,5,4,0,3,10,0,2] [] [] t103735 = true := by
  decide +kernel
def t103734 : CertTree := (.conflictDup 1 3 6 8)
theorem t103734_ok : checkTreeNode 12 85 11 [1,7,6,0,5,4,10,3,0,0,2] [] [] t103734 = true := by
  decide +kernel
def t103733 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t103733_ok : checkTreeNode 12 85 11 [1,7,6,10,5,4,0,3,0,0,2] [] [] t103733 = true := by
  decide +kernel
def t103732 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t103732_ok : checkTreeNode 12 85 11 [1,7,6,0,5,4,0,3,0,0,2] [10] [] t103732 = true := by
  decide +kernel
def t103731 : CertTree := (.branch false t142874 [(2,t142875),(3,t142876),(6,t142877),(8,t142878)])
theorem t103731_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,0,3,0,8,2] [] [] t103731 = true := by
  dsimp only [t103731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142874_ok,t142875_ok,t142876_ok,t142877_ok,t142878_ok]
  decide +kernel
def t103730 : CertTree := (.advance 7 9 t142873)
theorem t103730_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,0,3,8,10,2] [] [] t103730 = true := by
  dsimp only [t103730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142873_ok]
  decide +kernel
def t103729 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t103729_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,10,3,8,0,2] [] [] t103729 = true := by
  decide +kernel
def t103728 : CertTree := (.dual 9998 [(769,p 0xb96a48b520b92730939441c834618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t103728_ok : checkTreeNode 12 85 11 [1,6,0,10,5,4,0,3,8,0,2] [] [] t103728 = true := by
  decide +kernel
def t103727 : CertTree := (.advance 7 9 t142872)
theorem t103727_ok : checkTreeNode 12 85 11 [1,6,10,0,5,4,0,3,8,0,2] [] [] t103727 = true := by
  dsimp only [t103727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142872_ok]
  decide +kernel
def t103726 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t103726_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,0,3,8,0,2] [10] [] t103726 = true := by
  decide +kernel
def t103725 : CertTree := (.branch false t142868 [(3,t142869),(6,t142870),(8,t142871)])
theorem t103725_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,0,3,0,10,2] [] [] t103725 = true := by
  dsimp only [t103725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142868_ok,t142869_ok,t142870_ok,t142871_ok]
  decide +kernel
def t103724 : CertTree := (.branch false t142864 [(3,t142865),(6,t142866),(9,t142867)])
theorem t103724_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,0,3,10,0,2] [] [] t103724 = true := by
  dsimp only [t103724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142864_ok,t142865_ok,t142866_ok,t142867_ok]
  decide +kernel
def t103723 : CertTree := (.conflictDup 1 3 5 7)
theorem t103723_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,10,3,0,0,2] [] [] t103723 = true := by
  decide +kernel
def t103722 : CertTree := (.conflictDup 0 3 3 5)
theorem t103722_ok : checkTreeNode 12 85 11 [1,6,8,10,5,4,0,3,0,0,2] [] [] t103722 = true := by
  decide +kernel
def t103721 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t103721_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,0,3,0,0,2] [10] [] t103721 = true := by
  decide +kernel
def t103720 : CertTree := (.advance 4 6 t142863)
theorem t103720_ok : checkTreeNode 12 85 11 [1,9,0,5,7,4,0,3,0,6,2] [] [] t103720 = true := by
  dsimp only [t103720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142863_ok]
  decide +kernel
def t103719 : CertTree := (.branch false t142859 [(4,t142860),(6,t142861),(8,t142862)])
theorem t103719_ok : checkTreeNode 12 85 11 [1,9,7,5,0,4,0,3,0,6,2] [] [] t103719 = true := by
  dsimp only [t103719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142859_ok,t142860_ok,t142861_ok,t142862_ok]
  decide +kernel
def t103718 : CertTree := (.branch false t142855 [(2,t142856),(4,t142857),(6,t142858)])
theorem t103718_ok : checkTreeNode 12 85 11 [1,6,0,5,0,4,0,3,9,8,2] [] [] t103718 = true := by
  dsimp only [t103718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142855_ok,t142856_ok,t142857_ok,t142858_ok]
  decide +kernel
def t103717 : CertTree := (.branch false t142851 [(2,t142852),(4,t142853),(8,t142854)])
theorem t103717_ok : checkTreeNode 12 85 11 [1,6,0,5,0,4,9,3,0,8,2] [] [] t103717 = true := by
  dsimp only [t103717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142851_ok,t142852_ok,t142853_ok,t142854_ok]
  decide +kernel
def t103716 : CertTree := (.branch false t142847 [(2,t142848),(6,t142849),(8,t142850)])
theorem t103716_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,0,3,0,8,2] [] [] t103716 = true := by
  dsimp only [t103716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142847_ok,t142848_ok,t142849_ok,t142850_ok]
  decide +kernel
def t103715 : CertTree := (.branch false t142843 [(4,t142844),(6,t142845),(8,t142846)])
theorem t103715_ok : checkTreeNode 12 85 11 [1,6,9,5,0,4,0,3,0,8,2] [] [] t103715 = true := by
  dsimp only [t103715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142843_ok,t142844_ok,t142845_ok,t142846_ok]
  decide +kernel
def t103714 : CertTree := (.conflictDup 3 6 8 10)
theorem t103714_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,0,3,8,10,2] [] [] t103714 = true := by
  decide +kernel
def t103713 : CertTree := (.conflictDup 4 6 6 8)
theorem t103713_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,10,3,8,0,2] [] [] t103713 = true := by
  decide +kernel
def t103712 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t103712_ok : checkTreeNode 12 85 11 [1,6,10,5,9,4,0,3,8,0,2] [] [] t103712 = true := by
  decide +kernel
def t103711 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103711_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,0,3,8,0,2] [10] [] t103711 = true := by
  decide +kernel
def t103710 : CertTree := (.conflictDup 3 5 7 9)
theorem t103710_ok : checkTreeNode 12 85 11 [1,6,0,5,8,4,0,3,10,9,2] [] [] t103710 = true := by
  decide +kernel
def t103709 : CertTree := (.conflictDup 3 5 6 8)
theorem t103709_ok : checkTreeNode 12 85 11 [1,6,0,5,8,4,10,3,0,9,2] [] [] t103709 = true := by
  decide +kernel
def t103708 : CertTree := (.conflictDup 0 3 3 6)
theorem t103708_ok : checkTreeNode 12 85 11 [1,6,10,5,8,4,0,3,0,9,2] [] [] t103708 = true := by
  decide +kernel
def t103707 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103707_ok : checkTreeNode 12 85 11 [1,6,0,5,8,4,0,3,0,9,2] [10] [] t103707 = true := by
  decide +kernel
def t65844 : CertTree := (.branch false t103742 [(1,t103743),(2,t103744),(6,t103745),(8,t103746)])
theorem t65844_ok : checkTreeNode 12 85 10 [1,0,0,7,5,4,0,3,0,6,2] [] [] t65844 = true := by
  dsimp only [t65844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103742_ok,t103743_ok,t103744_ok,t103745_ok,t103746_ok]
  decide +kernel
def t65843 : CertTree := (.branch false t103737 [(1,t103738),(3,t103739),(6,t103740),(8,t103741)])
theorem t65843_ok : checkTreeNode 12 85 10 [1,0,7,0,5,4,0,3,0,6,2] [] [] t65843 = true := by
  dsimp only [t65843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103737_ok,t103738_ok,t103739_ok,t103740_ok,t103741_ok]
  decide +kernel
def t65842 : CertTree := (.branch false t103732 [(3,t103733),(6,t103734),(8,t103735),(9,t103736)])
theorem t65842_ok : checkTreeNode 12 85 10 [1,7,6,0,5,4,0,3,0,0,2] [] [] t65842 = true := by
  dsimp only [t65842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103732_ok,t103733_ok,t103734_ok,t103735_ok,t103736_ok]
  decide +kernel
def t65841 : CertTree := (.advance 9 11 t103731)
theorem t65841_ok : checkTreeNode 12 85 10 [1,6,0,0,5,4,0,3,0,8,2] [] [] t65841 = true := by
  dsimp only [t65841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103731_ok]
  decide +kernel
def t65840 : CertTree := (.branch false t103726 [(2,t103727),(3,t103728),(6,t103729),(9,t103730)])
theorem t65840_ok : checkTreeNode 12 85 10 [1,6,0,0,5,4,0,3,8,0,2] [] [] t65840 = true := by
  dsimp only [t65840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103726_ok,t103727_ok,t103728_ok,t103729_ok,t103730_ok]
  decide +kernel
def t65839 : CertTree := (.branch false t103721 [(3,t103722),(6,t103723),(8,t103724),(9,t103725)])
theorem t65839_ok : checkTreeNode 12 85 10 [1,6,8,0,5,4,0,3,0,0,2] [] [] t65839 = true := by
  dsimp only [t65839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103721_ok,t103722_ok,t103723_ok,t103724_ok,t103725_ok]
  decide +kernel
def t65838 : CertTree := (.conflictDup 3 5 7 9)
theorem t65838_ok : checkTreeNode 12 85 10 [1,0,0,5,7,4,0,3,9,6,2] [] [] t65838 = true := by
  decide +kernel
def t65837 : CertTree := (.conflictDup 3 5 6 8)
theorem t65837_ok : checkTreeNode 12 85 10 [1,0,0,5,7,4,9,3,0,6,2] [] [] t65837 = true := by
  decide +kernel
def t65836 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65836_ok : checkTreeNode 12 85 10 [1,0,9,5,7,4,0,3,0,6,2] [] [] t65836 = true := by
  decide +kernel
def t65835 : CertTree := (.advance 0 2 t103720)
theorem t65835_ok : checkTreeNode 12 85 10 [1,9,0,5,7,4,0,3,0,6,2] [] [] t65835 = true := by
  dsimp only [t65835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103720_ok]
  decide +kernel
def t65834 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t65834_ok : checkTreeNode 12 85 10 [1,0,0,5,7,4,0,3,0,6,2] [9] [] t65834 = true := by
  decide +kernel
def t65833 : CertTree := (.conflictDup 2 4 7 9)
theorem t65833_ok : checkTreeNode 12 85 10 [1,0,7,5,0,4,0,3,9,6,2] [] [] t65833 = true := by
  decide +kernel
def t65832 : CertTree := (.conflictDup 2 4 6 8)
theorem t65832_ok : checkTreeNode 12 85 10 [1,0,7,5,0,4,9,3,0,6,2] [] [] t65832 = true := by
  decide +kernel
def t65831 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65831_ok : checkTreeNode 12 85 10 [1,0,7,5,9,4,0,3,0,6,2] [] [] t65831 = true := by
  decide +kernel
def t65830 : CertTree := (.advance 0 2 t103719)
theorem t65830_ok : checkTreeNode 12 85 10 [1,9,7,5,0,4,0,3,0,6,2] [] [] t65830 = true := by
  dsimp only [t65830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103719_ok]
  decide +kernel
def t65829 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65829_ok : checkTreeNode 12 85 10 [1,0,7,5,0,4,0,3,0,6,2] [9] [] t65829 = true := by
  decide +kernel
def t65828 : CertTree := (.advance 9 11 t103718)
theorem t65828_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,3,9,8,2] [] [] t65828 = true := by
  dsimp only [t65828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103718_ok]
  decide +kernel
def t65827 : CertTree := (.advance 9 11 t103717)
theorem t65827_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,9,3,0,8,2] [] [] t65827 = true := by
  dsimp only [t65827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103717_ok]
  decide +kernel
def t65826 : CertTree := (.advance 9 11 t103716)
theorem t65826_ok : checkTreeNode 12 85 10 [1,6,0,5,9,4,0,3,0,8,2] [] [] t65826 = true := by
  dsimp only [t65826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103716_ok]
  decide +kernel
def t65825 : CertTree := (.advance 9 11 t103715)
theorem t65825_ok : checkTreeNode 12 85 10 [1,6,9,5,0,4,0,3,0,8,2] [] [] t65825 = true := by
  dsimp only [t65825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103715_ok]
  decide +kernel
def t65824 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t65824_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,3,0,8,2] [9] [] t65824 = true := by
  decide +kernel
def t65823 : CertTree := (.conflictDup 7 9 9 11)
theorem t65823_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,3,8,9,2] [] [] t65823 = true := by
  decide +kernel
def t65822 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t65822_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,9,3,8,0,2] [] [] t65822 = true := by
  decide +kernel
def t65821 : CertTree := (.branch false t103711 [(2,t103712),(6,t103713),(9,t103714)])
theorem t65821_ok : checkTreeNode 12 85 10 [1,6,0,5,9,4,0,3,8,0,2] [] [] t65821 = true := by
  dsimp only [t65821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103711_ok,t103712_ok,t103713_ok,t103714_ok]
  decide +kernel
def t65820 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65820_ok : checkTreeNode 12 85 10 [1,6,9,5,0,4,0,3,8,0,2] [] [] t65820 = true := by
  decide +kernel
def t65819 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65819_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,3,8,0,2] [9] [] t65819 = true := by
  decide +kernel
def t65818 : CertTree := (.conflictDup 6 8 9 11)
theorem t65818_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,8,3,0,9,2] [] [] t65818 = true := by
  decide +kernel
def t65817 : CertTree := (.conflictDup 5 7 7 9)
theorem t65817_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,8,3,9,0,2] [] [] t65817 = true := by
  decide +kernel
def t65816 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t65816_ok : checkTreeNode 12 85 10 [1,6,0,5,9,4,8,3,0,0,2] [] [] t65816 = true := by
  decide +kernel
def t65815 : CertTree := (.conflictDup 1 3 5 8)
theorem t65815_ok : checkTreeNode 12 85 10 [1,6,9,5,0,4,8,3,0,0,2] [] [] t65815 = true := by
  decide +kernel
def t65814 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65814_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,8,3,0,0,2] [9] [] t65814 = true := by
  decide +kernel
def t65813 : CertTree := (.branch false t103707 [(2,t103708),(6,t103709),(8,t103710)])
theorem t65813_ok : checkTreeNode 12 85 10 [1,6,0,5,8,4,0,3,0,9,2] [] [] t65813 = true := by
  dsimp only [t65813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103707_ok,t103708_ok,t103709_ok,t103710_ok]
  decide +kernel
def t65812 : CertTree := (.conflictDup 4 6 7 9)
theorem t65812_ok : checkTreeNode 12 85 10 [1,6,0,5,8,4,0,3,9,0,2] [] [] t65812 = true := by
  decide +kernel
def t65811 : CertTree := (.conflictDup 4 6 6 8)
theorem t65811_ok : checkTreeNode 12 85 10 [1,6,0,5,8,4,9,3,0,0,2] [] [] t65811 = true := by
  decide +kernel
def t65810 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t65810_ok : checkTreeNode 12 85 10 [1,6,9,5,8,4,0,3,0,0,2] [] [] t65810 = true := by
  decide +kernel
def t65809 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65809_ok : checkTreeNode 12 85 10 [1,6,0,5,8,4,0,3,0,0,2] [9] [] t65809 = true := by
  decide +kernel
def t35360 : CertTree := (.advance 4 6 t65844)
theorem t35360_ok : checkTreeNode 12 85 9 [1,0,0,7,5,4,0,3,0,6,2] [] [] t35360 = true := by
  dsimp only [t35360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65844_ok]
  decide +kernel
def t35359 : CertTree := (.advance 4 6 t65843)
theorem t35359_ok : checkTreeNode 12 85 9 [1,0,7,0,5,4,0,3,0,6,2] [] [] t35359 = true := by
  dsimp only [t35359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65843_ok]
  decide +kernel
def t35358 : CertTree := (.advance 4 6 t65842)
theorem t35358_ok : checkTreeNode 12 85 9 [1,7,6,0,5,4,0,3,0,0,2] [] [] t35358 = true := by
  dsimp only [t35358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65842_ok]
  decide +kernel
def t35357 : CertTree := (.advance 4 6 t65841)
theorem t35357_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,3,0,8,2] [] [] t35357 = true := by
  dsimp only [t35357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65841_ok]
  decide +kernel
def t35356 : CertTree := (.advance 4 6 t65840)
theorem t35356_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,3,8,0,2] [] [] t35356 = true := by
  dsimp only [t35356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65840_ok]
  decide +kernel
def t35355 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t35355_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,8,3,0,0,2] [] [] t35355 = true := by
  decide +kernel
def t35354 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t35354_ok : checkTreeNode 12 85 9 [1,6,0,8,5,4,0,3,0,0,2] [] [] t35354 = true := by
  decide +kernel
def t35353 : CertTree := (.advance 4 6 t65839)
theorem t35353_ok : checkTreeNode 12 85 9 [1,6,8,0,5,4,0,3,0,0,2] [] [] t35353 = true := by
  dsimp only [t35353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65839_ok]
  decide +kernel
def t35352 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t35352_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,3,0,0,2] [8] [] t35352 = true := by
  decide +kernel
def t35351 : CertTree := (.branch false t65834 [(1,t65835),(2,t65836),(6,t65837),(8,t65838)])
theorem t35351_ok : checkTreeNode 12 85 9 [1,0,0,5,7,4,0,3,0,6,2] [] [] t35351 = true := by
  dsimp only [t35351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65834_ok,t65835_ok,t65836_ok,t65837_ok,t65838_ok]
  decide +kernel
def t35350 : CertTree := (.branch false t65829 [(1,t65830),(4,t65831),(6,t65832),(8,t65833)])
theorem t35350_ok : checkTreeNode 12 85 9 [1,0,7,5,0,4,0,3,0,6,2] [] [] t35350 = true := by
  dsimp only [t35350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65829_ok,t65830_ok,t65831_ok,t65832_ok,t65833_ok]
  decide +kernel
def t35349 : CertTree := (.conflictDup 2 4 7 9)
theorem t35349_ok : checkTreeNode 12 85 9 [1,0,6,5,0,4,0,3,8,7,2] [] [] t35349 = true := by
  decide +kernel
def t35348 : CertTree := (.conflictDup 2 4 6 8)
theorem t35348_ok : checkTreeNode 12 85 9 [1,0,6,5,0,4,8,3,0,7,2] [] [] t35348 = true := by
  decide +kernel
def t35347 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t35347_ok : checkTreeNode 12 85 9 [1,0,6,5,8,4,0,3,0,7,2] [] [] t35347 = true := by
  decide +kernel
def t35346 : CertTree := (.conflictDup 0 2 9 11)
theorem t35346_ok : checkTreeNode 12 85 9 [1,8,6,5,0,4,0,3,0,7,2] [] [] t35346 = true := by
  decide +kernel
def t35345 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35345_ok : checkTreeNode 12 85 9 [1,0,6,5,0,4,0,3,0,7,2] [8] [] t35345 = true := by
  decide +kernel
def t35344 : CertTree := (.branch false t65824 [(2,t65825),(4,t65826),(6,t65827),(8,t65828)])
theorem t35344_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,3,0,8,2] [] [] t35344 = true := by
  dsimp only [t35344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65824_ok,t65825_ok,t65826_ok,t65827_ok,t65828_ok]
  decide +kernel
def t35343 : CertTree := (.branch false t65819 [(2,t65820),(4,t65821),(6,t65822),(9,t65823)])
theorem t35343_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,3,8,0,2] [] [] t35343 = true := by
  dsimp only [t35343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65819_ok,t65820_ok,t65821_ok,t65822_ok,t65823_ok]
  decide +kernel
def t35342 : CertTree := (.branch false t65814 [(2,t65815),(4,t65816),(8,t65817),(9,t65818)])
theorem t35342_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,8,3,0,0,2] [] [] t35342 = true := by
  dsimp only [t35342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65814_ok,t65815_ok,t65816_ok,t65817_ok,t65818_ok]
  decide +kernel
def t35341 : CertTree := (.branch false t65809 [(2,t65810),(6,t65811),(8,t65812),(9,t65813)])
theorem t35341_ok : checkTreeNode 12 85 9 [1,6,0,5,8,4,0,3,0,0,2] [] [] t35341 = true := by
  dsimp only [t35341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65809_ok,t65810_ok,t65811_ok,t65812_ok,t65813_ok]
  decide +kernel
def t35340 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t35340_ok : checkTreeNode 12 85 9 [1,6,8,5,0,4,0,3,0,0,2] [] [] t35340 = true := by
  decide +kernel
def t35339 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t35339_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,3,0,0,2] [8] [] t35339 = true := by
  decide +kernel
def t17919 : CertTree := (.dual 10001 [(1667,p 0x1320e61a48e1882),(833,p 0xf1ce61a48e1882)] [])
theorem t17919_ok : checkTreeNode 12 85 8 [1,0,0,0,5,4,0,3,7,6,2] [] [] t17919 = true := by
  decide +kernel
def t17918 : CertTree := (.dual 10004 [(417,p 0xb96940b49c5a4c2d252279a3082),(277,p 0x2d291a48e1882),(278,p 0x2d291638a1082),(2084,p 0x25291238a1082),(1111,p 0x18c6)] [])
theorem t17918_ok : checkTreeNode 12 85 8 [1,0,0,0,5,4,7,3,0,6,2] [] [] t17918 = true := by
  decide +kernel
def t17917 : CertTree := (.advance 9 11 t35360)
theorem t17917_ok : checkTreeNode 12 85 8 [1,0,0,7,5,4,0,3,0,6,2] [] [] t17917 = true := by
  dsimp only [t17917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35360_ok]
  decide +kernel
def t17916 : CertTree := (.advance 9 11 t35359)
theorem t17916_ok : checkTreeNode 12 85 8 [1,0,7,0,5,4,0,3,0,6,2] [] [] t17916 = true := by
  dsimp only [t17916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35359_ok]
  decide +kernel
def t17915 : CertTree := (.conflictDup 0 2 9 11)
theorem t17915_ok : checkTreeNode 12 85 8 [1,7,0,0,5,4,0,3,0,6,2] [] [] t17915 = true := by
  decide +kernel
def t17914 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t17914_ok : checkTreeNode 12 85 8 [1,0,0,0,5,4,0,3,0,6,2] [7] [] t17914 = true := by
  decide +kernel
def t17913 : CertTree := (.conflictDup 4 6 9 11)
theorem t17913_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,3,0,7,2] [] [] t17913 = true := by
  decide +kernel
def t17912 : CertTree := (.dual 10002 [(1087,p 0x172d4916a41324e610728d1883122082),(435,p 0xb96a48b52088e730b10830e1882),(435,p 0x2d4a0e1882)] [])
theorem t17912_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,3,7,0,2] [] [] t17912 = true := by
  decide +kernel
def t17911 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17911_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,7,3,0,0,2] [] [] t17911 = true := by
  decide +kernel
def t17910 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17910_ok : checkTreeNode 12 85 8 [1,0,6,7,5,4,0,3,0,0,2] [] [] t17910 = true := by
  decide +kernel
def t17909 : CertTree := (.advance 0 2 t35358)
theorem t17909_ok : checkTreeNode 12 85 8 [1,7,6,0,5,4,0,3,0,0,2] [] [] t17909 = true := by
  dsimp only [t17909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35358_ok]
  decide +kernel
def t17908 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17908_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,3,0,0,2] [7] [] t17908 = true := by
  decide +kernel
def t17907 : CertTree := (.branch false t35352 [(2,t35353),(3,t35354),(6,t35355),(8,t35356),(9,t35357)])
theorem t17907_ok : checkTreeNode 12 85 8 [1,6,0,0,5,4,0,3,0,0,2] [] [] t17907 = true := by
  dsimp only [t17907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35352_ok,t35353_ok,t35354_ok,t35355_ok,t35356_ok,t35357_ok]
  decide +kernel
def t17906 : CertTree := (.dual 10001 [(1667,p 0x2641cc34629048e1882),(833,p 0x1e39cc34629048e1882)] [])
theorem t17906_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,0,3,7,6,2] [] [] t17906 = true := by
  decide +kernel
def t17905 : CertTree := (.dual 9998 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(834,p 0x48a1082),(1000,p 0xa1082)] [])
theorem t17905_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,7,3,0,6,2] [] [] t17905 = true := by
  decide +kernel
def t17904 : CertTree := (.advance 9 11 t35351)
theorem t17904_ok : checkTreeNode 12 85 8 [1,0,0,5,7,4,0,3,0,6,2] [] [] t17904 = true := by
  dsimp only [t17904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35351_ok]
  decide +kernel
def t17903 : CertTree := (.advance 9 11 t35350)
theorem t17903_ok : checkTreeNode 12 85 8 [1,0,7,5,0,4,0,3,0,6,2] [] [] t17903 = true := by
  dsimp only [t17903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35350_ok]
  decide +kernel
def t17902 : CertTree := (.conflictDup 0 2 9 11)
theorem t17902_ok : checkTreeNode 12 85 8 [1,7,0,5,0,4,0,3,0,6,2] [] [] t17902 = true := by
  decide +kernel
def t17901 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t17901_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,0,3,0,6,2] [7] [] t17901 = true := by
  decide +kernel
def t17900 : CertTree := (.branch false t35345 [(1,t35346),(4,t35347),(6,t35348),(8,t35349)])
theorem t17900_ok : checkTreeNode 12 85 8 [1,0,6,5,0,4,0,3,0,7,2] [] [] t17900 = true := by
  dsimp only [t17900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35345_ok,t35346_ok,t35347_ok,t35348_ok,t35349_ok]
  decide +kernel
def t17899 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t17899_ok : checkTreeNode 12 85 8 [1,0,6,5,0,4,0,3,7,0,2] [] [] t17899 = true := by
  decide +kernel
def t17898 : CertTree := (.conflictDup 2 4 5 7)
theorem t17898_ok : checkTreeNode 12 85 8 [1,0,6,5,0,4,7,3,0,0,2] [] [] t17898 = true := by
  decide +kernel
def t17897 : CertTree := (.conflictDup 2 4 4 6)
theorem t17897_ok : checkTreeNode 12 85 8 [1,0,6,5,7,4,0,3,0,0,2] [] [] t17897 = true := by
  decide +kernel
def t17896 : CertTree := (.dual 10001 [(1667,p 0x5d725282241cc3462902946),(833,p 0xbae4a50448398314a)] [])
theorem t17896_ok : checkTreeNode 12 85 8 [1,7,6,5,0,4,0,3,0,0,2] [] [] t17896 = true := by
  decide +kernel
def t17895 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394818a3162882),(1,p 0x2eb96941320e61e314814a3122082),(2,p 0x175cb4a0890730f18a4122082),(3,p 0x5cb4a488e730d14a40e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17895_ok : checkTreeNode 12 85 8 [1,0,6,5,0,4,0,3,0,0,2] [7] [] t17895 = true := by
  decide +kernel
def t17894 : CertTree := (.branch false t35339 [(2,t35340),(4,t35341),(6,t35342),(8,t35343),(9,t35344)])
theorem t17894_ok : checkTreeNode 12 85 8 [1,6,0,5,0,4,0,3,0,0,2] [] [] t17894 = true := by
  dsimp only [t17894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35339_ok,t35340_ok,t35341_ok,t35342_ok,t35343_ok,t35344_ok]
  decide +kernel
def t8388 : CertTree := (.conflictDup 7 9 9 11)
theorem t8388_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,3,5,6,2] [] [] t8388 = true := by
  decide +kernel
def t8387 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t8387_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,6,3,5,0,2] [] [] t8387 = true := by
  decide +kernel
def t8386 : CertTree := (.dual 8 [(1,p 0x2e5a922d482649cc20e51a5922082),(1,p 0x2d4a1238a1082)] [])
theorem t8386_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,0,3,5,0,2] [] [] t8386 = true := by
  decide +kernel
def t8385 : CertTree := (.dual 10001 [(161,p 0x2e5a922d482e59cc4c929069a3082),(645,p 0x2e5a922d482649cc3c62905922082),(323,p 0x2e5a922d482641cc3462905922082),(323,p 0x2e5a922d482241cc34629048e1882),(645,p 0x529414a50a1082)] [])
theorem t8385_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,0,3,5,0,2] [] [] t8385 = true := by
  decide +kernel
def t8384 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t8384_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,0,3,5,0,2] [] [] t8384 = true := by
  decide +kernel
def t8383 : CertTree := (.dual 10002 [(833,p 0x2e5a922d482649cc3cd2c418820c2),(417,p 0x2e5a922d482641cc34d24418820c2),(417,p 0x2e5a922d482641cc34d24318818c2),(1666,p 0x294a)] [])
theorem t8383_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,0,3,5,0,2] [] [] t8383 = true := by
  decide +kernel
def t8382 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939889e6962882),(1,p 0x5cb5245a904c839879a5922082),(2,p 0x5cb5245a9044839879a4922082),(3,p 0x2e5a9244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t8382_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,3,5,0,2] [6] [] t8382 = true := by
  decide +kernel
def t8381 : CertTree := (.branch false t17914 [(1,t17915),(2,t17916),(3,t17917),(6,t17918),(8,t17919)])
theorem t8381_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,3,0,6,2] [] [] t8381 = true := by
  dsimp only [t8381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17914_ok,t17915_ok,t17916_ok,t17917_ok,t17918_ok,t17919_ok]
  decide +kernel
def t8380 : CertTree := (.conflictDup 4 6 7 9)
theorem t8380_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,3,6,0,2] [] [] t8380 = true := by
  decide +kernel
def t8379 : CertTree := (.conflictDup 4 6 6 8)
theorem t8379_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,6,3,0,0,2] [] [] t8379 = true := by
  decide +kernel
def t8378 : CertTree := (.dual 10000 [(833,p 0x2eb96941724e610728839069a3082),(209,p 0x5d729280a1082),(625,p 0x1725290a1082)] [])
theorem t8378_ok : checkTreeNode 12 85 7 [1,0,0,6,5,4,0,3,0,0,2] [] [] t8378 = true := by
  decide +kernel
def t8377 : CertTree := (.branch false t17908 [(1,t17909),(3,t17910),(6,t17911),(8,t17912),(9,t17913)])
theorem t8377_ok : checkTreeNode 12 85 7 [1,0,6,0,5,4,0,3,0,0,2] [] [] t8377 = true := by
  dsimp only [t8377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17908_ok,t17909_ok,t17910_ok,t17911_ok,t17912_ok,t17913_ok]
  decide +kernel
def t8376 : CertTree := (.advance 0 2 t17907)
theorem t8376_ok : checkTreeNode 12 85 7 [1,6,0,0,5,4,0,3,0,0,2] [] [] t8376 = true := by
  dsimp only [t8376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17907_ok]
  decide +kernel
def t8375 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t8375_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,3,0,0,2] [6] [] t8375 = true := by
  decide +kernel
def t8374 : CertTree := (.branch false t17901 [(1,t17902),(2,t17903),(4,t17904),(6,t17905),(8,t17906)])
theorem t8374_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,3,0,6,2] [] [] t8374 = true := by
  dsimp only [t8374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17901_ok,t17902_ok,t17903_ok,t17904_ok,t17905_ok,t17906_ok]
  decide +kernel
def t8373 : CertTree := (.dual 10001 [(161,p 0x2e5a922d482e59cc4c929069a3082),(645,p 0x2e5a922d482649cc3c62905922082),(323,p 0x2e5a922d482641cc3462905922082),(323,p 0x2e5a922d482241cc34629048e1882),(645,p 0x529414a50a1082)] [])
theorem t8373_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,3,6,0,2] [] [] t8373 = true := by
  decide +kernel
def t8372 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t8372_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,6,3,0,0,2] [] [] t8372 = true := by
  decide +kernel
def t8371 : CertTree := (.dual 10000 [(833,p 0x2eb96941724e610728839069a3082),(209,p 0x5d729280a1082),(625,p 0x1725290a1082)] [])
theorem t8371_ok : checkTreeNode 12 85 7 [1,0,0,5,6,4,0,3,0,0,2] [] [] t8371 = true := by
  decide +kernel
def t8370 : CertTree := (.branch false t17895 [(1,t17896),(4,t17897),(6,t17898),(8,t17899),(9,t17900)])
theorem t8370_ok : checkTreeNode 12 85 7 [1,0,6,5,0,4,0,3,0,0,2] [] [] t8370 = true := by
  dsimp only [t8370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17895_ok,t17896_ok,t17897_ok,t17898_ok,t17899_ok,t17900_ok]
  decide +kernel
def t8369 : CertTree := (.advance 0 2 t17894)
theorem t8369_ok : checkTreeNode 12 85 7 [1,6,0,5,0,4,0,3,0,0,2] [] [] t8369 = true := by
  dsimp only [t8369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17894_ok]
  decide +kernel
def t8368 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t8368_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,3,0,0,2] [6] [] t8368 = true := by
  decide +kernel
def t3155 : CertTree := (.branch false t8382 [(1,t8383),(2,t8384),(3,t8385),(4,t8386),(6,t8387),(9,t8388)])
theorem t3155_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,3,5,0,2] [] [] t3155 = true := by
  dsimp only [t3155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8382_ok,t8383_ok,t8384_ok,t8385_ok,t8386_ok,t8387_ok,t8388_ok]
  decide +kernel
def t3154 : CertTree := (.dual 9998 [(375,p 0x5d72d2816938b4989a279a3082),(312,p 0x5d72d2816938b49889e6922082),(250,p 0x5cb4a469638e1882),(438,p 0x5c94a459238e1882),(187,p 0x1725291238e1882),(438,p 0x5a9410840a1082)] [])
theorem t3154_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,5,3,0,0,2] [] [] t3154 = true := by
  decide +kernel
def t3153 : CertTree := (.branch false t8375 [(1,t8376),(2,t8377),(3,t8378),(6,t8379),(8,t8380),(9,t8381)])
theorem t3153_ok : checkTreeNode 12 85 6 [1,0,0,0,5,4,0,3,0,0,2] [] [] t3153 = true := by
  dsimp only [t3153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8375_ok,t8376_ok,t8377_ok,t8378_ok,t8379_ok,t8380_ok,t8381_ok]
  decide +kernel
def t3152 : CertTree := (.branch false t8368 [(1,t8369),(2,t8370),(4,t8371),(6,t8372),(8,t8373),(9,t8374)])
theorem t3152_ok : checkTreeNode 12 85 6 [1,0,0,5,0,4,0,3,0,0,2] [] [] t3152 = true := by
  dsimp only [t3152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8368_ok,t8369_ok,t8370_ok,t8371_ok,t8372_ok,t8373_ok,t8374_ok]
  decide +kernel
end Pure12L85
