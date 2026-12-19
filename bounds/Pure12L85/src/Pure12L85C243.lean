import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203363 : CertTree := (.conflictDup 5 7 8 11)
theorem t203363_ok : checkTreeNode 12 85 15 [1,7,0,10,3,9,11,5,14,2,4] [] [] t203363 = true := by
  decide +kernel
def t203362 : CertTree := (.conflictDup 0 3 3 6)
theorem t203362_ok : checkTreeNode 12 85 15 [1,7,14,10,3,9,11,5,0,2,4] [] [] t203362 = true := by
  decide +kernel
def t203361 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203361_ok : checkTreeNode 12 85 15 [1,7,0,10,3,9,11,5,0,2,4] [14] [] t203361 = true := by
  decide +kernel
def t203360 : CertTree := (.conflictDup 6 8 8 10)
theorem t203360_ok : checkTreeNode 12 85 15 [1,7,0,9,3,10,11,5,14,2,4] [] [] t203360 = true := by
  decide +kernel
def t203359 : CertTree := (.conflictDup 2 5 5 8)
theorem t203359_ok : checkTreeNode 12 85 15 [1,7,14,9,3,10,11,5,0,2,4] [] [] t203359 = true := by
  decide +kernel
def t203358 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203358_ok : checkTreeNode 12 85 15 [1,7,0,9,3,10,11,5,0,2,4] [14] [] t203358 = true := by
  decide +kernel
def t190655 : CertTree := (.conflictDup 3 5 8 10)
theorem t190655_ok : checkTreeNode 12 85 14 [1,8,0,12,3,7,11,5,13,2,4] [] [] t190655 = true := by
  decide +kernel
def t190654 : CertTree := (.conflictDup 1 3 4 7)
theorem t190654_ok : checkTreeNode 12 85 14 [1,8,13,12,3,7,11,5,0,2,4] [] [] t190654 = true := by
  decide +kernel
def t190653 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190653_ok : checkTreeNode 12 85 14 [1,8,0,12,3,7,11,5,0,2,4] [13] [] t190653 = true := by
  decide +kernel
def t190652 : CertTree := (.conflictDup 5 7 8 11)
theorem t190652_ok : checkTreeNode 12 85 14 [1,8,0,11,3,7,12,5,13,2,4] [] [] t190652 = true := by
  decide +kernel
def t190651 : CertTree := (.conflictDup 2 4 5 8)
theorem t190651_ok : checkTreeNode 12 85 14 [1,8,13,11,3,7,12,5,0,2,4] [] [] t190651 = true := by
  decide +kernel
def t190650 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190650_ok : checkTreeNode 12 85 14 [1,8,0,11,3,7,12,5,0,2,4] [13] [] t190650 = true := by
  decide +kernel
def t190649 : CertTree := (.conflictDup 1 3 8 11)
theorem t190649_ok : checkTreeNode 12 85 14 [1,8,11,12,3,7,0,5,13,2,4] [] [] t190649 = true := by
  decide +kernel
def t190648 : CertTree := (.conflictDup 0 3 5 7)
theorem t190648_ok : checkTreeNode 12 85 14 [1,8,11,12,3,7,13,5,0,2,4] [] [] t190648 = true := by
  decide +kernel
def t190647 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190647_ok : checkTreeNode 12 85 14 [1,8,11,12,3,7,0,5,0,2,4] [13] [] t190647 = true := by
  decide +kernel
def t190646 : CertTree := (.conflictDup 5 7 8 11)
theorem t190646_ok : checkTreeNode 12 85 14 [1,7,0,11,3,9,10,5,13,2,4] [] [] t190646 = true := by
  decide +kernel
def t190645 : CertTree := (.conflictDup 2 4 5 8)
theorem t190645_ok : checkTreeNode 12 85 14 [1,7,13,11,3,9,10,5,0,2,4] [] [] t190645 = true := by
  decide +kernel
def t190644 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190644_ok : checkTreeNode 12 85 14 [1,7,0,11,3,9,10,5,0,2,4] [13] [] t190644 = true := by
  decide +kernel
def t190643 : CertTree := (.branch false t203361 [(2,t203362),(8,t203363)])
theorem t190643_ok : checkTreeNode 12 85 14 [1,7,0,10,3,9,11,5,0,2,4] [] [] t190643 = true := by
  dsimp only [t190643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203361_ok,t203362_ok,t203363_ok]
  decide +kernel
def t190642 : CertTree := (.conflictDup 5 7 7 10)
theorem t190642_ok : checkTreeNode 12 85 14 [1,7,10,0,3,9,11,5,13,2,4] [] [] t190642 = true := by
  decide +kernel
def t190641 : CertTree := (.conflictDup 3 5 6 8)
theorem t190641_ok : checkTreeNode 12 85 14 [1,7,10,13,3,9,11,5,0,2,4] [] [] t190641 = true := by
  decide +kernel
def t190640 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190640_ok : checkTreeNode 12 85 14 [1,7,10,0,3,9,11,5,0,2,4] [13] [] t190640 = true := by
  decide +kernel
def t190639 : CertTree := (.conflictDup 6 8 8 10)
theorem t190639_ok : checkTreeNode 12 85 14 [1,7,0,9,3,11,10,5,13,2,4] [] [] t190639 = true := by
  decide +kernel
def t190638 : CertTree := (.conflictDup 0 3 5 7)
theorem t190638_ok : checkTreeNode 12 85 14 [1,7,13,9,3,11,10,5,0,2,4] [] [] t190638 = true := by
  decide +kernel
def t190637 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190637_ok : checkTreeNode 12 85 14 [1,7,0,9,3,11,10,5,0,2,4] [13] [] t190637 = true := by
  decide +kernel
def t190636 : CertTree := (.branch false t203358 [(2,t203359),(8,t203360)])
theorem t190636_ok : checkTreeNode 12 85 14 [1,7,0,9,3,10,11,5,0,2,4] [] [] t190636 = true := by
  dsimp only [t190636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203358_ok,t203359_ok,t203360_ok]
  decide +kernel
def t165462 : CertTree := (.conflictDup 5 7 8 11)
theorem t165462_ok : checkTreeNode 12 85 13 [1,8,0,0,3,7,11,5,12,2,4] [] [] t165462 = true := by
  decide +kernel
def t165461 : CertTree := (.branch false t190653 [(2,t190654),(8,t190655)])
theorem t165461_ok : checkTreeNode 12 85 13 [1,8,0,12,3,7,11,5,0,2,4] [] [] t165461 = true := by
  dsimp only [t165461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190653_ok,t190654_ok,t190655_ok]
  decide +kernel
def t165460 : CertTree := (.conflictDup 0 3 4 7)
theorem t165460_ok : checkTreeNode 12 85 13 [1,8,12,0,3,7,11,5,0,2,4] [] [] t165460 = true := by
  decide +kernel
def t165459 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t165459_ok : checkTreeNode 12 85 13 [1,8,0,0,3,7,11,5,0,2,4] [12] [] t165459 = true := by
  decide +kernel
def t165458 : CertTree := (.conflictDup 3 5 8 10)
theorem t165458_ok : checkTreeNode 12 85 13 [1,8,0,11,3,7,0,5,12,2,4] [] [] t165458 = true := by
  decide +kernel
def t165457 : CertTree := (.branch false t190650 [(2,t190651),(8,t190652)])
theorem t165457_ok : checkTreeNode 12 85 13 [1,8,0,11,3,7,12,5,0,2,4] [] [] t165457 = true := by
  dsimp only [t165457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190650_ok,t190651_ok,t190652_ok]
  decide +kernel
def t165456 : CertTree := (.conflictDup 0 3 3 6)
theorem t165456_ok : checkTreeNode 12 85 13 [1,8,12,11,3,7,0,5,0,2,4] [] [] t165456 = true := by
  decide +kernel
def t165455 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165455_ok : checkTreeNode 12 85 13 [1,8,0,11,3,7,0,5,0,2,4] [12] [] t165455 = true := by
  decide +kernel
def t165454 : CertTree := (.conflictDup 1 3 7 10)
theorem t165454_ok : checkTreeNode 12 85 13 [1,8,11,0,3,7,0,5,12,2,4] [] [] t165454 = true := by
  decide +kernel
def t165453 : CertTree := (.conflictDup 1 3 5 7)
theorem t165453_ok : checkTreeNode 12 85 13 [1,8,11,0,3,7,12,5,0,2,4] [] [] t165453 = true := by
  decide +kernel
def t165452 : CertTree := (.branch false t190647 [(6,t190648),(8,t190649)])
theorem t165452_ok : checkTreeNode 12 85 13 [1,8,11,12,3,7,0,5,0,2,4] [] [] t165452 = true := by
  dsimp only [t165452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190647_ok,t190648_ok,t190649_ok]
  decide +kernel
def t165451 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165451_ok : checkTreeNode 12 85 13 [1,8,11,0,3,7,0,5,0,2,4] [12] [] t165451 = true := by
  decide +kernel
def t165450 : CertTree := (.conflictDup 4 6 8 10)
theorem t165450_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,0,5,12,2,4] [] [] t165450 = true := by
  decide +kernel
def t165449 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t165449_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,12,5,0,2,4] [] [] t165449 = true := by
  decide +kernel
def t165448 : CertTree := (.conflictDup 0 3 3 6)
theorem t165448_ok : checkTreeNode 12 85 13 [1,8,12,7,3,11,0,5,0,2,4] [] [] t165448 = true := by
  decide +kernel
def t165447 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165447_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,0,5,0,2,4] [12] [] t165447 = true := by
  decide +kernel
def t165446 : CertTree := (.conflictDup 4 6 8 10)
theorem t165446_ok : checkTreeNode 12 85 13 [1,9,7,0,3,11,8,5,12,2,4] [] [] t165446 = true := by
  decide +kernel
def t165445 : CertTree := (.conflictDup 2 4 5 7)
theorem t165445_ok : checkTreeNode 12 85 13 [1,9,7,12,3,11,8,5,0,2,4] [] [] t165445 = true := by
  decide +kernel
def t165444 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t165444_ok : checkTreeNode 12 85 13 [1,9,7,0,3,11,8,5,0,2,4] [12] [] t165444 = true := by
  decide +kernel
def t165443 : CertTree := (.conflictDup 0 3 7 9)
theorem t165443_ok : checkTreeNode 12 85 13 [1,9,7,0,3,8,0,5,12,2,4] [] [] t165443 = true := by
  decide +kernel
def t165442 : CertTree := (.conflictDup 0 3 6 8)
theorem t165442_ok : checkTreeNode 12 85 13 [1,9,7,0,3,8,12,5,0,2,4] [] [] t165442 = true := by
  decide +kernel
def t165441 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t165441_ok : checkTreeNode 12 85 13 [1,9,7,12,3,8,0,5,0,2,4] [] [] t165441 = true := by
  decide +kernel
def t165440 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165440_ok : checkTreeNode 12 85 13 [1,9,7,0,3,8,0,5,0,2,4] [12] [] t165440 = true := by
  decide +kernel
def t165439 : CertTree := (.branch false t190644 [(2,t190645),(8,t190646)])
theorem t165439_ok : checkTreeNode 12 85 13 [1,7,0,11,3,9,10,5,0,2,4] [] [] t165439 = true := by
  dsimp only [t165439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190644_ok,t190645_ok,t190646_ok]
  decide +kernel
def t165438 : CertTree := (.advance 3 5 t190643)
theorem t165438_ok : checkTreeNode 12 85 13 [1,7,0,10,3,9,11,5,0,2,4] [] [] t165438 = true := by
  dsimp only [t165438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190643_ok]
  decide +kernel
def t165437 : CertTree := (.branch false t190640 [(3,t190641),(8,t190642)])
theorem t165437_ok : checkTreeNode 12 85 13 [1,7,10,0,3,9,11,5,0,2,4] [] [] t165437 = true := by
  dsimp only [t165437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190640_ok,t190641_ok,t190642_ok]
  decide +kernel
def t165436 : CertTree := (.branch false t190637 [(2,t190638),(8,t190639)])
theorem t165436_ok : checkTreeNode 12 85 13 [1,7,0,9,3,11,10,5,0,2,4] [] [] t165436 = true := by
  dsimp only [t165436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190637_ok,t190638_ok,t190639_ok]
  decide +kernel
def t165435 : CertTree := (.advance 4 6 t190636)
theorem t165435_ok : checkTreeNode 12 85 13 [1,7,0,9,3,10,11,5,0,2,4] [] [] t165435 = true := by
  dsimp only [t165435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190636_ok]
  decide +kernel
def t165434 : CertTree := (.conflictDup 4 6 8 10)
theorem t165434_ok : checkTreeNode 12 85 13 [1,7,9,0,3,11,10,5,12,2,4] [] [] t165434 = true := by
  decide +kernel
def t165433 : CertTree := (.conflictDup 3 5 6 8)
theorem t165433_ok : checkTreeNode 12 85 13 [1,7,9,12,3,11,10,5,0,2,4] [] [] t165433 = true := by
  decide +kernel
def t165432 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t165432_ok : checkTreeNode 12 85 13 [1,7,9,0,3,11,10,5,0,2,4] [12] [] t165432 = true := by
  decide +kernel
def t128967 : CertTree := (.conflictDup 1 3 8 11)
theorem t128967_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,7,5,11,2,4] [] [] t128967 = true := by
  decide +kernel
def t128966 : CertTree := (.conflictDup 0 3 5 7)
theorem t128966_ok : checkTreeNode 12 85 12 [1,9,8,0,3,11,7,5,0,2,4] [] [] t128966 = true := by
  decide +kernel
def t128965 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128965_ok : checkTreeNode 12 85 12 [1,9,8,11,3,0,7,5,0,2,4] [] [] t128965 = true := by
  decide +kernel
def t128964 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128964_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,7,5,0,2,4] [11] [] t128964 = true := by
  decide +kernel
def t128963 : CertTree := (.conflictDup 5 7 8 11)
theorem t128963_ok : checkTreeNode 12 85 12 [1,8,0,0,3,10,7,5,11,2,4] [] [] t128963 = true := by
  decide +kernel
def t128962 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t128962_ok : checkTreeNode 12 85 12 [1,8,0,11,3,10,7,5,0,2,4] [] [] t128962 = true := by
  decide +kernel
def t128961 : CertTree := (.conflictDup 0 3 4 7)
theorem t128961_ok : checkTreeNode 12 85 12 [1,8,11,0,3,10,7,5,0,2,4] [] [] t128961 = true := by
  decide +kernel
def t128960 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128960_ok : checkTreeNode 12 85 12 [1,8,0,0,3,10,7,5,0,2,4] [11] [] t128960 = true := by
  decide +kernel
def t128959 : CertTree := (.conflictDup 1 3 7 10)
theorem t128959_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,7,5,11,2,4] [] [] t128959 = true := by
  decide +kernel
def t128958 : CertTree := (.conflictDup 1 3 5 7)
theorem t128958_ok : checkTreeNode 12 85 12 [1,8,10,0,3,11,7,5,0,2,4] [] [] t128958 = true := by
  decide +kernel
def t128957 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128957_ok : checkTreeNode 12 85 12 [1,8,10,11,3,0,7,5,0,2,4] [] [] t128957 = true := by
  decide +kernel
def t128956 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128956_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,7,5,0,2,4] [11] [] t128956 = true := by
  decide +kernel
def t128955 : CertTree := (.dual 10001 [(714,p 0x1120e610728d2c318818c2),(715,p 0x111ce60e728d2c318818c2),(714,p 0x111ce60e728d24318818c2)] [])
theorem t128955_ok : checkTreeNode 12 85 12 [1,8,0,0,3,7,0,5,11,2,4] [] [] t128955 = true := by
  decide +kernel
def t128954 : CertTree := (.branch false t165459 [(2,t165460),(3,t165461),(8,t165462)])
theorem t128954_ok : checkTreeNode 12 85 12 [1,8,0,0,3,7,11,5,0,2,4] [] [] t128954 = true := by
  dsimp only [t128954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165459_ok,t165460_ok,t165461_ok,t165462_ok]
  decide +kernel
def t128953 : CertTree := (.branch false t165455 [(2,t165456),(6,t165457),(8,t165458)])
theorem t128953_ok : checkTreeNode 12 85 12 [1,8,0,11,3,7,0,5,0,2,4] [] [] t128953 = true := by
  dsimp only [t128953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165455_ok,t165456_ok,t165457_ok,t165458_ok]
  decide +kernel
def t128952 : CertTree := (.branch false t165451 [(3,t165452),(6,t165453),(8,t165454)])
theorem t128952_ok : checkTreeNode 12 85 12 [1,8,11,0,3,7,0,5,0,2,4] [] [] t128952 = true := by
  dsimp only [t128952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165451_ok,t165452_ok,t165453_ok,t165454_ok]
  decide +kernel
def t128951 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t128951_ok : checkTreeNode 12 85 12 [1,8,0,0,3,7,0,5,0,2,4] [11] [] t128951 = true := by
  decide +kernel
def t128950 : CertTree := (.dual 10002 [(417,p 0x1744831439882c518828c2),(833,p 0x1134631431882c318818c2),(2083,p 0x1134631418c6)] [])
theorem t128950_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,0,5,11,2,4] [] [] t128950 = true := by
  decide +kernel
def t128949 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t128949_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,11,5,0,2,4] [] [] t128949 = true := by
  decide +kernel
def t128948 : CertTree := (.branch false t165447 [(2,t165448),(6,t165449),(8,t165450)])
theorem t128948_ok : checkTreeNode 12 85 12 [1,8,0,7,3,11,0,5,0,2,4] [] [] t128948 = true := by
  dsimp only [t128948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165447_ok,t165448_ok,t165449_ok,t165450_ok]
  decide +kernel
def t128947 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t128947_ok : checkTreeNode 12 85 12 [1,8,11,7,3,0,0,5,0,2,4] [] [] t128947 = true := by
  decide +kernel
def t128946 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t128946_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,0,5,0,2,4] [11] [] t128946 = true := by
  decide +kernel
def t128945 : CertTree := (.conflictDup 0 3 8 11)
theorem t128945_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,8,5,11,2,4] [] [] t128945 = true := by
  decide +kernel
def t128944 : CertTree := (.branch false t165444 [(3,t165445),(8,t165446)])
theorem t128944_ok : checkTreeNode 12 85 12 [1,9,7,0,3,11,8,5,0,2,4] [] [] t128944 = true := by
  dsimp only [t128944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165444_ok,t165445_ok,t165446_ok]
  decide +kernel
def t128943 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128943_ok : checkTreeNode 12 85 12 [1,9,7,11,3,0,8,5,0,2,4] [] [] t128943 = true := by
  decide +kernel
def t128942 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128942_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,8,5,0,2,4] [11] [] t128942 = true := by
  decide +kernel
def t128941 : CertTree := (.branch false t165440 [(3,t165441),(6,t165442),(8,t165443)])
theorem t128941_ok : checkTreeNode 12 85 12 [1,9,7,0,3,8,0,5,0,2,4] [] [] t128941 = true := by
  dsimp only [t128941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165440_ok,t165441_ok,t165442_ok,t165443_ok]
  decide +kernel
def t128940 : CertTree := (.conflictDup 4 6 8 10)
theorem t128940_ok : checkTreeNode 12 85 12 [1,8,7,0,3,10,0,5,11,2,4] [] [] t128940 = true := by
  decide +kernel
def t128939 : CertTree := (.conflictDup 0 3 6 8)
theorem t128939_ok : checkTreeNode 12 85 12 [1,8,7,0,3,10,11,5,0,2,4] [] [] t128939 = true := by
  decide +kernel
def t128938 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t128938_ok : checkTreeNode 12 85 12 [1,8,7,11,3,10,0,5,0,2,4] [] [] t128938 = true := by
  decide +kernel
def t128937 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128937_ok : checkTreeNode 12 85 12 [1,8,7,0,3,10,0,5,0,2,4] [11] [] t128937 = true := by
  decide +kernel
def t128936 : CertTree := (.conflictDup 4 6 8 10)
theorem t128936_ok : checkTreeNode 12 85 12 [1,7,0,0,3,10,9,5,11,2,4] [] [] t128936 = true := by
  decide +kernel
def t128935 : CertTree := (.conflictDup 3 5 6 8)
theorem t128935_ok : checkTreeNode 12 85 12 [1,7,0,11,3,10,9,5,0,2,4] [] [] t128935 = true := by
  decide +kernel
def t128934 : CertTree := (.conflictDup 0 3 5 7)
theorem t128934_ok : checkTreeNode 12 85 12 [1,7,11,0,3,10,9,5,0,2,4] [] [] t128934 = true := by
  decide +kernel
def t128933 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128933_ok : checkTreeNode 12 85 12 [1,7,0,0,3,10,9,5,0,2,4] [11] [] t128933 = true := by
  decide +kernel
def t128932 : CertTree := (.conflictDup 3 5 8 10)
theorem t128932_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,9,5,11,2,4] [] [] t128932 = true := by
  decide +kernel
def t128931 : CertTree := (.conflictDup 4 6 6 8)
theorem t128931_ok : checkTreeNode 12 85 12 [1,7,0,10,3,11,9,5,0,2,4] [] [] t128931 = true := by
  decide +kernel
def t128930 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128930_ok : checkTreeNode 12 85 12 [1,7,11,10,3,0,9,5,0,2,4] [] [] t128930 = true := by
  decide +kernel
def t128929 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128929_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,9,5,0,2,4] [11] [] t128929 = true := by
  decide +kernel
def t128928 : CertTree := (.conflictDup 1 3 8 11)
theorem t128928_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,9,5,11,2,4] [] [] t128928 = true := by
  decide +kernel
def t128927 : CertTree := (.conflictDup 4 6 6 8)
theorem t128927_ok : checkTreeNode 12 85 12 [1,7,10,0,3,11,9,5,0,2,4] [] [] t128927 = true := by
  decide +kernel
def t128926 : CertTree := (.conflictDup 3 5 6 8)
theorem t128926_ok : checkTreeNode 12 85 12 [1,7,10,11,3,0,9,5,0,2,4] [] [] t128926 = true := by
  decide +kernel
def t128925 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128925_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,9,5,0,2,4] [11] [] t128925 = true := by
  decide +kernel
def t128924 : CertTree := (.conflictDup 4 7 7 11)
theorem t128924_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,10,5,11,2,4] [] [] t128924 = true := by
  decide +kernel
def t128923 : CertTree := (.advance 4 6 t165439)
theorem t128923_ok : checkTreeNode 12 85 12 [1,7,0,11,3,9,10,5,0,2,4] [] [] t128923 = true := by
  dsimp only [t128923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165439_ok]
  decide +kernel
def t128922 : CertTree := (.conflictDup 0 3 5 7)
theorem t128922_ok : checkTreeNode 12 85 12 [1,7,11,0,3,9,10,5,0,2,4] [] [] t128922 = true := by
  decide +kernel
def t128921 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128921_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,10,5,0,2,4] [11] [] t128921 = true := by
  decide +kernel
def t128920 : CertTree := (.conflictDup 3 5 8 10)
theorem t128920_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,0,5,11,2,4] [] [] t128920 = true := by
  decide +kernel
def t128919 : CertTree := (.advance 4 6 t165438)
theorem t128919_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,11,5,0,2,4] [] [] t128919 = true := by
  dsimp only [t128919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165438_ok]
  decide +kernel
def t128918 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t128918_ok : checkTreeNode 12 85 12 [1,7,11,10,3,9,0,5,0,2,4] [] [] t128918 = true := by
  decide +kernel
def t128917 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128917_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,0,5,0,2,4] [11] [] t128917 = true := by
  decide +kernel
def t128916 : CertTree := (.conflictDup 1 3 8 11)
theorem t128916_ok : checkTreeNode 12 85 12 [1,7,10,0,3,9,0,5,11,2,4] [] [] t128916 = true := by
  decide +kernel
def t128915 : CertTree := (.advance 4 6 t165437)
theorem t128915_ok : checkTreeNode 12 85 12 [1,7,10,0,3,9,11,5,0,2,4] [] [] t128915 = true := by
  dsimp only [t128915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165437_ok]
  decide +kernel
def t128914 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t128914_ok : checkTreeNode 12 85 12 [1,7,10,11,3,9,0,5,0,2,4] [] [] t128914 = true := by
  decide +kernel
def t128913 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128913_ok : checkTreeNode 12 85 12 [1,7,10,0,3,9,0,5,0,2,4] [11] [] t128913 = true := by
  decide +kernel
def t128912 : CertTree := (.dual 7 [(1,p 0x44831431882c418820c2)] [])
theorem t128912_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,10,5,11,2,4] [] [] t128912 = true := by
  decide +kernel
def t128911 : CertTree := (.advance 3 5 t165436)
theorem t128911_ok : checkTreeNode 12 85 12 [1,7,0,9,3,11,10,5,0,2,4] [] [] t128911 = true := by
  dsimp only [t128911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165436_ok]
  decide +kernel
def t128910 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128910_ok : checkTreeNode 12 85 12 [1,7,11,9,3,0,10,5,0,2,4] [] [] t128910 = true := by
  decide +kernel
def t128909 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128909_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,10,5,0,2,4] [11] [] t128909 = true := by
  decide +kernel
def t128908 : CertTree := (.conflictDup 4 6 8 10)
theorem t128908_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,0,5,11,2,4] [] [] t128908 = true := by
  decide +kernel
def t128907 : CertTree := (.advance 3 5 t165435)
theorem t128907_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,11,5,0,2,4] [] [] t128907 = true := by
  dsimp only [t128907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165435_ok]
  decide +kernel
def t128906 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t128906_ok : checkTreeNode 12 85 12 [1,7,11,9,3,10,0,5,0,2,4] [] [] t128906 = true := by
  decide +kernel
def t128905 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128905_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,0,5,0,2,4] [11] [] t128905 = true := by
  decide +kernel
def t128904 : CertTree := (.conflictDup 0 3 8 11)
theorem t128904_ok : checkTreeNode 12 85 12 [1,7,9,0,3,0,10,5,11,2,4] [] [] t128904 = true := by
  decide +kernel
def t128903 : CertTree := (.branch false t165432 [(3,t165433),(8,t165434)])
theorem t128903_ok : checkTreeNode 12 85 12 [1,7,9,0,3,11,10,5,0,2,4] [] [] t128903 = true := by
  dsimp only [t128903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165432_ok,t165433_ok,t165434_ok]
  decide +kernel
def t128902 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128902_ok : checkTreeNode 12 85 12 [1,7,9,11,3,0,10,5,0,2,4] [] [] t128902 = true := by
  decide +kernel
def t128901 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128901_ok : checkTreeNode 12 85 12 [1,7,9,0,3,0,10,5,0,2,4] [11] [] t128901 = true := by
  decide +kernel
def t128900 : CertTree := (.conflictDup 0 3 8 11)
theorem t128900_ok : checkTreeNode 12 85 12 [1,7,9,0,3,10,0,5,11,2,4] [] [] t128900 = true := by
  decide +kernel
def t128899 : CertTree := (.conflictDup 1 3 6 8)
theorem t128899_ok : checkTreeNode 12 85 12 [1,7,9,0,3,10,11,5,0,2,4] [] [] t128899 = true := by
  decide +kernel
def t128898 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t128898_ok : checkTreeNode 12 85 12 [1,7,9,11,3,10,0,5,0,2,4] [] [] t128898 = true := by
  decide +kernel
def t128897 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128897_ok : checkTreeNode 12 85 12 [1,7,9,0,3,10,0,5,0,2,4] [11] [] t128897 = true := by
  decide +kernel
def t91521 : CertTree := (.branch false t128964 [(3,t128965),(5,t128966),(8,t128967)])
theorem t91521_ok : checkTreeNode 12 85 11 [1,9,8,0,3,0,7,5,0,2,4] [] [] t91521 = true := by
  dsimp only [t91521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128964_ok,t128965_ok,t128966_ok,t128967_ok]
  decide +kernel
def t91520 : CertTree := (.conflictDup 6 8 8 10)
theorem t91520_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,7,5,10,2,4] [] [] t91520 = true := by
  decide +kernel
def t91519 : CertTree := (.branch false t128960 [(2,t128961),(3,t128962),(8,t128963)])
theorem t91519_ok : checkTreeNode 12 85 11 [1,8,0,0,3,10,7,5,0,2,4] [] [] t91519 = true := by
  dsimp only [t91519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128960_ok,t128961_ok,t128962_ok,t128963_ok]
  decide +kernel
def t91518 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91518_ok : checkTreeNode 12 85 11 [1,8,0,10,3,0,7,5,0,2,4] [] [] t91518 = true := by
  decide +kernel
def t91517 : CertTree := (.branch false t128956 [(3,t128957),(5,t128958),(8,t128959)])
theorem t91517_ok : checkTreeNode 12 85 11 [1,8,10,0,3,0,7,5,0,2,4] [] [] t91517 = true := by
  dsimp only [t91517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128956_ok,t128957_ok,t128958_ok,t128959_ok]
  decide +kernel
def t91516 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91516_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,7,5,0,2,4] [10] [] t91516 = true := by
  decide +kernel
def t91515 : CertTree := (.branch false t128951 [(2,t128952),(3,t128953),(6,t128954),(8,t128955)])
theorem t91515_ok : checkTreeNode 12 85 11 [1,8,0,0,3,7,0,5,0,2,4] [] [] t91515 = true := by
  dsimp only [t91515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128951_ok,t128952_ok,t128953_ok,t128954_ok,t128955_ok]
  decide +kernel
def t91514 : CertTree := (.branch false t128946 [(2,t128947),(5,t128948),(6,t128949),(8,t128950)])
theorem t91514_ok : checkTreeNode 12 85 11 [1,8,0,7,3,0,0,5,0,2,4] [] [] t91514 = true := by
  dsimp only [t91514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128946_ok,t128947_ok,t128948_ok,t128949_ok,t128950_ok]
  decide +kernel
def t91513 : CertTree := (.conflictDup 4 6 8 10)
theorem t91513_ok : checkTreeNode 12 85 11 [1,0,7,0,3,9,8,5,10,2,4] [] [] t91513 = true := by
  decide +kernel
def t91512 : CertTree := (.conflictDup 3 5 6 8)
theorem t91512_ok : checkTreeNode 12 85 11 [1,0,7,10,3,9,8,5,0,2,4] [] [] t91512 = true := by
  decide +kernel
def t91511 : CertTree := (.conflictDup 1 3 5 7)
theorem t91511_ok : checkTreeNode 12 85 11 [1,10,7,0,3,9,8,5,0,2,4] [] [] t91511 = true := by
  decide +kernel
def t91510 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91510_ok : checkTreeNode 12 85 11 [1,0,7,0,3,9,8,5,0,2,4] [10] [] t91510 = true := by
  decide +kernel
def t91509 : CertTree := (.branch false t128942 [(3,t128943),(5,t128944),(8,t128945)])
theorem t91509_ok : checkTreeNode 12 85 11 [1,9,7,0,3,0,8,5,0,2,4] [] [] t91509 = true := by
  dsimp only [t91509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128942_ok,t128943_ok,t128944_ok,t128945_ok]
  decide +kernel
def t91508 : CertTree := (.advance 4 6 t128941)
theorem t91508_ok : checkTreeNode 12 85 11 [1,9,7,0,3,8,0,5,0,2,4] [] [] t91508 = true := by
  dsimp only [t91508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128941_ok]
  decide +kernel
def t91507 : CertTree := (.conflictDup 0 3 8 11)
theorem t91507_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,0,5,10,2,4] [] [] t91507 = true := by
  decide +kernel
def t91506 : CertTree := (.conflictDup 1 3 6 8)
theorem t91506_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,10,5,0,2,4] [] [] t91506 = true := by
  decide +kernel
def t91505 : CertTree := (.branch false t128937 [(3,t128938),(6,t128939),(8,t128940)])
theorem t91505_ok : checkTreeNode 12 85 11 [1,8,7,0,3,10,0,5,0,2,4] [] [] t91505 = true := by
  dsimp only [t91505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128937_ok,t128938_ok,t128939_ok,t128940_ok]
  decide +kernel
def t91504 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t91504_ok : checkTreeNode 12 85 11 [1,8,7,10,3,0,0,5,0,2,4] [] [] t91504 = true := by
  decide +kernel
def t91503 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91503_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,0,5,0,2,4] [10] [] t91503 = true := by
  decide +kernel
def t91502 : CertTree := (.dual 7 [(1,p 0x890628d2c418820c2)] [])
theorem t91502_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,9,5,10,2,4] [] [] t91502 = true := by
  decide +kernel
def t91501 : CertTree := (.branch false t128933 [(2,t128934),(3,t128935),(8,t128936)])
theorem t91501_ok : checkTreeNode 12 85 11 [1,7,0,0,3,10,9,5,0,2,4] [] [] t91501 = true := by
  dsimp only [t91501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128933_ok,t128934_ok,t128935_ok,t128936_ok]
  decide +kernel
def t91500 : CertTree := (.branch false t128929 [(2,t128930),(5,t128931),(8,t128932)])
theorem t91500_ok : checkTreeNode 12 85 11 [1,7,0,10,3,0,9,5,0,2,4] [] [] t91500 = true := by
  dsimp only [t91500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128929_ok,t128930_ok,t128931_ok,t128932_ok]
  decide +kernel
def t91499 : CertTree := (.branch false t128925 [(3,t128926),(5,t128927),(8,t128928)])
theorem t91499_ok : checkTreeNode 12 85 11 [1,7,10,0,3,0,9,5,0,2,4] [] [] t91499 = true := by
  dsimp only [t91499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128925_ok,t128926_ok,t128927_ok,t128928_ok]
  decide +kernel
def t91498 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91498_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,9,5,0,2,4] [10] [] t91498 = true := by
  decide +kernel
def t91497 : CertTree := (.conflictDup 4 6 8 10)
theorem t91497_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,0,5,10,2,4] [] [] t91497 = true := by
  decide +kernel
def t91496 : CertTree := (.branch false t128921 [(2,t128922),(3,t128923),(8,t128924)])
theorem t91496_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,10,5,0,2,4] [] [] t91496 = true := by
  dsimp only [t91496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128921_ok,t128922_ok,t128923_ok,t128924_ok]
  decide +kernel
def t91495 : CertTree := (.branch false t128917 [(2,t128918),(6,t128919),(8,t128920)])
theorem t91495_ok : checkTreeNode 12 85 11 [1,7,0,10,3,9,0,5,0,2,4] [] [] t91495 = true := by
  dsimp only [t91495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128917_ok,t128918_ok,t128919_ok,t128920_ok]
  decide +kernel
def t91494 : CertTree := (.branch false t128913 [(3,t128914),(6,t128915),(8,t128916)])
theorem t91494_ok : checkTreeNode 12 85 11 [1,7,10,0,3,9,0,5,0,2,4] [] [] t91494 = true := by
  dsimp only [t91494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128913_ok,t128914_ok,t128915_ok,t128916_ok]
  decide +kernel
def t91493 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91493_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,0,5,0,2,4] [10] [] t91493 = true := by
  decide +kernel
def t91492 : CertTree := (.conflictDup 3 5 8 10)
theorem t91492_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,0,5,10,2,4] [] [] t91492 = true := by
  decide +kernel
def t91491 : CertTree := (.branch false t128909 [(2,t128910),(5,t128911),(8,t128912)])
theorem t91491_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,10,5,0,2,4] [] [] t91491 = true := by
  dsimp only [t91491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128909_ok,t128910_ok,t128911_ok,t128912_ok]
  decide +kernel
def t91490 : CertTree := (.branch false t128905 [(2,t128906),(6,t128907),(8,t128908)])
theorem t91490_ok : checkTreeNode 12 85 11 [1,7,0,9,3,10,0,5,0,2,4] [] [] t91490 = true := by
  dsimp only [t91490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128905_ok,t128906_ok,t128907_ok,t128908_ok]
  decide +kernel
def t91489 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t91489_ok : checkTreeNode 12 85 11 [1,7,10,9,3,0,0,5,0,2,4] [] [] t91489 = true := by
  decide +kernel
def t91488 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t91488_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,0,5,0,2,4] [10] [] t91488 = true := by
  decide +kernel
def t91487 : CertTree := (.conflictDup 1 3 8 11)
theorem t91487_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,0,5,10,2,4] [] [] t91487 = true := by
  decide +kernel
def t91486 : CertTree := (.branch false t128901 [(3,t128902),(5,t128903),(8,t128904)])
theorem t91486_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,10,5,0,2,4] [] [] t91486 = true := by
  dsimp only [t91486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128901_ok,t128902_ok,t128903_ok,t128904_ok]
  decide +kernel
def t91485 : CertTree := (.branch false t128897 [(3,t128898),(6,t128899),(8,t128900)])
theorem t91485_ok : checkTreeNode 12 85 11 [1,7,9,0,3,10,0,5,0,2,4] [] [] t91485 = true := by
  dsimp only [t91485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128897_ok,t128898_ok,t128899_ok,t128900_ok]
  decide +kernel
def t91484 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t91484_ok : checkTreeNode 12 85 11 [1,7,9,10,3,0,0,5,0,2,4] [] [] t91484 = true := by
  decide +kernel
def t91483 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t91483_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,0,5,0,2,4] [10] [] t91483 = true := by
  decide +kernel
def t55118 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55118_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,7,5,9,2,4] [] [] t55118 = true := by
  decide +kernel
def t55117 : CertTree := (.conflictDup 4 6 6 8)
theorem t55117_ok : checkTreeNode 12 85 10 [1,0,8,0,3,9,7,5,0,2,4] [] [] t55117 = true := by
  decide +kernel
def t55116 : CertTree := (.conflictDup 3 5 6 8)
theorem t55116_ok : checkTreeNode 12 85 10 [1,0,8,9,3,0,7,5,0,2,4] [] [] t55116 = true := by
  decide +kernel
def t55115 : CertTree := (.advance 0 2 t91521)
theorem t55115_ok : checkTreeNode 12 85 10 [1,9,8,0,3,0,7,5,0,2,4] [] [] t55115 = true := by
  dsimp only [t55115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91521_ok]
  decide +kernel
def t55114 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55114_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,7,5,0,2,4] [9] [] t55114 = true := by
  decide +kernel
def t55113 : CertTree := (.branch false t91516 [(2,t91517),(3,t91518),(5,t91519),(8,t91520)])
theorem t55113_ok : checkTreeNode 12 85 10 [1,8,0,0,3,0,7,5,0,2,4] [] [] t55113 = true := by
  dsimp only [t55113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91516_ok,t91517_ok,t91518_ok,t91519_ok,t91520_ok]
  decide +kernel
def t55112 : CertTree := (.dual 10001 [(119,p 0x172ce61672911c831a3082),(119,p 0x1120e60e728d14830e1882),(1429,p 0x111ce60e728d14830e1882),(119,p 0x111ce60e728d10830e1882),(1071,p 0x1ce70a1082)] [])
theorem t55112_ok : checkTreeNode 12 85 10 [1,0,8,0,3,7,0,5,9,2,4] [] [] t55112 = true := by
  decide +kernel
def t55111 : CertTree := (.dual 10000 [(417,p 0x5cb4a05a4e2d2614929120831a3082),(416,p 0x2e5a502d2712930d1883122082),(1667,p 0xa1082)] [])
theorem t55111_ok : checkTreeNode 12 85 10 [1,0,8,0,3,7,9,5,0,2,4] [] [] t55111 = true := by
  decide +kernel
def t55110 : CertTree := (.dual 80 [(1,p 0x5cb4a0b96730a39441c81ce31a3082),(4,p 0x2e5a5044839841ca1ce4122082),(7,p 0x172d282241cc1ce50e1882)] [])
theorem t55110_ok : checkTreeNode 12 85 10 [1,0,8,9,3,7,0,5,0,2,4] [] [] t55110 = true := by
  decide +kernel
def t55109 : CertTree := (.conflictDup 0 2 4 6)
theorem t55109_ok : checkTreeNode 12 85 10 [1,9,8,0,3,7,0,5,0,2,4] [] [] t55109 = true := by
  decide +kernel
def t55108 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55108_ok : checkTreeNode 12 85 10 [1,0,8,0,3,7,0,5,0,2,4] [9] [] t55108 = true := by
  decide +kernel
def t55107 : CertTree := (.advance 4 6 t91515)
theorem t55107_ok : checkTreeNode 12 85 10 [1,8,0,0,3,7,0,5,0,2,4] [] [] t55107 = true := by
  dsimp only [t55107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91515_ok]
  decide +kernel
def t55106 : CertTree := (.advance 3 5 t91514)
theorem t55106_ok : checkTreeNode 12 85 10 [1,8,0,7,3,0,0,5,0,2,4] [] [] t55106 = true := by
  dsimp only [t55106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91514_ok]
  decide +kernel
def t55105 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55105_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,8,5,9,2,4] [] [] t55105 = true := by
  decide +kernel
def t55104 : CertTree := (.branch false t91510 [(1,t91511),(3,t91512),(8,t91513)])
theorem t55104_ok : checkTreeNode 12 85 10 [1,0,7,0,3,9,8,5,0,2,4] [] [] t55104 = true := by
  dsimp only [t55104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91510_ok,t91511_ok,t91512_ok,t91513_ok]
  decide +kernel
def t55103 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55103_ok : checkTreeNode 12 85 10 [1,0,7,9,3,0,8,5,0,2,4] [] [] t55103 = true := by
  decide +kernel
def t55102 : CertTree := (.advance 0 2 t91509)
theorem t55102_ok : checkTreeNode 12 85 10 [1,9,7,0,3,0,8,5,0,2,4] [] [] t55102 = true := by
  dsimp only [t55102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91509_ok]
  decide +kernel
def t55101 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55101_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,8,5,0,2,4] [9] [] t55101 = true := by
  decide +kernel
def t55100 : CertTree := (.conflictDup 4 6 8 10)
theorem t55100_ok : checkTreeNode 12 85 10 [1,0,7,0,3,8,0,5,9,2,4] [] [] t55100 = true := by
  decide +kernel
def t55099 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t55099_ok : checkTreeNode 12 85 10 [1,0,7,0,3,8,9,5,0,2,4] [] [] t55099 = true := by
  decide +kernel
def t55098 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55098_ok : checkTreeNode 12 85 10 [1,0,7,9,3,8,0,5,0,2,4] [] [] t55098 = true := by
  decide +kernel
def t55097 : CertTree := (.advance 0 2 t91508)
theorem t55097_ok : checkTreeNode 12 85 10 [1,9,7,0,3,8,0,5,0,2,4] [] [] t55097 = true := by
  dsimp only [t55097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91508_ok]
  decide +kernel
def t55096 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55096_ok : checkTreeNode 12 85 10 [1,0,7,0,3,8,0,5,0,2,4] [9] [] t55096 = true := by
  decide +kernel
def t55095 : CertTree := (.branch false t91503 [(3,t91504),(5,t91505),(6,t91506),(8,t91507)])
theorem t55095_ok : checkTreeNode 12 85 10 [1,8,7,0,3,0,0,5,0,2,4] [] [] t55095 = true := by
  dsimp only [t55095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91503_ok,t91504_ok,t91505_ok,t91506_ok,t91507_ok]
  decide +kernel
def t55094 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t55094_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,0,5,9,2,4] [] [] t55094 = true := by
  decide +kernel
def t55093 : CertTree := (.branch false t91498 [(2,t91499),(3,t91500),(5,t91501),(8,t91502)])
theorem t55093_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,9,5,0,2,4] [] [] t55093 = true := by
  dsimp only [t55093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91498_ok,t91499_ok,t91500_ok,t91501_ok,t91502_ok]
  decide +kernel
def t55092 : CertTree := (.branch false t91493 [(2,t91494),(3,t91495),(6,t91496),(8,t91497)])
theorem t55092_ok : checkTreeNode 12 85 10 [1,7,0,0,3,9,0,5,0,2,4] [] [] t55092 = true := by
  dsimp only [t55092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91493_ok,t91494_ok,t91495_ok,t91496_ok,t91497_ok]
  decide +kernel
def t55091 : CertTree := (.branch false t91488 [(2,t91489),(5,t91490),(6,t91491),(8,t91492)])
theorem t55091_ok : checkTreeNode 12 85 10 [1,7,0,9,3,0,0,5,0,2,4] [] [] t55091 = true := by
  dsimp only [t55091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91488_ok,t91489_ok,t91490_ok,t91491_ok,t91492_ok]
  decide +kernel
def t55090 : CertTree := (.branch false t91483 [(3,t91484),(5,t91485),(6,t91486),(8,t91487)])
theorem t55090_ok : checkTreeNode 12 85 10 [1,7,9,0,3,0,0,5,0,2,4] [] [] t55090 = true := by
  dsimp only [t55090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91483_ok,t91484_ok,t91485_ok,t91486_ok,t91487_ok]
  decide +kernel
def t55089 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t55089_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,0,5,0,2,4] [9] [] t55089 = true := by
  decide +kernel
def t29439 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t29439_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,7,5,8,2,4] [] [] t29439 = true := by
  decide +kernel
def t29438 : CertTree := (.dual 10005 [(429,p 0xb96940b49c5a4c2d252289a3082),(238,p 0xb96940b49c5a4c2d25226962882),(285,p 0x1238a1082),(1334,p 0x38a1082),(285,p 0xa1082)] [])
theorem t29438_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,7,5,0,2,4] [] [] t29438 = true := by
  decide +kernel
def t29437 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29437_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,7,5,0,2,4] [] [] t29437 = true := by
  decide +kernel
def t29436 : CertTree := (.branch false t55114 [(1,t55115),(3,t55116),(5,t55117),(8,t55118)])
theorem t29436_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,7,5,0,2,4] [] [] t29436 = true := by
  dsimp only [t29436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55114_ok,t55115_ok,t55116_ok,t55117_ok,t55118_ok]
  decide +kernel
def t29435 : CertTree := (.advance 0 2 t55113)
theorem t29435_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,7,5,0,2,4] [] [] t29435 = true := by
  dsimp only [t29435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55113_ok]
  decide +kernel
def t29434 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t29434_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,7,5,0,2,4] [8] [] t29434 = true := by
  decide +kernel
def t29433 : CertTree := (.conflictDup 4 6 8 10)
theorem t29433_ok : checkTreeNode 12 85 9 [1,0,0,0,3,7,0,5,8,2,4] [] [] t29433 = true := by
  decide +kernel
def t29432 : CertTree := (.dual 10005 [(429,p 0xb96940b49c5a4c2d252289a3082),(238,p 0xb96940b49c5a4c2d25226962882),(285,p 0x1238a1082),(1334,p 0x38a1082),(285,p 0xa1082)] [])
theorem t29432_ok : checkTreeNode 12 85 9 [1,0,0,0,3,7,8,5,0,2,4] [] [] t29432 = true := by
  decide +kernel
def t29431 : CertTree := (.dual 20 [(1,p 0xb96941520e61072883906962882),(2,p 0x5cb4a0890730739458e1882),(2,p 0xa1082)] [])
theorem t29431_ok : checkTreeNode 12 85 9 [1,0,0,8,3,7,0,5,0,2,4] [] [] t29431 = true := by
  decide +kernel
def t29430 : CertTree := (.branch false t55108 [(1,t55109),(3,t55110),(6,t55111),(8,t55112)])
theorem t29430_ok : checkTreeNode 12 85 9 [1,0,8,0,3,7,0,5,0,2,4] [] [] t29430 = true := by
  dsimp only [t29430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55108_ok,t55109_ok,t55110_ok,t55111_ok,t55112_ok]
  decide +kernel
def t29429 : CertTree := (.advance 0 2 t55107)
theorem t29429_ok : checkTreeNode 12 85 9 [1,8,0,0,3,7,0,5,0,2,4] [] [] t29429 = true := by
  dsimp only [t29429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55107_ok]
  decide +kernel
def t29428 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t29428_ok : checkTreeNode 12 85 9 [1,0,0,0,3,7,0,5,0,2,4] [8] [] t29428 = true := by
  decide +kernel
def t29427 : CertTree := (.conflictDup 3 5 8 10)
theorem t29427_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,0,5,8,2,4] [] [] t29427 = true := by
  decide +kernel
def t29426 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29426_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,8,5,0,2,4] [] [] t29426 = true := by
  decide +kernel
def t29425 : CertTree := (.dual 10001 [(778,p 0xb96941720e61072883906962882),(111,p 0xb96941120e61072873906962882),(222,p 0x2e5a5044739858e1882),(1000,p 0x25290a1082)] [])
theorem t29425_ok : checkTreeNode 12 85 9 [1,0,0,7,3,8,0,5,0,2,4] [] [] t29425 = true := by
  decide +kernel
def t29424 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29424_ok : checkTreeNode 12 85 9 [1,0,8,7,3,0,0,5,0,2,4] [] [] t29424 = true := by
  decide +kernel
def t29423 : CertTree := (.advance 0 2 t55106)
theorem t29423_ok : checkTreeNode 12 85 9 [1,8,0,7,3,0,0,5,0,2,4] [] [] t29423 = true := by
  dsimp only [t29423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55106_ok]
  decide +kernel
def t29422 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t29422_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,0,5,0,2,4] [8] [] t29422 = true := by
  decide +kernel
def t29421 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t29421_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,0,5,8,2,4] [] [] t29421 = true := by
  decide +kernel
def t29420 : CertTree := (.branch false t55101 [(1,t55102),(3,t55103),(5,t55104),(8,t55105)])
theorem t29420_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,8,5,0,2,4] [] [] t29420 = true := by
  dsimp only [t29420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55101_ok,t55102_ok,t55103_ok,t55104_ok,t55105_ok]
  decide +kernel
def t29419 : CertTree := (.branch false t55096 [(1,t55097),(3,t55098),(6,t55099),(8,t55100)])
theorem t29419_ok : checkTreeNode 12 85 9 [1,0,7,0,3,8,0,5,0,2,4] [] [] t29419 = true := by
  dsimp only [t29419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55096_ok,t55097_ok,t55098_ok,t55099_ok,t55100_ok]
  decide +kernel
def t29418 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29418_ok : checkTreeNode 12 85 9 [1,0,7,8,3,0,0,5,0,2,4] [] [] t29418 = true := by
  decide +kernel
def t29417 : CertTree := (.advance 0 2 t55095)
theorem t29417_ok : checkTreeNode 12 85 9 [1,8,7,0,3,0,0,5,0,2,4] [] [] t29417 = true := by
  dsimp only [t29417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55095_ok]
  decide +kernel
def t29416 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29416_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,0,5,0,2,4] [8] [] t29416 = true := by
  decide +kernel
def t29415 : CertTree := (.branch false t55089 [(2,t55090),(3,t55091),(5,t55092),(6,t55093),(8,t55094)])
theorem t29415_ok : checkTreeNode 12 85 9 [1,7,0,0,3,0,0,5,0,2,4] [] [] t29415 = true := by
  dsimp only [t29415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55089_ok,t55090_ok,t55091_ok,t55092_ok,t55093_ok,t55094_ok]
  decide +kernel
def t14966 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t14966_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,0,5,7,2,4] [] [] t14966 = true := by
  decide +kernel
def t14965 : CertTree := (.branch false t29434 [(1,t29435),(2,t29436),(3,t29437),(5,t29438),(8,t29439)])
theorem t14965_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,7,5,0,2,4] [] [] t14965 = true := by
  dsimp only [t14965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29434_ok,t29435_ok,t29436_ok,t29437_ok,t29438_ok,t29439_ok]
  decide +kernel
def t14964 : CertTree := (.branch false t29428 [(1,t29429),(2,t29430),(3,t29431),(6,t29432),(8,t29433)])
theorem t14964_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,0,5,0,2,4] [] [] t14964 = true := by
  dsimp only [t14964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29428_ok,t29429_ok,t29430_ok,t29431_ok,t29432_ok,t29433_ok]
  decide +kernel
def t14963 : CertTree := (.branch false t29422 [(1,t29423),(2,t29424),(5,t29425),(6,t29426),(8,t29427)])
theorem t14963_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,0,5,0,2,4] [] [] t14963 = true := by
  dsimp only [t14963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29422_ok,t29423_ok,t29424_ok,t29425_ok,t29426_ok,t29427_ok]
  decide +kernel
def t14962 : CertTree := (.branch false t29416 [(1,t29417),(3,t29418),(5,t29419),(6,t29420),(8,t29421)])
theorem t14962_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,0,5,0,2,4] [] [] t14962 = true := by
  dsimp only [t14962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29416_ok,t29417_ok,t29418_ok,t29419_ok,t29420_ok,t29421_ok]
  decide +kernel
def t14961 : CertTree := (.advance 0 2 t29415)
theorem t14961_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,0,5,0,2,4] [] [] t14961 = true := by
  dsimp only [t14961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29415_ok]
  decide +kernel
def t14960 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14960_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,0,5,0,2,4] [7] [] t14960 = true := by
  decide +kernel
def t7016 : CertTree := (.branch false t14960 [(1,t14961),(2,t14962),(3,t14963),(5,t14964),(6,t14965),(8,t14966)])
theorem t7016_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,5,0,2,4] [] [] t7016 = true := by
  dsimp only [t7016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14960_ok,t14961_ok,t14962_ok,t14963_ok,t14964_ok,t14965_ok,t14966_ok]
  decide +kernel
def t2736 : CertTree := (.conflictDup 0 2 9 11)
theorem t2736_ok : checkTreeNode 12 85 6 [1,5,0,0,0,3,0,0,0,2,4] [] [] t2736 = true := by
  decide +kernel
def t2735 : CertTree := (.dual 48 [(2,p 0x5d75c939889e6962882),(1,p 0x5d74c839879a5922082),(2,p 0x5d744839879a4922082),(3,p 0x5d144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t2735_ok : checkTreeNode 12 85 6 [1,0,0,0,0,3,0,0,0,2,4] [5] [] t2735 = true := by
  decide +kernel
def t2693 : CertTree := (.dual 10002 [(1667,p 0x174cf1cc51a58e1882),(833,p 0x3cd18c51238a1082),(833,p 0x1ce71238a1082)] [])
theorem t2693_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,0,5,2,4] [] [] t2693 = true := by
  decide +kernel
def t2692 : CertTree := (.advance 9 11 t7016)
theorem t2692_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,5,0,2,4] [] [] t2692 = true := by
  dsimp only [t2692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7016_ok]
  decide +kernel
end Pure12L85
