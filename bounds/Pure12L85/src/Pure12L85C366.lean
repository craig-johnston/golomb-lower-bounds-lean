import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211245 : CertTree := (.conflictDup 1 4 8 11)
theorem t211245_ok : checkTreeNode 12 85 20 [1,11,5,9,13,8,7,3,19,4,2] [] [] t211245 = true := by
  decide +kernel
def t211244 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211244_ok : checkTreeNode 12 85 20 [1,11,5,9,13,8,7,3,0,4,2] [19] [] t211244 = true := by
  decide +kernel
def t211188 : CertTree := (.branch false t211244 [(8,t211245)])
theorem t211188_ok : checkTreeNode 12 85 19 [1,11,5,9,13,8,7,3,0,4,2] [] [] t211188 = true := by
  dsimp only [t211188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211244_ok,t211245_ok]
  decide +kernel
def t211187 : CertTree := (.conflictDup 1 4 8 11)
theorem t211187_ok : checkTreeNode 12 85 19 [1,8,5,11,10,7,12,3,18,4,2] [] [] t211187 = true := by
  decide +kernel
def t211186 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211186_ok : checkTreeNode 12 85 19 [1,8,5,11,10,7,12,3,0,4,2] [18] [] t211186 = true := by
  decide +kernel
def t211065 : CertTree := (.advance 5 8 t211188)
theorem t211065_ok : checkTreeNode 12 85 18 [1,11,5,9,13,8,7,3,0,4,2] [] [] t211065 = true := by
  dsimp only [t211065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211188_ok]
  decide +kernel
def t211064 : CertTree := (.branch false t211186 [(8,t211187)])
theorem t211064_ok : checkTreeNode 12 85 18 [1,8,5,11,10,7,12,3,0,4,2] [] [] t211064 = true := by
  dsimp only [t211064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211186_ok,t211187_ok]
  decide +kernel
def t210708 : CertTree := (.advance 0 3 t211065)
theorem t210708_ok : checkTreeNode 12 85 17 [1,11,5,9,13,8,7,3,0,4,2] [] [] t210708 = true := by
  dsimp only [t210708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211065_ok]
  decide +kernel
def t210707 : CertTree := (.advance 4 6 t211064)
theorem t210707_ok : checkTreeNode 12 85 17 [1,8,5,11,10,7,12,3,0,4,2] [] [] t210707 = true := by
  dsimp only [t210707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211064_ok]
  decide +kernel
def t210706 : CertTree := (.conflictDup 1 4 8 11)
theorem t210706_ok : checkTreeNode 12 85 17 [1,7,5,10,9,11,14,3,16,4,2] [] [] t210706 = true := by
  decide +kernel
def t210705 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210705_ok : checkTreeNode 12 85 17 [1,7,5,10,9,11,14,3,0,4,2] [16] [] t210705 = true := by
  decide +kernel
def t209687 : CertTree := (.advance 1 3 t210708)
theorem t209687_ok : checkTreeNode 12 85 16 [1,11,5,9,13,8,7,3,0,4,2] [] [] t209687 = true := by
  dsimp only [t209687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210708_ok]
  decide +kernel
def t209686 : CertTree := (.advance 2 4 t210707)
theorem t209686_ok : checkTreeNode 12 85 16 [1,8,5,11,10,7,12,3,0,4,2] [] [] t209686 = true := by
  dsimp only [t209686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210707_ok]
  decide +kernel
def t209685 : CertTree := (.conflictDup 4 6 8 10)
theorem t209685_ok : checkTreeNode 12 85 16 [1,7,5,0,10,9,11,3,15,4,2] [] [] t209685 = true := by
  decide +kernel
def t209684 : CertTree := (.conflictDup 2 4 5 7)
theorem t209684_ok : checkTreeNode 12 85 16 [1,7,5,15,10,9,11,3,0,4,2] [] [] t209684 = true := by
  decide +kernel
def t209683 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209683_ok : checkTreeNode 12 85 16 [1,7,5,0,10,9,11,3,0,4,2] [15] [] t209683 = true := by
  decide +kernel
def t209682 : CertTree := (.conflictDup 5 7 8 11)
theorem t209682_ok : checkTreeNode 12 85 16 [1,7,5,0,9,10,11,3,15,4,2] [] [] t209682 = true := by
  decide +kernel
def t209681 : CertTree := (.conflictDup 3 5 5 8)
theorem t209681_ok : checkTreeNode 12 85 16 [1,7,5,15,9,10,11,3,0,4,2] [] [] t209681 = true := by
  decide +kernel
def t209680 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209680_ok : checkTreeNode 12 85 16 [1,7,5,0,9,10,11,3,0,4,2] [15] [] t209680 = true := by
  decide +kernel
def t209679 : CertTree := (.branch false t210705 [(8,t210706)])
theorem t209679_ok : checkTreeNode 12 85 16 [1,7,5,10,9,11,14,3,0,4,2] [] [] t209679 = true := by
  dsimp only [t209679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210705_ok,t210706_ok]
  decide +kernel
def t206095 : CertTree := (.advance 5 7 t209687)
theorem t206095_ok : checkTreeNode 12 85 15 [1,11,5,9,13,8,7,3,0,4,2] [] [] t206095 = true := by
  dsimp only [t206095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209687_ok]
  decide +kernel
def t206094 : CertTree := (.advance 6 8 t209686)
theorem t206094_ok : checkTreeNode 12 85 15 [1,8,5,11,10,7,12,3,0,4,2] [] [] t206094 = true := by
  dsimp only [t206094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209686_ok]
  decide +kernel
def t206093 : CertTree := (.branch false t209683 [(3,t209684),(8,t209685)])
theorem t206093_ok : checkTreeNode 12 85 15 [1,7,5,0,10,9,11,3,0,4,2] [] [] t206093 = true := by
  dsimp only [t206093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209683_ok,t209684_ok,t209685_ok]
  decide +kernel
def t206092 : CertTree := (.conflictDup 1 4 7 11)
theorem t206092_ok : checkTreeNode 12 85 15 [1,7,5,11,10,9,0,3,14,4,2] [] [] t206092 = true := by
  decide +kernel
def t206091 : CertTree := (.conflictDup 2 5 5 8)
theorem t206091_ok : checkTreeNode 12 85 15 [1,7,5,11,10,9,14,3,0,4,2] [] [] t206091 = true := by
  decide +kernel
def t206090 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206090_ok : checkTreeNode 12 85 15 [1,7,5,11,10,9,0,3,0,4,2] [14] [] t206090 = true := by
  decide +kernel
def t206089 : CertTree := (.conflictDup 4 6 8 11)
theorem t206089_ok : checkTreeNode 12 85 15 [1,7,5,10,11,9,0,3,14,4,2] [] [] t206089 = true := by
  decide +kernel
def t206088 : CertTree := (.conflictDup 2 5 5 8)
theorem t206088_ok : checkTreeNode 12 85 15 [1,7,5,10,11,9,14,3,0,4,2] [] [] t206088 = true := by
  decide +kernel
def t206087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206087_ok : checkTreeNode 12 85 15 [1,7,5,10,11,9,0,3,0,4,2] [14] [] t206087 = true := by
  decide +kernel
def t206086 : CertTree := (.branch false t209680 [(3,t209681),(8,t209682)])
theorem t206086_ok : checkTreeNode 12 85 15 [1,7,5,0,9,10,11,3,0,4,2] [] [] t206086 = true := by
  dsimp only [t206086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209680_ok,t209681_ok,t209682_ok]
  decide +kernel
def t206085 : CertTree := (.conflictDup 3 5 8 11)
theorem t206085_ok : checkTreeNode 12 85 15 [1,7,5,11,9,10,0,3,14,4,2] [] [] t206085 = true := by
  decide +kernel
def t206084 : CertTree := (.conflictDup 0 4 5 7)
theorem t206084_ok : checkTreeNode 12 85 15 [1,7,5,11,9,10,14,3,0,4,2] [] [] t206084 = true := by
  decide +kernel
def t206083 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206083_ok : checkTreeNode 12 85 15 [1,7,5,11,9,10,0,3,0,4,2] [14] [] t206083 = true := by
  decide +kernel
def t206082 : CertTree := (.conflictDup 4 6 8 11)
theorem t206082_ok : checkTreeNode 12 85 15 [1,7,5,10,9,11,0,3,14,4,2] [] [] t206082 = true := by
  decide +kernel
def t206081 : CertTree := (.advance 2 4 t209679)
theorem t206081_ok : checkTreeNode 12 85 15 [1,7,5,10,9,11,14,3,0,4,2] [] [] t206081 = true := by
  dsimp only [t206081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209679_ok]
  decide +kernel
def t206080 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206080_ok : checkTreeNode 12 85 15 [1,7,5,10,9,11,0,3,0,4,2] [14] [] t206080 = true := by
  decide +kernel
def t196533 : CertTree := (.conflictDup 0 3 8 10)
theorem t196533_ok : checkTreeNode 12 85 14 [1,11,5,9,0,8,7,3,13,4,2] [] [] t196533 = true := by
  decide +kernel
def t196532 : CertTree := (.advance 2 4 t206095)
theorem t196532_ok : checkTreeNode 12 85 14 [1,11,5,9,13,8,7,3,0,4,2] [] [] t196532 = true := by
  dsimp only [t196532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206095_ok]
  decide +kernel
def t196531 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196531_ok : checkTreeNode 12 85 14 [1,11,5,9,0,8,7,3,0,4,2] [13] [] t196531 = true := by
  decide +kernel
def t196530 : CertTree := (.advance 0 3 t206094)
theorem t196530_ok : checkTreeNode 12 85 14 [1,8,5,11,10,7,12,3,0,4,2] [] [] t196530 = true := by
  dsimp only [t196530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206094_ok]
  decide +kernel
def t196529 : CertTree := (.conflictDup 4 6 8 11)
theorem t196529_ok : checkTreeNode 12 85 14 [1,9,5,0,7,12,8,3,13,4,2] [] [] t196529 = true := by
  decide +kernel
def t196528 : CertTree := (.conflictDup 3 5 5 7)
theorem t196528_ok : checkTreeNode 12 85 14 [1,9,5,13,7,12,8,3,0,4,2] [] [] t196528 = true := by
  decide +kernel
def t196527 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196527_ok : checkTreeNode 12 85 14 [1,9,5,0,7,12,8,3,0,4,2] [13] [] t196527 = true := by
  decide +kernel
def t196526 : CertTree := (.conflictDup 3 5 8 11)
theorem t196526_ok : checkTreeNode 12 85 14 [1,9,5,12,7,0,8,3,13,4,2] [] [] t196526 = true := by
  decide +kernel
def t196525 : CertTree := (.conflictDup 2 5 5 8)
theorem t196525_ok : checkTreeNode 12 85 14 [1,9,5,12,7,13,8,3,0,4,2] [] [] t196525 = true := by
  decide +kernel
def t196524 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196524_ok : checkTreeNode 12 85 14 [1,9,5,12,7,0,8,3,0,4,2] [13] [] t196524 = true := by
  decide +kernel
def t196523 : CertTree := (.advance 6 8 t206093)
theorem t196523_ok : checkTreeNode 12 85 14 [1,7,5,0,10,9,11,3,0,4,2] [] [] t196523 = true := by
  dsimp only [t196523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206093_ok]
  decide +kernel
def t196522 : CertTree := (.branch false t206090 [(6,t206091),(8,t206092)])
theorem t196522_ok : checkTreeNode 12 85 14 [1,7,5,11,10,9,0,3,0,4,2] [] [] t196522 = true := by
  dsimp only [t196522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206090_ok,t206091_ok,t206092_ok]
  decide +kernel
def t196521 : CertTree := (.branch false t206087 [(6,t206088),(8,t206089)])
theorem t196521_ok : checkTreeNode 12 85 14 [1,7,5,10,11,9,0,3,0,4,2] [] [] t196521 = true := by
  dsimp only [t196521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206087_ok,t206088_ok,t206089_ok]
  decide +kernel
def t196520 : CertTree := (.advance 6 8 t206086)
theorem t196520_ok : checkTreeNode 12 85 14 [1,7,5,0,9,10,11,3,0,4,2] [] [] t196520 = true := by
  dsimp only [t196520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206086_ok]
  decide +kernel
def t196519 : CertTree := (.branch false t206083 [(6,t206084),(8,t206085)])
theorem t196519_ok : checkTreeNode 12 85 14 [1,7,5,11,9,10,0,3,0,4,2] [] [] t196519 = true := by
  dsimp only [t196519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206083_ok,t206084_ok,t206085_ok]
  decide +kernel
def t196518 : CertTree := (.branch false t206080 [(6,t206081),(8,t206082)])
theorem t196518_ok : checkTreeNode 12 85 14 [1,7,5,10,9,11,0,3,0,4,2] [] [] t196518 = true := by
  dsimp only [t196518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206080_ok,t206081_ok,t206082_ok]
  decide +kernel
def t176411 : CertTree := (.branch false t196531 [(4,t196532),(8,t196533)])
theorem t176411_ok : checkTreeNode 12 85 13 [1,11,5,9,0,8,7,3,0,4,2] [] [] t176411 = true := by
  dsimp only [t176411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196531_ok,t196532_ok,t196533_ok]
  decide +kernel
def t176410 : CertTree := (.conflictDup 4 6 8 11)
theorem t176410_ok : checkTreeNode 12 85 13 [1,9,5,8,11,7,0,3,12,4,2] [] [] t176410 = true := by
  decide +kernel
def t176409 : CertTree := (.conflictDup 0 3 6 8)
theorem t176409_ok : checkTreeNode 12 85 13 [1,9,5,8,11,7,12,3,0,4,2] [] [] t176409 = true := by
  decide +kernel
def t176408 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176408_ok : checkTreeNode 12 85 13 [1,9,5,8,11,7,0,3,0,4,2] [12] [] t176408 = true := by
  decide +kernel
def t176407 : CertTree := (.conflictDup 2 4 8 10)
theorem t176407_ok : checkTreeNode 12 85 13 [1,8,5,11,10,7,0,3,12,4,2] [] [] t176407 = true := by
  decide +kernel
def t176406 : CertTree := (.advance 1 3 t196530)
theorem t176406_ok : checkTreeNode 12 85 13 [1,8,5,11,10,7,12,3,0,4,2] [] [] t176406 = true := by
  dsimp only [t176406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196530_ok]
  decide +kernel
def t176405 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176405_ok : checkTreeNode 12 85 13 [1,8,5,11,10,7,0,3,0,4,2] [12] [] t176405 = true := by
  decide +kernel
def t176404 : CertTree := (.conflictDup 4 6 8 11)
theorem t176404_ok : checkTreeNode 12 85 13 [1,8,5,10,11,7,0,3,12,4,2] [] [] t176404 = true := by
  decide +kernel
def t176403 : CertTree := (.conflictDup 2 4 6 8)
theorem t176403_ok : checkTreeNode 12 85 13 [1,8,5,10,11,7,12,3,0,4,2] [] [] t176403 = true := by
  decide +kernel
def t176402 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176402_ok : checkTreeNode 12 85 13 [1,8,5,10,11,7,0,3,0,4,2] [12] [] t176402 = true := by
  decide +kernel
def t176401 : CertTree := (.conflictDup 0 3 7 9)
theorem t176401_ok : checkTreeNode 12 85 13 [1,9,5,0,7,0,8,3,12,4,2] [] [] t176401 = true := by
  decide +kernel
def t176400 : CertTree := (.branch false t196527 [(3,t196528),(8,t196529)])
theorem t176400_ok : checkTreeNode 12 85 13 [1,9,5,0,7,12,8,3,0,4,2] [] [] t176400 = true := by
  dsimp only [t176400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196527_ok,t196528_ok,t196529_ok]
  decide +kernel
def t176399 : CertTree := (.branch false t196524 [(5,t196525),(8,t196526)])
theorem t176399_ok : checkTreeNode 12 85 13 [1,9,5,12,7,0,8,3,0,4,2] [] [] t176399 = true := by
  dsimp only [t176399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196524_ok,t196525_ok,t196526_ok]
  decide +kernel
def t176398 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176398_ok : checkTreeNode 12 85 13 [1,9,5,0,7,0,8,3,0,4,2] [12] [] t176398 = true := by
  decide +kernel
def t176397 : CertTree := (.conflictDup 3 5 8 11)
theorem t176397_ok : checkTreeNode 12 85 13 [1,8,5,11,7,10,0,3,12,4,2] [] [] t176397 = true := by
  decide +kernel
def t176396 : CertTree := (.conflictDup 0 4 5 8)
theorem t176396_ok : checkTreeNode 12 85 13 [1,8,5,11,7,10,12,3,0,4,2] [] [] t176396 = true := by
  decide +kernel
def t176395 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176395_ok : checkTreeNode 12 85 13 [1,8,5,11,7,10,0,3,0,4,2] [12] [] t176395 = true := by
  decide +kernel
def t176394 : CertTree := (.advance 0 3 t196523)
theorem t176394_ok : checkTreeNode 12 85 13 [1,7,5,0,10,9,11,3,0,4,2] [] [] t176394 = true := by
  dsimp only [t176394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196523_ok]
  decide +kernel
def t176393 : CertTree := (.advance 0 3 t196522)
theorem t176393_ok : checkTreeNode 12 85 13 [1,7,5,11,10,9,0,3,0,4,2] [] [] t176393 = true := by
  dsimp only [t176393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196522_ok]
  decide +kernel
def t176392 : CertTree := (.advance 0 3 t196521)
theorem t176392_ok : checkTreeNode 12 85 13 [1,7,5,10,11,9,0,3,0,4,2] [] [] t176392 = true := by
  dsimp only [t176392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196521_ok]
  decide +kernel
def t176391 : CertTree := (.advance 0 3 t196520)
theorem t176391_ok : checkTreeNode 12 85 13 [1,7,5,0,9,10,11,3,0,4,2] [] [] t176391 = true := by
  dsimp only [t176391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196520_ok]
  decide +kernel
def t176390 : CertTree := (.advance 0 3 t196519)
theorem t176390_ok : checkTreeNode 12 85 13 [1,7,5,11,9,10,0,3,0,4,2] [] [] t176390 = true := by
  dsimp only [t176390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196519_ok]
  decide +kernel
def t176389 : CertTree := (.advance 0 3 t196518)
theorem t176389_ok : checkTreeNode 12 85 13 [1,7,5,10,9,11,0,3,0,4,2] [] [] t176389 = true := by
  dsimp only [t176389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196518_ok]
  decide +kernel
def t143025 : CertTree := (.conflictDup 4 6 8 11)
theorem t143025_ok : checkTreeNode 12 85 12 [1,0,5,0,9,8,7,3,11,4,2] [] [] t143025 = true := by
  decide +kernel
def t143024 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t143024_ok : checkTreeNode 12 85 12 [1,0,5,11,9,8,7,3,0,4,2] [] [] t143024 = true := by
  decide +kernel
def t143023 : CertTree := (.conflictDup 0 3 4 6)
theorem t143023_ok : checkTreeNode 12 85 12 [1,11,5,0,9,8,7,3,0,4,2] [] [] t143023 = true := by
  decide +kernel
def t143022 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t143022_ok : checkTreeNode 12 85 12 [1,0,5,0,9,8,7,3,0,4,2] [11] [] t143022 = true := by
  decide +kernel
def t143021 : CertTree := (.conflictDup 5 7 8 10)
theorem t143021_ok : checkTreeNode 12 85 12 [1,0,5,9,0,8,7,3,11,4,2] [] [] t143021 = true := by
  decide +kernel
def t143020 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t143020_ok : checkTreeNode 12 85 12 [1,0,5,9,11,8,7,3,0,4,2] [] [] t143020 = true := by
  decide +kernel
def t143019 : CertTree := (.advance 0 2 t176411)
theorem t143019_ok : checkTreeNode 12 85 12 [1,11,5,9,0,8,7,3,0,4,2] [] [] t143019 = true := by
  dsimp only [t143019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176411_ok]
  decide +kernel
def t143018 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143018_ok : checkTreeNode 12 85 12 [1,0,5,9,0,8,7,3,0,4,2] [11] [] t143018 = true := by
  decide +kernel
def t143017 : CertTree := (.conflictDup 4 6 8 11)
theorem t143017_ok : checkTreeNode 12 85 12 [1,0,5,0,8,9,7,3,11,4,2] [] [] t143017 = true := by
  decide +kernel
def t143016 : CertTree := (.conflictDup 3 5 5 8)
theorem t143016_ok : checkTreeNode 12 85 12 [1,0,5,11,8,9,7,3,0,4,2] [] [] t143016 = true := by
  decide +kernel
def t143015 : CertTree := (.conflictDup 1 3 5 7)
theorem t143015_ok : checkTreeNode 12 85 12 [1,11,5,0,8,9,7,3,0,4,2] [] [] t143015 = true := by
  decide +kernel
def t143014 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t143014_ok : checkTreeNode 12 85 12 [1,0,5,0,8,9,7,3,0,4,2] [11] [] t143014 = true := by
  decide +kernel
def t143013 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143013_ok : checkTreeNode 12 85 12 [1,0,5,8,0,9,7,3,11,4,2] [] [] t143013 = true := by
  decide +kernel
def t143012 : CertTree := (.conflictDup 3 5 5 8)
theorem t143012_ok : checkTreeNode 12 85 12 [1,0,5,8,11,9,7,3,0,4,2] [] [] t143012 = true := by
  decide +kernel
def t143011 : CertTree := (.conflictDup 1 3 5 7)
theorem t143011_ok : checkTreeNode 12 85 12 [1,11,5,8,0,9,7,3,0,4,2] [] [] t143011 = true := by
  decide +kernel
def t143010 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143010_ok : checkTreeNode 12 85 12 [1,0,5,8,0,9,7,3,0,4,2] [11] [] t143010 = true := by
  decide +kernel
def t143009 : CertTree := (.conflictDup 0 3 8 10)
theorem t143009_ok : checkTreeNode 12 85 12 [1,9,5,8,0,7,0,3,11,4,2] [] [] t143009 = true := by
  decide +kernel
def t143008 : CertTree := (.conflictDup 1 3 6 8)
theorem t143008_ok : checkTreeNode 12 85 12 [1,9,5,8,0,7,11,3,0,4,2] [] [] t143008 = true := by
  decide +kernel
def t143007 : CertTree := (.branch false t176408 [(6,t176409),(8,t176410)])
theorem t143007_ok : checkTreeNode 12 85 12 [1,9,5,8,11,7,0,3,0,4,2] [] [] t143007 = true := by
  dsimp only [t143007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176408_ok,t176409_ok,t176410_ok]
  decide +kernel
def t143006 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t143006_ok : checkTreeNode 12 85 12 [1,9,5,8,0,7,0,3,0,4,2] [11] [] t143006 = true := by
  decide +kernel
def t143005 : CertTree := (.conflictDup 4 6 8 11)
theorem t143005_ok : checkTreeNode 12 85 12 [1,8,5,0,10,7,0,3,11,4,2] [] [] t143005 = true := by
  decide +kernel
def t143004 : CertTree := (.conflictDup 0 3 6 8)
theorem t143004_ok : checkTreeNode 12 85 12 [1,8,5,0,10,7,11,3,0,4,2] [] [] t143004 = true := by
  decide +kernel
def t143003 : CertTree := (.branch false t176405 [(6,t176406),(8,t176407)])
theorem t143003_ok : checkTreeNode 12 85 12 [1,8,5,11,10,7,0,3,0,4,2] [] [] t143003 = true := by
  dsimp only [t143003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176405_ok,t176406_ok,t176407_ok]
  decide +kernel
def t143002 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143002_ok : checkTreeNode 12 85 12 [1,8,5,0,10,7,0,3,0,4,2] [11] [] t143002 = true := by
  decide +kernel
def t143001 : CertTree := (.conflictDup 2 4 8 10)
theorem t143001_ok : checkTreeNode 12 85 12 [1,8,5,10,0,7,0,3,11,4,2] [] [] t143001 = true := by
  decide +kernel
def t143000 : CertTree := (.conflictDup 0 3 6 8)
theorem t143000_ok : checkTreeNode 12 85 12 [1,8,5,10,0,7,11,3,0,4,2] [] [] t143000 = true := by
  decide +kernel
def t142999 : CertTree := (.branch false t176402 [(6,t176403),(8,t176404)])
theorem t142999_ok : checkTreeNode 12 85 12 [1,8,5,10,11,7,0,3,0,4,2] [] [] t142999 = true := by
  dsimp only [t142999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176402_ok,t176403_ok,t176404_ok]
  decide +kernel
def t142998 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142998_ok : checkTreeNode 12 85 12 [1,8,5,10,0,7,0,3,0,4,2] [11] [] t142998 = true := by
  decide +kernel
def t142997 : CertTree := (.branch false t176398 [(3,t176399),(5,t176400),(8,t176401)])
theorem t142997_ok : checkTreeNode 12 85 12 [1,9,5,0,7,0,8,3,0,4,2] [] [] t142997 = true := by
  dsimp only [t142997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176398_ok,t176399_ok,t176400_ok,t176401_ok]
  decide +kernel
def t142996 : CertTree := (.conflictDup 4 6 8 11)
theorem t142996_ok : checkTreeNode 12 85 12 [1,8,5,0,7,10,0,3,11,4,2] [] [] t142996 = true := by
  decide +kernel
def t142995 : CertTree := (.conflictDup 0 3 6 8)
theorem t142995_ok : checkTreeNode 12 85 12 [1,8,5,0,7,10,11,3,0,4,2] [] [] t142995 = true := by
  decide +kernel
def t142994 : CertTree := (.branch false t176395 [(6,t176396),(8,t176397)])
theorem t142994_ok : checkTreeNode 12 85 12 [1,8,5,11,7,10,0,3,0,4,2] [] [] t142994 = true := by
  dsimp only [t142994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176395_ok,t176396_ok,t176397_ok]
  decide +kernel
def t142993 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142993_ok : checkTreeNode 12 85 12 [1,8,5,0,7,10,0,3,0,4,2] [11] [] t142993 = true := by
  decide +kernel
def t142992 : CertTree := (.conflictDup 3 5 8 11)
theorem t142992_ok : checkTreeNode 12 85 12 [1,8,5,10,7,0,0,3,11,4,2] [] [] t142992 = true := by
  decide +kernel
def t142991 : CertTree := (.conflictDup 0 3 6 8)
theorem t142991_ok : checkTreeNode 12 85 12 [1,8,5,10,7,0,11,3,0,4,2] [] [] t142991 = true := by
  decide +kernel
def t142990 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t142990_ok : checkTreeNode 12 85 12 [1,8,5,10,7,11,0,3,0,4,2] [] [] t142990 = true := by
  decide +kernel
def t142989 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t142989_ok : checkTreeNode 12 85 12 [1,8,5,10,7,0,0,3,0,4,2] [11] [] t142989 = true := by
  decide +kernel
def t142988 : CertTree := (.conflictDup 0 3 8 10)
theorem t142988_ok : checkTreeNode 12 85 12 [1,9,5,7,0,8,0,3,11,4,2] [] [] t142988 = true := by
  decide +kernel
def t142987 : CertTree := (.conflictDup 1 3 6 8)
theorem t142987_ok : checkTreeNode 12 85 12 [1,9,5,7,0,8,11,3,0,4,2] [] [] t142987 = true := by
  decide +kernel
def t142986 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142986_ok : checkTreeNode 12 85 12 [1,9,5,7,11,8,0,3,0,4,2] [] [] t142986 = true := by
  decide +kernel
def t142985 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142985_ok : checkTreeNode 12 85 12 [1,9,5,7,0,8,0,3,0,4,2] [11] [] t142985 = true := by
  decide +kernel
def t142984 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t142984_ok : checkTreeNode 12 85 12 [1,7,5,0,10,9,0,3,11,4,2] [] [] t142984 = true := by
  decide +kernel
def t142983 : CertTree := (.advance 1 3 t176394)
theorem t142983_ok : checkTreeNode 12 85 12 [1,7,5,0,10,9,11,3,0,4,2] [] [] t142983 = true := by
  dsimp only [t142983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176394_ok]
  decide +kernel
def t142982 : CertTree := (.advance 1 3 t176393)
theorem t142982_ok : checkTreeNode 12 85 12 [1,7,5,11,10,9,0,3,0,4,2] [] [] t142982 = true := by
  dsimp only [t142982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176393_ok]
  decide +kernel
def t142981 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142981_ok : checkTreeNode 12 85 12 [1,7,5,0,10,9,0,3,0,4,2] [11] [] t142981 = true := by
  decide +kernel
def t142980 : CertTree := (.conflictDup 2 4 8 10)
theorem t142980_ok : checkTreeNode 12 85 12 [1,7,5,10,0,9,0,3,11,4,2] [] [] t142980 = true := by
  decide +kernel
def t142979 : CertTree := (.conflictDup 0 4 5 8)
theorem t142979_ok : checkTreeNode 12 85 12 [1,7,5,10,0,9,11,3,0,4,2] [] [] t142979 = true := by
  decide +kernel
def t142978 : CertTree := (.advance 1 3 t176392)
theorem t142978_ok : checkTreeNode 12 85 12 [1,7,5,10,11,9,0,3,0,4,2] [] [] t142978 = true := by
  dsimp only [t142978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176392_ok]
  decide +kernel
def t142977 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142977_ok : checkTreeNode 12 85 12 [1,7,5,10,0,9,0,3,0,4,2] [11] [] t142977 = true := by
  decide +kernel
def t142976 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t142976_ok : checkTreeNode 12 85 12 [1,7,5,0,9,10,0,3,11,4,2] [] [] t142976 = true := by
  decide +kernel
def t142975 : CertTree := (.advance 1 3 t176391)
theorem t142975_ok : checkTreeNode 12 85 12 [1,7,5,0,9,10,11,3,0,4,2] [] [] t142975 = true := by
  dsimp only [t142975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176391_ok]
  decide +kernel
def t142974 : CertTree := (.advance 1 3 t176390)
theorem t142974_ok : checkTreeNode 12 85 12 [1,7,5,11,9,10,0,3,0,4,2] [] [] t142974 = true := by
  dsimp only [t142974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176390_ok]
  decide +kernel
def t142973 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142973_ok : checkTreeNode 12 85 12 [1,7,5,0,9,10,0,3,0,4,2] [11] [] t142973 = true := by
  decide +kernel
def t142972 : CertTree := (.conflictDup 2 4 8 10)
theorem t142972_ok : checkTreeNode 12 85 12 [1,7,5,10,9,0,0,3,11,4,2] [] [] t142972 = true := by
  decide +kernel
def t142971 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t142971_ok : checkTreeNode 12 85 12 [1,7,5,10,9,0,11,3,0,4,2] [] [] t142971 = true := by
  decide +kernel
def t142970 : CertTree := (.advance 1 3 t176389)
theorem t142970_ok : checkTreeNode 12 85 12 [1,7,5,10,9,11,0,3,0,4,2] [] [] t142970 = true := by
  dsimp only [t142970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176389_ok]
  decide +kernel
def t142969 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t142969_ok : checkTreeNode 12 85 12 [1,7,5,10,9,0,0,3,0,4,2] [11] [] t142969 = true := by
  decide +kernel
def t103873 : CertTree := (.branch false t143022 [(1,t143023),(3,t143024),(8,t143025)])
theorem t103873_ok : checkTreeNode 12 85 11 [1,0,5,0,9,8,7,3,0,4,2] [] [] t103873 = true := by
  dsimp only [t103873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143022_ok,t143023_ok,t143024_ok,t143025_ok]
  decide +kernel
def t103872 : CertTree := (.branch false t143018 [(1,t143019),(4,t143020),(8,t143021)])
theorem t103872_ok : checkTreeNode 12 85 11 [1,0,5,9,0,8,7,3,0,4,2] [] [] t103872 = true := by
  dsimp only [t103872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143018_ok,t143019_ok,t143020_ok,t143021_ok]
  decide +kernel
def t103871 : CertTree := (.branch false t143014 [(1,t143015),(3,t143016),(8,t143017)])
theorem t103871_ok : checkTreeNode 12 85 11 [1,0,5,0,8,9,7,3,0,4,2] [] [] t103871 = true := by
  dsimp only [t103871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143014_ok,t143015_ok,t143016_ok,t143017_ok]
  decide +kernel
def t103870 : CertTree := (.branch false t143010 [(1,t143011),(4,t143012),(8,t143013)])
theorem t103870_ok : checkTreeNode 12 85 11 [1,0,5,8,0,9,7,3,0,4,2] [] [] t103870 = true := by
  dsimp only [t103870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143010_ok,t143011_ok,t143012_ok,t143013_ok]
  decide +kernel
def t103869 : CertTree := (.conflictDup 4 6 8 11)
theorem t103869_ok : checkTreeNode 12 85 11 [1,0,5,0,9,7,8,3,10,4,2] [] [] t103869 = true := by
  decide +kernel
def t103868 : CertTree := (.conflictDup 2 4 5 7)
theorem t103868_ok : checkTreeNode 12 85 11 [1,0,5,10,9,7,8,3,0,4,2] [] [] t103868 = true := by
  decide +kernel
def t103867 : CertTree := (.conflictDup 0 2 6 8)
theorem t103867_ok : checkTreeNode 12 85 11 [1,10,5,0,9,7,8,3,0,4,2] [] [] t103867 = true := by
  decide +kernel
def t103866 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103866_ok : checkTreeNode 12 85 11 [1,0,5,0,9,7,8,3,0,4,2] [10] [] t103866 = true := by
  decide +kernel
def t103865 : CertTree := (.conflictDup 2 4 8 10)
theorem t103865_ok : checkTreeNode 12 85 11 [1,0,5,9,0,7,8,3,10,4,2] [] [] t103865 = true := by
  decide +kernel
def t103864 : CertTree := (.dual 10002 [(909,p 0x2e5a502d27162882),(455,p 0x172528122082)] [])
theorem t103864_ok : checkTreeNode 12 85 11 [1,0,5,9,10,7,8,3,0,4,2] [] [] t103864 = true := by
  decide +kernel
def t103863 : CertTree := (.conflictDup 0 2 6 8)
theorem t103863_ok : checkTreeNode 12 85 11 [1,10,5,9,0,7,8,3,0,4,2] [] [] t103863 = true := by
  decide +kernel
def t103862 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103862_ok : checkTreeNode 12 85 11 [1,0,5,9,0,7,8,3,0,4,2] [10] [] t103862 = true := by
  decide +kernel
def t103861 : CertTree := (.conflictDup 5 7 8 11)
theorem t103861_ok : checkTreeNode 12 85 11 [1,0,5,0,8,7,9,3,10,4,2] [] [] t103861 = true := by
  decide +kernel
def t103860 : CertTree := (.conflictDup 2 4 4 6)
theorem t103860_ok : checkTreeNode 12 85 11 [1,0,5,10,8,7,9,3,0,4,2] [] [] t103860 = true := by
  decide +kernel
def t103859 : CertTree := (.conflictDup 0 3 5 7)
theorem t103859_ok : checkTreeNode 12 85 11 [1,10,5,0,8,7,9,3,0,4,2] [] [] t103859 = true := by
  decide +kernel
def t103858 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103858_ok : checkTreeNode 12 85 11 [1,0,5,0,8,7,9,3,0,4,2] [10] [] t103858 = true := by
  decide +kernel
def t103857 : CertTree := (.conflictDup 5 7 8 11)
theorem t103857_ok : checkTreeNode 12 85 11 [1,0,5,8,0,7,9,3,10,4,2] [] [] t103857 = true := by
  decide +kernel
def t103856 : CertTree := (.dual 10000 [(208,p 0xb96940b49c4a4c25251a3082),(105,p 0x5cb4a04a4e25261a3082),(1145,p 0x172d28122082)] [])
theorem t103856_ok : checkTreeNode 12 85 11 [1,0,5,8,10,7,9,3,0,4,2] [] [] t103856 = true := by
  decide +kernel
def t103855 : CertTree := (.conflictDup 0 3 5 7)
theorem t103855_ok : checkTreeNode 12 85 11 [1,10,5,8,0,7,9,3,0,4,2] [] [] t103855 = true := by
  decide +kernel
def t103854 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103854_ok : checkTreeNode 12 85 11 [1,0,5,8,0,7,9,3,0,4,2] [10] [] t103854 = true := by
  decide +kernel
def t103853 : CertTree := (.branch false t143006 [(4,t143007),(6,t143008),(8,t143009)])
theorem t103853_ok : checkTreeNode 12 85 11 [1,9,5,8,0,7,0,3,0,4,2] [] [] t103853 = true := by
  dsimp only [t103853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143006_ok,t143007_ok,t143008_ok,t143009_ok]
  decide +kernel
def t103852 : CertTree := (.conflictDup 0 3 8 10)
theorem t103852_ok : checkTreeNode 12 85 11 [1,8,5,0,0,7,0,3,10,4,2] [] [] t103852 = true := by
  decide +kernel
def t103851 : CertTree := (.conflictDup 1 3 6 8)
theorem t103851_ok : checkTreeNode 12 85 11 [1,8,5,0,0,7,10,3,0,4,2] [] [] t103851 = true := by
  decide +kernel
def t103850 : CertTree := (.branch false t143002 [(3,t143003),(6,t143004),(8,t143005)])
theorem t103850_ok : checkTreeNode 12 85 11 [1,8,5,0,10,7,0,3,0,4,2] [] [] t103850 = true := by
  dsimp only [t103850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143002_ok,t143003_ok,t143004_ok,t143005_ok]
  decide +kernel
def t103849 : CertTree := (.branch false t142998 [(4,t142999),(6,t143000),(8,t143001)])
theorem t103849_ok : checkTreeNode 12 85 11 [1,8,5,10,0,7,0,3,0,4,2] [] [] t103849 = true := by
  dsimp only [t103849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142998_ok,t142999_ok,t143000_ok,t143001_ok]
  decide +kernel
def t103848 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103848_ok : checkTreeNode 12 85 11 [1,8,5,0,0,7,0,3,0,4,2] [10] [] t103848 = true := by
  decide +kernel
def t103847 : CertTree := (.conflictDup 4 6 8 11)
theorem t103847_ok : checkTreeNode 12 85 11 [1,0,5,0,7,9,8,3,10,4,2] [] [] t103847 = true := by
  decide +kernel
def t103846 : CertTree := (.conflictDup 3 5 5 7)
theorem t103846_ok : checkTreeNode 12 85 11 [1,0,5,10,7,9,8,3,0,4,2] [] [] t103846 = true := by
  decide +kernel
def t103845 : CertTree := (.conflictDup 0 2 6 8)
theorem t103845_ok : checkTreeNode 12 85 11 [1,10,5,0,7,9,8,3,0,4,2] [] [] t103845 = true := by
  decide +kernel
def t103844 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103844_ok : checkTreeNode 12 85 11 [1,0,5,0,7,9,8,3,0,4,2] [10] [] t103844 = true := by
  decide +kernel
def t103843 : CertTree := (.advance 6 8 t142997)
theorem t103843_ok : checkTreeNode 12 85 11 [1,9,5,0,7,0,8,3,0,4,2] [] [] t103843 = true := by
  dsimp only [t103843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142997_ok]
  decide +kernel
def t103842 : CertTree := (.conflictDup 5 7 7 10)
theorem t103842_ok : checkTreeNode 12 85 11 [1,0,5,0,7,8,9,3,10,4,2] [] [] t103842 = true := by
  decide +kernel
def t103841 : CertTree := (.conflictDup 3 5 5 7)
theorem t103841_ok : checkTreeNode 12 85 11 [1,0,5,10,7,8,9,3,0,4,2] [] [] t103841 = true := by
  decide +kernel
def t103840 : CertTree := (.conflictDup 1 3 4 6)
theorem t103840_ok : checkTreeNode 12 85 11 [1,10,5,0,7,8,9,3,0,4,2] [] [] t103840 = true := by
  decide +kernel
def t103839 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t103839_ok : checkTreeNode 12 85 11 [1,0,5,0,7,8,9,3,0,4,2] [10] [] t103839 = true := by
  decide +kernel
def t103838 : CertTree := (.conflictDup 0 3 8 10)
theorem t103838_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,0,3,10,4,2] [] [] t103838 = true := by
  decide +kernel
def t103837 : CertTree := (.conflictDup 1 3 6 8)
theorem t103837_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,10,3,0,4,2] [] [] t103837 = true := by
  decide +kernel
def t103836 : CertTree := (.branch false t142993 [(3,t142994),(6,t142995),(8,t142996)])
theorem t103836_ok : checkTreeNode 12 85 11 [1,8,5,0,7,10,0,3,0,4,2] [] [] t103836 = true := by
  dsimp only [t103836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142993_ok,t142994_ok,t142995_ok,t142996_ok]
  decide +kernel
def t103835 : CertTree := (.branch false t142989 [(5,t142990),(6,t142991),(8,t142992)])
theorem t103835_ok : checkTreeNode 12 85 11 [1,8,5,10,7,0,0,3,0,4,2] [] [] t103835 = true := by
  dsimp only [t103835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142989_ok,t142990_ok,t142991_ok,t142992_ok]
  decide +kernel
def t103834 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103834_ok : checkTreeNode 12 85 11 [1,8,5,0,7,0,0,3,0,4,2] [10] [] t103834 = true := by
  decide +kernel
def t103833 : CertTree := (.conflictDup 5 7 7 10)
theorem t103833_ok : checkTreeNode 12 85 11 [1,0,5,7,0,9,8,3,10,4,2] [] [] t103833 = true := by
  decide +kernel
def t103832 : CertTree := (.conflictDup 3 5 5 7)
theorem t103832_ok : checkTreeNode 12 85 11 [1,0,5,7,10,9,8,3,0,4,2] [] [] t103832 = true := by
  decide +kernel
def t103831 : CertTree := (.conflictDup 0 2 6 8)
theorem t103831_ok : checkTreeNode 12 85 11 [1,10,5,7,0,9,8,3,0,4,2] [] [] t103831 = true := by
  decide +kernel
def t103830 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103830_ok : checkTreeNode 12 85 11 [1,0,5,7,0,9,8,3,0,4,2] [10] [] t103830 = true := by
  decide +kernel
def t103829 : CertTree := (.branch false t142985 [(4,t142986),(6,t142987),(8,t142988)])
theorem t103829_ok : checkTreeNode 12 85 11 [1,9,5,7,0,8,0,3,0,4,2] [] [] t103829 = true := by
  dsimp only [t103829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142985_ok,t142986_ok,t142987_ok,t142988_ok]
  decide +kernel
def t103828 : CertTree := (.conflictDup 0 3 7 9)
theorem t103828_ok : checkTreeNode 12 85 11 [1,7,5,0,0,9,0,3,10,4,2] [] [] t103828 = true := by
  decide +kernel
def t103827 : CertTree := (.conflictDup 0 3 6 8)
theorem t103827_ok : checkTreeNode 12 85 11 [1,7,5,0,0,9,10,3,0,4,2] [] [] t103827 = true := by
  decide +kernel
def t103826 : CertTree := (.branch false t142981 [(3,t142982),(6,t142983),(8,t142984)])
theorem t103826_ok : checkTreeNode 12 85 11 [1,7,5,0,10,9,0,3,0,4,2] [] [] t103826 = true := by
  dsimp only [t103826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142981_ok,t142982_ok,t142983_ok,t142984_ok]
  decide +kernel
def t103825 : CertTree := (.branch false t142977 [(4,t142978),(6,t142979),(8,t142980)])
theorem t103825_ok : checkTreeNode 12 85 11 [1,7,5,10,0,9,0,3,0,4,2] [] [] t103825 = true := by
  dsimp only [t103825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142977_ok,t142978_ok,t142979_ok,t142980_ok]
  decide +kernel
def t103824 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103824_ok : checkTreeNode 12 85 11 [1,7,5,0,0,9,0,3,0,4,2] [10] [] t103824 = true := by
  decide +kernel
def t103823 : CertTree := (.conflictDup 0 3 7 9)
theorem t103823_ok : checkTreeNode 12 85 11 [1,7,5,0,9,0,0,3,10,4,2] [] [] t103823 = true := by
  decide +kernel
def t103822 : CertTree := (.conflictDup 0 3 6 8)
theorem t103822_ok : checkTreeNode 12 85 11 [1,7,5,0,9,0,10,3,0,4,2] [] [] t103822 = true := by
  decide +kernel
def t103821 : CertTree := (.branch false t142973 [(3,t142974),(6,t142975),(8,t142976)])
theorem t103821_ok : checkTreeNode 12 85 11 [1,7,5,0,9,10,0,3,0,4,2] [] [] t103821 = true := by
  dsimp only [t103821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142973_ok,t142974_ok,t142975_ok,t142976_ok]
  decide +kernel
def t103820 : CertTree := (.branch false t142969 [(5,t142970),(6,t142971),(8,t142972)])
theorem t103820_ok : checkTreeNode 12 85 11 [1,7,5,10,9,0,0,3,0,4,2] [] [] t103820 = true := by
  dsimp only [t103820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142969_ok,t142970_ok,t142971_ok,t142972_ok]
  decide +kernel
def t103819 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103819_ok : checkTreeNode 12 85 11 [1,7,5,0,9,0,0,3,0,4,2] [10] [] t103819 = true := by
  decide +kernel
def t65970 : CertTree := (.conflictDup 5 7 8 11)
theorem t65970_ok : checkTreeNode 12 85 10 [1,0,5,0,0,8,7,3,9,4,2] [] [] t65970 = true := by
  decide +kernel
def t65969 : CertTree := (.advance 6 8 t103873)
theorem t65969_ok : checkTreeNode 12 85 10 [1,0,5,0,9,8,7,3,0,4,2] [] [] t65969 = true := by
  dsimp only [t65969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103873_ok]
  decide +kernel
def t65968 : CertTree := (.advance 6 8 t103872)
theorem t65968_ok : checkTreeNode 12 85 10 [1,0,5,9,0,8,7,3,0,4,2] [] [] t65968 = true := by
  dsimp only [t65968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103872_ok]
  decide +kernel
def t65967 : CertTree := (.conflictDup 0 2 6 8)
theorem t65967_ok : checkTreeNode 12 85 10 [1,9,5,0,0,8,7,3,0,4,2] [] [] t65967 = true := by
  decide +kernel
def t65966 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65966_ok : checkTreeNode 12 85 10 [1,0,5,0,0,8,7,3,0,4,2] [9] [] t65966 = true := by
  decide +kernel
def t65965 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65965_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,7,3,9,4,2] [] [] t65965 = true := by
  decide +kernel
def t65964 : CertTree := (.advance 6 8 t103871)
theorem t65964_ok : checkTreeNode 12 85 10 [1,0,5,0,8,9,7,3,0,4,2] [] [] t65964 = true := by
  dsimp only [t65964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103871_ok]
  decide +kernel
def t65963 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x5cb4a05a4e448314318818c3162882),(556,p 0xa1082)] [])
theorem t65963_ok : checkTreeNode 12 85 10 [1,0,5,9,8,0,7,3,0,4,2] [] [] t65963 = true := by
  decide +kernel
def t65962 : CertTree := (.conflictDup 0 2 6 8)
theorem t65962_ok : checkTreeNode 12 85 10 [1,9,5,0,8,0,7,3,0,4,2] [] [] t65962 = true := by
  decide +kernel
def t65961 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65961_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,7,3,0,4,2] [9] [] t65961 = true := by
  decide +kernel
def t65960 : CertTree := (.conflictDup 2 4 8 10)
theorem t65960_ok : checkTreeNode 12 85 10 [1,0,5,8,0,0,7,3,9,4,2] [] [] t65960 = true := by
  decide +kernel
def t65959 : CertTree := (.advance 6 8 t103870)
theorem t65959_ok : checkTreeNode 12 85 10 [1,0,5,8,0,9,7,3,0,4,2] [] [] t65959 = true := by
  dsimp only [t65959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103870_ok]
  decide +kernel
def t65958 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x5cb4a05a4e448314318818c3162882),(556,p 0xa1082)] [])
theorem t65958_ok : checkTreeNode 12 85 10 [1,0,5,8,9,0,7,3,0,4,2] [] [] t65958 = true := by
  decide +kernel
def t65957 : CertTree := (.conflictDup 0 2 6 8)
theorem t65957_ok : checkTreeNode 12 85 10 [1,9,5,8,0,0,7,3,0,4,2] [] [] t65957 = true := by
  decide +kernel
def t65956 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65956_ok : checkTreeNode 12 85 10 [1,0,5,8,0,0,7,3,0,4,2] [9] [] t65956 = true := by
  decide +kernel
def t65955 : CertTree := (.conflictDup 5 7 8 11)
theorem t65955_ok : checkTreeNode 12 85 10 [1,0,5,0,0,7,8,3,9,4,2] [] [] t65955 = true := by
  decide +kernel
def t65954 : CertTree := (.branch false t103866 [(1,t103867),(3,t103868),(8,t103869)])
theorem t65954_ok : checkTreeNode 12 85 10 [1,0,5,0,9,7,8,3,0,4,2] [] [] t65954 = true := by
  dsimp only [t65954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103866_ok,t103867_ok,t103868_ok,t103869_ok]
  decide +kernel
def t65953 : CertTree := (.branch false t103862 [(1,t103863),(4,t103864),(8,t103865)])
theorem t65953_ok : checkTreeNode 12 85 10 [1,0,5,9,0,7,8,3,0,4,2] [] [] t65953 = true := by
  dsimp only [t65953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103862_ok,t103863_ok,t103864_ok,t103865_ok]
  decide +kernel
def t65952 : CertTree := (.conflictDup 0 3 5 7)
theorem t65952_ok : checkTreeNode 12 85 10 [1,9,5,0,0,7,8,3,0,4,2] [] [] t65952 = true := by
  decide +kernel
def t65951 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65951_ok : checkTreeNode 12 85 10 [1,0,5,0,0,7,8,3,0,4,2] [9] [] t65951 = true := by
  decide +kernel
def t65950 : CertTree := (.conflictDup 4 6 8 11)
theorem t65950_ok : checkTreeNode 12 85 10 [1,0,5,0,8,7,0,3,9,4,2] [] [] t65950 = true := by
  decide +kernel
def t65949 : CertTree := (.branch false t103858 [(1,t103859),(3,t103860),(8,t103861)])
theorem t65949_ok : checkTreeNode 12 85 10 [1,0,5,0,8,7,9,3,0,4,2] [] [] t65949 = true := by
  dsimp only [t65949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103858_ok,t103859_ok,t103860_ok,t103861_ok]
  decide +kernel
def t65948 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t65948_ok : checkTreeNode 12 85 10 [1,0,5,9,8,7,0,3,0,4,2] [] [] t65948 = true := by
  decide +kernel
def t65947 : CertTree := (.conflictDup 0 3 4 6)
theorem t65947_ok : checkTreeNode 12 85 10 [1,9,5,0,8,7,0,3,0,4,2] [] [] t65947 = true := by
  decide +kernel
def t65946 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65946_ok : checkTreeNode 12 85 10 [1,0,5,0,8,7,0,3,0,4,2] [9] [] t65946 = true := by
  decide +kernel
def t65945 : CertTree := (.conflictDup 2 4 8 10)
theorem t65945_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,0,3,9,4,2] [] [] t65945 = true := by
  decide +kernel
def t65944 : CertTree := (.branch false t103854 [(1,t103855),(4,t103856),(8,t103857)])
theorem t65944_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,9,3,0,4,2] [] [] t65944 = true := by
  dsimp only [t65944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103854_ok,t103855_ok,t103856_ok,t103857_ok]
  decide +kernel
def t65943 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t65943_ok : checkTreeNode 12 85 10 [1,0,5,8,9,7,0,3,0,4,2] [] [] t65943 = true := by
  decide +kernel
def t65942 : CertTree := (.advance 0 2 t103853)
theorem t65942_ok : checkTreeNode 12 85 10 [1,9,5,8,0,7,0,3,0,4,2] [] [] t65942 = true := by
  dsimp only [t65942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103853_ok]
  decide +kernel
def t65941 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65941_ok : checkTreeNode 12 85 10 [1,0,5,8,0,7,0,3,0,4,2] [9] [] t65941 = true := by
  decide +kernel
def t65940 : CertTree := (.branch false t103848 [(3,t103849),(4,t103850),(6,t103851),(8,t103852)])
theorem t65940_ok : checkTreeNode 12 85 10 [1,8,5,0,0,7,0,3,0,4,2] [] [] t65940 = true := by
  dsimp only [t65940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103848_ok,t103849_ok,t103850_ok,t103851_ok,t103852_ok]
  decide +kernel
def t65939 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65939_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,8,3,9,4,2] [] [] t65939 = true := by
  decide +kernel
def t65938 : CertTree := (.branch false t103844 [(1,t103845),(3,t103846),(8,t103847)])
theorem t65938_ok : checkTreeNode 12 85 10 [1,0,5,0,7,9,8,3,0,4,2] [] [] t65938 = true := by
  dsimp only [t65938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103844_ok,t103845_ok,t103846_ok,t103847_ok]
  decide +kernel
def t65937 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x5cb4a05a4e448314318818c3162882),(556,p 0xa1082)] [])
theorem t65937_ok : checkTreeNode 12 85 10 [1,0,5,9,7,0,8,3,0,4,2] [] [] t65937 = true := by
  decide +kernel
def t65936 : CertTree := (.advance 0 2 t103843)
theorem t65936_ok : checkTreeNode 12 85 10 [1,9,5,0,7,0,8,3,0,4,2] [] [] t65936 = true := by
  dsimp only [t65936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103843_ok]
  decide +kernel
def t65935 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65935_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,8,3,0,4,2] [9] [] t65935 = true := by
  decide +kernel
def t65934 : CertTree := (.conflictDup 4 6 8 11)
theorem t65934_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,0,3,9,4,2] [] [] t65934 = true := by
  decide +kernel
def t65933 : CertTree := (.branch false t103839 [(1,t103840),(3,t103841),(8,t103842)])
theorem t65933_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,9,3,0,4,2] [] [] t65933 = true := by
  dsimp only [t65933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103839_ok,t103840_ok,t103841_ok,t103842_ok]
  decide +kernel
def t65932 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t65932_ok : checkTreeNode 12 85 10 [1,0,5,9,7,8,0,3,0,4,2] [] [] t65932 = true := by
  decide +kernel
def t65931 : CertTree := (.conflictDup 0 3 4 6)
theorem t65931_ok : checkTreeNode 12 85 10 [1,9,5,0,7,8,0,3,0,4,2] [] [] t65931 = true := by
  decide +kernel
def t65930 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65930_ok : checkTreeNode 12 85 10 [1,0,5,0,7,8,0,3,0,4,2] [9] [] t65930 = true := by
  decide +kernel
def t65929 : CertTree := (.branch false t103834 [(3,t103835),(5,t103836),(6,t103837),(8,t103838)])
theorem t65929_ok : checkTreeNode 12 85 10 [1,8,5,0,7,0,0,3,0,4,2] [] [] t65929 = true := by
  dsimp only [t65929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103834_ok,t103835_ok,t103836_ok,t103837_ok,t103838_ok]
  decide +kernel
def t65928 : CertTree := (.conflictDup 2 4 7 9)
theorem t65928_ok : checkTreeNode 12 85 10 [1,0,5,7,0,0,8,3,9,4,2] [] [] t65928 = true := by
  decide +kernel
def t65927 : CertTree := (.branch false t103830 [(1,t103831),(4,t103832),(8,t103833)])
theorem t65927_ok : checkTreeNode 12 85 10 [1,0,5,7,0,9,8,3,0,4,2] [] [] t65927 = true := by
  dsimp only [t65927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103830_ok,t103831_ok,t103832_ok,t103833_ok]
  decide +kernel
def t65926 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t65926_ok : checkTreeNode 12 85 10 [1,0,5,7,9,0,8,3,0,4,2] [] [] t65926 = true := by
  decide +kernel
def t65925 : CertTree := (.dual 9999 [(769,p 0x172d281293913452902946),(769,p 0xb96940f3452902946),(3847,p 0x1a294a)] [])
theorem t65925_ok : checkTreeNode 12 85 10 [1,9,5,7,0,0,8,3,0,4,2] [] [] t65925 = true := by
  decide +kernel
def t65924 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65924_ok : checkTreeNode 12 85 10 [1,0,5,7,0,0,8,3,0,4,2] [9] [] t65924 = true := by
  decide +kernel
def t65923 : CertTree := (.conflictDup 2 4 7 9)
theorem t65923_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,0,3,9,4,2] [] [] t65923 = true := by
  decide +kernel
def t65922 : CertTree := (.conflictDup 2 4 6 8)
theorem t65922_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,9,3,0,4,2] [] [] t65922 = true := by
  decide +kernel
def t65921 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t65921_ok : checkTreeNode 12 85 10 [1,0,5,7,9,8,0,3,0,4,2] [] [] t65921 = true := by
  decide +kernel
def t65920 : CertTree := (.advance 0 2 t103829)
theorem t65920_ok : checkTreeNode 12 85 10 [1,9,5,7,0,8,0,3,0,4,2] [] [] t65920 = true := by
  dsimp only [t65920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103829_ok]
  decide +kernel
def t65919 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65919_ok : checkTreeNode 12 85 10 [1,0,5,7,0,8,0,3,0,4,2] [9] [] t65919 = true := by
  decide +kernel
def t65918 : CertTree := (.conflictDup 0 3 8 10)
theorem t65918_ok : checkTreeNode 12 85 10 [1,7,5,0,0,0,0,3,9,4,2] [] [] t65918 = true := by
  decide +kernel
def t65917 : CertTree := (.conflictDup 1 3 6 8)
theorem t65917_ok : checkTreeNode 12 85 10 [1,7,5,0,0,0,9,3,0,4,2] [] [] t65917 = true := by
  decide +kernel
def t65916 : CertTree := (.branch false t103824 [(3,t103825),(4,t103826),(6,t103827),(8,t103828)])
theorem t65916_ok : checkTreeNode 12 85 10 [1,7,5,0,0,9,0,3,0,4,2] [] [] t65916 = true := by
  dsimp only [t65916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103824_ok,t103825_ok,t103826_ok,t103827_ok,t103828_ok]
  decide +kernel
def t65915 : CertTree := (.branch false t103819 [(3,t103820),(5,t103821),(6,t103822),(8,t103823)])
theorem t65915_ok : checkTreeNode 12 85 10 [1,7,5,0,9,0,0,3,0,4,2] [] [] t65915 = true := by
  dsimp only [t65915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103819_ok,t103820_ok,t103821_ok,t103822_ok,t103823_ok]
  decide +kernel
def t65914 : CertTree := (.dual 9999 [(769,p 0x2e5a504d13452902946),(769,p 0x2e5a5044f3452902946),(3847,p 0x79a294a)] [])
theorem t65914_ok : checkTreeNode 12 85 10 [1,7,5,9,0,0,0,3,0,4,2] [] [] t65914 = true := by
  decide +kernel
def t65913 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t65913_ok : checkTreeNode 12 85 10 [1,7,5,0,0,0,0,3,0,4,2] [9] [] t65913 = true := by
  decide +kernel
def t35417 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t35417_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,7,3,8,4,2] [] [] t35417 = true := by
  decide +kernel
def t35416 : CertTree := (.branch false t65966 [(1,t65967),(3,t65968),(4,t65969),(8,t65970)])
theorem t35416_ok : checkTreeNode 12 85 9 [1,0,5,0,0,8,7,3,0,4,2] [] [] t35416 = true := by
  dsimp only [t35416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65966_ok,t65967_ok,t65968_ok,t65969_ok,t65970_ok]
  decide +kernel
def t35415 : CertTree := (.branch false t65961 [(1,t65962),(3,t65963),(5,t65964),(8,t65965)])
theorem t35415_ok : checkTreeNode 12 85 9 [1,0,5,0,8,0,7,3,0,4,2] [] [] t35415 = true := by
  dsimp only [t35415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65961_ok,t65962_ok,t65963_ok,t65964_ok,t65965_ok]
  decide +kernel
def t35414 : CertTree := (.branch false t65956 [(1,t65957),(4,t65958),(5,t65959),(8,t65960)])
theorem t35414_ok : checkTreeNode 12 85 9 [1,0,5,8,0,0,7,3,0,4,2] [] [] t35414 = true := by
  dsimp only [t35414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65956_ok,t65957_ok,t65958_ok,t65959_ok,t65960_ok]
  decide +kernel
def t35413 : CertTree := (.dual 9 [(1,p 0xb96940b49c8a258a41842082102),(3,p 0x6962108)] [])
theorem t35413_ok : checkTreeNode 12 85 9 [1,8,5,0,0,0,7,3,0,4,2] [] [] t35413 = true := by
  decide +kernel
def t35412 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t35412_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,7,3,0,4,2] [8] [] t35412 = true := by
  decide +kernel
def t35411 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t35411_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,0,3,8,4,2] [] [] t35411 = true := by
  decide +kernel
def t35410 : CertTree := (.branch false t65951 [(1,t65952),(3,t65953),(4,t65954),(8,t65955)])
theorem t35410_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,8,3,0,4,2] [] [] t35410 = true := by
  dsimp only [t35410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65951_ok,t65952_ok,t65953_ok,t65954_ok,t65955_ok]
  decide +kernel
def t35409 : CertTree := (.branch false t65946 [(1,t65947),(3,t65948),(6,t65949),(8,t65950)])
theorem t35409_ok : checkTreeNode 12 85 9 [1,0,5,0,8,7,0,3,0,4,2] [] [] t35409 = true := by
  dsimp only [t35409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65946_ok,t65947_ok,t65948_ok,t65949_ok,t65950_ok]
  decide +kernel
def t35408 : CertTree := (.branch false t65941 [(1,t65942),(4,t65943),(6,t65944),(8,t65945)])
theorem t35408_ok : checkTreeNode 12 85 9 [1,0,5,8,0,7,0,3,0,4,2] [] [] t35408 = true := by
  dsimp only [t35408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65941_ok,t65942_ok,t65943_ok,t65944_ok,t65945_ok]
  decide +kernel
def t35407 : CertTree := (.advance 0 2 t65940)
theorem t35407_ok : checkTreeNode 12 85 9 [1,8,5,0,0,7,0,3,0,4,2] [] [] t35407 = true := by
  dsimp only [t35407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65940_ok]
  decide +kernel
def t35406 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t35406_ok : checkTreeNode 12 85 9 [1,0,5,0,0,7,0,3,0,4,2] [8] [] t35406 = true := by
  decide +kernel
def t35405 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t35405_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,0,3,8,4,2] [] [] t35405 = true := by
  decide +kernel
def t35404 : CertTree := (.branch false t65935 [(1,t65936),(3,t65937),(5,t65938),(8,t65939)])
theorem t35404_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,8,3,0,4,2] [] [] t35404 = true := by
  dsimp only [t35404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65935_ok,t65936_ok,t65937_ok,t65938_ok,t65939_ok]
  decide +kernel
def t35403 : CertTree := (.branch false t65930 [(1,t65931),(3,t65932),(6,t65933),(8,t65934)])
theorem t35403_ok : checkTreeNode 12 85 9 [1,0,5,0,7,8,0,3,0,4,2] [] [] t35403 = true := by
  dsimp only [t35403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65930_ok,t65931_ok,t65932_ok,t65933_ok,t65934_ok]
  decide +kernel
def t35402 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35402_ok : checkTreeNode 12 85 9 [1,0,5,8,7,0,0,3,0,4,2] [] [] t35402 = true := by
  decide +kernel
def t35401 : CertTree := (.advance 0 2 t65929)
theorem t35401_ok : checkTreeNode 12 85 9 [1,8,5,0,7,0,0,3,0,4,2] [] [] t35401 = true := by
  dsimp only [t35401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65929_ok]
  decide +kernel
def t35400 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t35400_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,0,3,0,4,2] [8] [] t35400 = true := by
  decide +kernel
def t35399 : CertTree := (.conflictDup 2 4 8 10)
theorem t35399_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,0,3,8,4,2] [] [] t35399 = true := by
  decide +kernel
def t35398 : CertTree := (.branch false t65924 [(1,t65925),(4,t65926),(5,t65927),(8,t65928)])
theorem t35398_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,8,3,0,4,2] [] [] t35398 = true := by
  dsimp only [t35398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65924_ok,t65925_ok,t65926_ok,t65927_ok,t65928_ok]
  decide +kernel
def t35397 : CertTree := (.branch false t65919 [(1,t65920),(4,t65921),(6,t65922),(8,t65923)])
theorem t35397_ok : checkTreeNode 12 85 9 [1,0,5,7,0,8,0,3,0,4,2] [] [] t35397 = true := by
  dsimp only [t35397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65919_ok,t65920_ok,t65921_ok,t65922_ok,t65923_ok]
  decide +kernel
def t35396 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35396_ok : checkTreeNode 12 85 9 [1,0,5,7,8,0,0,3,0,4,2] [] [] t35396 = true := by
  decide +kernel
def t35395 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513452902946),(3333,p 0x79a294a)] [])
theorem t35395_ok : checkTreeNode 12 85 9 [1,8,5,7,0,0,0,3,0,4,2] [] [] t35395 = true := by
  decide +kernel
def t35394 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t35394_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,0,3,0,4,2] [8] [] t35394 = true := by
  decide +kernel
def t35393 : CertTree := (.branch false t65913 [(3,t65914),(4,t65915),(5,t65916),(6,t65917),(8,t65918)])
theorem t35393_ok : checkTreeNode 12 85 9 [1,7,5,0,0,0,0,3,0,4,2] [] [] t35393 = true := by
  dsimp only [t35393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65913_ok,t65914_ok,t65915_ok,t65916_ok,t65917_ok,t65918_ok]
  decide +kernel
def t17932 : CertTree := (.dual 10000 [(111,p 0x5d744d1883122082),(1111,p 0x4d13cd1483122082),(667,p 0x113cd14840e1882),(111,p 0x1a294a)] [])
theorem t17932_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,0,3,7,4,2] [] [] t17932 = true := by
  decide +kernel
def t17931 : CertTree := (.branch false t35412 [(1,t35413),(3,t35414),(4,t35415),(5,t35416),(8,t35417)])
theorem t17931_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,7,3,0,4,2] [] [] t17931 = true := by
  dsimp only [t17931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35412_ok,t35413_ok,t35414_ok,t35415_ok,t35416_ok,t35417_ok]
  decide +kernel
def t17930 : CertTree := (.branch false t35406 [(1,t35407),(3,t35408),(4,t35409),(6,t35410),(8,t35411)])
theorem t17930_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,0,3,0,4,2] [] [] t17930 = true := by
  dsimp only [t17930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35406_ok,t35407_ok,t35408_ok,t35409_ok,t35410_ok,t35411_ok]
  decide +kernel
def t17929 : CertTree := (.branch false t35400 [(1,t35401),(3,t35402),(5,t35403),(6,t35404),(8,t35405)])
theorem t17929_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,0,3,0,4,2] [] [] t17929 = true := by
  dsimp only [t17929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35400_ok,t35401_ok,t35402_ok,t35403_ok,t35404_ok,t35405_ok]
  decide +kernel
def t17928 : CertTree := (.branch false t35394 [(1,t35395),(4,t35396),(5,t35397),(6,t35398),(8,t35399)])
theorem t17928_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,0,3,0,4,2] [] [] t17928 = true := by
  dsimp only [t17928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35394_ok,t35395_ok,t35396_ok,t35397_ok,t35398_ok,t35399_ok]
  decide +kernel
def t17927 : CertTree := (.advance 0 2 t35393)
theorem t17927_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,0,3,0,4,2] [] [] t17927 = true := by
  dsimp only [t17927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35393_ok]
  decide +kernel
def t17926 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t17926_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,0,3,0,4,2] [7] [] t17926 = true := by
  decide +kernel
def t8411 : CertTree := (.branch false t17926 [(1,t17927),(3,t17928),(4,t17929),(5,t17930),(6,t17931),(8,t17932)])
theorem t8411_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,0,3,0,4,2] [] [] t8411 = true := by
  dsimp only [t8411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17926_ok,t17927_ok,t17928_ok,t17929_ok,t17930_ok,t17931_ok,t17932_ok]
  decide +kernel
def t3175 : CertTree := (.advance 9 11 t8411)
theorem t3175_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,0,3,0,4,2] [] [] t3175 = true := by
  dsimp only [t3175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8411_ok]
  decide +kernel
end Pure12L85
