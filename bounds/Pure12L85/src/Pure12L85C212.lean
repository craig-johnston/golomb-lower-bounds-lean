import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208625 : CertTree := (.conflictDup 5 8 8 10)
theorem t208625_ok : checkTreeNode 12 85 16 [1,8,5,0,11,6,10,2,15,3,4] [] [] t208625 = true := by
  decide +kernel
def t208624 : CertTree := (.conflictDup 0 4 4 8)
theorem t208624_ok : checkTreeNode 12 85 16 [1,8,5,15,11,6,10,2,0,3,4] [] [] t208624 = true := by
  decide +kernel
def t208623 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208623_ok : checkTreeNode 12 85 16 [1,8,5,0,11,6,10,2,0,3,4] [15] [] t208623 = true := by
  decide +kernel
def t208622 : CertTree := (.conflictDup 4 6 7 9)
theorem t208622_ok : checkTreeNode 12 85 16 [1,8,5,0,6,11,10,2,15,3,4] [] [] t208622 = true := by
  decide +kernel
def t208621 : CertTree := (.conflictDup 3 5 5 7)
theorem t208621_ok : checkTreeNode 12 85 16 [1,8,5,15,6,11,10,2,0,3,4] [] [] t208621 = true := by
  decide +kernel
def t208620 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208620_ok : checkTreeNode 12 85 16 [1,8,5,0,6,11,10,2,0,3,4] [15] [] t208620 = true := by
  decide +kernel
def t202873 : CertTree := (.branch false t208623 [(3,t208624),(8,t208625)])
theorem t202873_ok : checkTreeNode 12 85 15 [1,8,5,0,11,6,10,2,0,3,4] [] [] t202873 = true := by
  dsimp only [t202873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208623_ok,t208624_ok,t208625_ok]
  decide +kernel
def t202872 : CertTree := (.branch false t208620 [(3,t208621),(8,t208622)])
theorem t202872_ok : checkTreeNode 12 85 15 [1,8,5,0,6,11,10,2,0,3,4] [] [] t202872 = true := by
  dsimp only [t202872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208620_ok,t208621_ok,t208622_ok]
  decide +kernel
def t189654 : CertTree := (.advance 0 3 t202873)
theorem t189654_ok : checkTreeNode 12 85 14 [1,8,5,0,11,6,10,2,0,3,4] [] [] t189654 = true := by
  dsimp only [t189654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202873_ok]
  decide +kernel
def t189653 : CertTree := (.advance 0 3 t202872)
theorem t189653_ok : checkTreeNode 12 85 14 [1,8,5,0,6,11,10,2,0,3,4] [] [] t189653 = true := by
  dsimp only [t189653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202872_ok]
  decide +kernel
def t163379 : CertTree := (.advance 1 3 t189654)
theorem t163379_ok : checkTreeNode 12 85 13 [1,8,5,0,11,6,10,2,0,3,4] [] [] t163379 = true := by
  dsimp only [t163379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189654_ok]
  decide +kernel
def t163378 : CertTree := (.advance 1 3 t189653)
theorem t163378_ok : checkTreeNode 12 85 13 [1,8,5,0,6,11,10,2,0,3,4] [] [] t163378 = true := by
  dsimp only [t163378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189653_ok]
  decide +kernel
def t125612 : CertTree := (.conflictDup 5 8 8 11)
theorem t125612_ok : checkTreeNode 12 85 12 [1,8,5,0,0,6,10,2,11,3,4] [] [] t125612 = true := by
  decide +kernel
def t125611 : CertTree := (.advance 6 8 t163379)
theorem t125611_ok : checkTreeNode 12 85 12 [1,8,5,0,11,6,10,2,0,3,4] [] [] t125611 = true := by
  dsimp only [t125611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163379_ok]
  decide +kernel
def t125610 : CertTree := (.conflictDup 2 4 5 7)
theorem t125610_ok : checkTreeNode 12 85 12 [1,8,5,11,0,6,10,2,0,3,4] [] [] t125610 = true := by
  decide +kernel
def t125609 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t125609_ok : checkTreeNode 12 85 12 [1,8,5,0,0,6,10,2,0,3,4] [11] [] t125609 = true := by
  decide +kernel
def t125608 : CertTree := (.conflictDup 0 3 8 10)
theorem t125608_ok : checkTreeNode 12 85 12 [1,8,5,0,10,6,0,2,11,3,4] [] [] t125608 = true := by
  decide +kernel
def t125607 : CertTree := (.conflictDup 1 3 6 8)
theorem t125607_ok : checkTreeNode 12 85 12 [1,8,5,0,10,6,11,2,0,3,4] [] [] t125607 = true := by
  decide +kernel
def t125606 : CertTree := (.conflictDup 2 4 4 6)
theorem t125606_ok : checkTreeNode 12 85 12 [1,8,5,11,10,6,0,2,0,3,4] [] [] t125606 = true := by
  decide +kernel
def t125605 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125605_ok : checkTreeNode 12 85 12 [1,8,5,0,10,6,0,2,0,3,4] [11] [] t125605 = true := by
  decide +kernel
def t125604 : CertTree := (.conflictDup 0 3 8 10)
theorem t125604_ok : checkTreeNode 12 85 12 [1,8,5,10,0,6,0,2,11,3,4] [] [] t125604 = true := by
  decide +kernel
def t125603 : CertTree := (.conflictDup 1 3 6 8)
theorem t125603_ok : checkTreeNode 12 85 12 [1,8,5,10,0,6,11,2,0,3,4] [] [] t125603 = true := by
  decide +kernel
def t125602 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t125602_ok : checkTreeNode 12 85 12 [1,8,5,10,11,6,0,2,0,3,4] [] [] t125602 = true := by
  decide +kernel
def t125601 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125601_ok : checkTreeNode 12 85 12 [1,8,5,10,0,6,0,2,0,3,4] [11] [] t125601 = true := by
  decide +kernel
def t125600 : CertTree := (.conflictDup 0 3 8 10)
theorem t125600_ok : checkTreeNode 12 85 12 [1,8,5,0,6,0,10,2,11,3,4] [] [] t125600 = true := by
  decide +kernel
def t125599 : CertTree := (.advance 6 8 t163378)
theorem t125599_ok : checkTreeNode 12 85 12 [1,8,5,0,6,11,10,2,0,3,4] [] [] t125599 = true := by
  dsimp only [t125599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163378_ok]
  decide +kernel
def t125598 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t125598_ok : checkTreeNode 12 85 12 [1,8,5,11,6,0,10,2,0,3,4] [] [] t125598 = true := by
  decide +kernel
def t125597 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t125597_ok : checkTreeNode 12 85 12 [1,8,5,0,6,0,10,2,0,3,4] [11] [] t125597 = true := by
  decide +kernel
def t125596 : CertTree := (.conflictDup 0 3 8 10)
theorem t125596_ok : checkTreeNode 12 85 12 [1,8,5,0,6,10,0,2,11,3,4] [] [] t125596 = true := by
  decide +kernel
def t125595 : CertTree := (.conflictDup 1 3 6 8)
theorem t125595_ok : checkTreeNode 12 85 12 [1,8,5,0,6,10,11,2,0,3,4] [] [] t125595 = true := by
  decide +kernel
def t125594 : CertTree := (.conflictDup 2 4 4 6)
theorem t125594_ok : checkTreeNode 12 85 12 [1,8,5,11,6,10,0,2,0,3,4] [] [] t125594 = true := by
  decide +kernel
def t125593 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125593_ok : checkTreeNode 12 85 12 [1,8,5,0,6,10,0,2,0,3,4] [11] [] t125593 = true := by
  decide +kernel
def t88674 : CertTree := (.conflictDup 5 8 8 11)
theorem t88674_ok : checkTreeNode 12 85 11 [1,0,5,8,0,6,9,2,10,3,4] [] [] t88674 = true := by
  decide +kernel
def t88673 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t88673_ok : checkTreeNode 12 85 11 [1,0,5,8,10,6,9,2,0,3,4] [] [] t88673 = true := by
  decide +kernel
def t88672 : CertTree := (.conflictDup 0 2 6 8)
theorem t88672_ok : checkTreeNode 12 85 11 [1,10,5,8,0,6,9,2,0,3,4] [] [] t88672 = true := by
  decide +kernel
def t88671 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t88671_ok : checkTreeNode 12 85 11 [1,0,5,8,0,6,9,2,0,3,4] [10] [] t88671 = true := by
  decide +kernel
def t88670 : CertTree := (.conflictDup 1 3 8 10)
theorem t88670_ok : checkTreeNode 12 85 11 [1,8,5,0,0,6,0,2,10,3,4] [] [] t88670 = true := by
  decide +kernel
def t88669 : CertTree := (.branch false t125609 [(3,t125610),(4,t125611),(8,t125612)])
theorem t88669_ok : checkTreeNode 12 85 11 [1,8,5,0,0,6,10,2,0,3,4] [] [] t88669 = true := by
  dsimp only [t88669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125609_ok,t125610_ok,t125611_ok,t125612_ok]
  decide +kernel
def t88668 : CertTree := (.branch false t125605 [(3,t125606),(6,t125607),(8,t125608)])
theorem t88668_ok : checkTreeNode 12 85 11 [1,8,5,0,10,6,0,2,0,3,4] [] [] t88668 = true := by
  dsimp only [t88668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125605_ok,t125606_ok,t125607_ok,t125608_ok]
  decide +kernel
def t88667 : CertTree := (.branch false t125601 [(4,t125602),(6,t125603),(8,t125604)])
theorem t88667_ok : checkTreeNode 12 85 11 [1,8,5,10,0,6,0,2,0,3,4] [] [] t88667 = true := by
  dsimp only [t88667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125601_ok,t125602_ok,t125603_ok,t125604_ok]
  decide +kernel
def t88666 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88666_ok : checkTreeNode 12 85 11 [1,8,5,0,0,6,0,2,0,3,4] [10] [] t88666 = true := by
  decide +kernel
def t88665 : CertTree := (.conflictDup 1 3 8 10)
theorem t88665_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,0,2,10,3,4] [] [] t88665 = true := by
  decide +kernel
def t88664 : CertTree := (.branch false t125597 [(3,t125598),(5,t125599),(8,t125600)])
theorem t88664_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,10,2,0,3,4] [] [] t88664 = true := by
  dsimp only [t88664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125597_ok,t125598_ok,t125599_ok,t125600_ok]
  decide +kernel
def t88663 : CertTree := (.branch false t125593 [(3,t125594),(6,t125595),(8,t125596)])
theorem t88663_ok : checkTreeNode 12 85 11 [1,8,5,0,6,10,0,2,0,3,4] [] [] t88663 = true := by
  dsimp only [t88663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125593_ok,t125594_ok,t125595_ok,t125596_ok]
  decide +kernel
def t88662 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t88662_ok : checkTreeNode 12 85 11 [1,8,5,10,6,0,0,2,0,3,4] [] [] t88662 = true := by
  decide +kernel
def t88661 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88661_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,0,2,0,3,4] [10] [] t88661 = true := by
  decide +kernel
def t88361 : CertTree := (.conflictDup 4 6 8 10)
theorem t88361_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,0,2,10,5,6] [] [] t88361 = true := by
  decide +kernel
def t88360 : CertTree := (.conflictDup 3 5 5 7)
theorem t88360_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,10,2,0,5,6] [] [] t88360 = true := by
  decide +kernel
def t88359 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t88359_ok : checkTreeNode 12 85 11 [1,3,10,9,8,7,0,2,0,5,6] [] [] t88359 = true := by
  decide +kernel
def t88358 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88358_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,0,2,0,5,6] [10] [] t88358 = true := by
  decide +kernel
def t88357 : CertTree := (.conflictDup 4 6 8 10)
theorem t88357_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,0,2,10,5,6] [] [] t88357 = true := by
  decide +kernel
def t88356 : CertTree := (.conflictDup 1 3 6 8)
theorem t88356_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,10,2,0,5,6] [] [] t88356 = true := by
  decide +kernel
def t88355 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t88355_ok : checkTreeNode 12 85 11 [1,3,9,10,8,7,0,2,0,5,6] [] [] t88355 = true := by
  decide +kernel
def t88354 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t88354_ok : checkTreeNode 12 85 11 [1,3,9,0,8,7,0,2,0,5,6] [10] [] t88354 = true := by
  decide +kernel
def t88353 : CertTree := (.conflictDup 3 5 7 10)
theorem t88353_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,0,2,10,5,6] [] [] t88353 = true := by
  decide +kernel
def t88352 : CertTree := (.conflictDup 3 5 5 7)
theorem t88352_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,10,2,0,5,6] [] [] t88352 = true := by
  decide +kernel
def t88351 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t88351_ok : checkTreeNode 12 85 11 [1,3,10,8,9,7,0,2,0,5,6] [] [] t88351 = true := by
  decide +kernel
def t88350 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88350_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,0,2,0,5,6] [10] [] t88350 = true := by
  decide +kernel
def t88349 : CertTree := (.conflictDup 4 6 8 10)
theorem t88349_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,0,2,10,5,6] [] [] t88349 = true := by
  decide +kernel
def t88348 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88348_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,10,2,0,5,6] [] [] t88348 = true := by
  decide +kernel
def t88347 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t88347_ok : checkTreeNode 12 85 11 [1,3,10,9,7,8,0,2,0,5,6] [] [] t88347 = true := by
  decide +kernel
def t88346 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88346_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,0,2,0,5,6] [10] [] t88346 = true := by
  decide +kernel
def t88345 : CertTree := (.conflictDup 4 6 7 10)
theorem t88345_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,0,2,10,5,6] [] [] t88345 = true := by
  decide +kernel
def t88344 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88344_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,10,2,0,5,6] [] [] t88344 = true := by
  decide +kernel
def t88343 : CertTree := (.conflictDup 2 4 4 6)
theorem t88343_ok : checkTreeNode 12 85 11 [1,3,10,7,9,8,0,2,0,5,6] [] [] t88343 = true := by
  decide +kernel
def t88342 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88342_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,0,2,0,5,6] [10] [] t88342 = true := by
  decide +kernel
def t52633 : CertTree := (.conflictDup 4 6 7 10)
theorem t52633_ok : checkTreeNode 12 85 10 [1,0,5,0,8,6,0,2,9,3,4] [] [] t52633 = true := by
  decide +kernel
def t52632 : CertTree := (.dual 9998 [(333,p 0x5cb4a05a4e2d2614929120831a3082),(667,p 0x172d2814938d1483122082),(1333,p 0xa1082)] [])
theorem t52632_ok : checkTreeNode 12 85 10 [1,0,5,0,8,6,9,2,0,3,4] [] [] t52632 = true := by
  decide +kernel
def t52631 : CertTree := (.conflictDup 2 4 4 6)
theorem t52631_ok : checkTreeNode 12 85 10 [1,0,5,9,8,6,0,2,0,3,4] [] [] t52631 = true := by
  decide +kernel
def t52630 : CertTree := (.conflictDup 1 3 4 6)
theorem t52630_ok : checkTreeNode 12 85 10 [1,9,5,0,8,6,0,2,0,3,4] [] [] t52630 = true := by
  decide +kernel
def t52629 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52629_ok : checkTreeNode 12 85 10 [1,0,5,0,8,6,0,2,0,3,4] [9] [] t52629 = true := by
  decide +kernel
def t52628 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52628_ok : checkTreeNode 12 85 10 [1,0,5,8,0,6,0,2,9,3,4] [] [] t52628 = true := by
  decide +kernel
def t52627 : CertTree := (.branch false t88671 [(1,t88672),(4,t88673),(8,t88674)])
theorem t52627_ok : checkTreeNode 12 85 10 [1,0,5,8,0,6,9,2,0,3,4] [] [] t52627 = true := by
  dsimp only [t52627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88671_ok,t88672_ok,t88673_ok,t88674_ok]
  decide +kernel
def t52626 : CertTree := (.dual 9998 [(333,p 0x2e5a505c939841ca1ce4162882),(667,p 0x172d282641cc1ce5122082),(333,p 0x172d282241cc1ce5122082),(667,p 0x1ce70a1082)] [])
theorem t52626_ok : checkTreeNode 12 85 10 [1,0,5,8,9,6,0,2,0,3,4] [] [] t52626 = true := by
  decide +kernel
def t52625 : CertTree := (.dual 11 [(1,p 0x172d282241cc3462902946),(1,p 0x1729282241cc3462902946),(1,p 0x447398294a)] [])
theorem t52625_ok : checkTreeNode 12 85 10 [1,9,5,8,0,6,0,2,0,3,4] [] [] t52625 = true := by
  decide +kernel
def t52624 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52624_ok : checkTreeNode 12 85 10 [1,0,5,8,0,6,0,2,0,3,4] [9] [] t52624 = true := by
  decide +kernel
def t52623 : CertTree := (.branch false t88666 [(3,t88667),(4,t88668),(6,t88669),(8,t88670)])
theorem t52623_ok : checkTreeNode 12 85 10 [1,8,5,0,0,6,0,2,0,3,4] [] [] t52623 = true := by
  dsimp only [t52623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88666_ok,t88667_ok,t88668_ok,t88669_ok,t88670_ok]
  decide +kernel
def t52622 : CertTree := (.conflictDup 4 6 7 10)
theorem t52622_ok : checkTreeNode 12 85 10 [1,0,5,0,6,8,0,2,9,3,4] [] [] t52622 = true := by
  decide +kernel
def t52621 : CertTree := (.dual 9998 [(333,p 0x5cb4a05a4e2d2614929120831a3082),(667,p 0x172d2814938d1483122082),(1333,p 0xa1082)] [])
theorem t52621_ok : checkTreeNode 12 85 10 [1,0,5,0,6,8,9,2,0,3,4] [] [] t52621 = true := by
  decide +kernel
def t52620 : CertTree := (.conflictDup 2 4 4 6)
theorem t52620_ok : checkTreeNode 12 85 10 [1,0,5,9,6,8,0,2,0,3,4] [] [] t52620 = true := by
  decide +kernel
def t52619 : CertTree := (.conflictDup 1 3 4 6)
theorem t52619_ok : checkTreeNode 12 85 10 [1,9,5,0,6,8,0,2,0,3,4] [] [] t52619 = true := by
  decide +kernel
def t52618 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52618_ok : checkTreeNode 12 85 10 [1,0,5,0,6,8,0,2,0,3,4] [9] [] t52618 = true := by
  decide +kernel
def t52617 : CertTree := (.branch false t88661 [(3,t88662),(5,t88663),(6,t88664),(8,t88665)])
theorem t52617_ok : checkTreeNode 12 85 10 [1,8,5,0,6,0,0,2,0,3,4] [] [] t52617 = true := by
  dsimp only [t52617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88661_ok,t88662_ok,t88663_ok,t88664_ok,t88665_ok]
  decide +kernel
def t52447 : CertTree := (.conflictDup 7 9 9 11)
theorem t52447_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,0,2,9,5,6] [] [] t52447 = true := by
  decide +kernel
def t52446 : CertTree := (.conflictDup 6 8 9 11)
theorem t52446_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,9,2,0,5,6] [] [] t52446 = true := by
  decide +kernel
def t52445 : CertTree := (.branch false t88358 [(2,t88359),(6,t88360),(8,t88361)])
theorem t52445_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,0,2,0,5,6] [] [] t52445 = true := by
  dsimp only [t52445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88358_ok,t88359_ok,t88360_ok,t88361_ok]
  decide +kernel
def t52444 : CertTree := (.branch false t88354 [(3,t88355),(6,t88356),(8,t88357)])
theorem t52444_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,0,2,0,5,6] [] [] t52444 = true := by
  dsimp only [t52444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88354_ok,t88355_ok,t88356_ok,t88357_ok]
  decide +kernel
def t52443 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52443_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,0,2,0,5,6] [9] [] t52443 = true := by
  decide +kernel
def t52442 : CertTree := (.conflictDup 7 9 9 11)
theorem t52442_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,0,2,9,5,6] [] [] t52442 = true := by
  decide +kernel
def t52441 : CertTree := (.conflictDup 6 8 9 11)
theorem t52441_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,9,2,0,5,6] [] [] t52441 = true := by
  decide +kernel
def t52440 : CertTree := (.branch false t88350 [(2,t88351),(6,t88352),(8,t88353)])
theorem t52440_ok : checkTreeNode 12 85 10 [1,3,0,8,9,7,0,2,0,5,6] [] [] t52440 = true := by
  dsimp only [t52440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88350_ok,t88351_ok,t88352_ok,t88353_ok]
  decide +kernel
def t52439 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t52439_ok : checkTreeNode 12 85 10 [1,3,9,8,0,7,0,2,0,5,6] [] [] t52439 = true := by
  decide +kernel
def t52438 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52438_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,0,2,0,5,6] [9] [] t52438 = true := by
  decide +kernel
def t52437 : CertTree := (.conflictDup 7 9 9 11)
theorem t52437_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,0,2,9,5,6] [] [] t52437 = true := by
  decide +kernel
def t52436 : CertTree := (.conflictDup 6 8 9 11)
theorem t52436_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,9,2,0,5,6] [] [] t52436 = true := by
  decide +kernel
def t52435 : CertTree := (.branch false t88346 [(2,t88347),(6,t88348),(8,t88349)])
theorem t52435_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,0,2,0,5,6] [] [] t52435 = true := by
  dsimp only [t52435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88346_ok,t88347_ok,t88348_ok,t88349_ok]
  decide +kernel
def t52434 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839468a41852082902),(1,p 0x992940839c2108)] [])
theorem t52434_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,0,2,0,5,6] [] [] t52434 = true := by
  decide +kernel
def t52433 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52433_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,0,2,0,5,6] [9] [] t52433 = true := by
  decide +kernel
def t52432 : CertTree := (.conflictDup 7 9 9 11)
theorem t52432_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,0,2,9,5,6] [] [] t52432 = true := by
  decide +kernel
def t52431 : CertTree := (.conflictDup 6 8 9 11)
theorem t52431_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,9,2,0,5,6] [] [] t52431 = true := by
  decide +kernel
def t52430 : CertTree := (.branch false t88342 [(2,t88343),(6,t88344),(8,t88345)])
theorem t52430_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,0,2,0,5,6] [] [] t52430 = true := by
  dsimp only [t52430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88342_ok,t88343_ok,t88344_ok,t88345_ok]
  decide +kernel
def t52429 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t52429_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,0,2,0,5,6] [] [] t52429 = true := by
  decide +kernel
def t52428 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52428_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,0,2,0,5,6] [9] [] t52428 = true := by
  decide +kernel
def t27804 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t27804_ok : checkTreeNode 12 85 9 [1,0,5,0,0,6,0,2,8,3,4] [] [] t27804 = true := by
  decide +kernel
def t27803 : CertTree := (.dual 10001 [(208,p 0xb96940b49c5a4c4511883162882),(834,p 0x5cb4a0524e44d1483122082),(833,p 0x4a5234910830e1882)] [])
theorem t27803_ok : checkTreeNode 12 85 9 [1,0,5,0,0,6,8,2,0,3,4] [] [] t27803 = true := by
  decide +kernel
def t27802 : CertTree := (.branch false t52629 [(1,t52630),(3,t52631),(6,t52632),(8,t52633)])
theorem t27802_ok : checkTreeNode 12 85 9 [1,0,5,0,8,6,0,2,0,3,4] [] [] t27802 = true := by
  dsimp only [t27802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52629_ok,t52630_ok,t52631_ok,t52632_ok,t52633_ok]
  decide +kernel
def t27801 : CertTree := (.branch false t52624 [(1,t52625),(4,t52626),(6,t52627),(8,t52628)])
theorem t27801_ok : checkTreeNode 12 85 9 [1,0,5,8,0,6,0,2,0,3,4] [] [] t27801 = true := by
  dsimp only [t27801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52624_ok,t52625_ok,t52626_ok,t52627_ok,t52628_ok]
  decide +kernel
def t27800 : CertTree := (.advance 0 2 t52623)
theorem t27800_ok : checkTreeNode 12 85 9 [1,8,5,0,0,6,0,2,0,3,4] [] [] t27800 = true := by
  dsimp only [t27800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52623_ok]
  decide +kernel
def t27799 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t27799_ok : checkTreeNode 12 85 9 [1,0,5,0,0,6,0,2,0,3,4] [8] [] t27799 = true := by
  decide +kernel
def t27798 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t27798_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,0,2,8,3,4] [] [] t27798 = true := by
  decide +kernel
def t27797 : CertTree := (.dual 10001 [(192,p 0xb96940b49c990628f1883162882),(385,p 0xb96940b49c890628d1883162882),(577,p 0xb96940a49c890628d1483122082),(961,p 0x18c60a1082)] [])
theorem t27797_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,8,2,0,3,4] [] [] t27797 = true := by
  decide +kernel
def t27796 : CertTree := (.branch false t52618 [(1,t52619),(3,t52620),(6,t52621),(8,t52622)])
theorem t27796_ok : checkTreeNode 12 85 9 [1,0,5,0,6,8,0,2,0,3,4] [] [] t27796 = true := by
  dsimp only [t27796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52618_ok,t52619_ok,t52620_ok,t52621_ok,t52622_ok]
  decide +kernel
def t27795 : CertTree := (.dual 16 [(1,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a08a2398a18c4122082)] [])
theorem t27795_ok : checkTreeNode 12 85 9 [1,0,5,8,6,0,0,2,0,3,4] [] [] t27795 = true := by
  decide +kernel
def t27794 : CertTree := (.advance 0 2 t52617)
theorem t27794_ok : checkTreeNode 12 85 9 [1,8,5,0,6,0,0,2,0,3,4] [] [] t27794 = true := by
  dsimp only [t27794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52617_ok]
  decide +kernel
def t27793 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t27793_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,0,2,0,3,4] [8] [] t27793 = true := by
  decide +kernel
def t27629 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27629_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,2,8,5,6] [] [] t27629 = true := by
  decide +kernel
def t27628 : CertTree := (.dual 33 [(2,p 0xb96940b49c524c45134518828c2),(1,p 0xb96940a49c4a4c44d2c418820c2),(2,p 0x4a522c91c318818c2)] [])
theorem t27628_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,8,2,0,5,6] [] [] t27628 = true := by
  decide +kernel
def t27627 : CertTree := (.branch false t52443 [(2,t52444),(3,t52445),(6,t52446),(8,t52447)])
theorem t27627_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,0,2,0,5,6] [] [] t27627 = true := by
  dsimp only [t27627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52443_ok,t52444_ok,t52445_ok,t52446_ok,t52447_ok]
  decide +kernel
def t27626 : CertTree := (.branch false t52438 [(2,t52439),(4,t52440),(6,t52441),(8,t52442)])
theorem t27626_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,0,2,0,5,6] [] [] t27626 = true := by
  dsimp only [t27626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52438_ok,t52439_ok,t52440_ok,t52441_ok,t52442_ok]
  decide +kernel
def t27625 : CertTree := (.conflictDup 1 3 9 11)
theorem t27625_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,0,2,0,5,6] [] [] t27625 = true := by
  decide +kernel
def t27624 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t27624_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,2,0,5,6] [8] [] t27624 = true := by
  decide +kernel
def t27623 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27623_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,2,8,5,6] [] [] t27623 = true := by
  decide +kernel
def t27622 : CertTree := (.dual 10000 [(833,p 0xb96940a49c890628d2c518828c2),(417,p 0xb96940a49c890628d24418820c2),(1250,p 0x318c)] [])
theorem t27622_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,8,2,0,5,6] [] [] t27622 = true := by
  decide +kernel
def t27621 : CertTree := (.branch false t52433 [(2,t52434),(3,t52435),(6,t52436),(8,t52437)])
theorem t27621_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,0,2,0,5,6] [] [] t27621 = true := by
  dsimp only [t27621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52433_ok,t52434_ok,t52435_ok,t52436_ok,t52437_ok]
  decide +kernel
def t27620 : CertTree := (.dual 10000 [(833,p 0xb96941544831431882c518828c2),(417,p 0xb969415448314318824418820c2),(1250,p 0x318c)] [])
theorem t27620_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,0,2,0,5,6] [] [] t27620 = true := by
  decide +kernel
def t27619 : CertTree := (.conflictDup 1 3 9 11)
theorem t27619_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,0,2,0,5,6] [] [] t27619 = true := by
  decide +kernel
def t27618 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27618_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,2,0,5,6] [8] [] t27618 = true := by
  decide +kernel
def t27617 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t27617_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,2,8,5,6] [] [] t27617 = true := by
  decide +kernel
def t27616 : CertTree := (.dual 10000 [(833,p 0xb96940a49c8a231482c518828c2),(417,p 0xb96940a49c8a2314824418820c2),(1250,p 0x318c)] [])
theorem t27616_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,8,2,0,5,6] [] [] t27616 = true := by
  decide +kernel
def t27615 : CertTree := (.branch false t52428 [(2,t52429),(4,t52430),(6,t52431),(8,t52432)])
theorem t27615_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,0,2,0,5,6] [] [] t27615 = true := by
  dsimp only [t27615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52428_ok,t52429_ok,t52430_ok,t52431_ok,t52432_ok]
  decide +kernel
def t27614 : CertTree := (.dual 10000 [(833,p 0xb96941544831431882c518828c2),(417,p 0xb969415448314318824418820c2),(1250,p 0x318c)] [])
theorem t27614_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,0,2,0,5,6] [] [] t27614 = true := by
  decide +kernel
def t27613 : CertTree := (.conflictDup 1 3 9 11)
theorem t27613_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,0,2,0,5,6] [] [] t27613 = true := by
  decide +kernel
def t27612 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t27612_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,2,0,5,6] [8] [] t27612 = true := by
  decide +kernel
def t14028 : CertTree := (.branch false t27799 [(1,t27800),(3,t27801),(4,t27802),(6,t27803),(8,t27804)])
theorem t14028_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,0,2,0,3,4] [] [] t14028 = true := by
  dsimp only [t14028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27799_ok,t27800_ok,t27801_ok,t27802_ok,t27803_ok,t27804_ok]
  decide +kernel
def t14027 : CertTree := (.branch false t27793 [(1,t27794),(3,t27795),(5,t27796),(6,t27797),(8,t27798)])
theorem t14027_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,0,2,0,3,4] [] [] t14027 = true := by
  dsimp only [t14027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27793_ok,t27794_ok,t27795_ok,t27796_ok,t27797_ok,t27798_ok]
  decide +kernel
def t13903 : CertTree := (.dual 48 [(2,p 0x5d344f34518828c2),(1,p 0x4d13cd2c418820c2),(2,p 0x4513cd24418820c2),(3,p 0x44f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t13903_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,2,7,5,6] [] [] t13903 = true := by
  decide +kernel
def t13902 : CertTree := (.dual 9999 [(952,p 0x172d2816939344f2c518828c2),(477,p 0x12948f2c91c318818c2)] [])
theorem t13902_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,7,2,0,5,6] [] [] t13902 = true := by
  decide +kernel
def t13901 : CertTree := (.branch false t27624 [(2,t27625),(3,t27626),(4,t27627),(6,t27628),(8,t27629)])
theorem t13901_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,0,2,0,5,6] [] [] t13901 = true := by
  dsimp only [t13901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27624_ok,t27625_ok,t27626_ok,t27627_ok,t27628_ok,t27629_ok]
  decide +kernel
def t13900 : CertTree := (.branch false t27618 [(2,t27619),(3,t27620),(5,t27621),(6,t27622),(8,t27623)])
theorem t13900_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,0,2,0,5,6] [] [] t13900 = true := by
  dsimp only [t13900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27618_ok,t27619_ok,t27620_ok,t27621_ok,t27622_ok,t27623_ok]
  decide +kernel
def t13899 : CertTree := (.branch false t27612 [(2,t27613),(4,t27614),(5,t27615),(6,t27616),(8,t27617)])
theorem t13899_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,0,2,0,5,6] [] [] t13899 = true := by
  dsimp only [t13899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27612_ok,t27613_ok,t27614_ok,t27615_ok,t27616_ok,t27617_ok]
  decide +kernel
def t13898 : CertTree := (.conflictDup 0 3 9 11)
theorem t13898_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,0,2,0,5,6] [] [] t13898 = true := by
  decide +kernel
def t13897 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t13897_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,2,0,5,6] [7] [] t13897 = true := by
  decide +kernel
def t6417 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6417_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,0,2,6,3,4] [] [] t6417 = true := by
  decide +kernel
def t6416 : CertTree := (.dual 10000 [(357,p 0x172d2816939344f1883162882),(714,p 0x172d2816939144d1483122082),(358,p 0x3cb10840e1882),(714,p 0x34b10840a1082)] [])
theorem t6416_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,6,2,0,3,4] [] [] t6416 = true := by
  decide +kernel
def t6415 : CertTree := (.advance 9 11 t14028)
theorem t6415_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,0,2,0,3,4] [] [] t6415 = true := by
  dsimp only [t6415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14028_ok]
  decide +kernel
def t6414 : CertTree := (.advance 9 11 t14027)
theorem t6414_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,0,2,0,3,4] [] [] t6414 = true := by
  dsimp only [t6414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14027_ok]
  decide +kernel
def t6413 : CertTree := (.dual 9999 [(161,p 0x172d282eaa2414820a31a3082),(1089,p 0x172d282689e314814a3122082),(121,p 0x1729282289a314814a3122082),(282,p 0x44d14a50e1882)] [])
theorem t6413_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,0,2,0,3,4] [] [] t6413 = true := by
  decide +kernel
def t6412 : CertTree := (.conflictDup 0 2 9 11)
theorem t6412_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,0,2,0,3,4] [] [] t6412 = true := by
  decide +kernel
def t6411 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t6411_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,0,2,0,3,4] [6] [] t6411 = true := by
  decide +kernel
def t6307 : CertTree := (.branch false t13897 [(2,t13898),(3,t13899),(4,t13900),(5,t13901),(6,t13902),(8,t13903)])
theorem t6307_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,2,0,5,6] [] [] t6307 = true := by
  dsimp only [t6307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13897_ok,t13898_ok,t13899_ok,t13900_ok,t13901_ok,t13902_ok,t13903_ok]
  decide +kernel
def t6306 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t6306_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,2,6,5,0] [] [] t6306 = true := by
  decide +kernel
def t6305 : CertTree := (.dual 10003 [(455,p 0xb96b5172d2814939144d2c518820c2),(454,p 0xb96b5172d2812939144d2c518820c2),(455,p 0xb96b5172d2812939144d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t6305_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,6,2,0,5,0] [] [] t6305 = true := by
  decide +kernel
def t6304 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a41cc44d2c518820c2),(454,p 0xb96b5172d282641cc44d2c518820c2),(455,p 0xb96b5172d282641cc44d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t6304_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,0,2,0,5,0] [] [] t6304 = true := by
  decide +kernel
def t6303 : CertTree := (.dual 10002 [(159,p 0xb96b5172d282ea94629134618830c2),(793,p 0xb96b5172d282a890628d2c518828c2),(318,p 0xb96b51729282278e628b1c318818c2),(635,p 0xb5ac318c)] [])
theorem t6303_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,0,2,0,5,0] [] [] t6303 = true := by
  decide +kernel
def t6302 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a8a231482c518820c2),(454,p 0xb96b5172d28268a231482c518820c2),(455,p 0xb96b5172d28268a2314824418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t6302_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,0,2,0,5,0] [] [] t6302 = true := by
  decide +kernel
def t6301 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a8a268a41852082102),(454,p 0xb96b5172d28268a268a41852082102),(455,p 0xb96b5172d28268a268841842082102),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t6301_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,0,2,0,5,0] [] [] t6301 = true := by
  decide +kernel
def t6300 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f34518828c2),(1,p 0x172d6a2e5a504d13cd2c418820c2),(2,p 0x172d6a2e5a504513cd24418820c2),(3,p 0x5cb5a85a5244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t6300_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,2,0,5,0] [6] [] t6300 = true := by
  decide +kernel
def t2417 : CertTree := (.branch false t6411 [(1,t6412),(3,t6413),(4,t6414),(5,t6415),(6,t6416),(8,t6417)])
theorem t2417_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,0,2,0,3,4] [] [] t2417 = true := by
  dsimp only [t2417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6411_ok,t6412_ok,t6413_ok,t6414_ok,t6415_ok,t6416_ok,t6417_ok]
  decide +kernel
def t2415 : CertTree := (.dual 48 [(2,p 0x5cb4a0ba689e6962882),(1,p 0x5cb4a09a279a5922082),(2,p 0x5cb4a08a279a4922082),(3,p 0xb4a489e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t2415_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,2,0,3,4] [5] [] t2415 = true := by
  decide +kernel
def t2340 : CertTree := (.branch false t6300 [(2,t6301),(3,t6302),(4,t6303),(5,t6304),(6,t6305),(8,t6306),(10,t6307)])
theorem t2340_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,2,0,5,0] [] [] t2340 = true := by
  dsimp only [t2340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6300_ok,t6301_ok,t6302_ok,t6303_ok,t6304_ok,t6305_ok,t6306_ok,t6307_ok]
  decide +kernel
end Pure12L85
