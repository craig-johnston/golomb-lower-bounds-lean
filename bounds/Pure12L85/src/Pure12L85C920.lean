import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211222 : CertTree := (.conflictDup 4 7 8 10)
theorem t211222_ok : checkTreeNode 12 85 20 [1,5,10,8,9,11,2,12,19,3,4] [] [] t211222 = true := by
  decide +kernel
def t211221 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211221_ok : checkTreeNode 12 85 20 [1,5,10,8,9,11,2,12,0,3,4] [19] [] t211221 = true := by
  decide +kernel
def t211138 : CertTree := (.branch false t211221 [(8,t211222)])
theorem t211138_ok : checkTreeNode 12 85 19 [1,5,10,8,9,11,2,12,0,3,4] [] [] t211138 = true := by
  dsimp only [t211138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211221_ok,t211222_ok]
  decide +kernel
def t210948 : CertTree := (.advance 2 4 t211138)
theorem t210948_ok : checkTreeNode 12 85 18 [1,5,10,8,9,11,2,12,0,3,4] [] [] t210948 = true := by
  dsimp only [t210948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211138_ok]
  decide +kernel
def t210289 : CertTree := (.advance 3 5 t210948)
theorem t210289_ok : checkTreeNode 12 85 17 [1,5,10,8,9,11,2,12,0,3,4] [] [] t210289 = true := by
  dsimp only [t210289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210948_ok]
  decide +kernel
def t208557 : CertTree := (.conflictDup 3 7 7 11)
theorem t208557_ok : checkTreeNode 12 85 16 [1,5,14,8,10,11,2,15,9,3,4] [] [] t208557 = true := by
  decide +kernel
def t208556 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208556_ok : checkTreeNode 12 85 16 [1,5,14,8,10,11,2,0,9,3,4] [15] [] t208556 = true := by
  decide +kernel
def t208555 : CertTree := (.advance 0 3 t210289)
theorem t208555_ok : checkTreeNode 12 85 16 [1,5,10,8,9,11,2,12,0,3,4] [] [] t208555 = true := by
  dsimp only [t208555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210289_ok]
  decide +kernel
def t202615 : CertTree := (.conflictDup 6 8 8 11)
theorem t202615_ok : checkTreeNode 12 85 15 [1,5,0,10,8,11,2,14,9,3,4] [] [] t202615 = true := by
  decide +kernel
def t202614 : CertTree := (.conflictDup 1 3 4 6)
theorem t202614_ok : checkTreeNode 12 85 15 [1,5,14,10,8,11,2,0,9,3,4] [] [] t202614 = true := by
  decide +kernel
def t202613 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202613_ok : checkTreeNode 12 85 15 [1,5,0,10,8,11,2,0,9,3,4] [14] [] t202613 = true := by
  decide +kernel
def t202612 : CertTree := (.conflictDup 4 7 8 11)
theorem t202612_ok : checkTreeNode 12 85 15 [1,5,0,9,8,11,2,10,14,3,4] [] [] t202612 = true := by
  decide +kernel
def t202611 : CertTree := (.conflictDup 2 4 5 8)
theorem t202611_ok : checkTreeNode 12 85 15 [1,5,14,9,8,11,2,10,0,3,4] [] [] t202611 = true := by
  decide +kernel
def t202610 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202610_ok : checkTreeNode 12 85 15 [1,5,0,9,8,11,2,10,0,3,4] [14] [] t202610 = true := by
  decide +kernel
def t202609 : CertTree := (.conflictDup 3 5 8 10)
theorem t202609_ok : checkTreeNode 12 85 15 [1,5,0,9,8,10,2,11,14,3,4] [] [] t202609 = true := by
  decide +kernel
def t202608 : CertTree := (.conflictDup 2 4 5 8)
theorem t202608_ok : checkTreeNode 12 85 15 [1,5,14,9,8,10,2,11,0,3,4] [] [] t202608 = true := by
  decide +kernel
def t202607 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202607_ok : checkTreeNode 12 85 15 [1,5,0,9,8,10,2,11,0,3,4] [14] [] t202607 = true := by
  decide +kernel
def t202606 : CertTree := (.conflictDup 6 8 8 11)
theorem t202606_ok : checkTreeNode 12 85 15 [1,5,0,8,10,11,2,14,9,3,4] [] [] t202606 = true := by
  decide +kernel
def t202605 : CertTree := (.branch false t208556 [(7,t208557)])
theorem t202605_ok : checkTreeNode 12 85 15 [1,5,14,8,10,11,2,0,9,3,4] [] [] t202605 = true := by
  dsimp only [t202605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208556_ok,t208557_ok]
  decide +kernel
def t202604 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202604_ok : checkTreeNode 12 85 15 [1,5,0,8,10,11,2,0,9,3,4] [14] [] t202604 = true := by
  decide +kernel
def t202603 : CertTree := (.conflictDup 3 7 7 11)
theorem t202603_ok : checkTreeNode 12 85 15 [1,5,0,8,12,9,2,14,10,3,4] [] [] t202603 = true := by
  decide +kernel
def t202602 : CertTree := (.conflictDup 0 3 3 5)
theorem t202602_ok : checkTreeNode 12 85 15 [1,5,14,8,12,9,2,0,10,3,4] [] [] t202602 = true := by
  decide +kernel
def t202601 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202601_ok : checkTreeNode 12 85 15 [1,5,0,8,12,9,2,0,10,3,4] [14] [] t202601 = true := by
  decide +kernel
def t202600 : CertTree := (.conflictDup 3 5 8 10)
theorem t202600_ok : checkTreeNode 12 85 15 [1,5,0,8,9,11,2,10,14,3,4] [] [] t202600 = true := by
  decide +kernel
def t202599 : CertTree := (.conflictDup 2 4 4 7)
theorem t202599_ok : checkTreeNode 12 85 15 [1,5,14,8,9,11,2,10,0,3,4] [] [] t202599 = true := by
  decide +kernel
def t202598 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202598_ok : checkTreeNode 12 85 15 [1,5,0,8,9,11,2,10,0,3,4] [14] [] t202598 = true := by
  decide +kernel
def t202597 : CertTree := (.conflictDup 4 7 8 11)
theorem t202597_ok : checkTreeNode 12 85 15 [1,5,0,8,9,10,2,11,14,3,4] [] [] t202597 = true := by
  decide +kernel
def t202596 : CertTree := (.conflictDup 1 3 4 6)
theorem t202596_ok : checkTreeNode 12 85 15 [1,5,14,8,9,10,2,11,0,3,4] [] [] t202596 = true := by
  decide +kernel
def t202595 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202595_ok : checkTreeNode 12 85 15 [1,5,0,8,9,10,2,11,0,3,4] [14] [] t202595 = true := by
  decide +kernel
def t202594 : CertTree := (.advance 1 3 t208555)
theorem t202594_ok : checkTreeNode 12 85 15 [1,5,10,8,9,11,2,12,0,3,4] [] [] t202594 = true := by
  dsimp only [t202594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208555_ok]
  decide +kernel
def t189113 : CertTree := (.branch false t202613 [(2,t202614),(7,t202615)])
theorem t189113_ok : checkTreeNode 12 85 14 [1,5,0,10,8,11,2,0,9,3,4] [] [] t189113 = true := by
  dsimp only [t189113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202613_ok,t202614_ok,t202615_ok]
  decide +kernel
def t189112 : CertTree := (.conflictDup 4 7 8 11)
theorem t189112_ok : checkTreeNode 12 85 14 [1,5,0,0,8,10,2,9,13,3,4] [] [] t189112 = true := by
  decide +kernel
def t189111 : CertTree := (.conflictDup 3 5 5 8)
theorem t189111_ok : checkTreeNode 12 85 14 [1,5,0,13,8,10,2,9,0,3,4] [] [] t189111 = true := by
  decide +kernel
def t189110 : CertTree := (.conflictDup 1 3 4 6)
theorem t189110_ok : checkTreeNode 12 85 14 [1,5,13,0,8,10,2,9,0,3,4] [] [] t189110 = true := by
  decide +kernel
def t189109 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t189109_ok : checkTreeNode 12 85 14 [1,5,0,0,8,10,2,9,0,3,4] [13] [] t189109 = true := by
  decide +kernel
def t189108 : CertTree := (.conflictDup 5 7 8 10)
theorem t189108_ok : checkTreeNode 12 85 14 [1,5,0,10,8,13,2,9,12,3,4] [] [] t189108 = true := by
  decide +kernel
def t189107 : CertTree := (.conflictDup 0 3 8 11)
theorem t189107_ok : checkTreeNode 12 85 14 [1,5,13,10,8,0,2,9,12,3,4] [] [] t189107 = true := by
  decide +kernel
def t189106 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189106_ok : checkTreeNode 12 85 14 [1,5,0,10,8,0,2,9,12,3,4] [13] [] t189106 = true := by
  decide +kernel
def t189105 : CertTree := (.conflictDup 4 6 8 11)
theorem t189105_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,2,9,13,3,4] [] [] t189105 = true := by
  decide +kernel
def t189104 : CertTree := (.conflictDup 2 4 5 8)
theorem t189104_ok : checkTreeNode 12 85 14 [1,5,13,10,8,12,2,9,0,3,4] [] [] t189104 = true := by
  decide +kernel
def t189103 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189103_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,2,9,0,3,4] [13] [] t189103 = true := by
  decide +kernel
def t189102 : CertTree := (.conflictDup 4 6 8 11)
theorem t189102_ok : checkTreeNode 12 85 14 [1,5,10,0,8,12,2,9,13,3,4] [] [] t189102 = true := by
  decide +kernel
def t189101 : CertTree := (.conflictDup 2 4 5 8)
theorem t189101_ok : checkTreeNode 12 85 14 [1,5,10,13,8,12,2,9,0,3,4] [] [] t189101 = true := by
  decide +kernel
def t189100 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189100_ok : checkTreeNode 12 85 14 [1,5,10,0,8,12,2,9,0,3,4] [13] [] t189100 = true := by
  decide +kernel
def t189099 : CertTree := (.conflictDup 3 5 8 11)
theorem t189099_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,2,9,13,3,4] [] [] t189099 = true := by
  decide +kernel
def t189098 : CertTree := (.conflictDup 1 3 5 7)
theorem t189098_ok : checkTreeNode 12 85 14 [1,5,10,12,8,13,2,9,0,3,4] [] [] t189098 = true := by
  decide +kernel
def t189097 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189097_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,2,9,0,3,4] [13] [] t189097 = true := by
  decide +kernel
def t189096 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t189096_ok : checkTreeNode 12 85 14 [1,5,0,0,8,9,2,10,13,3,4] [] [] t189096 = true := by
  decide +kernel
def t189095 : CertTree := (.conflictDup 3 5 5 8)
theorem t189095_ok : checkTreeNode 12 85 14 [1,5,0,13,8,9,2,10,0,3,4] [] [] t189095 = true := by
  decide +kernel
def t189094 : CertTree := (.conflictDup 0 3 4 7)
theorem t189094_ok : checkTreeNode 12 85 14 [1,5,13,0,8,9,2,10,0,3,4] [] [] t189094 = true := by
  decide +kernel
def t189093 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t189093_ok : checkTreeNode 12 85 14 [1,5,0,0,8,9,2,10,0,3,4] [13] [] t189093 = true := by
  decide +kernel
def t189092 : CertTree := (.conflictDup 3 6 6 9)
theorem t189092_ok : checkTreeNode 12 85 14 [1,5,0,10,8,9,2,12,13,3,4] [] [] t189092 = true := by
  decide +kernel
def t189091 : CertTree := (.conflictDup 2 4 5 8)
theorem t189091_ok : checkTreeNode 12 85 14 [1,5,13,10,8,9,2,12,0,3,4] [] [] t189091 = true := by
  decide +kernel
def t189090 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189090_ok : checkTreeNode 12 85 14 [1,5,0,10,8,9,2,12,0,3,4] [13] [] t189090 = true := by
  decide +kernel
def t189089 : CertTree := (.conflictDup 4 6 7 9)
theorem t189089_ok : checkTreeNode 12 85 14 [1,5,0,9,8,13,2,10,11,3,4] [] [] t189089 = true := by
  decide +kernel
def t189088 : CertTree := (.conflictDup 1 3 8 11)
theorem t189088_ok : checkTreeNode 12 85 14 [1,5,13,9,8,0,2,10,11,3,4] [] [] t189088 = true := by
  decide +kernel
def t189087 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189087_ok : checkTreeNode 12 85 14 [1,5,0,9,8,0,2,10,11,3,4] [13] [] t189087 = true := by
  decide +kernel
def t189086 : CertTree := (.branch false t202610 [(2,t202611),(8,t202612)])
theorem t189086_ok : checkTreeNode 12 85 14 [1,5,0,9,8,11,2,10,0,3,4] [] [] t189086 = true := by
  dsimp only [t189086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202610_ok,t202611_ok,t202612_ok]
  decide +kernel
def t189085 : CertTree := (.branch false t202607 [(2,t202608),(8,t202609)])
theorem t189085_ok : checkTreeNode 12 85 14 [1,5,0,9,8,10,2,11,0,3,4] [] [] t189085 = true := by
  dsimp only [t189085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202607_ok,t202608_ok,t202609_ok]
  decide +kernel
def t189084 : CertTree := (.conflictDup 2 4 8 11)
theorem t189084_ok : checkTreeNode 12 85 14 [1,5,9,11,8,0,2,10,13,3,4] [] [] t189084 = true := by
  decide +kernel
def t189083 : CertTree := (.conflictDup 1 4 5 8)
theorem t189083_ok : checkTreeNode 12 85 14 [1,5,9,11,8,13,2,10,0,3,4] [] [] t189083 = true := by
  decide +kernel
def t189082 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189082_ok : checkTreeNode 12 85 14 [1,5,9,11,8,0,2,10,0,3,4] [13] [] t189082 = true := by
  decide +kernel
def t189081 : CertTree := (.branch false t202604 [(2,t202605),(7,t202606)])
theorem t189081_ok : checkTreeNode 12 85 14 [1,5,0,8,10,11,2,0,9,3,4] [] [] t189081 = true := by
  dsimp only [t189081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202604_ok,t202605_ok,t202606_ok]
  decide +kernel
def t189080 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t189080_ok : checkTreeNode 12 85 14 [1,5,0,8,0,10,2,9,13,3,4] [] [] t189080 = true := by
  decide +kernel
def t189079 : CertTree := (.conflictDup 3 5 5 8)
theorem t189079_ok : checkTreeNode 12 85 14 [1,5,0,8,13,10,2,9,0,3,4] [] [] t189079 = true := by
  decide +kernel
def t189078 : CertTree := (.conflictDup 2 4 5 8)
theorem t189078_ok : checkTreeNode 12 85 14 [1,5,13,8,0,10,2,9,0,3,4] [] [] t189078 = true := by
  decide +kernel
def t189077 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189077_ok : checkTreeNode 12 85 14 [1,5,0,8,0,10,2,9,0,3,4] [13] [] t189077 = true := by
  decide +kernel
def t189076 : CertTree := (.conflictDup 4 6 7 9)
theorem t189076_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,2,9,13,3,4] [] [] t189076 = true := by
  decide +kernel
def t189075 : CertTree := (.conflictDup 1 3 3 5)
theorem t189075_ok : checkTreeNode 12 85 14 [1,5,13,8,10,12,2,9,0,3,4] [] [] t189075 = true := by
  decide +kernel
def t189074 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189074_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,2,9,0,3,4] [13] [] t189074 = true := by
  decide +kernel
def t189073 : CertTree := (.conflictDup 3 5 8 11)
theorem t189073_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,2,9,13,3,4] [] [] t189073 = true := by
  decide +kernel
def t189072 : CertTree := (.conflictDup 0 4 5 8)
theorem t189072_ok : checkTreeNode 12 85 14 [1,5,10,8,12,13,2,9,0,3,4] [] [] t189072 = true := by
  decide +kernel
def t189071 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189071_ok : checkTreeNode 12 85 14 [1,5,10,8,12,0,2,9,0,3,4] [13] [] t189071 = true := by
  decide +kernel
def t189070 : CertTree := (.branch false t202601 [(2,t202602),(7,t202603)])
theorem t189070_ok : checkTreeNode 12 85 14 [1,5,0,8,12,9,2,0,10,3,4] [] [] t189070 = true := by
  dsimp only [t189070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202601_ok,t202602_ok,t202603_ok]
  decide +kernel
def t189069 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t189069_ok : checkTreeNode 12 85 14 [1,5,0,8,0,9,2,10,13,3,4] [] [] t189069 = true := by
  decide +kernel
def t189068 : CertTree := (.conflictDup 3 5 5 8)
theorem t189068_ok : checkTreeNode 12 85 14 [1,5,0,8,13,9,2,10,0,3,4] [] [] t189068 = true := by
  decide +kernel
def t189067 : CertTree := (.conflictDup 2 4 5 8)
theorem t189067_ok : checkTreeNode 12 85 14 [1,5,13,8,0,9,2,10,0,3,4] [] [] t189067 = true := by
  decide +kernel
def t189066 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189066_ok : checkTreeNode 12 85 14 [1,5,0,8,0,9,2,10,0,3,4] [13] [] t189066 = true := by
  decide +kernel
def t189065 : CertTree := (.conflictDup 3 6 6 9)
theorem t189065_ok : checkTreeNode 12 85 14 [1,5,0,8,10,9,2,12,13,3,4] [] [] t189065 = true := by
  decide +kernel
def t189064 : CertTree := (.conflictDup 2 4 4 7)
theorem t189064_ok : checkTreeNode 12 85 14 [1,5,13,8,10,9,2,12,0,3,4] [] [] t189064 = true := by
  decide +kernel
def t189063 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189063_ok : checkTreeNode 12 85 14 [1,5,0,8,10,9,2,12,0,3,4] [13] [] t189063 = true := by
  decide +kernel
def t189062 : CertTree := (.branch false t202598 [(2,t202599),(8,t202600)])
theorem t189062_ok : checkTreeNode 12 85 14 [1,5,0,8,9,11,2,10,0,3,4] [] [] t189062 = true := by
  dsimp only [t189062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202598_ok,t202599_ok,t202600_ok]
  decide +kernel
def t189061 : CertTree := (.conflictDup 3 6 7 10)
theorem t189061_ok : checkTreeNode 12 85 14 [1,5,0,8,9,10,2,13,11,3,4] [] [] t189061 = true := by
  decide +kernel
def t189060 : CertTree := (.conflictDup 1 3 8 11)
theorem t189060_ok : checkTreeNode 12 85 14 [1,5,13,8,9,10,2,0,11,3,4] [] [] t189060 = true := by
  decide +kernel
def t189059 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189059_ok : checkTreeNode 12 85 14 [1,5,0,8,9,10,2,0,11,3,4] [13] [] t189059 = true := by
  decide +kernel
def t189058 : CertTree := (.branch false t202595 [(2,t202596),(8,t202597)])
theorem t189058_ok : checkTreeNode 12 85 14 [1,5,0,8,9,10,2,11,0,3,4] [] [] t189058 = true := by
  dsimp only [t189058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202595_ok,t202596_ok,t202597_ok]
  decide +kernel
def t189057 : CertTree := (.advance 6 8 t202594)
theorem t189057_ok : checkTreeNode 12 85 14 [1,5,10,8,9,11,2,12,0,3,4] [] [] t189057 = true := by
  dsimp only [t189057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202594_ok]
  decide +kernel
def t189056 : CertTree := (.conflictDup 0 4 7 9)
theorem t189056_ok : checkTreeNode 12 85 14 [1,5,9,8,11,0,2,10,13,3,4] [] [] t189056 = true := by
  decide +kernel
def t189055 : CertTree := (.conflictDup 0 3 5 7)
theorem t189055_ok : checkTreeNode 12 85 14 [1,5,9,8,11,13,2,10,0,3,4] [] [] t189055 = true := by
  decide +kernel
def t189054 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189054_ok : checkTreeNode 12 85 14 [1,5,9,8,11,0,2,10,0,3,4] [13] [] t189054 = true := by
  decide +kernel
def t162553 : CertTree := (.advance 5 7 t189113)
theorem t162553_ok : checkTreeNode 12 85 13 [1,5,0,10,8,11,2,0,9,3,4] [] [] t162553 = true := by
  dsimp only [t162553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189113_ok]
  decide +kernel
def t162552 : CertTree := (.branch false t189109 [(2,t189110),(3,t189111),(8,t189112)])
theorem t162552_ok : checkTreeNode 12 85 13 [1,5,0,0,8,10,2,9,0,3,4] [] [] t162552 = true := by
  dsimp only [t162552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189109_ok,t189110_ok,t189111_ok,t189112_ok]
  decide +kernel
def t162551 : CertTree := (.branch false t189106 [(2,t189107),(5,t189108)])
theorem t162551_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,2,9,12,3,4] [] [] t162551 = true := by
  dsimp only [t162551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189106_ok,t189107_ok,t189108_ok]
  decide +kernel
def t162550 : CertTree := (.branch false t189103 [(2,t189104),(8,t189105)])
theorem t162550_ok : checkTreeNode 12 85 13 [1,5,0,10,8,12,2,9,0,3,4] [] [] t162550 = true := by
  dsimp only [t162550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189103_ok,t189104_ok,t189105_ok]
  decide +kernel
def t162549 : CertTree := (.conflictDup 0 3 3 5)
theorem t162549_ok : checkTreeNode 12 85 13 [1,5,12,10,8,0,2,9,0,3,4] [] [] t162549 = true := by
  decide +kernel
def t162548 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t162548_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,2,9,0,3,4] [12] [] t162548 = true := by
  decide +kernel
def t162547 : CertTree := (.conflictDup 1 3 8 10)
theorem t162547_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,2,9,12,3,4] [] [] t162547 = true := by
  decide +kernel
def t162546 : CertTree := (.branch false t189100 [(3,t189101),(8,t189102)])
theorem t162546_ok : checkTreeNode 12 85 13 [1,5,10,0,8,12,2,9,0,3,4] [] [] t162546 = true := by
  dsimp only [t162546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189100_ok,t189101_ok,t189102_ok]
  decide +kernel
def t162545 : CertTree := (.branch false t189097 [(5,t189098),(8,t189099)])
theorem t162545_ok : checkTreeNode 12 85 13 [1,5,10,12,8,0,2,9,0,3,4] [] [] t162545 = true := by
  dsimp only [t162545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189097_ok,t189098_ok,t189099_ok]
  decide +kernel
def t162544 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162544_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,2,9,0,3,4] [12] [] t162544 = true := by
  decide +kernel
def t162543 : CertTree := (.branch false t189093 [(2,t189094),(3,t189095),(8,t189096)])
theorem t162543_ok : checkTreeNode 12 85 13 [1,5,0,0,8,9,2,10,0,3,4] [] [] t162543 = true := by
  dsimp only [t162543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189093_ok,t189094_ok,t189095_ok,t189096_ok]
  decide +kernel
def t162542 : CertTree := (.conflictDup 4 7 8 11)
theorem t162542_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,2,0,12,3,4] [] [] t162542 = true := by
  decide +kernel
def t162541 : CertTree := (.branch false t189090 [(2,t189091),(8,t189092)])
theorem t162541_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,2,12,0,3,4] [] [] t162541 = true := by
  dsimp only [t162541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189090_ok,t189091_ok,t189092_ok]
  decide +kernel
def t162540 : CertTree := (.conflictDup 1 3 4 6)
theorem t162540_ok : checkTreeNode 12 85 13 [1,5,12,10,8,9,2,0,0,3,4] [] [] t162540 = true := by
  decide +kernel
def t162539 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162539_ok : checkTreeNode 12 85 13 [1,5,0,10,8,9,2,0,0,3,4] [12] [] t162539 = true := by
  decide +kernel
def t162538 : CertTree := (.branch false t189087 [(2,t189088),(5,t189089)])
theorem t162538_ok : checkTreeNode 12 85 13 [1,5,0,9,8,0,2,10,11,3,4] [] [] t162538 = true := by
  dsimp only [t162538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189087_ok,t189088_ok,t189089_ok]
  decide +kernel
def t162537 : CertTree := (.advance 5 7 t189086)
theorem t162537_ok : checkTreeNode 12 85 13 [1,5,0,9,8,11,2,10,0,3,4] [] [] t162537 = true := by
  dsimp only [t162537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189086_ok]
  decide +kernel
def t162536 : CertTree := (.advance 6 8 t189085)
theorem t162536_ok : checkTreeNode 12 85 13 [1,5,0,9,8,10,2,11,0,3,4] [] [] t162536 = true := by
  dsimp only [t162536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189085_ok]
  decide +kernel
def t162535 : CertTree := (.conflictDup 6 8 8 10)
theorem t162535_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,2,12,11,3,4] [] [] t162535 = true := by
  decide +kernel
def t162534 : CertTree := (.conflictDup 5 7 8 10)
theorem t162534_ok : checkTreeNode 12 85 13 [1,5,10,9,8,12,2,0,11,3,4] [] [] t162534 = true := by
  decide +kernel
def t162533 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t162533_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,2,0,11,3,4] [12] [] t162533 = true := by
  decide +kernel
def t162532 : CertTree := (.conflictDup 2 4 8 11)
theorem t162532_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,2,11,12,3,4] [] [] t162532 = true := by
  decide +kernel
def t162531 : CertTree := (.conflictDup 0 4 5 8)
theorem t162531_ok : checkTreeNode 12 85 13 [1,5,10,9,8,12,2,11,0,3,4] [] [] t162531 = true := by
  decide +kernel
def t162530 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t162530_ok : checkTreeNode 12 85 13 [1,5,10,9,8,0,2,11,0,3,4] [12] [] t162530 = true := by
  decide +kernel
def t162529 : CertTree := (.branch false t189082 [(5,t189083),(8,t189084)])
theorem t162529_ok : checkTreeNode 12 85 13 [1,5,9,11,8,0,2,10,0,3,4] [] [] t162529 = true := by
  dsimp only [t162529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189082_ok,t189083_ok,t189084_ok]
  decide +kernel
def t162528 : CertTree := (.conflictDup 2 4 8 11)
theorem t162528_ok : checkTreeNode 12 85 13 [1,5,9,10,8,0,2,11,12,3,4] [] [] t162528 = true := by
  decide +kernel
def t162527 : CertTree := (.conflictDup 0 4 5 8)
theorem t162527_ok : checkTreeNode 12 85 13 [1,5,9,10,8,12,2,11,0,3,4] [] [] t162527 = true := by
  decide +kernel
def t162526 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t162526_ok : checkTreeNode 12 85 13 [1,5,9,10,8,0,2,11,0,3,4] [12] [] t162526 = true := by
  decide +kernel
def t162525 : CertTree := (.advance 5 7 t189081)
theorem t162525_ok : checkTreeNode 12 85 13 [1,5,0,8,10,11,2,0,9,3,4] [] [] t162525 = true := by
  dsimp only [t162525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189081_ok]
  decide +kernel
def t162524 : CertTree := (.branch false t189077 [(2,t189078),(4,t189079),(8,t189080)])
theorem t162524_ok : checkTreeNode 12 85 13 [1,5,0,8,0,10,2,9,0,3,4] [] [] t162524 = true := by
  dsimp only [t162524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189077_ok,t189078_ok,t189079_ok,t189080_ok]
  decide +kernel
def t162523 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t162523_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,2,9,12,3,4] [] [] t162523 = true := by
  decide +kernel
def t162522 : CertTree := (.branch false t189074 [(2,t189075),(8,t189076)])
theorem t162522_ok : checkTreeNode 12 85 13 [1,5,0,8,10,12,2,9,0,3,4] [] [] t162522 = true := by
  dsimp only [t162522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189074_ok,t189075_ok,t189076_ok]
  decide +kernel
def t162521 : CertTree := (.conflictDup 0 3 3 5)
theorem t162521_ok : checkTreeNode 12 85 13 [1,5,12,8,10,0,2,9,0,3,4] [] [] t162521 = true := by
  decide +kernel
def t162520 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t162520_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,2,9,0,3,4] [12] [] t162520 = true := by
  decide +kernel
def t162519 : CertTree := (.conflictDup 1 3 8 10)
theorem t162519_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,2,9,12,3,4] [] [] t162519 = true := by
  decide +kernel
def t162518 : CertTree := (.conflictDup 1 4 5 8)
theorem t162518_ok : checkTreeNode 12 85 13 [1,5,10,8,0,12,2,9,0,3,4] [] [] t162518 = true := by
  decide +kernel
def t162517 : CertTree := (.branch false t189071 [(5,t189072),(8,t189073)])
theorem t162517_ok : checkTreeNode 12 85 13 [1,5,10,8,12,0,2,9,0,3,4] [] [] t162517 = true := by
  dsimp only [t162517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189071_ok,t189072_ok,t189073_ok]
  decide +kernel
def t162516 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t162516_ok : checkTreeNode 12 85 13 [1,5,10,8,0,0,2,9,0,3,4] [12] [] t162516 = true := by
  decide +kernel
def t162515 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t162515_ok : checkTreeNode 12 85 13 [1,5,0,8,0,9,2,12,10,3,4] [] [] t162515 = true := by
  decide +kernel
def t162514 : CertTree := (.advance 8 10 t189070)
theorem t162514_ok : checkTreeNode 12 85 13 [1,5,0,8,12,9,2,0,10,3,4] [] [] t162514 = true := by
  dsimp only [t162514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189070_ok]
  decide +kernel
def t162513 : CertTree := (.conflictDup 1 3 8 11)
theorem t162513_ok : checkTreeNode 12 85 13 [1,5,12,8,0,9,2,0,10,3,4] [] [] t162513 = true := by
  decide +kernel
def t162512 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162512_ok : checkTreeNode 12 85 13 [1,5,0,8,0,9,2,0,10,3,4] [12] [] t162512 = true := by
  decide +kernel
def t162511 : CertTree := (.branch false t189066 [(2,t189067),(4,t189068),(8,t189069)])
theorem t162511_ok : checkTreeNode 12 85 13 [1,5,0,8,0,9,2,10,0,3,4] [] [] t162511 = true := by
  dsimp only [t162511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189066_ok,t189067_ok,t189068_ok,t189069_ok]
  decide +kernel
def t162510 : CertTree := (.conflictDup 4 6 8 11)
theorem t162510_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,2,0,12,3,4] [] [] t162510 = true := by
  decide +kernel
def t162509 : CertTree := (.branch false t189063 [(2,t189064),(8,t189065)])
theorem t162509_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,2,12,0,3,4] [] [] t162509 = true := by
  dsimp only [t162509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189063_ok,t189064_ok,t189065_ok]
  decide +kernel
def t162508 : CertTree := (.conflictDup 0 3 3 5)
theorem t162508_ok : checkTreeNode 12 85 13 [1,5,12,8,10,9,2,0,0,3,4] [] [] t162508 = true := by
  decide +kernel
def t162507 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162507_ok : checkTreeNode 12 85 13 [1,5,0,8,10,9,2,0,0,3,4] [12] [] t162507 = true := by
  decide +kernel
def t162506 : CertTree := (.conflictDup 1 3 8 10)
theorem t162506_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,2,0,12,3,4] [] [] t162506 = true := by
  decide +kernel
def t162505 : CertTree := (.conflictDup 1 4 5 8)
theorem t162505_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,2,12,0,3,4] [] [] t162505 = true := by
  decide +kernel
def t162504 : CertTree := (.conflictDup 1 4 4 7)
theorem t162504_ok : checkTreeNode 12 85 13 [1,5,10,8,12,9,2,0,0,3,4] [] [] t162504 = true := by
  decide +kernel
def t162503 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162503_ok : checkTreeNode 12 85 13 [1,5,10,8,0,9,2,0,0,3,4] [12] [] t162503 = true := by
  decide +kernel
def t162502 : CertTree := (.advance 5 7 t189062)
theorem t162502_ok : checkTreeNode 12 85 13 [1,5,0,8,9,11,2,10,0,3,4] [] [] t162502 = true := by
  dsimp only [t162502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189062_ok]
  decide +kernel
def t162501 : CertTree := (.branch false t189059 [(2,t189060),(7,t189061)])
theorem t162501_ok : checkTreeNode 12 85 13 [1,5,0,8,9,10,2,0,11,3,4] [] [] t162501 = true := by
  dsimp only [t162501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189059_ok,t189060_ok,t189061_ok]
  decide +kernel
def t162500 : CertTree := (.advance 6 8 t189058)
theorem t162500_ok : checkTreeNode 12 85 13 [1,5,0,8,9,10,2,11,0,3,4] [] [] t162500 = true := by
  dsimp only [t162500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189058_ok]
  decide +kernel
def t162499 : CertTree := (.conflictDup 1 3 8 10)
theorem t162499_ok : checkTreeNode 12 85 13 [1,5,10,8,9,0,2,11,12,3,4] [] [] t162499 = true := by
  decide +kernel
def t162498 : CertTree := (.conflictDup 1 4 4 7)
theorem t162498_ok : checkTreeNode 12 85 13 [1,5,10,8,9,12,2,11,0,3,4] [] [] t162498 = true := by
  decide +kernel
def t162497 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t162497_ok : checkTreeNode 12 85 13 [1,5,10,8,9,0,2,11,0,3,4] [12] [] t162497 = true := by
  decide +kernel
def t162496 : CertTree := (.conflictDup 1 3 8 10)
theorem t162496_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,2,0,12,3,4] [] [] t162496 = true := by
  decide +kernel
def t162495 : CertTree := (.advance 5 7 t189057)
theorem t162495_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,2,12,0,3,4] [] [] t162495 = true := by
  dsimp only [t162495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189057_ok]
  decide +kernel
def t162494 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t162494_ok : checkTreeNode 12 85 13 [1,5,10,8,9,11,2,0,0,3,4] [12] [] t162494 = true := by
  decide +kernel
def t162493 : CertTree := (.branch false t189054 [(5,t189055),(8,t189056)])
theorem t162493_ok : checkTreeNode 12 85 13 [1,5,9,8,11,0,2,10,0,3,4] [] [] t162493 = true := by
  dsimp only [t162493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189054_ok,t189055_ok,t189056_ok]
  decide +kernel
def t162492 : CertTree := (.conflictDup 0 3 8 10)
theorem t162492_ok : checkTreeNode 12 85 13 [1,5,9,8,10,0,2,11,12,3,4] [] [] t162492 = true := by
  decide +kernel
def t162491 : CertTree := (.conflictDup 1 3 5 7)
theorem t162491_ok : checkTreeNode 12 85 13 [1,5,9,8,10,12,2,11,0,3,4] [] [] t162491 = true := by
  decide +kernel
def t162490 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t162490_ok : checkTreeNode 12 85 13 [1,5,9,8,10,0,2,11,0,3,4] [12] [] t162490 = true := by
  decide +kernel
def t124613 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t124613_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,2,11,9,3,4] [] [] t124613 = true := by
  decide +kernel
def t124612 : CertTree := (.advance 8 10 t162553)
theorem t124612_ok : checkTreeNode 12 85 12 [1,5,0,10,8,11,2,0,9,3,4] [] [] t124612 = true := by
  dsimp only [t124612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162553_ok]
  decide +kernel
def t124611 : CertTree := (.conflictDup 1 3 8 11)
theorem t124611_ok : checkTreeNode 12 85 12 [1,5,11,10,8,0,2,0,9,3,4] [] [] t124611 = true := by
  decide +kernel
def t124610 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124610_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,2,0,9,3,4] [11] [] t124610 = true := by
  decide +kernel
def t124609 : CertTree := (.advance 5 7 t162552)
theorem t124609_ok : checkTreeNode 12 85 12 [1,5,0,0,8,10,2,9,0,3,4] [] [] t124609 = true := by
  dsimp only [t124609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162552_ok]
  decide +kernel
def t124608 : CertTree := (.branch false t162548 [(2,t162549),(5,t162550),(8,t162551)])
theorem t124608_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,2,9,0,3,4] [] [] t124608 = true := by
  dsimp only [t124608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162548_ok,t162549_ok,t162550_ok,t162551_ok]
  decide +kernel
def t124607 : CertTree := (.branch false t162544 [(3,t162545),(5,t162546),(8,t162547)])
theorem t124607_ok : checkTreeNode 12 85 12 [1,5,10,0,8,0,2,9,0,3,4] [] [] t124607 = true := by
  dsimp only [t124607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162544_ok,t162545_ok,t162546_ok,t162547_ok]
  decide +kernel
def t124606 : CertTree := (.advance 6 8 t162543)
theorem t124606_ok : checkTreeNode 12 85 12 [1,5,0,0,8,9,2,10,0,3,4] [] [] t124606 = true := by
  dsimp only [t124606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162543_ok]
  decide +kernel
def t124605 : CertTree := (.branch false t162539 [(2,t162540),(7,t162541),(8,t162542)])
theorem t124605_ok : checkTreeNode 12 85 12 [1,5,0,10,8,9,2,0,0,3,4] [] [] t124605 = true := by
  dsimp only [t124605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162539_ok,t162540_ok,t162541_ok,t162542_ok]
  decide +kernel
def t124604 : CertTree := (.advance 6 8 t162538)
theorem t124604_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,2,10,11,3,4] [] [] t124604 = true := by
  dsimp only [t124604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162538_ok]
  decide +kernel
def t124603 : CertTree := (.advance 6 8 t162537)
theorem t124603_ok : checkTreeNode 12 85 12 [1,5,0,9,8,11,2,10,0,3,4] [] [] t124603 = true := by
  dsimp only [t124603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162537_ok]
  decide +kernel
def t124602 : CertTree := (.conflictDup 0 3 3 5)
theorem t124602_ok : checkTreeNode 12 85 12 [1,5,11,9,8,0,2,10,0,3,4] [] [] t124602 = true := by
  decide +kernel
def t124601 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t124601_ok : checkTreeNode 12 85 12 [1,5,0,9,8,0,2,10,0,3,4] [11] [] t124601 = true := by
  decide +kernel
def t124600 : CertTree := (.conflictDup 4 6 8 11)
theorem t124600_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,2,0,11,3,4] [] [] t124600 = true := by
  decide +kernel
def t124599 : CertTree := (.advance 5 7 t162536)
theorem t124599_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,2,11,0,3,4] [] [] t124599 = true := by
  dsimp only [t124599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162536_ok]
  decide +kernel
def t124598 : CertTree := (.conflictDup 2 4 4 7)
theorem t124598_ok : checkTreeNode 12 85 12 [1,5,11,9,8,10,2,0,0,3,4] [] [] t124598 = true := by
  decide +kernel
def t124597 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t124597_ok : checkTreeNode 12 85 12 [1,5,0,9,8,10,2,0,0,3,4] [11] [] t124597 = true := by
  decide +kernel
def t124596 : CertTree := (.branch false t162533 [(5,t162534),(7,t162535)])
theorem t124596_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,2,0,11,3,4] [] [] t124596 = true := by
  dsimp only [t124596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162533_ok,t162534_ok,t162535_ok]
  decide +kernel
def t124595 : CertTree := (.branch false t162530 [(5,t162531),(8,t162532)])
theorem t124595_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,2,11,0,3,4] [] [] t124595 = true := by
  dsimp only [t124595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162530_ok,t162531_ok,t162532_ok]
  decide +kernel
def t124594 : CertTree := (.conflictDup 2 4 4 6)
theorem t124594_ok : checkTreeNode 12 85 12 [1,5,10,9,8,11,2,0,0,3,4] [] [] t124594 = true := by
  decide +kernel
def t124593 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t124593_ok : checkTreeNode 12 85 12 [1,5,10,9,8,0,2,0,0,3,4] [11] [] t124593 = true := by
  decide +kernel
def t124592 : CertTree := (.conflictDup 6 8 8 10)
theorem t124592_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,2,11,10,3,4] [] [] t124592 = true := by
  decide +kernel
def t124591 : CertTree := (.conflictDup 5 7 8 10)
theorem t124591_ok : checkTreeNode 12 85 12 [1,5,9,0,8,11,2,0,10,3,4] [] [] t124591 = true := by
  decide +kernel
def t124590 : CertTree := (.dual 2 [(1,p 0x44841c398c)] [])
theorem t124590_ok : checkTreeNode 12 85 12 [1,5,9,11,8,0,2,0,10,3,4] [] [] t124590 = true := by
  decide +kernel
def t124589 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124589_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,2,0,10,3,4] [11] [] t124589 = true := by
  decide +kernel
def t124588 : CertTree := (.conflictDup 1 3 8 10)
theorem t124588_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,2,10,11,3,4] [] [] t124588 = true := by
  decide +kernel
def t124587 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t124587_ok : checkTreeNode 12 85 12 [1,5,9,0,8,11,2,10,0,3,4] [] [] t124587 = true := by
  decide +kernel
def t124586 : CertTree := (.advance 6 8 t162529)
theorem t124586_ok : checkTreeNode 12 85 12 [1,5,9,11,8,0,2,10,0,3,4] [] [] t124586 = true := by
  dsimp only [t124586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162529_ok]
  decide +kernel
def t124585 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t124585_ok : checkTreeNode 12 85 12 [1,5,9,0,8,0,2,10,0,3,4] [11] [] t124585 = true := by
  decide +kernel
def t124584 : CertTree := (.conflictDup 4 6 8 11)
theorem t124584_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,2,0,11,3,4] [] [] t124584 = true := by
  decide +kernel
def t124583 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t124583_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,2,11,0,3,4] [] [] t124583 = true := by
  decide +kernel
def t124582 : CertTree := (.conflictDup 2 4 4 7)
theorem t124582_ok : checkTreeNode 12 85 12 [1,5,9,11,8,10,2,0,0,3,4] [] [] t124582 = true := by
  decide +kernel
def t124581 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t124581_ok : checkTreeNode 12 85 12 [1,5,9,0,8,10,2,0,0,3,4] [11] [] t124581 = true := by
  decide +kernel
def t124580 : CertTree := (.conflictDup 3 5 8 11)
theorem t124580_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,2,0,11,3,4] [] [] t124580 = true := by
  decide +kernel
def t124579 : CertTree := (.branch false t162526 [(5,t162527),(8,t162528)])
theorem t124579_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,2,11,0,3,4] [] [] t124579 = true := by
  dsimp only [t124579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162526_ok,t162527_ok,t162528_ok]
  decide +kernel
def t124578 : CertTree := (.conflictDup 2 4 4 6)
theorem t124578_ok : checkTreeNode 12 85 12 [1,5,9,10,8,11,2,0,0,3,4] [] [] t124578 = true := by
  decide +kernel
def t124577 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t124577_ok : checkTreeNode 12 85 12 [1,5,9,10,8,0,2,0,0,3,4] [11] [] t124577 = true := by
  decide +kernel
def t124576 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t124576_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,2,11,9,3,4] [] [] t124576 = true := by
  decide +kernel
def t124575 : CertTree := (.advance 8 10 t162525)
theorem t124575_ok : checkTreeNode 12 85 12 [1,5,0,8,10,11,2,0,9,3,4] [] [] t124575 = true := by
  dsimp only [t124575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162525_ok]
  decide +kernel
def t124574 : CertTree := (.conflictDup 1 3 8 11)
theorem t124574_ok : checkTreeNode 12 85 12 [1,5,11,8,10,0,2,0,9,3,4] [] [] t124574 = true := by
  decide +kernel
def t124573 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124573_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,2,0,9,3,4] [11] [] t124573 = true := by
  decide +kernel
def t124572 : CertTree := (.advance 5 7 t162524)
theorem t124572_ok : checkTreeNode 12 85 12 [1,5,0,8,0,10,2,9,0,3,4] [] [] t124572 = true := by
  dsimp only [t124572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162524_ok]
  decide +kernel
def t124571 : CertTree := (.branch false t162520 [(2,t162521),(5,t162522),(8,t162523)])
theorem t124571_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,2,9,0,3,4] [] [] t124571 = true := by
  dsimp only [t124571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162520_ok,t162521_ok,t162522_ok,t162523_ok]
  decide +kernel
def t124570 : CertTree := (.branch false t162516 [(4,t162517),(5,t162518),(8,t162519)])
theorem t124570_ok : checkTreeNode 12 85 12 [1,5,10,8,0,0,2,9,0,3,4] [] [] t124570 = true := by
  dsimp only [t124570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162516_ok,t162517_ok,t162518_ok,t162519_ok]
  decide +kernel
def t124569 : CertTree := (.branch false t162512 [(2,t162513),(4,t162514),(7,t162515)])
theorem t124569_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,2,0,10,3,4] [] [] t124569 = true := by
  dsimp only [t124569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162512_ok,t162513_ok,t162514_ok,t162515_ok]
  decide +kernel
def t124568 : CertTree := (.advance 6 8 t162511)
theorem t124568_ok : checkTreeNode 12 85 12 [1,5,0,8,0,9,2,10,0,3,4] [] [] t124568 = true := by
  dsimp only [t124568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162511_ok]
  decide +kernel
def t124567 : CertTree := (.branch false t162507 [(2,t162508),(7,t162509),(8,t162510)])
theorem t124567_ok : checkTreeNode 12 85 12 [1,5,0,8,10,9,2,0,0,3,4] [] [] t124567 = true := by
  dsimp only [t124567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162507_ok,t162508_ok,t162509_ok,t162510_ok]
  decide +kernel
def t124566 : CertTree := (.branch false t162503 [(4,t162504),(7,t162505),(8,t162506)])
theorem t124566_ok : checkTreeNode 12 85 12 [1,5,10,8,0,9,2,0,0,3,4] [] [] t124566 = true := by
  dsimp only [t124566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162503_ok,t162504_ok,t162505_ok,t162506_ok]
  decide +kernel
def t124565 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t124565_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,2,10,11,3,4] [] [] t124565 = true := by
  decide +kernel
def t124564 : CertTree := (.advance 6 8 t162502)
theorem t124564_ok : checkTreeNode 12 85 12 [1,5,0,8,9,11,2,10,0,3,4] [] [] t124564 = true := by
  dsimp only [t124564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162502_ok]
  decide +kernel
def t124563 : CertTree := (.conflictDup 0 3 3 5)
theorem t124563_ok : checkTreeNode 12 85 12 [1,5,11,8,9,0,2,10,0,3,4] [] [] t124563 = true := by
  decide +kernel
def t124562 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t124562_ok : checkTreeNode 12 85 12 [1,5,0,8,9,0,2,10,0,3,4] [11] [] t124562 = true := by
  decide +kernel
def t124561 : CertTree := (.advance 5 7 t162501)
theorem t124561_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,2,0,11,3,4] [] [] t124561 = true := by
  dsimp only [t124561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162501_ok]
  decide +kernel
def t124560 : CertTree := (.advance 5 7 t162500)
theorem t124560_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,2,11,0,3,4] [] [] t124560 = true := by
  dsimp only [t124560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162500_ok]
  decide +kernel
def t124559 : CertTree := (.conflictDup 2 4 4 6)
theorem t124559_ok : checkTreeNode 12 85 12 [1,5,11,8,9,10,2,0,0,3,4] [] [] t124559 = true := by
  decide +kernel
def t124558 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t124558_ok : checkTreeNode 12 85 12 [1,5,0,8,9,10,2,0,0,3,4] [11] [] t124558 = true := by
  decide +kernel
def t124557 : CertTree := (.conflictDup 2 4 8 11)
theorem t124557_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,2,0,11,3,4] [] [] t124557 = true := by
  decide +kernel
def t124556 : CertTree := (.branch false t162497 [(5,t162498),(8,t162499)])
theorem t124556_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,2,11,0,3,4] [] [] t124556 = true := by
  dsimp only [t124556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162497_ok,t162498_ok,t162499_ok]
  decide +kernel
def t124555 : CertTree := (.branch false t162494 [(7,t162495),(8,t162496)])
theorem t124555_ok : checkTreeNode 12 85 12 [1,5,10,8,9,11,2,0,0,3,4] [] [] t124555 = true := by
  dsimp only [t124555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162494_ok,t162495_ok,t162496_ok]
  decide +kernel
def t124554 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t124554_ok : checkTreeNode 12 85 12 [1,5,10,8,9,0,2,0,0,3,4] [11] [] t124554 = true := by
  decide +kernel
def t124553 : CertTree := (.conflictDup 1 3 8 10)
theorem t124553_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,2,10,11,3,4] [] [] t124553 = true := by
  decide +kernel
def t124552 : CertTree := (.conflictDup 0 4 5 8)
theorem t124552_ok : checkTreeNode 12 85 12 [1,5,9,8,0,11,2,10,0,3,4] [] [] t124552 = true := by
  decide +kernel
def t124551 : CertTree := (.advance 6 8 t162493)
theorem t124551_ok : checkTreeNode 12 85 12 [1,5,9,8,11,0,2,10,0,3,4] [] [] t124551 = true := by
  dsimp only [t124551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162493_ok]
  decide +kernel
def t124550 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t124550_ok : checkTreeNode 12 85 12 [1,5,9,8,0,0,2,10,0,3,4] [11] [] t124550 = true := by
  decide +kernel
def t124549 : CertTree := (.conflictDup 3 5 8 11)
theorem t124549_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,2,0,11,3,4] [] [] t124549 = true := by
  decide +kernel
def t124548 : CertTree := (.branch false t162490 [(5,t162491),(8,t162492)])
theorem t124548_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,2,11,0,3,4] [] [] t124548 = true := by
  dsimp only [t124548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162490_ok,t162491_ok,t162492_ok]
  decide +kernel
def t124547 : CertTree := (.conflictDup 0 4 4 7)
theorem t124547_ok : checkTreeNode 12 85 12 [1,5,9,8,10,11,2,0,0,3,4] [] [] t124547 = true := by
  decide +kernel
def t124546 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t124546_ok : checkTreeNode 12 85 12 [1,5,9,8,10,0,2,0,0,3,4] [11] [] t124546 = true := by
  decide +kernel
def t87646 : CertTree := (.conflictDup 6 8 8 10)
theorem t87646_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,2,10,9,3,4] [] [] t87646 = true := by
  decide +kernel
def t87645 : CertTree := (.conflictDup 5 7 8 10)
theorem t87645_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,2,0,9,3,4] [] [] t87645 = true := by
  decide +kernel
def t87644 : CertTree := (.branch false t124610 [(2,t124611),(5,t124612),(7,t124613)])
theorem t87644_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,2,0,9,3,4] [] [] t87644 = true := by
  dsimp only [t87644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124610_ok,t124611_ok,t124612_ok,t124613_ok]
  decide +kernel
def t87643 : CertTree := (.conflictDup 0 3 8 11)
theorem t87643_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,2,0,9,3,4] [] [] t87643 = true := by
  decide +kernel
def t87642 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t87642_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,2,0,9,3,4] [10] [] t87642 = true := by
  decide +kernel
def t87641 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t87641_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,2,9,10,3,4] [] [] t87641 = true := by
  decide +kernel
def t87640 : CertTree := (.advance 6 8 t124609)
theorem t87640_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,2,9,0,3,4] [] [] t87640 = true := by
  dsimp only [t87640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124609_ok]
  decide +kernel
def t87639 : CertTree := (.advance 6 8 t124608)
theorem t87639_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,2,9,0,3,4] [] [] t87639 = true := by
  dsimp only [t87639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124608_ok]
  decide +kernel
def t87638 : CertTree := (.advance 6 8 t124607)
theorem t87638_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,2,9,0,3,4] [] [] t87638 = true := by
  dsimp only [t87638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124607_ok]
  decide +kernel
def t87637 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87637_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,2,9,0,3,4] [10] [] t87637 = true := by
  decide +kernel
def t87636 : CertTree := (.conflictDup 4 6 8 11)
theorem t87636_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,2,0,10,3,4] [] [] t87636 = true := by
  decide +kernel
def t87635 : CertTree := (.advance 5 7 t124606)
theorem t87635_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,2,10,0,3,4] [] [] t87635 = true := by
  dsimp only [t87635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124606_ok]
  decide +kernel
def t87634 : CertTree := (.advance 5 7 t124605)
theorem t87634_ok : checkTreeNode 12 85 11 [1,5,0,10,8,9,2,0,0,3,4] [] [] t87634 = true := by
  dsimp only [t87634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124605_ok]
  decide +kernel
def t87633 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t87633_ok : checkTreeNode 12 85 11 [1,5,10,0,8,9,2,0,0,3,4] [] [] t87633 = true := by
  decide +kernel
def t87632 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t87632_ok : checkTreeNode 12 85 11 [1,5,0,0,8,9,2,0,0,3,4] [10] [] t87632 = true := by
  decide +kernel
def t87631 : CertTree := (.conflictDup 3 5 8 11)
theorem t87631_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,2,0,10,3,4] [] [] t87631 = true := by
  decide +kernel
def t87630 : CertTree := (.branch false t124601 [(2,t124602),(5,t124603),(8,t124604)])
theorem t87630_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,2,10,0,3,4] [] [] t87630 = true := by
  dsimp only [t87630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124601_ok,t124602_ok,t124603_ok,t124604_ok]
  decide +kernel
def t87629 : CertTree := (.branch false t124597 [(2,t124598),(7,t124599),(8,t124600)])
theorem t87629_ok : checkTreeNode 12 85 11 [1,5,0,9,8,10,2,0,0,3,4] [] [] t87629 = true := by
  dsimp only [t87629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124597_ok,t124598_ok,t124599_ok,t124600_ok]
  decide +kernel
def t87628 : CertTree := (.branch false t124593 [(5,t124594),(7,t124595),(8,t124596)])
theorem t87628_ok : checkTreeNode 12 85 11 [1,5,10,9,8,0,2,0,0,3,4] [] [] t87628 = true := by
  dsimp only [t87628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124593_ok,t124594_ok,t124595_ok,t124596_ok]
  decide +kernel
def t87627 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87627_ok : checkTreeNode 12 85 11 [1,5,0,9,8,0,2,0,0,3,4] [10] [] t87627 = true := by
  decide +kernel
def t87626 : CertTree := (.branch false t124589 [(3,t124590),(5,t124591),(7,t124592)])
theorem t87626_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,2,0,10,3,4] [] [] t87626 = true := by
  dsimp only [t87626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124589_ok,t124590_ok,t124591_ok,t124592_ok]
  decide +kernel
def t87625 : CertTree := (.branch false t124585 [(3,t124586),(5,t124587),(8,t124588)])
theorem t87625_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,2,10,0,3,4] [] [] t87625 = true := by
  dsimp only [t87625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124585_ok,t124586_ok,t124587_ok,t124588_ok]
  decide +kernel
def t87624 : CertTree := (.branch false t124581 [(3,t124582),(7,t124583),(8,t124584)])
theorem t87624_ok : checkTreeNode 12 85 11 [1,5,9,0,8,10,2,0,0,3,4] [] [] t87624 = true := by
  dsimp only [t87624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124581_ok,t124582_ok,t124583_ok,t124584_ok]
  decide +kernel
def t87623 : CertTree := (.branch false t124577 [(5,t124578),(7,t124579),(8,t124580)])
theorem t87623_ok : checkTreeNode 12 85 11 [1,5,9,10,8,0,2,0,0,3,4] [] [] t87623 = true := by
  dsimp only [t87623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124577_ok,t124578_ok,t124579_ok,t124580_ok]
  decide +kernel
def t87622 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87622_ok : checkTreeNode 12 85 11 [1,5,9,0,8,0,2,0,0,3,4] [10] [] t87622 = true := by
  decide +kernel
def t87621 : CertTree := (.conflictDup 6 8 8 10)
theorem t87621_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,2,10,9,3,4] [] [] t87621 = true := by
  decide +kernel
def t87620 : CertTree := (.conflictDup 5 7 8 10)
theorem t87620_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,2,0,9,3,4] [] [] t87620 = true := by
  decide +kernel
def t87619 : CertTree := (.branch false t124573 [(2,t124574),(5,t124575),(7,t124576)])
theorem t87619_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,2,0,9,3,4] [] [] t87619 = true := by
  dsimp only [t87619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124573_ok,t124574_ok,t124575_ok,t124576_ok]
  decide +kernel
def t87618 : CertTree := (.conflictDup 0 3 8 11)
theorem t87618_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,2,0,9,3,4] [] [] t87618 = true := by
  decide +kernel
def t87617 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87617_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,2,0,9,3,4] [10] [] t87617 = true := by
  decide +kernel
def t87616 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t87616_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,2,9,10,3,4] [] [] t87616 = true := by
  decide +kernel
def t87615 : CertTree := (.advance 6 8 t124572)
theorem t87615_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,2,9,0,3,4] [] [] t87615 = true := by
  dsimp only [t87615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124572_ok]
  decide +kernel
def t87614 : CertTree := (.advance 6 8 t124571)
theorem t87614_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,2,9,0,3,4] [] [] t87614 = true := by
  dsimp only [t87614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124571_ok]
  decide +kernel
def t87613 : CertTree := (.advance 6 8 t124570)
theorem t87613_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,2,9,0,3,4] [] [] t87613 = true := by
  dsimp only [t87613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124570_ok]
  decide +kernel
def t87612 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87612_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,2,9,0,3,4] [10] [] t87612 = true := by
  decide +kernel
def t87611 : CertTree := (.advance 5 7 t124569)
theorem t87611_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,2,0,10,3,4] [] [] t87611 = true := by
  dsimp only [t87611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124569_ok]
  decide +kernel
def t87610 : CertTree := (.advance 5 7 t124568)
theorem t87610_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,2,10,0,3,4] [] [] t87610 = true := by
  dsimp only [t87610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124568_ok]
  decide +kernel
def t87609 : CertTree := (.advance 5 7 t124567)
theorem t87609_ok : checkTreeNode 12 85 11 [1,5,0,8,10,9,2,0,0,3,4] [] [] t87609 = true := by
  dsimp only [t87609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124567_ok]
  decide +kernel
def t87608 : CertTree := (.advance 5 7 t124566)
theorem t87608_ok : checkTreeNode 12 85 11 [1,5,10,8,0,9,2,0,0,3,4] [] [] t87608 = true := by
  dsimp only [t87608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124566_ok]
  decide +kernel
def t87607 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87607_ok : checkTreeNode 12 85 11 [1,5,0,8,0,9,2,0,0,3,4] [10] [] t87607 = true := by
  decide +kernel
def t87606 : CertTree := (.conflictDup 3 5 8 11)
theorem t87606_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,2,0,10,3,4] [] [] t87606 = true := by
  decide +kernel
def t87605 : CertTree := (.branch false t124562 [(2,t124563),(5,t124564),(8,t124565)])
theorem t87605_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,2,10,0,3,4] [] [] t87605 = true := by
  dsimp only [t87605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124562_ok,t124563_ok,t124564_ok,t124565_ok]
  decide +kernel
def t87604 : CertTree := (.branch false t124558 [(2,t124559),(7,t124560),(8,t124561)])
theorem t87604_ok : checkTreeNode 12 85 11 [1,5,0,8,9,10,2,0,0,3,4] [] [] t87604 = true := by
  dsimp only [t87604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124558_ok,t124559_ok,t124560_ok,t124561_ok]
  decide +kernel
def t87603 : CertTree := (.branch false t124554 [(5,t124555),(7,t124556),(8,t124557)])
theorem t87603_ok : checkTreeNode 12 85 11 [1,5,10,8,9,0,2,0,0,3,4] [] [] t87603 = true := by
  dsimp only [t87603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124554_ok,t124555_ok,t124556_ok,t124557_ok]
  decide +kernel
def t87602 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87602_ok : checkTreeNode 12 85 11 [1,5,0,8,9,0,2,0,0,3,4] [10] [] t87602 = true := by
  decide +kernel
def t87601 : CertTree := (.conflictDup 2 4 8 11)
theorem t87601_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,2,0,10,3,4] [] [] t87601 = true := by
  decide +kernel
def t87600 : CertTree := (.branch false t124550 [(4,t124551),(5,t124552),(8,t124553)])
theorem t87600_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,2,10,0,3,4] [] [] t87600 = true := by
  dsimp only [t87600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124550_ok,t124551_ok,t124552_ok,t124553_ok]
  decide +kernel
def t87599 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t87599_ok : checkTreeNode 12 85 11 [1,5,9,8,0,10,2,0,0,3,4] [] [] t87599 = true := by
  decide +kernel
def t87598 : CertTree := (.branch false t124546 [(5,t124547),(7,t124548),(8,t124549)])
theorem t87598_ok : checkTreeNode 12 85 11 [1,5,9,8,10,0,2,0,0,3,4] [] [] t87598 = true := by
  dsimp only [t87598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124546_ok,t124547_ok,t124548_ok,t124549_ok]
  decide +kernel
def t87597 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t87597_ok : checkTreeNode 12 85 11 [1,5,9,8,0,0,2,0,0,3,4] [10] [] t87597 = true := by
  decide +kernel
def t51674 : CertTree := (.branch false t87642 [(2,t87643),(3,t87644),(5,t87645),(7,t87646)])
theorem t51674_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,0,9,3,4] [] [] t51674 = true := by
  dsimp only [t51674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87642_ok,t87643_ok,t87644_ok,t87645_ok,t87646_ok]
  decide +kernel
def t51673 : CertTree := (.branch false t87637 [(2,t87638),(3,t87639),(5,t87640),(8,t87641)])
theorem t51673_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,9,0,3,4] [] [] t51673 = true := by
  dsimp only [t51673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87637_ok,t87638_ok,t87639_ok,t87640_ok,t87641_ok]
  decide +kernel
def t51672 : CertTree := (.branch false t87632 [(2,t87633),(3,t87634),(7,t87635),(8,t87636)])
theorem t51672_ok : checkTreeNode 12 85 10 [1,5,0,0,8,9,2,0,0,3,4] [] [] t51672 = true := by
  dsimp only [t51672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87632_ok,t87633_ok,t87634_ok,t87635_ok,t87636_ok]
  decide +kernel
def t51671 : CertTree := (.branch false t87627 [(2,t87628),(5,t87629),(7,t87630),(8,t87631)])
theorem t51671_ok : checkTreeNode 12 85 10 [1,5,0,9,8,0,2,0,0,3,4] [] [] t51671 = true := by
  dsimp only [t51671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87627_ok,t87628_ok,t87629_ok,t87630_ok,t87631_ok]
  decide +kernel
def t51670 : CertTree := (.branch false t87622 [(3,t87623),(5,t87624),(7,t87625),(8,t87626)])
theorem t51670_ok : checkTreeNode 12 85 10 [1,5,9,0,8,0,2,0,0,3,4] [] [] t51670 = true := by
  dsimp only [t51670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87622_ok,t87623_ok,t87624_ok,t87625_ok,t87626_ok]
  decide +kernel
def t51669 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51669_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,2,0,0,3,4] [9] [] t51669 = true := by
  decide +kernel
def t51668 : CertTree := (.branch false t87617 [(2,t87618),(4,t87619),(5,t87620),(7,t87621)])
theorem t51668_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,0,9,3,4] [] [] t51668 = true := by
  dsimp only [t51668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87617_ok,t87618_ok,t87619_ok,t87620_ok,t87621_ok]
  decide +kernel
def t51667 : CertTree := (.branch false t87612 [(2,t87613),(4,t87614),(5,t87615),(8,t87616)])
theorem t51667_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,9,0,3,4] [] [] t51667 = true := by
  dsimp only [t51667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87612_ok,t87613_ok,t87614_ok,t87615_ok,t87616_ok]
  decide +kernel
def t51666 : CertTree := (.branch false t87607 [(2,t87608),(4,t87609),(7,t87610),(8,t87611)])
theorem t51666_ok : checkTreeNode 12 85 10 [1,5,0,8,0,9,2,0,0,3,4] [] [] t51666 = true := by
  dsimp only [t51666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87607_ok,t87608_ok,t87609_ok,t87610_ok,t87611_ok]
  decide +kernel
def t51665 : CertTree := (.branch false t87602 [(2,t87603),(5,t87604),(7,t87605),(8,t87606)])
theorem t51665_ok : checkTreeNode 12 85 10 [1,5,0,8,9,0,2,0,0,3,4] [] [] t51665 = true := by
  dsimp only [t51665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87602_ok,t87603_ok,t87604_ok,t87605_ok,t87606_ok]
  decide +kernel
def t51664 : CertTree := (.branch false t87597 [(4,t87598),(5,t87599),(7,t87600),(8,t87601)])
theorem t51664_ok : checkTreeNode 12 85 10 [1,5,9,8,0,0,2,0,0,3,4] [] [] t51664 = true := by
  dsimp only [t51664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87597_ok,t87598_ok,t87599_ok,t87600_ok,t87601_ok]
  decide +kernel
def t51663 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51663_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,2,0,0,3,4] [9] [] t51663 = true := by
  decide +kernel
def t27140 : CertTree := (.branch false t51669 [(2,t51670),(3,t51671),(5,t51672),(7,t51673),(8,t51674)])
theorem t27140_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,2,0,0,3,4] [] [] t27140 = true := by
  dsimp only [t27140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51669_ok,t51670_ok,t51671_ok,t51672_ok,t51673_ok,t51674_ok]
  decide +kernel
def t27139 : CertTree := (.branch false t51663 [(2,t51664),(4,t51665),(5,t51666),(7,t51667),(8,t51668)])
theorem t27139_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,2,0,0,3,4] [] [] t27139 = true := by
  dsimp only [t27139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51663_ok,t51664_ok,t51665_ok,t51666_ok,t51667_ok,t51668_ok]
  decide +kernel
end Pure12L85
