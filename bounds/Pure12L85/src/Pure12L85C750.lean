import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211127 : CertTree := (.conflictDup 3 6 8 11)
theorem t211127_ok : checkTreeNode 12 85 19 [1,2,13,11,8,9,5,7,18,6,4] [] [] t211127 = true := by
  decide +kernel
def t211126 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211126_ok : checkTreeNode 12 85 19 [1,2,13,11,8,9,5,7,0,6,4] [18] [] t211126 = true := by
  decide +kernel
def t210930 : CertTree := (.branch false t211126 [(8,t211127)])
theorem t210930_ok : checkTreeNode 12 85 18 [1,2,13,11,8,9,5,7,0,6,4] [] [] t210930 = true := by
  dsimp only [t210930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211126_ok,t211127_ok]
  decide +kernel
def t210224 : CertTree := (.advance 4 6 t210930)
theorem t210224_ok : checkTreeNode 12 85 17 [1,2,13,11,8,9,5,7,0,6,4] [] [] t210224 = true := by
  dsimp only [t210224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210930_ok]
  decide +kernel
def t210223 : CertTree := (.conflictDup 0 4 8 10)
theorem t210223_ok : checkTreeNode 12 85 17 [1,2,11,8,9,15,5,7,16,6,4] [] [] t210223 = true := by
  decide +kernel
def t210222 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210222_ok : checkTreeNode 12 85 17 [1,2,11,8,9,15,5,7,0,6,4] [16] [] t210222 = true := by
  decide +kernel
def t208204 : CertTree := (.advance 0 3 t210224)
theorem t208204_ok : checkTreeNode 12 85 16 [1,2,13,11,8,9,5,7,0,6,4] [] [] t208204 = true := by
  dsimp only [t208204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210224_ok]
  decide +kernel
def t208203 : CertTree := (.conflictDup 2 5 7 10)
theorem t208203_ok : checkTreeNode 12 85 16 [1,2,11,9,8,0,5,7,15,6,4] [] [] t208203 = true := by
  decide +kernel
def t208202 : CertTree := (.conflictDup 2 4 5 7)
theorem t208202_ok : checkTreeNode 12 85 16 [1,2,11,9,8,15,5,7,0,6,4] [] [] t208202 = true := by
  decide +kernel
def t208201 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t208201_ok : checkTreeNode 12 85 16 [1,2,11,9,8,0,5,7,0,6,4] [15] [] t208201 = true := by
  decide +kernel
def t208200 : CertTree := (.conflictDup 1 4 8 10)
theorem t208200_ok : checkTreeNode 12 85 16 [1,2,11,8,9,0,5,7,15,6,4] [] [] t208200 = true := by
  decide +kernel
def t208199 : CertTree := (.branch false t210222 [(8,t210223)])
theorem t208199_ok : checkTreeNode 12 85 16 [1,2,11,8,9,15,5,7,0,6,4] [] [] t208199 = true := by
  dsimp only [t208199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210222_ok,t210223_ok]
  decide +kernel
def t208198 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t208198_ok : checkTreeNode 12 85 16 [1,2,11,8,9,0,5,7,0,6,4] [15] [] t208198 = true := by
  decide +kernel
def t201804 : CertTree := (.advance 1 3 t208204)
theorem t201804_ok : checkTreeNode 12 85 15 [1,2,13,11,8,9,5,7,0,6,4] [] [] t201804 = true := by
  dsimp only [t201804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208204_ok]
  decide +kernel
def t201803 : CertTree := (.branch false t208201 [(5,t208202),(8,t208203)])
theorem t201803_ok : checkTreeNode 12 85 15 [1,2,11,9,8,0,5,7,0,6,4] [] [] t201803 = true := by
  dsimp only [t201803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208201_ok,t208202_ok,t208203_ok]
  decide +kernel
def t201802 : CertTree := (.branch false t208198 [(5,t208199),(8,t208200)])
theorem t201802_ok : checkTreeNode 12 85 15 [1,2,11,8,9,0,5,7,0,6,4] [] [] t201802 = true := by
  dsimp only [t201802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208198_ok,t208199_ok,t208200_ok]
  decide +kernel
def t187099 : CertTree := (.conflictDup 3 5 8 10)
theorem t187099_ok : checkTreeNode 12 85 14 [1,2,0,11,8,9,5,7,13,6,4] [] [] t187099 = true := by
  decide +kernel
def t187098 : CertTree := (.advance 5 7 t201804)
theorem t187098_ok : checkTreeNode 12 85 14 [1,2,13,11,8,9,5,7,0,6,4] [] [] t187098 = true := by
  dsimp only [t187098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201804_ok]
  decide +kernel
def t187097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187097_ok : checkTreeNode 12 85 14 [1,2,0,11,8,9,5,7,0,6,4] [13] [] t187097 = true := by
  decide +kernel
def t187096 : CertTree := (.conflictDup 5 8 8 11)
theorem t187096_ok : checkTreeNode 12 85 14 [1,2,0,9,8,11,5,7,13,6,4] [] [] t187096 = true := by
  decide +kernel
def t187095 : CertTree := (.conflictDup 0 3 5 7)
theorem t187095_ok : checkTreeNode 12 85 14 [1,2,13,9,8,11,5,7,0,6,4] [] [] t187095 = true := by
  decide +kernel
def t187094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187094_ok : checkTreeNode 12 85 14 [1,2,0,9,8,11,5,7,0,6,4] [13] [] t187094 = true := by
  decide +kernel
def t187093 : CertTree := (.advance 0 3 t201803)
theorem t187093_ok : checkTreeNode 12 85 14 [1,2,11,9,8,0,5,7,0,6,4] [] [] t187093 = true := by
  dsimp only [t187093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201803_ok]
  decide +kernel
def t187092 : CertTree := (.conflictDup 3 5 8 10)
theorem t187092_ok : checkTreeNode 12 85 14 [1,2,0,8,11,9,5,7,13,6,4] [] [] t187092 = true := by
  decide +kernel
def t187091 : CertTree := (.conflictDup 2 4 5 8)
theorem t187091_ok : checkTreeNode 12 85 14 [1,2,13,8,11,9,5,7,0,6,4] [] [] t187091 = true := by
  decide +kernel
def t187090 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187090_ok : checkTreeNode 12 85 14 [1,2,0,8,11,9,5,7,0,6,4] [13] [] t187090 = true := by
  decide +kernel
def t187089 : CertTree := (.conflictDup 5 8 8 11)
theorem t187089_ok : checkTreeNode 12 85 14 [1,2,0,8,9,11,5,7,13,6,4] [] [] t187089 = true := by
  decide +kernel
def t187088 : CertTree := (.conflictDup 1 4 5 8)
theorem t187088_ok : checkTreeNode 12 85 14 [1,2,13,8,9,11,5,7,0,6,4] [] [] t187088 = true := by
  decide +kernel
def t187087 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187087_ok : checkTreeNode 12 85 14 [1,2,0,8,9,11,5,7,0,6,4] [13] [] t187087 = true := by
  decide +kernel
def t187086 : CertTree := (.advance 0 3 t201802)
theorem t187086_ok : checkTreeNode 12 85 14 [1,2,11,8,9,0,5,7,0,6,4] [] [] t187086 = true := by
  dsimp only [t187086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201802_ok]
  decide +kernel
def t187085 : CertTree := (.conflictDup 6 8 8 11)
theorem t187085_ok : checkTreeNode 12 85 14 [1,2,0,11,9,7,5,13,8,6,4] [] [] t187085 = true := by
  decide +kernel
def t187084 : CertTree := (.conflictDup 0 3 4 6)
theorem t187084_ok : checkTreeNode 12 85 14 [1,2,13,11,9,7,5,0,8,6,4] [] [] t187084 = true := by
  decide +kernel
def t187083 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187083_ok : checkTreeNode 12 85 14 [1,2,0,11,9,7,5,0,8,6,4] [13] [] t187083 = true := by
  decide +kernel
def t187082 : CertTree := (.conflictDup 3 5 8 10)
theorem t187082_ok : checkTreeNode 12 85 14 [1,2,0,11,8,7,5,9,13,6,4] [] [] t187082 = true := by
  decide +kernel
def t187081 : CertTree := (.conflictDup 1 3 4 6)
theorem t187081_ok : checkTreeNode 12 85 14 [1,2,13,11,8,7,5,9,0,6,4] [] [] t187081 = true := by
  decide +kernel
def t187080 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187080_ok : checkTreeNode 12 85 14 [1,2,0,11,8,7,5,9,0,6,4] [13] [] t187080 = true := by
  decide +kernel
def t187079 : CertTree := (.conflictDup 5 8 8 11)
theorem t187079_ok : checkTreeNode 12 85 14 [1,2,0,9,8,7,5,11,13,6,4] [] [] t187079 = true := by
  decide +kernel
def t187078 : CertTree := (.conflictDup 0 3 6 8)
theorem t187078_ok : checkTreeNode 12 85 14 [1,2,13,9,8,7,5,11,0,6,4] [] [] t187078 = true := by
  decide +kernel
def t187077 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187077_ok : checkTreeNode 12 85 14 [1,2,0,9,8,7,5,11,0,6,4] [13] [] t187077 = true := by
  decide +kernel
def t187076 : CertTree := (.conflictDup 4 6 7 9)
theorem t187076_ok : checkTreeNode 12 85 14 [1,2,0,8,13,7,5,11,9,6,4] [] [] t187076 = true := by
  decide +kernel
def t187075 : CertTree := (.conflictDup 1 3 8 10)
theorem t187075_ok : checkTreeNode 12 85 14 [1,2,13,8,0,7,5,11,9,6,4] [] [] t187075 = true := by
  decide +kernel
def t187074 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187074_ok : checkTreeNode 12 85 14 [1,2,0,8,0,7,5,11,9,6,4] [13] [] t187074 = true := by
  decide +kernel
def t187073 : CertTree := (.conflictDup 4 7 8 11)
theorem t187073_ok : checkTreeNode 12 85 14 [1,2,0,8,11,7,5,9,13,6,4] [] [] t187073 = true := by
  decide +kernel
def t187072 : CertTree := (.conflictDup 2 4 5 8)
theorem t187072_ok : checkTreeNode 12 85 14 [1,2,13,8,11,7,5,9,0,6,4] [] [] t187072 = true := by
  decide +kernel
def t187071 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187071_ok : checkTreeNode 12 85 14 [1,2,0,8,11,7,5,9,0,6,4] [13] [] t187071 = true := by
  decide +kernel
def t159119 : CertTree := (.branch false t187097 [(2,t187098),(8,t187099)])
theorem t159119_ok : checkTreeNode 12 85 13 [1,2,0,11,8,9,5,7,0,6,4] [] [] t159119 = true := by
  dsimp only [t159119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187097_ok,t187098_ok,t187099_ok]
  decide +kernel
def t159118 : CertTree := (.branch false t187094 [(2,t187095),(8,t187096)])
theorem t159118_ok : checkTreeNode 12 85 13 [1,2,0,9,8,11,5,7,0,6,4] [] [] t159118 = true := by
  dsimp only [t159118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187094_ok,t187095_ok,t187096_ok]
  decide +kernel
def t159117 : CertTree := (.advance 1 3 t187093)
theorem t159117_ok : checkTreeNode 12 85 13 [1,2,11,9,8,0,5,7,0,6,4] [] [] t159117 = true := by
  dsimp only [t159117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187093_ok]
  decide +kernel
def t159116 : CertTree := (.branch false t187090 [(2,t187091),(8,t187092)])
theorem t159116_ok : checkTreeNode 12 85 13 [1,2,0,8,11,9,5,7,0,6,4] [] [] t159116 = true := by
  dsimp only [t159116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187090_ok,t187091_ok,t187092_ok]
  decide +kernel
def t159115 : CertTree := (.branch false t187087 [(2,t187088),(8,t187089)])
theorem t159115_ok : checkTreeNode 12 85 13 [1,2,0,8,9,11,5,7,0,6,4] [] [] t159115 = true := by
  dsimp only [t159115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187087_ok,t187088_ok,t187089_ok]
  decide +kernel
def t159114 : CertTree := (.advance 1 3 t187086)
theorem t159114_ok : checkTreeNode 12 85 13 [1,2,11,8,9,0,5,7,0,6,4] [] [] t159114 = true := by
  dsimp only [t159114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187086_ok]
  decide +kernel
def t159113 : CertTree := (.branch false t187083 [(2,t187084),(7,t187085)])
theorem t159113_ok : checkTreeNode 12 85 13 [1,2,0,11,9,7,5,0,8,6,4] [] [] t159113 = true := by
  dsimp only [t159113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187083_ok,t187084_ok,t187085_ok]
  decide +kernel
def t159112 : CertTree := (.branch false t187080 [(2,t187081),(8,t187082)])
theorem t159112_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,5,9,0,6,4] [] [] t159112 = true := by
  dsimp only [t159112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187080_ok,t187081_ok,t187082_ok]
  decide +kernel
def t159111 : CertTree := (.branch false t187077 [(2,t187078),(8,t187079)])
theorem t159111_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,5,11,0,6,4] [] [] t159111 = true := by
  dsimp only [t159111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187077_ok,t187078_ok,t187079_ok]
  decide +kernel
def t159110 : CertTree := (.branch false t187074 [(2,t187075),(4,t187076)])
theorem t159110_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,5,11,9,6,4] [] [] t159110 = true := by
  dsimp only [t159110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187074_ok,t187075_ok,t187076_ok]
  decide +kernel
def t159109 : CertTree := (.branch false t187071 [(2,t187072),(8,t187073)])
theorem t159109_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,5,9,0,6,4] [] [] t159109 = true := by
  dsimp only [t159109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187071_ok,t187072_ok,t187073_ok]
  decide +kernel
def t159108 : CertTree := (.conflictDup 4 6 8 11)
theorem t159108_ok : checkTreeNode 12 85 13 [1,2,0,11,7,12,5,8,9,6,4] [] [] t159108 = true := by
  decide +kernel
def t159107 : CertTree := (.conflictDup 0 3 8 10)
theorem t159107_ok : checkTreeNode 12 85 13 [1,2,12,11,7,0,5,8,9,6,4] [] [] t159107 = true := by
  decide +kernel
def t159106 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159106_ok : checkTreeNode 12 85 13 [1,2,0,11,7,0,5,8,9,6,4] [12] [] t159106 = true := by
  decide +kernel
def t159105 : CertTree := (.conflictDup 5 8 8 11)
theorem t159105_ok : checkTreeNode 12 85 13 [1,2,0,11,7,9,5,8,12,6,4] [] [] t159105 = true := by
  decide +kernel
def t159104 : CertTree := (.conflictDup 1 3 5 7)
theorem t159104_ok : checkTreeNode 12 85 13 [1,2,12,11,7,9,5,8,0,6,4] [] [] t159104 = true := by
  decide +kernel
def t159103 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159103_ok : checkTreeNode 12 85 13 [1,2,0,11,7,9,5,8,0,6,4] [12] [] t159103 = true := by
  decide +kernel
def t159102 : CertTree := (.conflictDup 5 7 8 10)
theorem t159102_ok : checkTreeNode 12 85 13 [1,2,0,9,7,12,5,8,11,6,4] [] [] t159102 = true := by
  decide +kernel
def t159101 : CertTree := (.conflictDup 2 4 8 11)
theorem t159101_ok : checkTreeNode 12 85 13 [1,2,12,9,7,0,5,8,11,6,4] [] [] t159101 = true := by
  decide +kernel
def t159100 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159100_ok : checkTreeNode 12 85 13 [1,2,0,9,7,0,5,8,11,6,4] [12] [] t159100 = true := by
  decide +kernel
def t159099 : CertTree := (.conflictDup 5 8 8 11)
theorem t159099_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,5,9,12,6,4] [] [] t159099 = true := by
  decide +kernel
def t159098 : CertTree := (.conflictDup 1 3 6 8)
theorem t159098_ok : checkTreeNode 12 85 13 [1,2,12,11,7,8,5,9,0,6,4] [] [] t159098 = true := by
  decide +kernel
def t159097 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159097_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,5,9,0,6,4] [12] [] t159097 = true := by
  decide +kernel
def t159096 : CertTree := (.conflictDup 6 8 8 10)
theorem t159096_ok : checkTreeNode 12 85 13 [1,2,0,9,7,8,5,12,11,6,4] [] [] t159096 = true := by
  decide +kernel
def t159095 : CertTree := (.conflictDup 2 4 8 11)
theorem t159095_ok : checkTreeNode 12 85 13 [1,2,12,9,7,8,5,0,11,6,4] [] [] t159095 = true := by
  decide +kernel
def t159094 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159094_ok : checkTreeNode 12 85 13 [1,2,0,9,7,8,5,0,11,6,4] [12] [] t159094 = true := by
  decide +kernel
def t159093 : CertTree := (.conflictDup 5 7 8 10)
theorem t159093_ok : checkTreeNode 12 85 13 [1,2,0,8,7,12,5,9,11,6,4] [] [] t159093 = true := by
  decide +kernel
def t159092 : CertTree := (.conflictDup 0 5 7 11)
theorem t159092_ok : checkTreeNode 12 85 13 [1,2,12,8,7,0,5,9,11,6,4] [] [] t159092 = true := by
  decide +kernel
def t159091 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159091_ok : checkTreeNode 12 85 13 [1,2,0,8,7,0,5,9,11,6,4] [12] [] t159091 = true := by
  decide +kernel
def t159090 : CertTree := (.conflictDup 4 6 8 10)
theorem t159090_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,5,9,12,6,4] [] [] t159090 = true := by
  decide +kernel
def t159089 : CertTree := (.conflictDup 1 3 6 8)
theorem t159089_ok : checkTreeNode 12 85 13 [1,2,12,8,7,11,5,9,0,6,4] [] [] t159089 = true := by
  decide +kernel
def t159088 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159088_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,5,9,0,6,4] [12] [] t159088 = true := by
  decide +kernel
def t159087 : CertTree := (.conflictDup 4 6 8 11)
theorem t159087_ok : checkTreeNode 12 85 13 [1,2,0,7,12,9,5,8,11,6,4] [] [] t159087 = true := by
  decide +kernel
def t159086 : CertTree := (.conflictDup 1 4 8 11)
theorem t159086_ok : checkTreeNode 12 85 13 [1,2,12,7,0,9,5,8,11,6,4] [] [] t159086 = true := by
  decide +kernel
def t159085 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159085_ok : checkTreeNode 12 85 13 [1,2,0,7,0,9,5,8,11,6,4] [12] [] t159085 = true := by
  decide +kernel
def t159084 : CertTree := (.conflictDup 5 8 8 11)
theorem t159084_ok : checkTreeNode 12 85 13 [1,2,0,7,11,9,5,8,12,6,4] [] [] t159084 = true := by
  decide +kernel
def t159083 : CertTree := (.conflictDup 0 4 5 8)
theorem t159083_ok : checkTreeNode 12 85 13 [1,2,12,7,11,9,5,8,0,6,4] [] [] t159083 = true := by
  decide +kernel
def t159082 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159082_ok : checkTreeNode 12 85 13 [1,2,0,7,11,9,5,8,0,6,4] [12] [] t159082 = true := by
  decide +kernel
def t159081 : CertTree := (.conflictDup 4 6 8 11)
theorem t159081_ok : checkTreeNode 12 85 13 [1,2,0,7,9,12,5,8,11,6,4] [] [] t159081 = true := by
  decide +kernel
def t159080 : CertTree := (.conflictDup 1 4 8 11)
theorem t159080_ok : checkTreeNode 12 85 13 [1,2,12,7,9,0,5,8,11,6,4] [] [] t159080 = true := by
  decide +kernel
def t159079 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159079_ok : checkTreeNode 12 85 13 [1,2,0,7,9,0,5,8,11,6,4] [12] [] t159079 = true := by
  decide +kernel
def t159078 : CertTree := (.conflictDup 3 5 8 11)
theorem t159078_ok : checkTreeNode 12 85 13 [1,2,0,7,12,8,5,11,9,6,4] [] [] t159078 = true := by
  decide +kernel
def t159077 : CertTree := (.conflictDup 2 4 8 11)
theorem t159077_ok : checkTreeNode 12 85 13 [1,2,12,7,0,8,5,11,9,6,4] [] [] t159077 = true := by
  decide +kernel
def t159076 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159076_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,5,11,9,6,4] [12] [] t159076 = true := by
  decide +kernel
def t159075 : CertTree := (.conflictDup 4 6 7 9)
theorem t159075_ok : checkTreeNode 12 85 13 [1,2,0,7,12,8,5,9,11,6,4] [] [] t159075 = true := by
  decide +kernel
def t159074 : CertTree := (.conflictDup 1 4 8 11)
theorem t159074_ok : checkTreeNode 12 85 13 [1,2,12,7,0,8,5,9,11,6,4] [] [] t159074 = true := by
  decide +kernel
def t159073 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159073_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,5,9,11,6,4] [12] [] t159073 = true := by
  decide +kernel
def t159072 : CertTree := (.conflictDup 5 8 8 11)
theorem t159072_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,5,9,12,6,4] [] [] t159072 = true := by
  decide +kernel
def t159071 : CertTree := (.conflictDup 1 3 6 8)
theorem t159071_ok : checkTreeNode 12 85 13 [1,2,12,7,11,8,5,9,0,6,4] [] [] t159071 = true := by
  decide +kernel
def t159070 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159070_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,5,9,0,6,4] [12] [] t159070 = true := by
  decide +kernel
def t159069 : CertTree := (.conflictDup 5 7 8 10)
theorem t159069_ok : checkTreeNode 12 85 13 [1,2,0,7,8,12,5,9,11,6,4] [] [] t159069 = true := by
  decide +kernel
def t159068 : CertTree := (.conflictDup 1 4 8 11)
theorem t159068_ok : checkTreeNode 12 85 13 [1,2,12,7,8,0,5,9,11,6,4] [] [] t159068 = true := by
  decide +kernel
def t159067 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159067_ok : checkTreeNode 12 85 13 [1,2,0,7,8,0,5,9,11,6,4] [12] [] t159067 = true := by
  decide +kernel
def t159066 : CertTree := (.conflictDup 3 7 7 11)
theorem t159066_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,5,9,12,6,4] [] [] t159066 = true := by
  decide +kernel
def t159065 : CertTree := (.conflictDup 1 3 6 8)
theorem t159065_ok : checkTreeNode 12 85 13 [1,2,12,7,8,11,5,9,0,6,4] [] [] t159065 = true := by
  decide +kernel
def t159064 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159064_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,5,9,0,6,4] [12] [] t159064 = true := by
  decide +kernel
def t159063 : CertTree := (.conflictDup 4 7 8 11)
theorem t159063_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,5,11,12,6,4] [] [] t159063 = true := by
  decide +kernel
def t159062 : CertTree := (.conflictDup 1 3 5 7)
theorem t159062_ok : checkTreeNode 12 85 13 [1,2,12,7,8,9,5,11,0,6,4] [] [] t159062 = true := by
  decide +kernel
def t159061 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159061_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,5,11,0,6,4] [12] [] t159061 = true := by
  decide +kernel
def t120125 : CertTree := (.conflictDup 4 6 8 10)
theorem t120125_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,5,7,11,6,4] [] [] t120125 = true := by
  decide +kernel
def t120124 : CertTree := (.conflictDup 3 5 5 8)
theorem t120124_ok : checkTreeNode 12 85 12 [1,2,0,11,9,8,5,7,0,6,4] [] [] t120124 = true := by
  decide +kernel
def t120123 : CertTree := (.conflictDup 1 3 5 7)
theorem t120123_ok : checkTreeNode 12 85 12 [1,2,11,0,9,8,5,7,0,6,4] [] [] t120123 = true := by
  decide +kernel
def t120122 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120122_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,5,7,0,6,4] [11] [] t120122 = true := by
  decide +kernel
def t120121 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t120121_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,5,7,11,6,4] [] [] t120121 = true := by
  decide +kernel
def t120120 : CertTree := (.conflictDup 3 5 5 8)
theorem t120120_ok : checkTreeNode 12 85 12 [1,2,0,9,11,8,5,7,0,6,4] [] [] t120120 = true := by
  decide +kernel
def t120119 : CertTree := (.conflictDup 2 4 5 8)
theorem t120119_ok : checkTreeNode 12 85 12 [1,2,11,9,0,8,5,7,0,6,4] [] [] t120119 = true := by
  decide +kernel
def t120118 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120118_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,5,7,0,6,4] [11] [] t120118 = true := by
  decide +kernel
def t120117 : CertTree := (.conflictDup 5 8 8 11)
theorem t120117_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,5,7,11,6,4] [] [] t120117 = true := by
  decide +kernel
def t120116 : CertTree := (.advance 6 8 t159119)
theorem t120116_ok : checkTreeNode 12 85 12 [1,2,0,11,8,9,5,7,0,6,4] [] [] t120116 = true := by
  dsimp only [t120116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159119_ok]
  decide +kernel
def t120115 : CertTree := (.conflictDup 0 3 5 7)
theorem t120115_ok : checkTreeNode 12 85 12 [1,2,11,0,8,9,5,7,0,6,4] [] [] t120115 = true := by
  decide +kernel
def t120114 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120114_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,5,7,0,6,4] [11] [] t120114 = true := by
  decide +kernel
def t120113 : CertTree := (.conflictDup 3 5 8 10)
theorem t120113_ok : checkTreeNode 12 85 12 [1,2,0,9,8,0,5,7,11,6,4] [] [] t120113 = true := by
  decide +kernel
def t120112 : CertTree := (.advance 6 8 t159118)
theorem t120112_ok : checkTreeNode 12 85 12 [1,2,0,9,8,11,5,7,0,6,4] [] [] t120112 = true := by
  dsimp only [t120112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159118_ok]
  decide +kernel
def t120111 : CertTree := (.advance 6 8 t159117)
theorem t120111_ok : checkTreeNode 12 85 12 [1,2,11,9,8,0,5,7,0,6,4] [] [] t120111 = true := by
  dsimp only [t120111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159117_ok]
  decide +kernel
def t120110 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120110_ok : checkTreeNode 12 85 12 [1,2,0,9,8,0,5,7,0,6,4] [11] [] t120110 = true := by
  decide +kernel
def t120109 : CertTree := (.conflictDup 5 8 8 11)
theorem t120109_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,5,7,11,6,4] [] [] t120109 = true := by
  decide +kernel
def t120108 : CertTree := (.advance 6 8 t159116)
theorem t120108_ok : checkTreeNode 12 85 12 [1,2,0,8,11,9,5,7,0,6,4] [] [] t120108 = true := by
  dsimp only [t120108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159116_ok]
  decide +kernel
def t120107 : CertTree := (.conflictDup 1 4 5 8)
theorem t120107_ok : checkTreeNode 12 85 12 [1,2,11,8,0,9,5,7,0,6,4] [] [] t120107 = true := by
  decide +kernel
def t120106 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120106_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,5,7,0,6,4] [11] [] t120106 = true := by
  decide +kernel
def t120105 : CertTree := (.conflictDup 3 5 8 10)
theorem t120105_ok : checkTreeNode 12 85 12 [1,2,0,8,9,0,5,7,11,6,4] [] [] t120105 = true := by
  decide +kernel
def t120104 : CertTree := (.advance 6 8 t159115)
theorem t120104_ok : checkTreeNode 12 85 12 [1,2,0,8,9,11,5,7,0,6,4] [] [] t120104 = true := by
  dsimp only [t120104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159115_ok]
  decide +kernel
def t120103 : CertTree := (.advance 6 8 t159114)
theorem t120103_ok : checkTreeNode 12 85 12 [1,2,11,8,9,0,5,7,0,6,4] [] [] t120103 = true := by
  dsimp only [t120103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159114_ok]
  decide +kernel
def t120102 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120102_ok : checkTreeNode 12 85 12 [1,2,0,8,9,0,5,7,0,6,4] [11] [] t120102 = true := by
  decide +kernel
def t120101 : CertTree := (.conflictDup 4 6 6 8)
theorem t120101_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,5,11,8,6,4] [] [] t120101 = true := by
  decide +kernel
def t120100 : CertTree := (.advance 5 7 t159113)
theorem t120100_ok : checkTreeNode 12 85 12 [1,2,0,11,9,7,5,0,8,6,4] [] [] t120100 = true := by
  dsimp only [t120100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159113_ok]
  decide +kernel
def t120099 : CertTree := (.conflictDup 0 3 8 10)
theorem t120099_ok : checkTreeNode 12 85 12 [1,2,11,0,9,7,5,0,8,6,4] [] [] t120099 = true := by
  decide +kernel
def t120098 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t120098_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,5,0,8,6,4] [11] [] t120098 = true := by
  decide +kernel
def t120097 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t120097_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,5,11,8,6,4] [] [] t120097 = true := by
  decide +kernel
def t120096 : CertTree := (.conflictDup 4 6 8 11)
theorem t120096_ok : checkTreeNode 12 85 12 [1,2,0,9,11,7,5,0,8,6,4] [] [] t120096 = true := by
  decide +kernel
def t120095 : CertTree := (.conflictDup 0 3 8 10)
theorem t120095_ok : checkTreeNode 12 85 12 [1,2,11,9,0,7,5,0,8,6,4] [] [] t120095 = true := by
  decide +kernel
def t120094 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120094_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,5,0,8,6,4] [11] [] t120094 = true := by
  decide +kernel
def t120093 : CertTree := (.conflictDup 4 7 8 11)
theorem t120093_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,5,8,11,6,4] [] [] t120093 = true := by
  decide +kernel
def t120092 : CertTree := (.conflictDup 3 5 5 8)
theorem t120092_ok : checkTreeNode 12 85 12 [1,2,0,11,9,7,5,8,0,6,4] [] [] t120092 = true := by
  decide +kernel
def t120091 : CertTree := (.conflictDup 1 3 6 8)
theorem t120091_ok : checkTreeNode 12 85 12 [1,2,11,0,9,7,5,8,0,6,4] [] [] t120091 = true := by
  decide +kernel
def t120090 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120090_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,5,8,0,6,4] [11] [] t120090 = true := by
  decide +kernel
def t120089 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t120089_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,5,8,11,6,4] [] [] t120089 = true := by
  decide +kernel
def t120088 : CertTree := (.conflictDup 3 5 5 8)
theorem t120088_ok : checkTreeNode 12 85 12 [1,2,0,9,11,7,5,8,0,6,4] [] [] t120088 = true := by
  decide +kernel
def t120087 : CertTree := (.conflictDup 1 3 6 8)
theorem t120087_ok : checkTreeNode 12 85 12 [1,2,11,9,0,7,5,8,0,6,4] [] [] t120087 = true := by
  decide +kernel
def t120086 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120086_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,5,8,0,6,4] [11] [] t120086 = true := by
  decide +kernel
def t120085 : CertTree := (.conflictDup 5 8 8 11)
theorem t120085_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,5,9,11,6,4] [] [] t120085 = true := by
  decide +kernel
def t120084 : CertTree := (.advance 5 7 t159112)
theorem t120084_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,5,9,0,6,4] [] [] t120084 = true := by
  dsimp only [t120084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159112_ok]
  decide +kernel
def t120083 : CertTree := (.conflictDup 0 3 6 8)
theorem t120083_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,5,9,0,6,4] [] [] t120083 = true := by
  decide +kernel
def t120082 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120082_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,5,9,0,6,4] [11] [] t120082 = true := by
  decide +kernel
def t120081 : CertTree := (.conflictDup 3 5 8 10)
theorem t120081_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,5,0,11,6,4] [] [] t120081 = true := by
  decide +kernel
def t120080 : CertTree := (.advance 5 7 t159111)
theorem t120080_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,5,11,0,6,4] [] [] t120080 = true := by
  dsimp only [t120080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159111_ok]
  decide +kernel
def t120079 : CertTree := (.conflictDup 2 4 4 7)
theorem t120079_ok : checkTreeNode 12 85 12 [1,2,11,9,8,7,5,0,0,6,4] [] [] t120079 = true := by
  decide +kernel
def t120078 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120078_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,5,0,0,6,4] [11] [] t120078 = true := by
  decide +kernel
def t120077 : CertTree := (.advance 5 7 t159110)
theorem t120077_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,5,11,9,6,4] [] [] t120077 = true := by
  dsimp only [t120077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159110_ok]
  decide +kernel
def t120076 : CertTree := (.conflictDup 3 5 8 11)
theorem t120076_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,5,0,9,6,4] [] [] t120076 = true := by
  decide +kernel
def t120075 : CertTree := (.conflictDup 2 4 8 11)
theorem t120075_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,5,0,9,6,4] [] [] t120075 = true := by
  decide +kernel
def t120074 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120074_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,5,0,9,6,4] [11] [] t120074 = true := by
  decide +kernel
def t120073 : CertTree := (.conflictDup 5 8 8 11)
theorem t120073_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,5,9,11,6,4] [] [] t120073 = true := by
  decide +kernel
def t120072 : CertTree := (.advance 5 7 t159109)
theorem t120072_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,5,9,0,6,4] [] [] t120072 = true := by
  dsimp only [t120072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159109_ok]
  decide +kernel
def t120071 : CertTree := (.conflictDup 0 3 6 8)
theorem t120071_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,5,9,0,6,4] [] [] t120071 = true := by
  decide +kernel
def t120070 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120070_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,5,9,0,6,4] [11] [] t120070 = true := by
  decide +kernel
def t120069 : CertTree := (.conflictDup 4 7 8 11)
theorem t120069_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,5,0,11,6,4] [] [] t120069 = true := by
  decide +kernel
def t120068 : CertTree := (.conflictDup 4 6 6 8)
theorem t120068_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,5,11,0,6,4] [] [] t120068 = true := by
  decide +kernel
def t120067 : CertTree := (.conflictDup 1 4 4 7)
theorem t120067_ok : checkTreeNode 12 85 12 [1,2,11,8,9,7,5,0,0,6,4] [] [] t120067 = true := by
  decide +kernel
def t120066 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120066_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,5,0,0,6,4] [11] [] t120066 = true := by
  decide +kernel
def t120065 : CertTree := (.conflictDup 3 5 6 8)
theorem t120065_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,5,11,8,6,4] [] [] t120065 = true := by
  decide +kernel
def t120064 : CertTree := (.conflictDup 4 6 8 11)
theorem t120064_ok : checkTreeNode 12 85 12 [1,2,0,9,7,11,5,0,8,6,4] [] [] t120064 = true := by
  decide +kernel
def t120063 : CertTree := (.conflictDup 0 3 8 10)
theorem t120063_ok : checkTreeNode 12 85 12 [1,2,11,9,7,0,5,0,8,6,4] [] [] t120063 = true := by
  decide +kernel
def t120062 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120062_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,5,0,8,6,4] [11] [] t120062 = true := by
  decide +kernel
def t120061 : CertTree := (.conflictDup 4 7 7 10)
theorem t120061_ok : checkTreeNode 12 85 12 [1,2,0,0,7,11,5,8,9,6,4] [] [] t120061 = true := by
  decide +kernel
def t120060 : CertTree := (.branch false t159106 [(2,t159107),(5,t159108)])
theorem t120060_ok : checkTreeNode 12 85 12 [1,2,0,11,7,0,5,8,9,6,4] [] [] t120060 = true := by
  dsimp only [t120060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159106_ok,t159107_ok,t159108_ok]
  decide +kernel
def t120059 : CertTree := (.conflictDup 1 3 6 8)
theorem t120059_ok : checkTreeNode 12 85 12 [1,2,11,0,7,0,5,8,9,6,4] [] [] t120059 = true := by
  decide +kernel
def t120058 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120058_ok : checkTreeNode 12 85 12 [1,2,0,0,7,0,5,8,9,6,4] [11] [] t120058 = true := by
  decide +kernel
def t120057 : CertTree := (.conflictDup 4 7 8 11)
theorem t120057_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,5,8,11,6,4] [] [] t120057 = true := by
  decide +kernel
def t120056 : CertTree := (.branch false t159103 [(2,t159104),(8,t159105)])
theorem t120056_ok : checkTreeNode 12 85 12 [1,2,0,11,7,9,5,8,0,6,4] [] [] t120056 = true := by
  dsimp only [t120056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159103_ok,t159104_ok,t159105_ok]
  decide +kernel
def t120055 : CertTree := (.conflictDup 1 3 6 8)
theorem t120055_ok : checkTreeNode 12 85 12 [1,2,11,0,7,9,5,8,0,6,4] [] [] t120055 = true := by
  decide +kernel
def t120054 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120054_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,5,8,0,6,4] [11] [] t120054 = true := by
  decide +kernel
def t120053 : CertTree := (.branch false t159100 [(2,t159101),(5,t159102)])
theorem t120053_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,5,8,11,6,4] [] [] t120053 = true := by
  dsimp only [t120053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159100_ok,t159101_ok,t159102_ok]
  decide +kernel
def t120052 : CertTree := (.conflictDup 3 5 5 7)
theorem t120052_ok : checkTreeNode 12 85 12 [1,2,0,9,7,11,5,8,0,6,4] [] [] t120052 = true := by
  decide +kernel
def t120051 : CertTree := (.conflictDup 1 3 6 8)
theorem t120051_ok : checkTreeNode 12 85 12 [1,2,11,9,7,0,5,8,0,6,4] [] [] t120051 = true := by
  decide +kernel
def t120050 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120050_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,5,8,0,6,4] [11] [] t120050 = true := by
  decide +kernel
def t120049 : CertTree := (.conflictDup 4 7 7 9)
theorem t120049_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,5,9,11,6,4] [] [] t120049 = true := by
  decide +kernel
def t120048 : CertTree := (.branch false t159097 [(2,t159098),(8,t159099)])
theorem t120048_ok : checkTreeNode 12 85 12 [1,2,0,11,7,8,5,9,0,6,4] [] [] t120048 = true := by
  dsimp only [t120048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159097_ok,t159098_ok,t159099_ok]
  decide +kernel
def t120047 : CertTree := (.conflictDup 0 3 6 8)
theorem t120047_ok : checkTreeNode 12 85 12 [1,2,11,0,7,8,5,9,0,6,4] [] [] t120047 = true := by
  decide +kernel
def t120046 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120046_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,5,9,0,6,4] [11] [] t120046 = true := by
  decide +kernel
def t120045 : CertTree := (.branch false t159094 [(2,t159095),(7,t159096)])
theorem t120045_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,5,0,11,6,4] [] [] t120045 = true := by
  dsimp only [t120045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159094_ok,t159095_ok,t159096_ok]
  decide +kernel
def t120044 : CertTree := (.conflictDup 3 5 6 8)
theorem t120044_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,5,11,0,6,4] [] [] t120044 = true := by
  decide +kernel
def t120043 : CertTree := (.conflictDup 1 3 5 7)
theorem t120043_ok : checkTreeNode 12 85 12 [1,2,11,9,7,8,5,0,0,6,4] [] [] t120043 = true := by
  decide +kernel
def t120042 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120042_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,5,0,0,6,4] [11] [] t120042 = true := by
  decide +kernel
def t120041 : CertTree := (.branch false t159091 [(2,t159092),(5,t159093)])
theorem t120041_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,5,9,11,6,4] [] [] t120041 = true := by
  dsimp only [t120041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159091_ok,t159092_ok,t159093_ok]
  decide +kernel
def t120040 : CertTree := (.branch false t159088 [(2,t159089),(8,t159090)])
theorem t120040_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,5,9,0,6,4] [] [] t120040 = true := by
  dsimp only [t120040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159088_ok,t159089_ok,t159090_ok]
  decide +kernel
def t120039 : CertTree := (.conflictDup 0 3 6 8)
theorem t120039_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,5,9,0,6,4] [] [] t120039 = true := by
  decide +kernel
def t120038 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120038_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,5,9,0,6,4] [11] [] t120038 = true := by
  decide +kernel
def t120037 : CertTree := (.conflictDup 4 7 8 11)
theorem t120037_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,5,0,11,6,4] [] [] t120037 = true := by
  decide +kernel
def t120036 : CertTree := (.conflictDup 4 6 6 8)
theorem t120036_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,5,11,0,6,4] [] [] t120036 = true := by
  decide +kernel
def t120035 : CertTree := (.conflictDup 0 3 5 7)
theorem t120035_ok : checkTreeNode 12 85 12 [1,2,11,8,7,9,5,0,0,6,4] [] [] t120035 = true := by
  decide +kernel
def t120034 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120034_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,5,0,0,6,4] [11] [] t120034 = true := by
  decide +kernel
def t120033 : CertTree := (.conflictDup 3 5 6 8)
theorem t120033_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,5,11,8,6,4] [] [] t120033 = true := by
  decide +kernel
def t120032 : CertTree := (.conflictDup 3 5 5 7)
theorem t120032_ok : checkTreeNode 12 85 12 [1,2,0,7,9,11,5,0,8,6,4] [] [] t120032 = true := by
  decide +kernel
def t120031 : CertTree := (.conflictDup 2 4 8 11)
theorem t120031_ok : checkTreeNode 12 85 12 [1,2,11,7,9,0,5,0,8,6,4] [] [] t120031 = true := by
  decide +kernel
def t120030 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120030_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,5,0,8,6,4] [11] [] t120030 = true := by
  decide +kernel
def t120029 : CertTree := (.branch false t159085 [(2,t159086),(4,t159087)])
theorem t120029_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,5,8,11,6,4] [] [] t120029 = true := by
  dsimp only [t120029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159085_ok,t159086_ok,t159087_ok]
  decide +kernel
def t120028 : CertTree := (.branch false t159082 [(2,t159083),(8,t159084)])
theorem t120028_ok : checkTreeNode 12 85 12 [1,2,0,7,11,9,5,8,0,6,4] [] [] t120028 = true := by
  dsimp only [t120028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159082_ok,t159083_ok,t159084_ok]
  decide +kernel
def t120027 : CertTree := (.conflictDup 1 3 6 8)
theorem t120027_ok : checkTreeNode 12 85 12 [1,2,11,7,0,9,5,8,0,6,4] [] [] t120027 = true := by
  decide +kernel
def t120026 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120026_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,5,8,0,6,4] [11] [] t120026 = true := by
  decide +kernel
def t120025 : CertTree := (.branch false t159079 [(2,t159080),(5,t159081)])
theorem t120025_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,5,8,11,6,4] [] [] t120025 = true := by
  dsimp only [t120025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159079_ok,t159080_ok,t159081_ok]
  decide +kernel
def t120024 : CertTree := (.conflictDup 3 5 5 7)
theorem t120024_ok : checkTreeNode 12 85 12 [1,2,0,7,9,11,5,8,0,6,4] [] [] t120024 = true := by
  decide +kernel
def t120023 : CertTree := (.conflictDup 1 3 6 8)
theorem t120023_ok : checkTreeNode 12 85 12 [1,2,11,7,9,0,5,8,0,6,4] [] [] t120023 = true := by
  decide +kernel
def t120022 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120022_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,5,8,0,6,4] [11] [] t120022 = true := by
  decide +kernel
def t120021 : CertTree := (.branch false t159076 [(2,t159077),(4,t159078)])
theorem t120021_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,5,11,9,6,4] [] [] t120021 = true := by
  dsimp only [t120021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159076_ok,t159077_ok,t159078_ok]
  decide +kernel
def t120020 : CertTree := (.conflictDup 4 6 8 11)
theorem t120020_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,5,0,9,6,4] [] [] t120020 = true := by
  decide +kernel
def t120019 : CertTree := (.conflictDup 1 3 5 7)
theorem t120019_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,5,0,9,6,4] [] [] t120019 = true := by
  decide +kernel
def t120018 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120018_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,5,0,9,6,4] [11] [] t120018 = true := by
  decide +kernel
def t120017 : CertTree := (.branch false t159073 [(2,t159074),(4,t159075)])
theorem t120017_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,5,9,11,6,4] [] [] t120017 = true := by
  dsimp only [t120017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159073_ok,t159074_ok,t159075_ok]
  decide +kernel
def t120016 : CertTree := (.branch false t159070 [(2,t159071),(8,t159072)])
theorem t120016_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,5,9,0,6,4] [] [] t120016 = true := by
  dsimp only [t120016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159070_ok,t159071_ok,t159072_ok]
  decide +kernel
def t120015 : CertTree := (.conflictDup 0 3 6 8)
theorem t120015_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,5,9,0,6,4] [] [] t120015 = true := by
  decide +kernel
def t120014 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120014_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,5,9,0,6,4] [11] [] t120014 = true := by
  decide +kernel
def t120013 : CertTree := (.conflictDup 4 6 8 10)
theorem t120013_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,5,0,11,6,4] [] [] t120013 = true := by
  decide +kernel
def t120012 : CertTree := (.conflictDup 3 5 6 8)
theorem t120012_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,5,11,0,6,4] [] [] t120012 = true := by
  decide +kernel
def t120011 : CertTree := (.conflictDup 1 3 5 7)
theorem t120011_ok : checkTreeNode 12 85 12 [1,2,11,7,9,8,5,0,0,6,4] [] [] t120011 = true := by
  decide +kernel
def t120010 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120010_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,5,0,0,6,4] [11] [] t120010 = true := by
  decide +kernel
def t120009 : CertTree := (.branch false t159067 [(2,t159068),(5,t159069)])
theorem t120009_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,5,9,11,6,4] [] [] t120009 = true := by
  dsimp only [t120009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159067_ok,t159068_ok,t159069_ok]
  decide +kernel
def t120008 : CertTree := (.branch false t159064 [(2,t159065),(8,t159066)])
theorem t120008_ok : checkTreeNode 12 85 12 [1,2,0,7,8,11,5,9,0,6,4] [] [] t120008 = true := by
  dsimp only [t120008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159064_ok,t159065_ok,t159066_ok]
  decide +kernel
def t120007 : CertTree := (.conflictDup 0 3 6 8)
theorem t120007_ok : checkTreeNode 12 85 12 [1,2,11,7,8,0,5,9,0,6,4] [] [] t120007 = true := by
  decide +kernel
def t120006 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120006_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,5,9,0,6,4] [11] [] t120006 = true := by
  decide +kernel
def t120005 : CertTree := (.conflictDup 4 6 8 10)
theorem t120005_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,5,0,11,6,4] [] [] t120005 = true := by
  decide +kernel
def t120004 : CertTree := (.branch false t159061 [(2,t159062),(8,t159063)])
theorem t120004_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,5,11,0,6,4] [] [] t120004 = true := by
  dsimp only [t120004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159061_ok,t159062_ok,t159063_ok]
  decide +kernel
def t120003 : CertTree := (.conflictDup 0 3 5 7)
theorem t120003_ok : checkTreeNode 12 85 12 [1,2,11,7,8,9,5,0,0,6,4] [] [] t120003 = true := by
  decide +kernel
def t120002 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120002_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,5,0,0,6,4] [11] [] t120002 = true := by
  decide +kernel
def t82663 : CertTree := (.branch false t120122 [(2,t120123),(3,t120124),(8,t120125)])
theorem t82663_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,5,7,0,6,4] [] [] t82663 = true := by
  dsimp only [t82663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120122_ok,t120123_ok,t120124_ok,t120125_ok]
  decide +kernel
def t82662 : CertTree := (.branch false t120118 [(2,t120119),(4,t120120),(8,t120121)])
theorem t82662_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,5,7,0,6,4] [] [] t82662 = true := by
  dsimp only [t82662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120118_ok,t120119_ok,t120120_ok,t120121_ok]
  decide +kernel
def t82661 : CertTree := (.branch false t120114 [(2,t120115),(3,t120116),(8,t120117)])
theorem t82661_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,5,7,0,6,4] [] [] t82661 = true := by
  dsimp only [t82661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120114_ok,t120115_ok,t120116_ok,t120117_ok]
  decide +kernel
def t82660 : CertTree := (.branch false t120110 [(2,t120111),(5,t120112),(8,t120113)])
theorem t82660_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,5,7,0,6,4] [] [] t82660 = true := by
  dsimp only [t82660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120110_ok,t120111_ok,t120112_ok,t120113_ok]
  decide +kernel
def t82659 : CertTree := (.branch false t120106 [(2,t120107),(4,t120108),(8,t120109)])
theorem t82659_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,5,7,0,6,4] [] [] t82659 = true := by
  dsimp only [t82659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120106_ok,t120107_ok,t120108_ok,t120109_ok]
  decide +kernel
def t82658 : CertTree := (.branch false t120102 [(2,t120103),(5,t120104),(8,t120105)])
theorem t82658_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,5,7,0,6,4] [] [] t82658 = true := by
  dsimp only [t82658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120102_ok,t120103_ok,t120104_ok,t120105_ok]
  decide +kernel
def t82657 : CertTree := (.branch false t120098 [(2,t120099),(3,t120100),(7,t120101)])
theorem t82657_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,5,0,8,6,4] [] [] t82657 = true := by
  dsimp only [t82657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120098_ok,t120099_ok,t120100_ok,t120101_ok]
  decide +kernel
def t82656 : CertTree := (.branch false t120094 [(2,t120095),(4,t120096),(7,t120097)])
theorem t82656_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,5,0,8,6,4] [] [] t82656 = true := by
  dsimp only [t82656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120094_ok,t120095_ok,t120096_ok,t120097_ok]
  decide +kernel
def t82655 : CertTree := (.branch false t120090 [(2,t120091),(3,t120092),(8,t120093)])
theorem t82655_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,5,8,0,6,4] [] [] t82655 = true := by
  dsimp only [t82655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120090_ok,t120091_ok,t120092_ok,t120093_ok]
  decide +kernel
def t82654 : CertTree := (.branch false t120086 [(2,t120087),(4,t120088),(8,t120089)])
theorem t82654_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,5,8,0,6,4] [] [] t82654 = true := by
  dsimp only [t82654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120086_ok,t120087_ok,t120088_ok,t120089_ok]
  decide +kernel
def t82653 : CertTree := (.branch false t120082 [(2,t120083),(3,t120084),(8,t120085)])
theorem t82653_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,5,9,0,6,4] [] [] t82653 = true := by
  dsimp only [t82653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120082_ok,t120083_ok,t120084_ok,t120085_ok]
  decide +kernel
def t82652 : CertTree := (.branch false t120078 [(2,t120079),(7,t120080),(8,t120081)])
theorem t82652_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,5,0,0,6,4] [] [] t82652 = true := by
  dsimp only [t82652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120078_ok,t120079_ok,t120080_ok,t120081_ok]
  decide +kernel
def t82651 : CertTree := (.branch false t120074 [(2,t120075),(4,t120076),(7,t120077)])
theorem t82651_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,5,0,9,6,4] [] [] t82651 = true := by
  dsimp only [t82651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120074_ok,t120075_ok,t120076_ok,t120077_ok]
  decide +kernel
def t82650 : CertTree := (.branch false t120070 [(2,t120071),(4,t120072),(8,t120073)])
theorem t82650_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,5,9,0,6,4] [] [] t82650 = true := by
  dsimp only [t82650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120070_ok,t120071_ok,t120072_ok,t120073_ok]
  decide +kernel
def t82649 : CertTree := (.branch false t120066 [(2,t120067),(7,t120068),(8,t120069)])
theorem t82649_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,5,0,0,6,4] [] [] t82649 = true := by
  dsimp only [t82649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120066_ok,t120067_ok,t120068_ok,t120069_ok]
  decide +kernel
def t82648 : CertTree := (.branch false t120062 [(2,t120063),(5,t120064),(7,t120065)])
theorem t82648_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,5,0,8,6,4] [] [] t82648 = true := by
  dsimp only [t82648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120062_ok,t120063_ok,t120064_ok,t120065_ok]
  decide +kernel
def t82647 : CertTree := (.branch false t120058 [(2,t120059),(3,t120060),(5,t120061)])
theorem t82647_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,5,8,9,6,4] [] [] t82647 = true := by
  dsimp only [t82647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120058_ok,t120059_ok,t120060_ok,t120061_ok]
  decide +kernel
def t82646 : CertTree := (.branch false t120054 [(2,t120055),(3,t120056),(8,t120057)])
theorem t82646_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,5,8,0,6,4] [] [] t82646 = true := by
  dsimp only [t82646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120054_ok,t120055_ok,t120056_ok,t120057_ok]
  decide +kernel
def t82645 : CertTree := (.branch false t120050 [(2,t120051),(5,t120052),(8,t120053)])
theorem t82645_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,5,8,0,6,4] [] [] t82645 = true := by
  dsimp only [t82645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120050_ok,t120051_ok,t120052_ok,t120053_ok]
  decide +kernel
def t82644 : CertTree := (.branch false t120046 [(2,t120047),(3,t120048),(8,t120049)])
theorem t82644_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,5,9,0,6,4] [] [] t82644 = true := by
  dsimp only [t82644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120046_ok,t120047_ok,t120048_ok,t120049_ok]
  decide +kernel
def t82643 : CertTree := (.branch false t120042 [(2,t120043),(7,t120044),(8,t120045)])
theorem t82643_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,5,0,0,6,4] [] [] t82643 = true := by
  dsimp only [t82643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120042_ok,t120043_ok,t120044_ok,t120045_ok]
  decide +kernel
def t82642 : CertTree := (.branch false t120038 [(2,t120039),(5,t120040),(8,t120041)])
theorem t82642_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,5,9,0,6,4] [] [] t82642 = true := by
  dsimp only [t82642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120038_ok,t120039_ok,t120040_ok,t120041_ok]
  decide +kernel
def t82641 : CertTree := (.branch false t120034 [(2,t120035),(7,t120036),(8,t120037)])
theorem t82641_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,5,0,0,6,4] [] [] t82641 = true := by
  dsimp only [t82641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120034_ok,t120035_ok,t120036_ok,t120037_ok]
  decide +kernel
def t82640 : CertTree := (.branch false t120030 [(2,t120031),(5,t120032),(7,t120033)])
theorem t82640_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,5,0,8,6,4] [] [] t82640 = true := by
  dsimp only [t82640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120030_ok,t120031_ok,t120032_ok,t120033_ok]
  decide +kernel
def t82639 : CertTree := (.branch false t120026 [(2,t120027),(4,t120028),(8,t120029)])
theorem t82639_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,5,8,0,6,4] [] [] t82639 = true := by
  dsimp only [t82639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120026_ok,t120027_ok,t120028_ok,t120029_ok]
  decide +kernel
def t82638 : CertTree := (.branch false t120022 [(2,t120023),(5,t120024),(8,t120025)])
theorem t82638_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,5,8,0,6,4] [] [] t82638 = true := by
  dsimp only [t82638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120022_ok,t120023_ok,t120024_ok,t120025_ok]
  decide +kernel
def t82637 : CertTree := (.branch false t120018 [(2,t120019),(4,t120020),(7,t120021)])
theorem t82637_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,5,0,9,6,4] [] [] t82637 = true := by
  dsimp only [t82637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120018_ok,t120019_ok,t120020_ok,t120021_ok]
  decide +kernel
def t82636 : CertTree := (.branch false t120014 [(2,t120015),(4,t120016),(8,t120017)])
theorem t82636_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,5,9,0,6,4] [] [] t82636 = true := by
  dsimp only [t82636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120014_ok,t120015_ok,t120016_ok,t120017_ok]
  decide +kernel
def t82635 : CertTree := (.branch false t120010 [(2,t120011),(7,t120012),(8,t120013)])
theorem t82635_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,5,0,0,6,4] [] [] t82635 = true := by
  dsimp only [t82635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120010_ok,t120011_ok,t120012_ok,t120013_ok]
  decide +kernel
def t82634 : CertTree := (.branch false t120006 [(2,t120007),(5,t120008),(8,t120009)])
theorem t82634_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,5,9,0,6,4] [] [] t82634 = true := by
  dsimp only [t82634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120006_ok,t120007_ok,t120008_ok,t120009_ok]
  decide +kernel
def t82633 : CertTree := (.branch false t120002 [(2,t120003),(7,t120004),(8,t120005)])
theorem t82633_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,5,0,0,6,4] [] [] t82633 = true := by
  dsimp only [t82633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120002_ok,t120003_ok,t120004_ok,t120005_ok]
  decide +kernel
def t46961 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t46961_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,5,7,9,6,4] [] [] t46961 = true := by
  decide +kernel
def t46960 : CertTree := (.advance 9 11 t82663)
theorem t46960_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,5,7,0,6,4] [] [] t46960 = true := by
  dsimp only [t46960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82663_ok]
  decide +kernel
def t46959 : CertTree := (.advance 9 11 t82662)
theorem t46959_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,5,7,0,6,4] [] [] t46959 = true := by
  dsimp only [t46959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82662_ok]
  decide +kernel
def t46958 : CertTree := (.conflictDup 0 3 6 8)
theorem t46958_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,5,7,0,6,4] [] [] t46958 = true := by
  decide +kernel
def t46957 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t46957_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,5,7,0,6,4] [9] [] t46957 = true := by
  decide +kernel
def t46956 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t46956_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,7,9,6,4] [] [] t46956 = true := by
  decide +kernel
def t46955 : CertTree := (.advance 9 11 t82661)
theorem t46955_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,5,7,0,6,4] [] [] t46955 = true := by
  dsimp only [t46955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82661_ok]
  decide +kernel
def t46954 : CertTree := (.advance 9 11 t82660)
theorem t46954_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,5,7,0,6,4] [] [] t46954 = true := by
  dsimp only [t46954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82660_ok]
  decide +kernel
def t46953 : CertTree := (.conflictDup 0 3 6 8)
theorem t46953_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,5,7,0,6,4] [] [] t46953 = true := by
  decide +kernel
def t46952 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t46952_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,7,0,6,4] [9] [] t46952 = true := by
  decide +kernel
def t46951 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t46951_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,7,9,6,4] [] [] t46951 = true := by
  decide +kernel
def t46950 : CertTree := (.advance 9 11 t82659)
theorem t46950_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,5,7,0,6,4] [] [] t46950 = true := by
  dsimp only [t46950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82659_ok]
  decide +kernel
def t46949 : CertTree := (.advance 9 11 t82658)
theorem t46949_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,5,7,0,6,4] [] [] t46949 = true := by
  dsimp only [t46949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82658_ok]
  decide +kernel
def t46948 : CertTree := (.conflictDup 0 3 6 8)
theorem t46948_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,5,7,0,6,4] [] [] t46948 = true := by
  decide +kernel
def t46947 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t46947_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,7,0,6,4] [9] [] t46947 = true := by
  decide +kernel
def t46946 : CertTree := (.conflictDup 6 8 8 10)
theorem t46946_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,5,9,8,6,4] [] [] t46946 = true := by
  decide +kernel
def t46945 : CertTree := (.advance 9 11 t82657)
theorem t46945_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,5,0,8,6,4] [] [] t46945 = true := by
  dsimp only [t46945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82657_ok]
  decide +kernel
def t46944 : CertTree := (.advance 9 11 t82656)
theorem t46944_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,5,0,8,6,4] [] [] t46944 = true := by
  dsimp only [t46944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82656_ok]
  decide +kernel
def t46943 : CertTree := (.conflictDup 0 3 5 7)
theorem t46943_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,5,0,8,6,4] [] [] t46943 = true := by
  decide +kernel
def t46942 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t46942_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,5,0,8,6,4] [9] [] t46942 = true := by
  decide +kernel
def t46941 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t46941_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,5,8,9,6,4] [] [] t46941 = true := by
  decide +kernel
def t46940 : CertTree := (.advance 9 11 t82655)
theorem t46940_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,5,8,0,6,4] [] [] t46940 = true := by
  dsimp only [t46940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82655_ok]
  decide +kernel
def t46939 : CertTree := (.advance 9 11 t82654)
theorem t46939_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,5,8,0,6,4] [] [] t46939 = true := by
  dsimp only [t46939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82654_ok]
  decide +kernel
def t46938 : CertTree := (.conflictDup 0 3 5 7)
theorem t46938_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,5,8,0,6,4] [] [] t46938 = true := by
  decide +kernel
def t46937 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t46937_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,5,8,0,6,4] [9] [] t46937 = true := by
  decide +kernel
def t46936 : CertTree := (.conflictDup 4 6 8 10)
theorem t46936_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,0,9,6,4] [] [] t46936 = true := by
  decide +kernel
def t46935 : CertTree := (.advance 9 11 t82653)
theorem t46935_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,9,0,6,4] [] [] t46935 = true := by
  dsimp only [t46935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82653_ok]
  decide +kernel
def t46934 : CertTree := (.advance 9 11 t82652)
theorem t46934_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,5,0,0,6,4] [] [] t46934 = true := by
  dsimp only [t46934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82652_ok]
  decide +kernel
def t46933 : CertTree := (.conflictDup 0 3 5 7)
theorem t46933_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,5,0,0,6,4] [] [] t46933 = true := by
  decide +kernel
def t46932 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t46932_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,0,0,6,4] [9] [] t46932 = true := by
  decide +kernel
def t46931 : CertTree := (.advance 9 11 t82651)
theorem t46931_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,0,9,6,4] [] [] t46931 = true := by
  dsimp only [t46931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82651_ok]
  decide +kernel
def t46930 : CertTree := (.advance 9 11 t82650)
theorem t46930_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,9,0,6,4] [] [] t46930 = true := by
  dsimp only [t46930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82650_ok]
  decide +kernel
def t46929 : CertTree := (.advance 9 11 t82649)
theorem t46929_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,5,0,0,6,4] [] [] t46929 = true := by
  dsimp only [t46929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82649_ok]
  decide +kernel
def t46928 : CertTree := (.conflictDup 0 3 5 7)
theorem t46928_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,5,0,0,6,4] [] [] t46928 = true := by
  decide +kernel
def t46927 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t46927_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,0,0,6,4] [9] [] t46927 = true := by
  decide +kernel
def t46926 : CertTree := (.conflictDup 6 8 8 10)
theorem t46926_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,9,8,6,4] [] [] t46926 = true := by
  decide +kernel
def t46925 : CertTree := (.conflictDup 5 7 8 10)
theorem t46925_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,5,0,8,6,4] [] [] t46925 = true := by
  decide +kernel
def t46924 : CertTree := (.advance 9 11 t82648)
theorem t46924_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,5,0,8,6,4] [] [] t46924 = true := by
  dsimp only [t46924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82648_ok]
  decide +kernel
def t46923 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t46923_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,5,0,8,6,4] [] [] t46923 = true := by
  decide +kernel
def t46922 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46922_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,0,8,6,4] [9] [] t46922 = true := by
  decide +kernel
def t46921 : CertTree := (.advance 9 11 t82647)
theorem t46921_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,8,9,6,4] [] [] t46921 = true := by
  dsimp only [t46921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82647_ok]
  decide +kernel
def t46920 : CertTree := (.advance 9 11 t82646)
theorem t46920_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,5,8,0,6,4] [] [] t46920 = true := by
  dsimp only [t46920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82646_ok]
  decide +kernel
def t46919 : CertTree := (.advance 9 11 t82645)
theorem t46919_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,5,8,0,6,4] [] [] t46919 = true := by
  dsimp only [t46919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82645_ok]
  decide +kernel
def t46918 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t46918_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,5,8,0,6,4] [] [] t46918 = true := by
  decide +kernel
def t46917 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t46917_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,8,0,6,4] [9] [] t46917 = true := by
  decide +kernel
def t46916 : CertTree := (.conflictDup 4 6 8 10)
theorem t46916_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,0,9,6,4] [] [] t46916 = true := by
  decide +kernel
def t46915 : CertTree := (.advance 9 11 t82644)
theorem t46915_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,9,0,6,4] [] [] t46915 = true := by
  dsimp only [t46915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82644_ok]
  decide +kernel
def t46914 : CertTree := (.advance 9 11 t82643)
theorem t46914_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,5,0,0,6,4] [] [] t46914 = true := by
  dsimp only [t46914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82643_ok]
  decide +kernel
def t46913 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t46913_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,5,0,0,6,4] [] [] t46913 = true := by
  decide +kernel
def t46912 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t46912_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,0,0,6,4] [9] [] t46912 = true := by
  decide +kernel
def t46911 : CertTree := (.conflictDup 3 5 8 10)
theorem t46911_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,5,0,9,6,4] [] [] t46911 = true := by
  decide +kernel
def t46910 : CertTree := (.advance 9 11 t82642)
theorem t46910_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,5,9,0,6,4] [] [] t46910 = true := by
  dsimp only [t46910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82642_ok]
  decide +kernel
def t46909 : CertTree := (.advance 9 11 t82641)
theorem t46909_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,5,0,0,6,4] [] [] t46909 = true := by
  dsimp only [t46909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82641_ok]
  decide +kernel
def t46908 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t46908_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,5,0,0,6,4] [] [] t46908 = true := by
  decide +kernel
def t46907 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t46907_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,5,0,0,6,4] [9] [] t46907 = true := by
  decide +kernel
def t46906 : CertTree := (.conflictDup 6 8 8 10)
theorem t46906_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,9,8,6,4] [] [] t46906 = true := by
  decide +kernel
def t46905 : CertTree := (.conflictDup 5 7 8 10)
theorem t46905_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,5,0,8,6,4] [] [] t46905 = true := by
  decide +kernel
def t46904 : CertTree := (.advance 9 11 t82640)
theorem t46904_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,5,0,8,6,4] [] [] t46904 = true := by
  dsimp only [t46904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82640_ok]
  decide +kernel
def t46903 : CertTree := (.conflictDup 1 4 8 11)
theorem t46903_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,5,0,8,6,4] [] [] t46903 = true := by
  decide +kernel
def t46902 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t46902_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,0,8,6,4] [9] [] t46902 = true := by
  decide +kernel
def t46901 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t46901_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,8,9,6,4] [] [] t46901 = true := by
  decide +kernel
def t46900 : CertTree := (.advance 9 11 t82639)
theorem t46900_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,5,8,0,6,4] [] [] t46900 = true := by
  dsimp only [t46900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82639_ok]
  decide +kernel
def t46899 : CertTree := (.advance 9 11 t82638)
theorem t46899_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,5,8,0,6,4] [] [] t46899 = true := by
  dsimp only [t46899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82638_ok]
  decide +kernel
def t46898 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t46898_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,5,8,0,6,4] [] [] t46898 = true := by
  decide +kernel
def t46897 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t46897_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,8,0,6,4] [9] [] t46897 = true := by
  decide +kernel
def t46896 : CertTree := (.advance 9 11 t82637)
theorem t46896_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,0,9,6,4] [] [] t46896 = true := by
  dsimp only [t46896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82637_ok]
  decide +kernel
def t46895 : CertTree := (.advance 9 11 t82636)
theorem t46895_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,9,0,6,4] [] [] t46895 = true := by
  dsimp only [t46895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82636_ok]
  decide +kernel
def t46894 : CertTree := (.advance 9 11 t82635)
theorem t46894_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,5,0,0,6,4] [] [] t46894 = true := by
  dsimp only [t46894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82635_ok]
  decide +kernel
def t46893 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t46893_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,5,0,0,6,4] [] [] t46893 = true := by
  decide +kernel
def t46892 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t46892_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,0,0,6,4] [9] [] t46892 = true := by
  decide +kernel
def t46891 : CertTree := (.conflictDup 3 5 8 10)
theorem t46891_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,5,0,9,6,4] [] [] t46891 = true := by
  decide +kernel
def t46890 : CertTree := (.advance 9 11 t82634)
theorem t46890_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,5,9,0,6,4] [] [] t46890 = true := by
  dsimp only [t46890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82634_ok]
  decide +kernel
def t46889 : CertTree := (.advance 9 11 t82633)
theorem t46889_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,5,0,0,6,4] [] [] t46889 = true := by
  dsimp only [t46889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82633_ok]
  decide +kernel
def t46888 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t46888_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,5,0,0,6,4] [] [] t46888 = true := by
  decide +kernel
def t46887 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t46887_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,5,0,0,6,4] [9] [] t46887 = true := by
  decide +kernel
def t23846 : CertTree := (.dual 6 [(1,p 0x113cd24418820c2)] [])
theorem t23846_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,7,8,6,4] [] [] t23846 = true := by
  decide +kernel
def t23845 : CertTree := (.branch false t46957 [(2,t46958),(3,t46959),(4,t46960),(8,t46961)])
theorem t23845_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,5,7,0,6,4] [] [] t23845 = true := by
  dsimp only [t23845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46957_ok,t46958_ok,t46959_ok,t46960_ok,t46961_ok]
  decide +kernel
def t23844 : CertTree := (.branch false t46952 [(2,t46953),(3,t46954),(5,t46955),(8,t46956)])
theorem t23844_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,5,7,0,6,4] [] [] t23844 = true := by
  dsimp only [t23844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46952_ok,t46953_ok,t46954_ok,t46955_ok,t46956_ok]
  decide +kernel
def t23843 : CertTree := (.branch false t46947 [(2,t46948),(4,t46949),(5,t46950),(8,t46951)])
theorem t23843_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,5,7,0,6,4] [] [] t23843 = true := by
  dsimp only [t23843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46947_ok,t46948_ok,t46949_ok,t46950_ok,t46951_ok]
  decide +kernel
def t23842 : CertTree := (.conflictDup 1 3 9 11)
theorem t23842_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,5,7,0,6,4] [] [] t23842 = true := by
  decide +kernel
def t23841 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t23841_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,7,0,6,4] [8] [] t23841 = true := by
  decide +kernel
def t23840 : CertTree := (.branch false t46942 [(2,t46943),(3,t46944),(4,t46945),(7,t46946)])
theorem t23840_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,0,8,6,4] [] [] t23840 = true := by
  dsimp only [t23840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46942_ok,t46943_ok,t46944_ok,t46945_ok,t46946_ok]
  decide +kernel
def t23839 : CertTree := (.branch false t46937 [(2,t46938),(3,t46939),(4,t46940),(8,t46941)])
theorem t23839_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,8,0,6,4] [] [] t23839 = true := by
  dsimp only [t23839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46937_ok,t46938_ok,t46939_ok,t46940_ok,t46941_ok]
  decide +kernel
def t23838 : CertTree := (.branch false t46932 [(2,t46933),(3,t46934),(7,t46935),(8,t46936)])
theorem t23838_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,5,0,0,6,4] [] [] t23838 = true := by
  dsimp only [t23838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46932_ok,t46933_ok,t46934_ok,t46935_ok,t46936_ok]
  decide +kernel
def t23837 : CertTree := (.branch false t46927 [(2,t46928),(4,t46929),(7,t46930),(8,t46931)])
theorem t23837_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,5,0,0,6,4] [] [] t23837 = true := by
  dsimp only [t23837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46927_ok,t46928_ok,t46929_ok,t46930_ok,t46931_ok]
  decide +kernel
def t23836 : CertTree := (.conflictDup 1 3 9 11)
theorem t23836_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,5,0,0,6,4] [] [] t23836 = true := by
  decide +kernel
def t23835 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t23835_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,0,0,6,4] [8] [] t23835 = true := by
  decide +kernel
def t23834 : CertTree := (.branch false t46922 [(2,t46923),(3,t46924),(5,t46925),(7,t46926)])
theorem t23834_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,0,8,6,4] [] [] t23834 = true := by
  dsimp only [t23834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46922_ok,t46923_ok,t46924_ok,t46925_ok,t46926_ok]
  decide +kernel
def t23833 : CertTree := (.branch false t46917 [(2,t46918),(3,t46919),(5,t46920),(8,t46921)])
theorem t23833_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,8,0,6,4] [] [] t23833 = true := by
  dsimp only [t23833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46917_ok,t46918_ok,t46919_ok,t46920_ok,t46921_ok]
  decide +kernel
def t23832 : CertTree := (.branch false t46912 [(2,t46913),(3,t46914),(7,t46915),(8,t46916)])
theorem t23832_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,5,0,0,6,4] [] [] t23832 = true := by
  dsimp only [t23832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46912_ok,t46913_ok,t46914_ok,t46915_ok,t46916_ok]
  decide +kernel
def t23831 : CertTree := (.branch false t46907 [(2,t46908),(5,t46909),(7,t46910),(8,t46911)])
theorem t23831_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,5,0,0,6,4] [] [] t23831 = true := by
  dsimp only [t23831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46907_ok,t46908_ok,t46909_ok,t46910_ok,t46911_ok]
  decide +kernel
def t23830 : CertTree := (.conflictDup 1 3 9 11)
theorem t23830_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,5,0,0,6,4] [] [] t23830 = true := by
  decide +kernel
def t23829 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t23829_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,0,0,6,4] [8] [] t23829 = true := by
  decide +kernel
def t23828 : CertTree := (.branch false t46902 [(2,t46903),(4,t46904),(5,t46905),(7,t46906)])
theorem t23828_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,0,8,6,4] [] [] t23828 = true := by
  dsimp only [t23828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46902_ok,t46903_ok,t46904_ok,t46905_ok,t46906_ok]
  decide +kernel
def t23827 : CertTree := (.branch false t46897 [(2,t46898),(4,t46899),(5,t46900),(8,t46901)])
theorem t23827_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,8,0,6,4] [] [] t23827 = true := by
  dsimp only [t23827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46897_ok,t46898_ok,t46899_ok,t46900_ok,t46901_ok]
  decide +kernel
def t23826 : CertTree := (.branch false t46892 [(2,t46893),(4,t46894),(7,t46895),(8,t46896)])
theorem t23826_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,5,0,0,6,4] [] [] t23826 = true := by
  dsimp only [t23826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46892_ok,t46893_ok,t46894_ok,t46895_ok,t46896_ok]
  decide +kernel
def t23825 : CertTree := (.branch false t46887 [(2,t46888),(5,t46889),(7,t46890),(8,t46891)])
theorem t23825_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,5,0,0,6,4] [] [] t23825 = true := by
  dsimp only [t23825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46887_ok,t46888_ok,t46889_ok,t46890_ok,t46891_ok]
  decide +kernel
def t23824 : CertTree := (.conflictDup 1 3 9 11)
theorem t23824_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,5,0,0,6,4] [] [] t23824 = true := by
  decide +kernel
def t23823 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t23823_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,0,0,6,4] [8] [] t23823 = true := by
  decide +kernel
def t11377 : CertTree := (.branch false t23841 [(2,t23842),(3,t23843),(4,t23844),(5,t23845),(8,t23846)])
theorem t11377_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,7,0,6,4] [] [] t11377 = true := by
  dsimp only [t11377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23841_ok,t23842_ok,t23843_ok,t23844_ok,t23845_ok,t23846_ok]
  decide +kernel
def t11376 : CertTree := (.branch false t23835 [(2,t23836),(3,t23837),(4,t23838),(7,t23839),(8,t23840)])
theorem t11376_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,5,0,0,6,4] [] [] t11376 = true := by
  dsimp only [t11376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23835_ok,t23836_ok,t23837_ok,t23838_ok,t23839_ok,t23840_ok]
  decide +kernel
def t11375 : CertTree := (.branch false t23829 [(2,t23830),(3,t23831),(5,t23832),(7,t23833),(8,t23834)])
theorem t11375_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,5,0,0,6,4] [] [] t11375 = true := by
  dsimp only [t11375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23829_ok,t23830_ok,t23831_ok,t23832_ok,t23833_ok,t23834_ok]
  decide +kernel
def t11374 : CertTree := (.branch false t23823 [(2,t23824),(4,t23825),(5,t23826),(7,t23827),(8,t23828)])
theorem t11374_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,5,0,0,6,4] [] [] t11374 = true := by
  dsimp only [t11374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23823_ok,t23824_ok,t23825_ok,t23826_ok,t23827_ok,t23828_ok]
  decide +kernel
end Pure12L85
