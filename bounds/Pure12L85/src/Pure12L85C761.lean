import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210338 : CertTree := (.conflictDup 2 4 8 11)
theorem t210338_ok : checkTreeNode 12 85 17 [1,3,11,13,5,7,10,9,16,2,6] [] [] t210338 = true := by
  decide +kernel
def t210337 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210337_ok : checkTreeNode 12 85 17 [1,3,11,13,5,7,10,9,0,2,6] [16] [] t210337 = true := by
  decide +kernel
def t208718 : CertTree := (.branch false t210337 [(8,t210338)])
theorem t208718_ok : checkTreeNode 12 85 16 [1,3,11,13,5,7,10,9,0,2,6] [] [] t208718 = true := by
  dsimp only [t208718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210337_ok,t210338_ok]
  decide +kernel
def t208575 : CertTree := (.conflictDup 3 6 7 11)
theorem t208575_ok : checkTreeNode 12 85 16 [1,4,14,11,12,8,2,15,7,6,3] [] [] t208575 = true := by
  decide +kernel
def t208574 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208574_ok : checkTreeNode 12 85 16 [1,4,14,11,12,8,2,0,7,6,3] [15] [] t208574 = true := by
  decide +kernel
def t203116 : CertTree := (.advance 0 3 t208718)
theorem t203116_ok : checkTreeNode 12 85 15 [1,3,11,13,5,7,10,9,0,2,6] [] [] t203116 = true := by
  dsimp only [t203116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208718_ok]
  decide +kernel
def t202703 : CertTree := (.conflictDup 6 8 8 11)
theorem t202703_ok : checkTreeNode 12 85 15 [1,4,0,12,11,8,2,14,7,6,3] [] [] t202703 = true := by
  decide +kernel
def t202702 : CertTree := (.conflictDup 0 3 4 6)
theorem t202702_ok : checkTreeNode 12 85 15 [1,4,14,12,11,8,2,0,7,6,3] [] [] t202702 = true := by
  decide +kernel
def t202701 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202701_ok : checkTreeNode 12 85 15 [1,4,0,12,11,8,2,0,7,6,3] [14] [] t202701 = true := by
  decide +kernel
def t202700 : CertTree := (.conflictDup 6 8 8 11)
theorem t202700_ok : checkTreeNode 12 85 15 [1,4,0,11,12,8,2,14,7,6,3] [] [] t202700 = true := by
  decide +kernel
def t202699 : CertTree := (.branch false t208574 [(7,t208575)])
theorem t202699_ok : checkTreeNode 12 85 15 [1,4,14,11,12,8,2,0,7,6,3] [] [] t202699 = true := by
  dsimp only [t202699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208574_ok,t208575_ok]
  decide +kernel
def t202698 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202698_ok : checkTreeNode 12 85 15 [1,4,0,11,12,8,2,0,7,6,3] [14] [] t202698 = true := by
  decide +kernel
def t202697 : CertTree := (.conflictDup 6 8 8 11)
theorem t202697_ok : checkTreeNode 12 85 15 [1,4,0,11,8,10,2,14,7,6,3] [] [] t202697 = true := by
  decide +kernel
def t202696 : CertTree := (.conflictDup 1 3 4 6)
theorem t202696_ok : checkTreeNode 12 85 15 [1,4,14,11,8,10,2,0,7,6,3] [] [] t202696 = true := by
  decide +kernel
def t202695 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202695_ok : checkTreeNode 12 85 15 [1,4,0,11,8,10,2,0,7,6,3] [14] [] t202695 = true := by
  decide +kernel
def t202694 : CertTree := (.conflictDup 6 8 8 11)
theorem t202694_ok : checkTreeNode 12 85 15 [1,4,0,8,11,10,2,14,7,6,3] [] [] t202694 = true := by
  decide +kernel
def t202693 : CertTree := (.conflictDup 0 3 3 5)
theorem t202693_ok : checkTreeNode 12 85 15 [1,4,14,8,11,10,2,0,7,6,3] [] [] t202693 = true := by
  decide +kernel
def t202692 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202692_ok : checkTreeNode 12 85 15 [1,4,0,8,11,10,2,0,7,6,3] [14] [] t202692 = true := by
  decide +kernel
def t202691 : CertTree := (.conflictDup 4 7 8 10)
theorem t202691_ok : checkTreeNode 12 85 15 [1,4,0,12,7,11,2,8,14,6,3] [] [] t202691 = true := by
  decide +kernel
def t202690 : CertTree := (.conflictDup 1 3 4 6)
theorem t202690_ok : checkTreeNode 12 85 15 [1,4,14,12,7,11,2,8,0,6,3] [] [] t202690 = true := by
  decide +kernel
def t202689 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202689_ok : checkTreeNode 12 85 15 [1,4,0,12,7,11,2,8,0,6,3] [14] [] t202689 = true := by
  decide +kernel
def t202688 : CertTree := (.conflictDup 4 7 8 10)
theorem t202688_ok : checkTreeNode 12 85 15 [1,4,12,0,7,11,2,8,14,6,3] [] [] t202688 = true := by
  decide +kernel
def t202687 : CertTree := (.conflictDup 3 5 5 8)
theorem t202687_ok : checkTreeNode 12 85 15 [1,4,12,14,7,11,2,8,0,6,3] [] [] t202687 = true := by
  decide +kernel
def t202686 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202686_ok : checkTreeNode 12 85 15 [1,4,12,0,7,11,2,8,0,6,3] [14] [] t202686 = true := by
  decide +kernel
def t202685 : CertTree := (.conflictDup 3 6 6 9)
theorem t202685_ok : checkTreeNode 12 85 15 [1,4,0,12,7,8,2,11,14,6,3] [] [] t202685 = true := by
  decide +kernel
def t202684 : CertTree := (.conflictDup 0 3 3 5)
theorem t202684_ok : checkTreeNode 12 85 15 [1,4,14,12,7,8,2,11,0,6,3] [] [] t202684 = true := by
  decide +kernel
def t202683 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202683_ok : checkTreeNode 12 85 15 [1,4,0,12,7,8,2,11,0,6,3] [14] [] t202683 = true := by
  decide +kernel
def t202682 : CertTree := (.conflictDup 5 8 8 11)
theorem t202682_ok : checkTreeNode 12 85 15 [1,4,0,8,7,11,2,10,14,6,3] [] [] t202682 = true := by
  decide +kernel
def t202681 : CertTree := (.conflictDup 1 3 4 6)
theorem t202681_ok : checkTreeNode 12 85 15 [1,4,14,8,7,11,2,10,0,6,3] [] [] t202681 = true := by
  decide +kernel
def t202680 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202680_ok : checkTreeNode 12 85 15 [1,4,0,8,7,11,2,10,0,6,3] [14] [] t202680 = true := by
  decide +kernel
def t202679 : CertTree := (.conflictDup 5 8 8 11)
theorem t202679_ok : checkTreeNode 12 85 15 [1,4,0,8,7,10,2,11,14,6,3] [] [] t202679 = true := by
  decide +kernel
def t202678 : CertTree := (.conflictDup 0 3 4 7)
theorem t202678_ok : checkTreeNode 12 85 15 [1,4,14,8,7,10,2,11,0,6,3] [] [] t202678 = true := by
  decide +kernel
def t202677 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202677_ok : checkTreeNode 12 85 15 [1,4,0,8,7,10,2,11,0,6,3] [14] [] t202677 = true := by
  decide +kernel
def t190157 : CertTree := (.conflictDup 4 7 7 9)
theorem t190157_ok : checkTreeNode 12 85 14 [1,3,0,11,5,7,10,9,13,2,6] [] [] t190157 = true := by
  decide +kernel
def t190156 : CertTree := (.conflictDup 0 3 5 7)
theorem t190156_ok : checkTreeNode 12 85 14 [1,3,13,11,5,7,10,9,0,2,6] [] [] t190156 = true := by
  decide +kernel
def t190155 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190155_ok : checkTreeNode 12 85 14 [1,3,0,11,5,7,10,9,0,2,6] [13] [] t190155 = true := by
  decide +kernel
def t190154 : CertTree := (.conflictDup 0 3 8 10)
theorem t190154_ok : checkTreeNode 12 85 14 [1,3,11,0,5,7,10,9,13,2,6] [] [] t190154 = true := by
  decide +kernel
def t190153 : CertTree := (.advance 1 3 t203116)
theorem t190153_ok : checkTreeNode 12 85 14 [1,3,11,13,5,7,10,9,0,2,6] [] [] t190153 = true := by
  dsimp only [t190153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203116_ok]
  decide +kernel
def t190152 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190152_ok : checkTreeNode 12 85 14 [1,3,11,0,5,7,10,9,0,2,6] [13] [] t190152 = true := by
  decide +kernel
def t190151 : CertTree := (.conflictDup 3 5 8 10)
theorem t190151_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,11,9,13,2,6] [] [] t190151 = true := by
  decide +kernel
def t190150 : CertTree := (.conflictDup 0 4 5 8)
theorem t190150_ok : checkTreeNode 12 85 14 [1,3,13,10,5,7,11,9,0,2,6] [] [] t190150 = true := by
  decide +kernel
def t190149 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190149_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,11,9,0,2,6] [13] [] t190149 = true := by
  decide +kernel
def t190148 : CertTree := (.conflictDup 4 7 8 11)
theorem t190148_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,9,11,13,2,6] [] [] t190148 = true := by
  decide +kernel
def t190147 : CertTree := (.conflictDup 0 4 5 8)
theorem t190147_ok : checkTreeNode 12 85 14 [1,3,13,10,5,7,9,11,0,2,6] [] [] t190147 = true := by
  decide +kernel
def t190146 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190146_ok : checkTreeNode 12 85 14 [1,3,0,10,5,7,9,11,0,2,6] [13] [] t190146 = true := by
  decide +kernel
def t190145 : CertTree := (.conflictDup 5 7 8 11)
theorem t190145_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,10,9,13,2,6] [] [] t190145 = true := by
  decide +kernel
def t190144 : CertTree := (.conflictDup 1 3 4 6)
theorem t190144_ok : checkTreeNode 12 85 14 [1,3,13,7,5,11,10,9,0,2,6] [] [] t190144 = true := by
  decide +kernel
def t190143 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190143_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,10,9,0,2,6] [13] [] t190143 = true := by
  decide +kernel
def t190142 : CertTree := (.conflictDup 5 7 8 11)
theorem t190142_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,11,9,13,2,6] [] [] t190142 = true := by
  decide +kernel
def t190141 : CertTree := (.conflictDup 2 4 6 8)
theorem t190141_ok : checkTreeNode 12 85 14 [1,3,13,7,5,10,11,9,0,2,6] [] [] t190141 = true := by
  decide +kernel
def t190140 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190140_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,11,9,0,2,6] [13] [] t190140 = true := by
  decide +kernel
def t190139 : CertTree := (.conflictDup 4 7 7 10)
theorem t190139_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,9,10,13,2,6] [] [] t190139 = true := by
  decide +kernel
def t190138 : CertTree := (.conflictDup 2 4 5 7)
theorem t190138_ok : checkTreeNode 12 85 14 [1,3,13,7,5,11,9,10,0,2,6] [] [] t190138 = true := by
  decide +kernel
def t190137 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190137_ok : checkTreeNode 12 85 14 [1,3,0,7,5,11,9,10,0,2,6] [13] [] t190137 = true := by
  decide +kernel
def t190136 : CertTree := (.conflictDup 4 6 8 10)
theorem t190136_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,9,11,13,2,6] [] [] t190136 = true := by
  decide +kernel
def t190135 : CertTree := (.conflictDup 2 4 6 8)
theorem t190135_ok : checkTreeNode 12 85 14 [1,3,13,7,5,10,9,11,0,2,6] [] [] t190135 = true := by
  decide +kernel
def t190134 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190134_ok : checkTreeNode 12 85 14 [1,3,0,7,5,10,9,11,0,2,6] [13] [] t190134 = true := by
  decide +kernel
def t189302 : CertTree := (.branch false t202701 [(2,t202702),(7,t202703)])
theorem t189302_ok : checkTreeNode 12 85 14 [1,4,0,12,11,8,2,0,7,6,3] [] [] t189302 = true := by
  dsimp only [t189302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202701_ok,t202702_ok,t202703_ok]
  decide +kernel
def t189301 : CertTree := (.branch false t202698 [(2,t202699),(7,t202700)])
theorem t189301_ok : checkTreeNode 12 85 14 [1,4,0,11,12,8,2,0,7,6,3] [] [] t189301 = true := by
  dsimp only [t189301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202698_ok,t202699_ok,t202700_ok]
  decide +kernel
def t189300 : CertTree := (.branch false t202695 [(2,t202696),(7,t202697)])
theorem t189300_ok : checkTreeNode 12 85 14 [1,4,0,11,8,10,2,0,7,6,3] [] [] t189300 = true := by
  dsimp only [t189300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202695_ok,t202696_ok,t202697_ok]
  decide +kernel
def t189299 : CertTree := (.branch false t202692 [(2,t202693),(7,t202694)])
theorem t189299_ok : checkTreeNode 12 85 14 [1,4,0,8,11,10,2,0,7,6,3] [] [] t189299 = true := by
  dsimp only [t189299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202692_ok,t202693_ok,t202694_ok]
  decide +kernel
def t189298 : CertTree := (.branch false t202689 [(2,t202690),(8,t202691)])
theorem t189298_ok : checkTreeNode 12 85 14 [1,4,0,12,7,11,2,8,0,6,3] [] [] t189298 = true := by
  dsimp only [t189298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202689_ok,t202690_ok,t202691_ok]
  decide +kernel
def t189297 : CertTree := (.branch false t202686 [(3,t202687),(8,t202688)])
theorem t189297_ok : checkTreeNode 12 85 14 [1,4,12,0,7,11,2,8,0,6,3] [] [] t189297 = true := by
  dsimp only [t189297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202686_ok,t202687_ok,t202688_ok]
  decide +kernel
def t189296 : CertTree := (.conflictDup 5 8 8 11)
theorem t189296_ok : checkTreeNode 12 85 14 [1,4,0,11,7,12,2,8,13,6,3] [] [] t189296 = true := by
  decide +kernel
def t189295 : CertTree := (.conflictDup 0 4 4 8)
theorem t189295_ok : checkTreeNode 12 85 14 [1,4,13,11,7,12,2,8,0,6,3] [] [] t189295 = true := by
  decide +kernel
def t189294 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189294_ok : checkTreeNode 12 85 14 [1,4,0,11,7,12,2,8,0,6,3] [13] [] t189294 = true := by
  decide +kernel
def t189293 : CertTree := (.conflictDup 2 5 7 11)
theorem t189293_ok : checkTreeNode 12 85 14 [1,4,12,11,7,0,2,8,13,6,3] [] [] t189293 = true := by
  decide +kernel
def t189292 : CertTree := (.conflictDup 2 4 5 8)
theorem t189292_ok : checkTreeNode 12 85 14 [1,4,12,11,7,13,2,8,0,6,3] [] [] t189292 = true := by
  decide +kernel
def t189291 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189291_ok : checkTreeNode 12 85 14 [1,4,12,11,7,0,2,8,0,6,3] [13] [] t189291 = true := by
  decide +kernel
def t189290 : CertTree := (.conflictDup 4 6 7 9)
theorem t189290_ok : checkTreeNode 12 85 14 [1,4,11,0,7,13,2,8,12,6,3] [] [] t189290 = true := by
  decide +kernel
def t189289 : CertTree := (.conflictDup 0 4 7 11)
theorem t189289_ok : checkTreeNode 12 85 14 [1,4,11,13,7,0,2,8,12,6,3] [] [] t189289 = true := by
  decide +kernel
def t189288 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t189288_ok : checkTreeNode 12 85 14 [1,4,11,0,7,0,2,8,12,6,3] [13] [] t189288 = true := by
  decide +kernel
def t189287 : CertTree := (.conflictDup 5 8 8 11)
theorem t189287_ok : checkTreeNode 12 85 14 [1,4,11,0,7,12,2,8,13,6,3] [] [] t189287 = true := by
  decide +kernel
def t189286 : CertTree := (.conflictDup 0 4 4 8)
theorem t189286_ok : checkTreeNode 12 85 14 [1,4,11,13,7,12,2,8,0,6,3] [] [] t189286 = true := by
  decide +kernel
def t189285 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189285_ok : checkTreeNode 12 85 14 [1,4,11,0,7,12,2,8,0,6,3] [13] [] t189285 = true := by
  decide +kernel
def t189284 : CertTree := (.conflictDup 3 5 8 10)
theorem t189284_ok : checkTreeNode 12 85 14 [1,4,11,12,7,0,2,8,13,6,3] [] [] t189284 = true := by
  decide +kernel
def t189283 : CertTree := (.conflictDup 2 4 5 8)
theorem t189283_ok : checkTreeNode 12 85 14 [1,4,11,12,7,13,2,8,0,6,3] [] [] t189283 = true := by
  decide +kernel
def t189282 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t189282_ok : checkTreeNode 12 85 14 [1,4,11,12,7,0,2,8,0,6,3] [13] [] t189282 = true := by
  decide +kernel
def t189281 : CertTree := (.branch false t202683 [(2,t202684),(8,t202685)])
theorem t189281_ok : checkTreeNode 12 85 14 [1,4,0,12,7,8,2,11,0,6,3] [] [] t189281 = true := by
  dsimp only [t189281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202683_ok,t202684_ok,t202685_ok]
  decide +kernel
def t189280 : CertTree := (.conflictDup 5 8 8 11)
theorem t189280_ok : checkTreeNode 12 85 14 [1,4,0,11,7,8,2,12,13,6,3] [] [] t189280 = true := by
  decide +kernel
def t189279 : CertTree := (.conflictDup 0 4 4 8)
theorem t189279_ok : checkTreeNode 12 85 14 [1,4,13,11,7,8,2,12,0,6,3] [] [] t189279 = true := by
  decide +kernel
def t189278 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189278_ok : checkTreeNode 12 85 14 [1,4,0,11,7,8,2,12,0,6,3] [13] [] t189278 = true := by
  decide +kernel
def t189277 : CertTree := (.conflictDup 4 6 8 11)
theorem t189277_ok : checkTreeNode 12 85 14 [1,4,0,8,7,13,2,10,11,6,3] [] [] t189277 = true := by
  decide +kernel
def t189276 : CertTree := (.conflictDup 1 3 8 10)
theorem t189276_ok : checkTreeNode 12 85 14 [1,4,13,8,7,0,2,10,11,6,3] [] [] t189276 = true := by
  decide +kernel
def t189275 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t189275_ok : checkTreeNode 12 85 14 [1,4,0,8,7,0,2,10,11,6,3] [13] [] t189275 = true := by
  decide +kernel
def t189274 : CertTree := (.branch false t202680 [(2,t202681),(8,t202682)])
theorem t189274_ok : checkTreeNode 12 85 14 [1,4,0,8,7,11,2,10,0,6,3] [] [] t189274 = true := by
  dsimp only [t189274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202680_ok,t202681_ok,t202682_ok]
  decide +kernel
def t189273 : CertTree := (.branch false t202677 [(2,t202678),(8,t202679)])
theorem t189273_ok : checkTreeNode 12 85 14 [1,4,0,8,7,10,2,11,0,6,3] [] [] t189273 = true := by
  dsimp only [t189273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202677_ok,t202678_ok,t202679_ok]
  decide +kernel
def t164257 : CertTree := (.branch false t190155 [(2,t190156),(8,t190157)])
theorem t164257_ok : checkTreeNode 12 85 13 [1,3,0,11,5,7,10,9,0,2,6] [] [] t164257 = true := by
  dsimp only [t164257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190155_ok,t190156_ok,t190157_ok]
  decide +kernel
def t164256 : CertTree := (.branch false t190152 [(3,t190153),(8,t190154)])
theorem t164256_ok : checkTreeNode 12 85 13 [1,3,11,0,5,7,10,9,0,2,6] [] [] t164256 = true := by
  dsimp only [t164256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190152_ok,t190153_ok,t190154_ok]
  decide +kernel
def t164255 : CertTree := (.branch false t190149 [(2,t190150),(8,t190151)])
theorem t164255_ok : checkTreeNode 12 85 13 [1,3,0,10,5,7,11,9,0,2,6] [] [] t164255 = true := by
  dsimp only [t164255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190149_ok,t190150_ok,t190151_ok]
  decide +kernel
def t164254 : CertTree := (.branch false t190146 [(2,t190147),(8,t190148)])
theorem t164254_ok : checkTreeNode 12 85 13 [1,3,0,10,5,7,9,11,0,2,6] [] [] t164254 = true := by
  dsimp only [t164254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190146_ok,t190147_ok,t190148_ok]
  decide +kernel
def t164253 : CertTree := (.branch false t190143 [(2,t190144),(8,t190145)])
theorem t164253_ok : checkTreeNode 12 85 13 [1,3,0,7,5,11,10,9,0,2,6] [] [] t164253 = true := by
  dsimp only [t164253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190143_ok,t190144_ok,t190145_ok]
  decide +kernel
def t164252 : CertTree := (.branch false t190140 [(2,t190141),(8,t190142)])
theorem t164252_ok : checkTreeNode 12 85 13 [1,3,0,7,5,10,11,9,0,2,6] [] [] t164252 = true := by
  dsimp only [t164252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190140_ok,t190141_ok,t190142_ok]
  decide +kernel
def t164251 : CertTree := (.branch false t190137 [(2,t190138),(8,t190139)])
theorem t164251_ok : checkTreeNode 12 85 13 [1,3,0,7,5,11,9,10,0,2,6] [] [] t164251 = true := by
  dsimp only [t164251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190137_ok,t190138_ok,t190139_ok]
  decide +kernel
def t164250 : CertTree := (.branch false t190134 [(2,t190135),(8,t190136)])
theorem t164250_ok : checkTreeNode 12 85 13 [1,3,0,7,5,10,9,11,0,2,6] [] [] t164250 = true := by
  dsimp only [t164250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190134_ok,t190135_ok,t190136_ok]
  decide +kernel
def t162822 : CertTree := (.conflictDup 4 6 7 9)
theorem t162822_ok : checkTreeNode 12 85 13 [1,4,0,0,11,8,2,12,7,6,3] [] [] t162822 = true := by
  decide +kernel
def t162821 : CertTree := (.advance 8 10 t189302)
theorem t162821_ok : checkTreeNode 12 85 13 [1,4,0,12,11,8,2,0,7,6,3] [] [] t162821 = true := by
  dsimp only [t162821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189302_ok]
  decide +kernel
def t162820 : CertTree := (.conflictDup 1 3 8 11)
theorem t162820_ok : checkTreeNode 12 85 13 [1,4,12,0,11,8,2,0,7,6,3] [] [] t162820 = true := by
  decide +kernel
def t162819 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t162819_ok : checkTreeNode 12 85 13 [1,4,0,0,11,8,2,0,7,6,3] [12] [] t162819 = true := by
  decide +kernel
def t162818 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t162818_ok : checkTreeNode 12 85 13 [1,4,0,11,0,8,2,12,7,6,3] [] [] t162818 = true := by
  decide +kernel
def t162817 : CertTree := (.advance 8 10 t189301)
theorem t162817_ok : checkTreeNode 12 85 13 [1,4,0,11,12,8,2,0,7,6,3] [] [] t162817 = true := by
  dsimp only [t162817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189301_ok]
  decide +kernel
def t162816 : CertTree := (.conflictDup 1 3 8 11)
theorem t162816_ok : checkTreeNode 12 85 13 [1,4,12,11,0,8,2,0,7,6,3] [] [] t162816 = true := by
  decide +kernel
def t162815 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162815_ok : checkTreeNode 12 85 13 [1,4,0,11,0,8,2,0,7,6,3] [12] [] t162815 = true := by
  decide +kernel
def t162814 : CertTree := (.advance 8 10 t189300)
theorem t162814_ok : checkTreeNode 12 85 13 [1,4,0,11,8,10,2,0,7,6,3] [] [] t162814 = true := by
  dsimp only [t162814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189300_ok]
  decide +kernel
def t162813 : CertTree := (.conflictDup 1 4 7 10)
theorem t162813_ok : checkTreeNode 12 85 13 [1,4,10,11,8,0,2,12,7,6,3] [] [] t162813 = true := by
  decide +kernel
def t162812 : CertTree := (.conflictDup 1 3 5 7)
theorem t162812_ok : checkTreeNode 12 85 13 [1,4,10,11,8,12,2,0,7,6,3] [] [] t162812 = true := by
  decide +kernel
def t162811 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t162811_ok : checkTreeNode 12 85 13 [1,4,10,11,8,0,2,0,7,6,3] [12] [] t162811 = true := by
  decide +kernel
def t162810 : CertTree := (.advance 8 10 t189299)
theorem t162810_ok : checkTreeNode 12 85 13 [1,4,0,8,11,10,2,0,7,6,3] [] [] t162810 = true := by
  dsimp only [t162810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189299_ok]
  decide +kernel
def t162809 : CertTree := (.conflictDup 4 6 7 9)
theorem t162809_ok : checkTreeNode 12 85 13 [1,4,0,0,7,12,2,8,11,6,3] [] [] t162809 = true := by
  decide +kernel
def t162808 : CertTree := (.conflictDup 3 5 7 9)
theorem t162808_ok : checkTreeNode 12 85 13 [1,4,0,12,7,0,2,8,11,6,3] [] [] t162808 = true := by
  decide +kernel
def t162807 : CertTree := (.conflictDup 0 3 8 10)
theorem t162807_ok : checkTreeNode 12 85 13 [1,4,12,0,7,0,2,8,11,6,3] [] [] t162807 = true := by
  decide +kernel
def t162806 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t162806_ok : checkTreeNode 12 85 13 [1,4,0,0,7,0,2,8,11,6,3] [12] [] t162806 = true := by
  decide +kernel
def t162805 : CertTree := (.conflictDup 5 8 8 11)
theorem t162805_ok : checkTreeNode 12 85 13 [1,4,0,0,7,11,2,8,12,6,3] [] [] t162805 = true := by
  decide +kernel
def t162804 : CertTree := (.advance 5 7 t189298)
theorem t162804_ok : checkTreeNode 12 85 13 [1,4,0,12,7,11,2,8,0,6,3] [] [] t162804 = true := by
  dsimp only [t162804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189298_ok]
  decide +kernel
def t162803 : CertTree := (.advance 5 7 t189297)
theorem t162803_ok : checkTreeNode 12 85 13 [1,4,12,0,7,11,2,8,0,6,3] [] [] t162803 = true := by
  dsimp only [t162803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189297_ok]
  decide +kernel
def t162802 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t162802_ok : checkTreeNode 12 85 13 [1,4,0,0,7,11,2,8,0,6,3] [12] [] t162802 = true := by
  decide +kernel
def t162801 : CertTree := (.conflictDup 3 5 8 10)
theorem t162801_ok : checkTreeNode 12 85 13 [1,4,0,11,7,0,2,8,12,6,3] [] [] t162801 = true := by
  decide +kernel
def t162800 : CertTree := (.branch false t189294 [(2,t189295),(8,t189296)])
theorem t162800_ok : checkTreeNode 12 85 13 [1,4,0,11,7,12,2,8,0,6,3] [] [] t162800 = true := by
  dsimp only [t162800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189294_ok,t189295_ok,t189296_ok]
  decide +kernel
def t162799 : CertTree := (.branch false t189291 [(5,t189292),(8,t189293)])
theorem t162799_ok : checkTreeNode 12 85 13 [1,4,12,11,7,0,2,8,0,6,3] [] [] t162799 = true := by
  dsimp only [t162799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189291_ok,t189292_ok,t189293_ok]
  decide +kernel
def t162798 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t162798_ok : checkTreeNode 12 85 13 [1,4,0,11,7,0,2,8,0,6,3] [12] [] t162798 = true := by
  decide +kernel
def t162797 : CertTree := (.branch false t189288 [(3,t189289),(5,t189290)])
theorem t162797_ok : checkTreeNode 12 85 13 [1,4,11,0,7,0,2,8,12,6,3] [] [] t162797 = true := by
  dsimp only [t162797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189288_ok,t189289_ok,t189290_ok]
  decide +kernel
def t162796 : CertTree := (.branch false t189285 [(3,t189286),(8,t189287)])
theorem t162796_ok : checkTreeNode 12 85 13 [1,4,11,0,7,12,2,8,0,6,3] [] [] t162796 = true := by
  dsimp only [t162796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189285_ok,t189286_ok,t189287_ok]
  decide +kernel
def t162795 : CertTree := (.branch false t189282 [(5,t189283),(8,t189284)])
theorem t162795_ok : checkTreeNode 12 85 13 [1,4,11,12,7,0,2,8,0,6,3] [] [] t162795 = true := by
  dsimp only [t162795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189282_ok,t189283_ok,t189284_ok]
  decide +kernel
def t162794 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162794_ok : checkTreeNode 12 85 13 [1,4,11,0,7,0,2,8,0,6,3] [12] [] t162794 = true := by
  decide +kernel
def t162793 : CertTree := (.conflictDup 5 8 8 11)
theorem t162793_ok : checkTreeNode 12 85 13 [1,4,0,0,7,8,2,11,12,6,3] [] [] t162793 = true := by
  decide +kernel
def t162792 : CertTree := (.advance 6 8 t189281)
theorem t162792_ok : checkTreeNode 12 85 13 [1,4,0,12,7,8,2,11,0,6,3] [] [] t162792 = true := by
  dsimp only [t162792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189281_ok]
  decide +kernel
def t162791 : CertTree := (.conflictDup 0 3 4 7)
theorem t162791_ok : checkTreeNode 12 85 13 [1,4,12,0,7,8,2,11,0,6,3] [] [] t162791 = true := by
  decide +kernel
def t162790 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t162790_ok : checkTreeNode 12 85 13 [1,4,0,0,7,8,2,11,0,6,3] [12] [] t162790 = true := by
  decide +kernel
def t162789 : CertTree := (.conflictDup 3 5 8 10)
theorem t162789_ok : checkTreeNode 12 85 13 [1,4,0,11,7,8,2,0,12,6,3] [] [] t162789 = true := by
  decide +kernel
def t162788 : CertTree := (.branch false t189278 [(2,t189279),(8,t189280)])
theorem t162788_ok : checkTreeNode 12 85 13 [1,4,0,11,7,8,2,12,0,6,3] [] [] t162788 = true := by
  dsimp only [t162788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189278_ok,t189279_ok,t189280_ok]
  decide +kernel
def t162787 : CertTree := (.conflictDup 0 3 4 7)
theorem t162787_ok : checkTreeNode 12 85 13 [1,4,12,11,7,8,2,0,0,6,3] [] [] t162787 = true := by
  decide +kernel
def t162786 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162786_ok : checkTreeNode 12 85 13 [1,4,0,11,7,8,2,0,0,6,3] [12] [] t162786 = true := by
  decide +kernel
def t162785 : CertTree := (.conflictDup 4 6 8 11)
theorem t162785_ok : checkTreeNode 12 85 13 [1,4,0,8,7,12,2,11,10,6,3] [] [] t162785 = true := by
  decide +kernel
def t162784 : CertTree := (.conflictDup 1 3 8 10)
theorem t162784_ok : checkTreeNode 12 85 13 [1,4,12,8,7,0,2,11,10,6,3] [] [] t162784 = true := by
  decide +kernel
def t162783 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t162783_ok : checkTreeNode 12 85 13 [1,4,0,8,7,0,2,11,10,6,3] [12] [] t162783 = true := by
  decide +kernel
def t162782 : CertTree := (.conflictDup 3 7 7 10)
theorem t162782_ok : checkTreeNode 12 85 13 [1,4,0,8,7,11,2,12,10,6,3] [] [] t162782 = true := by
  decide +kernel
def t162781 : CertTree := (.conflictDup 1 3 8 10)
theorem t162781_ok : checkTreeNode 12 85 13 [1,4,12,8,7,11,2,0,10,6,3] [] [] t162781 = true := by
  decide +kernel
def t162780 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t162780_ok : checkTreeNode 12 85 13 [1,4,0,8,7,11,2,0,10,6,3] [12] [] t162780 = true := by
  decide +kernel
def t162779 : CertTree := (.branch false t189275 [(2,t189276),(5,t189277)])
theorem t162779_ok : checkTreeNode 12 85 13 [1,4,0,8,7,0,2,10,11,6,3] [] [] t162779 = true := by
  dsimp only [t162779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189275_ok,t189276_ok,t189277_ok]
  decide +kernel
def t162778 : CertTree := (.advance 5 7 t189274)
theorem t162778_ok : checkTreeNode 12 85 13 [1,4,0,8,7,11,2,10,0,6,3] [] [] t162778 = true := by
  dsimp only [t162778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189274_ok]
  decide +kernel
def t162777 : CertTree := (.advance 6 8 t189273)
theorem t162777_ok : checkTreeNode 12 85 13 [1,4,0,8,7,10,2,11,0,6,3] [] [] t162777 = true := by
  dsimp only [t162777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189273_ok]
  decide +kernel
def t126973 : CertTree := (.conflictDup 6 8 8 11)
theorem t126973_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,10,9,11,2,6] [] [] t126973 = true := by
  decide +kernel
def t126972 : CertTree := (.advance 4 6 t164257)
theorem t126972_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,10,9,0,2,6] [] [] t126972 = true := by
  dsimp only [t126972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164257_ok]
  decide +kernel
def t126971 : CertTree := (.advance 4 6 t164256)
theorem t126971_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,10,9,0,2,6] [] [] t126971 = true := by
  dsimp only [t126971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164256_ok]
  decide +kernel
def t126970 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126970_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,10,9,0,2,6] [11] [] t126970 = true := by
  decide +kernel
def t126969 : CertTree := (.conflictDup 3 6 7 10)
theorem t126969_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,0,9,11,2,6] [] [] t126969 = true := by
  decide +kernel
def t126968 : CertTree := (.advance 4 6 t164255)
theorem t126968_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,11,9,0,2,6] [] [] t126968 = true := by
  dsimp only [t126968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164255_ok]
  decide +kernel
def t126967 : CertTree := (.conflictDup 0 3 3 5)
theorem t126967_ok : checkTreeNode 12 85 12 [1,3,11,10,5,7,0,9,0,2,6] [] [] t126967 = true := by
  decide +kernel
def t126966 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126966_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,0,9,0,2,6] [11] [] t126966 = true := by
  decide +kernel
def t126965 : CertTree := (.conflictDup 6 8 8 11)
theorem t126965_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,9,10,11,2,6] [] [] t126965 = true := by
  decide +kernel
def t126964 : CertTree := (.conflictDup 3 5 5 7)
theorem t126964_ok : checkTreeNode 12 85 12 [1,3,0,11,5,7,9,10,0,2,6] [] [] t126964 = true := by
  decide +kernel
def t126963 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t126963_ok : checkTreeNode 12 85 12 [1,3,11,0,5,7,9,10,0,2,6] [] [] t126963 = true := by
  decide +kernel
def t126962 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126962_ok : checkTreeNode 12 85 12 [1,3,0,0,5,7,9,10,0,2,6] [11] [] t126962 = true := by
  decide +kernel
def t126961 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t126961_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,9,0,11,2,6] [] [] t126961 = true := by
  decide +kernel
def t126960 : CertTree := (.advance 4 6 t164254)
theorem t126960_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,9,11,0,2,6] [] [] t126960 = true := by
  dsimp only [t126960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164254_ok]
  decide +kernel
def t126959 : CertTree := (.conflictDup 2 4 4 7)
theorem t126959_ok : checkTreeNode 12 85 12 [1,3,11,10,5,7,9,0,0,2,6] [] [] t126959 = true := by
  decide +kernel
def t126958 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126958_ok : checkTreeNode 12 85 12 [1,3,0,10,5,7,9,0,0,2,6] [11] [] t126958 = true := by
  decide +kernel
def t126957 : CertTree := (.conflictDup 3 6 7 9)
theorem t126957_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,0,10,11,2,6] [] [] t126957 = true := by
  decide +kernel
def t126956 : CertTree := (.conflictDup 3 6 6 8)
theorem t126956_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,11,10,0,2,6] [] [] t126956 = true := by
  decide +kernel
def t126955 : CertTree := (.conflictDup 1 3 3 5)
theorem t126955_ok : checkTreeNode 12 85 12 [1,3,11,9,5,7,0,10,0,2,6] [] [] t126955 = true := by
  decide +kernel
def t126954 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126954_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,0,10,0,2,6] [11] [] t126954 = true := by
  decide +kernel
def t126953 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t126953_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,10,0,11,2,6] [] [] t126953 = true := by
  decide +kernel
def t126952 : CertTree := (.conflictDup 3 6 6 8)
theorem t126952_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,10,11,0,2,6] [] [] t126952 = true := by
  decide +kernel
def t126951 : CertTree := (.conflictDup 1 3 3 5)
theorem t126951_ok : checkTreeNode 12 85 12 [1,3,11,9,5,7,10,0,0,2,6] [] [] t126951 = true := by
  decide +kernel
def t126950 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126950_ok : checkTreeNode 12 85 12 [1,3,0,9,5,7,10,0,0,2,6] [11] [] t126950 = true := by
  decide +kernel
def t126949 : CertTree := (.conflictDup 6 8 8 11)
theorem t126949_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,10,9,11,2,6] [] [] t126949 = true := by
  decide +kernel
def t126948 : CertTree := (.advance 3 5 t164253)
theorem t126948_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,10,9,0,2,6] [] [] t126948 = true := by
  dsimp only [t126948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164253_ok]
  decide +kernel
def t126947 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t126947_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,10,9,0,2,6] [] [] t126947 = true := by
  decide +kernel
def t126946 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126946_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,10,9,0,2,6] [11] [] t126946 = true := by
  decide +kernel
def t126945 : CertTree := (.conflictDup 3 6 7 10)
theorem t126945_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,0,9,11,2,6] [] [] t126945 = true := by
  decide +kernel
def t126944 : CertTree := (.advance 3 5 t164252)
theorem t126944_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,11,9,0,2,6] [] [] t126944 = true := by
  dsimp only [t126944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164252_ok]
  decide +kernel
def t126943 : CertTree := (.conflictDup 0 3 4 6)
theorem t126943_ok : checkTreeNode 12 85 12 [1,3,11,7,5,10,0,9,0,2,6] [] [] t126943 = true := by
  decide +kernel
def t126942 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126942_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,0,9,0,2,6] [11] [] t126942 = true := by
  decide +kernel
def t126941 : CertTree := (.conflictDup 6 8 8 11)
theorem t126941_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,10,11,2,6] [] [] t126941 = true := by
  decide +kernel
def t126940 : CertTree := (.advance 3 5 t164251)
theorem t126940_ok : checkTreeNode 12 85 12 [1,3,0,7,5,11,9,10,0,2,6] [] [] t126940 = true := by
  dsimp only [t126940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164251_ok]
  decide +kernel
def t126939 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t126939_ok : checkTreeNode 12 85 12 [1,3,11,7,5,0,9,10,0,2,6] [] [] t126939 = true := by
  decide +kernel
def t126938 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t126938_ok : checkTreeNode 12 85 12 [1,3,0,7,5,0,9,10,0,2,6] [11] [] t126938 = true := by
  decide +kernel
def t126937 : CertTree := (.conflictDup 5 7 8 11)
theorem t126937_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,9,0,11,2,6] [] [] t126937 = true := by
  decide +kernel
def t126936 : CertTree := (.advance 3 5 t164250)
theorem t126936_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,9,11,0,2,6] [] [] t126936 = true := by
  dsimp only [t126936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164250_ok]
  decide +kernel
def t126935 : CertTree := (.conflictDup 0 3 4 6)
theorem t126935_ok : checkTreeNode 12 85 12 [1,3,11,7,5,10,9,0,0,2,6] [] [] t126935 = true := by
  decide +kernel
def t126934 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126934_ok : checkTreeNode 12 85 12 [1,3,0,7,5,10,9,0,0,2,6] [11] [] t126934 = true := by
  decide +kernel
def t126933 : CertTree := (.conflictDup 3 6 7 9)
theorem t126933_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,0,10,11,2,6] [] [] t126933 = true := by
  decide +kernel
def t126932 : CertTree := (.conflictDup 3 6 6 8)
theorem t126932_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,11,10,0,2,6] [] [] t126932 = true := by
  decide +kernel
def t126931 : CertTree := (.conflictDup 1 3 4 6)
theorem t126931_ok : checkTreeNode 12 85 12 [1,3,11,7,5,9,0,10,0,2,6] [] [] t126931 = true := by
  decide +kernel
def t126930 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126930_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,0,10,0,2,6] [11] [] t126930 = true := by
  decide +kernel
def t126929 : CertTree := (.conflictDup 5 7 8 11)
theorem t126929_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,10,0,11,2,6] [] [] t126929 = true := by
  decide +kernel
def t126928 : CertTree := (.conflictDup 3 6 6 8)
theorem t126928_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,10,11,0,2,6] [] [] t126928 = true := by
  decide +kernel
def t126927 : CertTree := (.conflictDup 1 3 4 6)
theorem t126927_ok : checkTreeNode 12 85 12 [1,3,11,7,5,9,10,0,0,2,6] [] [] t126927 = true := by
  decide +kernel
def t126926 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126926_ok : checkTreeNode 12 85 12 [1,3,0,7,5,9,10,0,0,2,6] [11] [] t126926 = true := by
  decide +kernel
def t124874 : CertTree := (.conflictDup 6 8 8 10)
theorem t124874_ok : checkTreeNode 12 85 12 [1,4,0,0,0,8,2,11,7,6,3] [] [] t124874 = true := by
  decide +kernel
def t124873 : CertTree := (.branch false t162819 [(2,t162820),(3,t162821),(7,t162822)])
theorem t124873_ok : checkTreeNode 12 85 12 [1,4,0,0,11,8,2,0,7,6,3] [] [] t124873 = true := by
  dsimp only [t124873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162819_ok,t162820_ok,t162821_ok,t162822_ok]
  decide +kernel
def t124872 : CertTree := (.branch false t162815 [(2,t162816),(4,t162817),(7,t162818)])
theorem t124872_ok : checkTreeNode 12 85 12 [1,4,0,11,0,8,2,0,7,6,3] [] [] t124872 = true := by
  dsimp only [t124872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162815_ok,t162816_ok,t162817_ok,t162818_ok]
  decide +kernel
def t124871 : CertTree := (.conflictDup 0 3 8 11)
theorem t124871_ok : checkTreeNode 12 85 12 [1,4,11,0,0,8,2,0,7,6,3] [] [] t124871 = true := by
  decide +kernel
def t124870 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t124870_ok : checkTreeNode 12 85 12 [1,4,0,0,0,8,2,0,7,6,3] [11] [] t124870 = true := by
  decide +kernel
def t124869 : CertTree := (.conflictDup 6 8 8 10)
theorem t124869_ok : checkTreeNode 12 85 12 [1,4,0,0,8,10,2,11,7,6,3] [] [] t124869 = true := by
  decide +kernel
def t124868 : CertTree := (.advance 5 7 t162814)
theorem t124868_ok : checkTreeNode 12 85 12 [1,4,0,11,8,10,2,0,7,6,3] [] [] t124868 = true := by
  dsimp only [t124868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162814_ok]
  decide +kernel
def t124867 : CertTree := (.conflictDup 0 3 8 11)
theorem t124867_ok : checkTreeNode 12 85 12 [1,4,11,0,8,10,2,0,7,6,3] [] [] t124867 = true := by
  decide +kernel
def t124866 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t124866_ok : checkTreeNode 12 85 12 [1,4,0,0,8,10,2,0,7,6,3] [11] [] t124866 = true := by
  decide +kernel
def t124865 : CertTree := (.conflictDup 6 8 8 10)
theorem t124865_ok : checkTreeNode 12 85 12 [1,4,0,10,8,0,2,11,7,6,3] [] [] t124865 = true := by
  decide +kernel
def t124864 : CertTree := (.conflictDup 5 7 8 10)
theorem t124864_ok : checkTreeNode 12 85 12 [1,4,0,10,8,11,2,0,7,6,3] [] [] t124864 = true := by
  decide +kernel
def t124863 : CertTree := (.conflictDup 0 3 8 11)
theorem t124863_ok : checkTreeNode 12 85 12 [1,4,11,10,8,0,2,0,7,6,3] [] [] t124863 = true := by
  decide +kernel
def t124862 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124862_ok : checkTreeNode 12 85 12 [1,4,0,10,8,0,2,0,7,6,3] [11] [] t124862 = true := by
  decide +kernel
def t124861 : CertTree := (.conflictDup 6 8 8 10)
theorem t124861_ok : checkTreeNode 12 85 12 [1,4,10,0,8,0,2,11,7,6,3] [] [] t124861 = true := by
  decide +kernel
def t124860 : CertTree := (.conflictDup 5 7 8 10)
theorem t124860_ok : checkTreeNode 12 85 12 [1,4,10,0,8,11,2,0,7,6,3] [] [] t124860 = true := by
  decide +kernel
def t124859 : CertTree := (.branch false t162811 [(5,t162812),(7,t162813)])
theorem t124859_ok : checkTreeNode 12 85 12 [1,4,10,11,8,0,2,0,7,6,3] [] [] t124859 = true := by
  dsimp only [t124859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162811_ok,t162812_ok,t162813_ok]
  decide +kernel
def t124858 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124858_ok : checkTreeNode 12 85 12 [1,4,10,0,8,0,2,0,7,6,3] [11] [] t124858 = true := by
  decide +kernel
def t124857 : CertTree := (.conflictDup 6 8 8 10)
theorem t124857_ok : checkTreeNode 12 85 12 [1,4,0,8,0,10,2,11,7,6,3] [] [] t124857 = true := by
  decide +kernel
def t124856 : CertTree := (.advance 5 7 t162810)
theorem t124856_ok : checkTreeNode 12 85 12 [1,4,0,8,11,10,2,0,7,6,3] [] [] t124856 = true := by
  dsimp only [t124856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162810_ok]
  decide +kernel
def t124855 : CertTree := (.conflictDup 0 3 8 11)
theorem t124855_ok : checkTreeNode 12 85 12 [1,4,11,8,0,10,2,0,7,6,3] [] [] t124855 = true := by
  decide +kernel
def t124854 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124854_ok : checkTreeNode 12 85 12 [1,4,0,8,0,10,2,0,7,6,3] [11] [] t124854 = true := by
  decide +kernel
def t124853 : CertTree := (.conflictDup 6 8 8 10)
theorem t124853_ok : checkTreeNode 12 85 12 [1,4,0,8,10,0,2,11,7,6,3] [] [] t124853 = true := by
  decide +kernel
def t124852 : CertTree := (.conflictDup 5 7 8 10)
theorem t124852_ok : checkTreeNode 12 85 12 [1,4,0,8,10,11,2,0,7,6,3] [] [] t124852 = true := by
  decide +kernel
def t124851 : CertTree := (.conflictDup 0 3 8 11)
theorem t124851_ok : checkTreeNode 12 85 12 [1,4,11,8,10,0,2,0,7,6,3] [] [] t124851 = true := by
  decide +kernel
def t124850 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124850_ok : checkTreeNode 12 85 12 [1,4,0,8,10,0,2,0,7,6,3] [11] [] t124850 = true := by
  decide +kernel
def t124849 : CertTree := (.conflictDup 4 6 7 9)
theorem t124849_ok : checkTreeNode 12 85 12 [1,4,0,0,7,11,2,10,8,6,3] [] [] t124849 = true := by
  decide +kernel
def t124848 : CertTree := (.conflictDup 3 5 7 9)
theorem t124848_ok : checkTreeNode 12 85 12 [1,4,0,11,7,0,2,10,8,6,3] [] [] t124848 = true := by
  decide +kernel
def t124847 : CertTree := (.dual 9 [(1,p 0x44731468a41842082102),(1,p 0x3c63142908)] [])
theorem t124847_ok : checkTreeNode 12 85 12 [1,4,11,0,7,0,2,10,8,6,3] [] [] t124847 = true := by
  decide +kernel
def t124846 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124846_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,2,10,8,6,3] [11] [] t124846 = true := by
  decide +kernel
def t124845 : CertTree := (.branch false t162806 [(2,t162807),(3,t162808),(5,t162809)])
theorem t124845_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,2,8,11,6,3] [] [] t124845 = true := by
  dsimp only [t124845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162806_ok,t162807_ok,t162808_ok,t162809_ok]
  decide +kernel
def t124844 : CertTree := (.branch false t162802 [(2,t162803),(3,t162804),(8,t162805)])
theorem t124844_ok : checkTreeNode 12 85 12 [1,4,0,0,7,11,2,8,0,6,3] [] [] t124844 = true := by
  dsimp only [t124844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162802_ok,t162803_ok,t162804_ok,t162805_ok]
  decide +kernel
def t124843 : CertTree := (.branch false t162798 [(2,t162799),(5,t162800),(8,t162801)])
theorem t124843_ok : checkTreeNode 12 85 12 [1,4,0,11,7,0,2,8,0,6,3] [] [] t124843 = true := by
  dsimp only [t124843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162798_ok,t162799_ok,t162800_ok,t162801_ok]
  decide +kernel
def t124842 : CertTree := (.branch false t162794 [(3,t162795),(5,t162796),(8,t162797)])
theorem t124842_ok : checkTreeNode 12 85 12 [1,4,11,0,7,0,2,8,0,6,3] [] [] t124842 = true := by
  dsimp only [t124842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162794_ok,t162795_ok,t162796_ok,t162797_ok]
  decide +kernel
def t124841 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t124841_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,2,8,0,6,3] [11] [] t124841 = true := by
  decide +kernel
def t124840 : CertTree := (.conflictDup 4 7 8 10)
theorem t124840_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,2,0,11,6,3] [] [] t124840 = true := by
  decide +kernel
def t124839 : CertTree := (.branch false t162790 [(2,t162791),(3,t162792),(8,t162793)])
theorem t124839_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,2,11,0,6,3] [] [] t124839 = true := by
  dsimp only [t124839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162790_ok,t162791_ok,t162792_ok,t162793_ok]
  decide +kernel
def t124838 : CertTree := (.branch false t162786 [(2,t162787),(7,t162788),(8,t162789)])
theorem t124838_ok : checkTreeNode 12 85 12 [1,4,0,11,7,8,2,0,0,6,3] [] [] t124838 = true := by
  dsimp only [t124838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162786_ok,t162787_ok,t162788_ok,t162789_ok]
  decide +kernel
def t124837 : CertTree := (.conflictDup 1 3 4 6)
theorem t124837_ok : checkTreeNode 12 85 12 [1,4,11,0,7,8,2,0,0,6,3] [] [] t124837 = true := by
  decide +kernel
def t124836 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t124836_ok : checkTreeNode 12 85 12 [1,4,0,0,7,8,2,0,0,6,3] [11] [] t124836 = true := by
  decide +kernel
def t124835 : CertTree := (.branch false t162783 [(2,t162784),(5,t162785)])
theorem t124835_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,2,11,10,6,3] [] [] t124835 = true := by
  dsimp only [t124835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162783_ok,t162784_ok,t162785_ok]
  decide +kernel
def t124834 : CertTree := (.branch false t162780 [(2,t162781),(7,t162782)])
theorem t124834_ok : checkTreeNode 12 85 12 [1,4,0,8,7,11,2,0,10,6,3] [] [] t124834 = true := by
  dsimp only [t124834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162780_ok,t162781_ok,t162782_ok]
  decide +kernel
def t124833 : CertTree := (.conflictDup 2 4 8 11)
theorem t124833_ok : checkTreeNode 12 85 12 [1,4,11,8,7,0,2,0,10,6,3] [] [] t124833 = true := by
  decide +kernel
def t124832 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124832_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,2,0,10,6,3] [11] [] t124832 = true := by
  decide +kernel
def t124831 : CertTree := (.advance 6 8 t162779)
theorem t124831_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,2,10,11,6,3] [] [] t124831 = true := by
  dsimp only [t124831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162779_ok]
  decide +kernel
def t124830 : CertTree := (.advance 6 8 t162778)
theorem t124830_ok : checkTreeNode 12 85 12 [1,4,0,8,7,11,2,10,0,6,3] [] [] t124830 = true := by
  dsimp only [t124830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162778_ok]
  decide +kernel
def t124829 : CertTree := (.conflictDup 1 3 3 5)
theorem t124829_ok : checkTreeNode 12 85 12 [1,4,11,8,7,0,2,10,0,6,3] [] [] t124829 = true := by
  decide +kernel
def t124828 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t124828_ok : checkTreeNode 12 85 12 [1,4,0,8,7,0,2,10,0,6,3] [11] [] t124828 = true := by
  decide +kernel
def t124827 : CertTree := (.conflictDup 4 6 8 10)
theorem t124827_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,2,0,11,6,3] [] [] t124827 = true := by
  decide +kernel
def t124826 : CertTree := (.advance 5 7 t162777)
theorem t124826_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,2,11,0,6,3] [] [] t124826 = true := by
  dsimp only [t124826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162777_ok]
  decide +kernel
def t124825 : CertTree := (.conflictDup 2 4 4 7)
theorem t124825_ok : checkTreeNode 12 85 12 [1,4,11,8,7,10,2,0,0,6,3] [] [] t124825 = true := by
  decide +kernel
def t124824 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t124824_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,2,0,0,6,3] [11] [] t124824 = true := by
  decide +kernel
def t124823 : CertTree := (.conflictDup 0 3 6 8)
theorem t124823_ok : checkTreeNode 12 85 12 [1,4,8,0,7,0,2,11,10,6,3] [] [] t124823 = true := by
  decide +kernel
def t124822 : CertTree := (.conflictDup 0 3 5 7)
theorem t124822_ok : checkTreeNode 12 85 12 [1,4,8,0,7,11,2,0,10,6,3] [] [] t124822 = true := by
  decide +kernel
def t124821 : CertTree := (.conflictDup 2 4 8 11)
theorem t124821_ok : checkTreeNode 12 85 12 [1,4,8,11,7,0,2,0,10,6,3] [] [] t124821 = true := by
  decide +kernel
def t124820 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124820_ok : checkTreeNode 12 85 12 [1,4,8,0,7,0,2,0,10,6,3] [11] [] t124820 = true := by
  decide +kernel
def t124819 : CertTree := (.conflictDup 3 5 8 10)
theorem t124819_ok : checkTreeNode 12 85 12 [1,4,8,10,7,0,2,0,11,6,3] [] [] t124819 = true := by
  decide +kernel
def t124818 : CertTree := (.conflictDup 0 3 6 8)
theorem t124818_ok : checkTreeNode 12 85 12 [1,4,8,10,7,0,2,11,0,6,3] [] [] t124818 = true := by
  decide +kernel
def t124817 : CertTree := (.conflictDup 0 3 5 7)
theorem t124817_ok : checkTreeNode 12 85 12 [1,4,8,10,7,11,2,0,0,6,3] [] [] t124817 = true := by
  decide +kernel
def t124816 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t124816_ok : checkTreeNode 12 85 12 [1,4,8,10,7,0,2,0,0,6,3] [11] [] t124816 = true := by
  decide +kernel
def t90097 : CertTree := (.conflictDup 4 6 8 10)
theorem t90097_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,9,10,2,6] [] [] t90097 = true := by
  decide +kernel
def t90096 : CertTree := (.branch false t126970 [(2,t126971),(3,t126972),(8,t126973)])
theorem t90096_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,10,9,0,2,6] [] [] t90096 = true := by
  dsimp only [t90096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126970_ok,t126971_ok,t126972_ok,t126973_ok]
  decide +kernel
def t90095 : CertTree := (.branch false t126966 [(2,t126967),(6,t126968),(8,t126969)])
theorem t90095_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,0,9,0,2,6] [] [] t90095 = true := by
  dsimp only [t90095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126966_ok,t126967_ok,t126968_ok,t126969_ok]
  decide +kernel
def t90094 : CertTree := (.dual 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] [])
theorem t90094_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,0,9,0,2,6] [] [] t90094 = true := by
  decide +kernel
def t90093 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90093_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,0,9,0,2,6] [10] [] t90093 = true := by
  decide +kernel
def t90092 : CertTree := (.conflictDup 4 6 8 10)
theorem t90092_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,0,10,2,6] [] [] t90092 = true := by
  decide +kernel
def t90091 : CertTree := (.branch false t126962 [(2,t126963),(3,t126964),(8,t126965)])
theorem t90091_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,10,0,2,6] [] [] t90091 = true := by
  dsimp only [t90091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126962_ok,t126963_ok,t126964_ok,t126965_ok]
  decide +kernel
def t90090 : CertTree := (.branch false t126958 [(2,t126959),(7,t126960),(8,t126961)])
theorem t90090_ok : checkTreeNode 12 85 11 [1,3,0,10,5,7,9,0,0,2,6] [] [] t90090 = true := by
  dsimp only [t90090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126958_ok,t126959_ok,t126960_ok,t126961_ok]
  decide +kernel
def t90089 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t90089_ok : checkTreeNode 12 85 11 [1,3,10,0,5,7,9,0,0,2,6] [] [] t90089 = true := by
  decide +kernel
def t90088 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90088_ok : checkTreeNode 12 85 11 [1,3,0,0,5,7,9,0,0,2,6] [10] [] t90088 = true := by
  decide +kernel
def t90087 : CertTree := (.conflictDup 4 6 8 10)
theorem t90087_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,0,0,10,2,6] [] [] t90087 = true := by
  decide +kernel
def t90086 : CertTree := (.branch false t126954 [(2,t126955),(6,t126956),(8,t126957)])
theorem t90086_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,0,10,0,2,6] [] [] t90086 = true := by
  dsimp only [t90086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126954_ok,t126955_ok,t126956_ok,t126957_ok]
  decide +kernel
def t90085 : CertTree := (.branch false t126950 [(2,t126951),(7,t126952),(8,t126953)])
theorem t90085_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,10,0,0,2,6] [] [] t90085 = true := by
  dsimp only [t90085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126950_ok,t126951_ok,t126952_ok,t126953_ok]
  decide +kernel
def t90084 : CertTree := (.conflictDup 0 3 3 5)
theorem t90084_ok : checkTreeNode 12 85 11 [1,3,10,9,5,7,0,0,0,2,6] [] [] t90084 = true := by
  decide +kernel
def t90083 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90083_ok : checkTreeNode 12 85 11 [1,3,0,9,5,7,0,0,0,2,6] [10] [] t90083 = true := by
  decide +kernel
def t90082 : CertTree := (.conflictDup 3 5 8 10)
theorem t90082_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,9,10,2,6] [] [] t90082 = true := by
  decide +kernel
def t90081 : CertTree := (.branch false t126946 [(2,t126947),(5,t126948),(8,t126949)])
theorem t90081_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,10,9,0,2,6] [] [] t90081 = true := by
  dsimp only [t90081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126946_ok,t126947_ok,t126948_ok,t126949_ok]
  decide +kernel
def t90080 : CertTree := (.branch false t126942 [(2,t126943),(6,t126944),(8,t126945)])
theorem t90080_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,0,9,0,2,6] [] [] t90080 = true := by
  dsimp only [t90080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126942_ok,t126943_ok,t126944_ok,t126945_ok]
  decide +kernel
def t90079 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t90079_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,0,9,0,2,6] [] [] t90079 = true := by
  decide +kernel
def t90078 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90078_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,0,9,0,2,6] [10] [] t90078 = true := by
  decide +kernel
def t90077 : CertTree := (.conflictDup 3 5 8 10)
theorem t90077_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,0,10,2,6] [] [] t90077 = true := by
  decide +kernel
def t90076 : CertTree := (.branch false t126938 [(2,t126939),(5,t126940),(8,t126941)])
theorem t90076_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,10,0,2,6] [] [] t90076 = true := by
  dsimp only [t90076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126938_ok,t126939_ok,t126940_ok,t126941_ok]
  decide +kernel
def t90075 : CertTree := (.branch false t126934 [(2,t126935),(7,t126936),(8,t126937)])
theorem t90075_ok : checkTreeNode 12 85 11 [1,3,0,7,5,10,9,0,0,2,6] [] [] t90075 = true := by
  dsimp only [t90075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126934_ok,t126935_ok,t126936_ok,t126937_ok]
  decide +kernel
def t90074 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t90074_ok : checkTreeNode 12 85 11 [1,3,10,7,5,0,9,0,0,2,6] [] [] t90074 = true := by
  decide +kernel
def t90073 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90073_ok : checkTreeNode 12 85 11 [1,3,0,7,5,0,9,0,0,2,6] [10] [] t90073 = true := by
  decide +kernel
def t90072 : CertTree := (.conflictDup 3 5 8 10)
theorem t90072_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,0,0,10,2,6] [] [] t90072 = true := by
  decide +kernel
def t90071 : CertTree := (.branch false t126930 [(2,t126931),(6,t126932),(8,t126933)])
theorem t90071_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,0,10,0,2,6] [] [] t90071 = true := by
  dsimp only [t90071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126930_ok,t126931_ok,t126932_ok,t126933_ok]
  decide +kernel
def t90070 : CertTree := (.branch false t126926 [(2,t126927),(7,t126928),(8,t126929)])
theorem t90070_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,10,0,0,2,6] [] [] t90070 = true := by
  dsimp only [t90070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126926_ok,t126927_ok,t126928_ok,t126929_ok]
  decide +kernel
def t90069 : CertTree := (.conflictDup 0 3 4 6)
theorem t90069_ok : checkTreeNode 12 85 11 [1,3,10,7,5,9,0,0,0,2,6] [] [] t90069 = true := by
  decide +kernel
def t90068 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90068_ok : checkTreeNode 12 85 11 [1,3,0,7,5,9,0,0,0,2,6] [10] [] t90068 = true := by
  decide +kernel
def t87921 : CertTree := (.branch false t124870 [(2,t124871),(3,t124872),(4,t124873),(7,t124874)])
theorem t87921_ok : checkTreeNode 12 85 11 [1,4,0,0,0,8,2,0,7,6,3] [] [] t87921 = true := by
  dsimp only [t87921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124870_ok,t124871_ok,t124872_ok,t124873_ok,t124874_ok]
  decide +kernel
def t87920 : CertTree := (.dual 16 [(1,p 0x990628f2c518828c2),(1,p 0x990628b2c418820c2)] [])
theorem t87920_ok : checkTreeNode 12 85 11 [1,4,0,0,8,0,2,10,7,6,3] [] [] t87920 = true := by
  decide +kernel
def t87919 : CertTree := (.branch false t124866 [(2,t124867),(3,t124868),(7,t124869)])
theorem t87919_ok : checkTreeNode 12 85 11 [1,4,0,0,8,10,2,0,7,6,3] [] [] t87919 = true := by
  dsimp only [t87919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124866_ok,t124867_ok,t124868_ok,t124869_ok]
  decide +kernel
def t87918 : CertTree := (.branch false t124862 [(2,t124863),(5,t124864),(7,t124865)])
theorem t87918_ok : checkTreeNode 12 85 11 [1,4,0,10,8,0,2,0,7,6,3] [] [] t87918 = true := by
  dsimp only [t87918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124862_ok,t124863_ok,t124864_ok,t124865_ok]
  decide +kernel
def t87917 : CertTree := (.branch false t124858 [(3,t124859),(5,t124860),(7,t124861)])
theorem t87917_ok : checkTreeNode 12 85 11 [1,4,10,0,8,0,2,0,7,6,3] [] [] t87917 = true := by
  dsimp only [t87917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124858_ok,t124859_ok,t124860_ok,t124861_ok]
  decide +kernel
def t87916 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t87916_ok : checkTreeNode 12 85 11 [1,4,0,0,8,0,2,0,7,6,3] [10] [] t87916 = true := by
  decide +kernel
def t87915 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t87915_ok : checkTreeNode 12 85 11 [1,4,0,8,0,0,2,10,7,6,3] [] [] t87915 = true := by
  decide +kernel
def t87914 : CertTree := (.branch false t124854 [(2,t124855),(4,t124856),(7,t124857)])
theorem t87914_ok : checkTreeNode 12 85 11 [1,4,0,8,0,10,2,0,7,6,3] [] [] t87914 = true := by
  dsimp only [t87914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124854_ok,t124855_ok,t124856_ok,t124857_ok]
  decide +kernel
def t87913 : CertTree := (.branch false t124850 [(2,t124851),(5,t124852),(7,t124853)])
theorem t87913_ok : checkTreeNode 12 85 11 [1,4,0,8,10,0,2,0,7,6,3] [] [] t87913 = true := by
  dsimp only [t87913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124850_ok,t124851_ok,t124852_ok,t124853_ok]
  decide +kernel
def t87912 : CertTree := (.dual 8 [(1,p 0x4c941c79a2948),(1,p 0x44841c79a2948),(1,p 0x44841c7962948)] [])
theorem t87912_ok : checkTreeNode 12 85 11 [1,4,10,8,0,0,2,0,7,6,3] [] [] t87912 = true := by
  decide +kernel
def t87911 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t87911_ok : checkTreeNode 12 85 11 [1,4,0,8,0,0,2,0,7,6,3] [10] [] t87911 = true := by
  decide +kernel
def t87910 : CertTree := (.branch false t124846 [(2,t124847),(3,t124848),(5,t124849)])
theorem t87910_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,2,10,8,6,3] [] [] t87910 = true := by
  dsimp only [t87910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124846_ok,t124847_ok,t124848_ok,t124849_ok]
  decide +kernel
def t87909 : CertTree := (.conflictDup 4 6 8 11)
theorem t87909_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,2,0,8,6,3] [] [] t87909 = true := by
  decide +kernel
def t87908 : CertTree := (.conflictDup 3 5 8 11)
theorem t87908_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,2,0,8,6,3] [] [] t87908 = true := by
  decide +kernel
def t87907 : CertTree := (.conflictDup 1 3 8 10)
theorem t87907_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,2,0,8,6,3] [] [] t87907 = true := by
  decide +kernel
def t87906 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t87906_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,2,0,8,6,3] [10] [] t87906 = true := by
  decide +kernel
def t87905 : CertTree := (.branch false t124841 [(2,t124842),(3,t124843),(5,t124844),(8,t124845)])
theorem t87905_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,2,8,0,6,3] [] [] t87905 = true := by
  dsimp only [t87905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124841_ok,t124842_ok,t124843_ok,t124844_ok,t124845_ok]
  decide +kernel
def t87904 : CertTree := (.branch false t124836 [(2,t124837),(3,t124838),(7,t124839),(8,t124840)])
theorem t87904_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,2,0,0,6,3] [] [] t87904 = true := by
  dsimp only [t87904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124836_ok,t124837_ok,t124838_ok,t124839_ok,t124840_ok]
  decide +kernel
def t87903 : CertTree := (.branch false t124832 [(2,t124833),(5,t124834),(7,t124835)])
theorem t87903_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,2,0,10,6,3] [] [] t87903 = true := by
  dsimp only [t87903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124832_ok,t124833_ok,t124834_ok,t124835_ok]
  decide +kernel
def t87902 : CertTree := (.branch false t124828 [(2,t124829),(5,t124830),(8,t124831)])
theorem t87902_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,2,10,0,6,3] [] [] t87902 = true := by
  dsimp only [t87902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124828_ok,t124829_ok,t124830_ok,t124831_ok]
  decide +kernel
def t87901 : CertTree := (.branch false t124824 [(2,t124825),(7,t124826),(8,t124827)])
theorem t87901_ok : checkTreeNode 12 85 11 [1,4,0,8,7,10,2,0,0,6,3] [] [] t87901 = true := by
  dsimp only [t87901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124824_ok,t124825_ok,t124826_ok,t124827_ok]
  decide +kernel
def t87900 : CertTree := (.conflictDup 0 3 3 5)
theorem t87900_ok : checkTreeNode 12 85 11 [1,4,10,8,7,0,2,0,0,6,3] [] [] t87900 = true := by
  decide +kernel
def t87899 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87899_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,2,0,0,6,3] [10] [] t87899 = true := by
  decide +kernel
def t87898 : CertTree := (.branch false t124820 [(3,t124821),(5,t124822),(7,t124823)])
theorem t87898_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,2,0,10,6,3] [] [] t87898 = true := by
  dsimp only [t87898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124820_ok,t124821_ok,t124822_ok,t124823_ok]
  decide +kernel
def t87897 : CertTree := (.conflictDup 1 3 6 8)
theorem t87897_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,2,10,0,6,3] [] [] t87897 = true := by
  decide +kernel
def t87896 : CertTree := (.conflictDup 1 3 5 7)
theorem t87896_ok : checkTreeNode 12 85 11 [1,4,8,0,7,10,2,0,0,6,3] [] [] t87896 = true := by
  decide +kernel
def t87895 : CertTree := (.branch false t124816 [(5,t124817),(7,t124818),(8,t124819)])
theorem t87895_ok : checkTreeNode 12 85 11 [1,4,8,10,7,0,2,0,0,6,3] [] [] t87895 = true := by
  dsimp only [t87895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124816_ok,t124817_ok,t124818_ok,t124819_ok]
  decide +kernel
def t87894 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87894_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,2,0,0,6,3] [10] [] t87894 = true := by
  decide +kernel
def t54304 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t54304_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,0,9,2,6] [] [] t54304 = true := by
  decide +kernel
def t54303 : CertTree := (.branch false t90093 [(2,t90094),(3,t90095),(6,t90096),(8,t90097)])
theorem t54303_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,9,0,2,6] [] [] t54303 = true := by
  dsimp only [t54303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90093_ok,t90094_ok,t90095_ok,t90096_ok,t90097_ok]
  decide +kernel
def t54302 : CertTree := (.branch false t90088 [(2,t90089),(3,t90090),(7,t90091),(8,t90092)])
theorem t54302_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,9,0,0,2,6] [] [] t54302 = true := by
  dsimp only [t54302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90088_ok,t90089_ok,t90090_ok,t90091_ok,t90092_ok]
  decide +kernel
def t54301 : CertTree := (.branch false t90083 [(2,t90084),(6,t90085),(7,t90086),(8,t90087)])
theorem t54301_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,0,0,0,2,6] [] [] t54301 = true := by
  dsimp only [t54301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90083_ok,t90084_ok,t90085_ok,t90086_ok,t90087_ok]
  decide +kernel
def t54300 : CertTree := (.conflictDup 1 3 4 6)
theorem t54300_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,0,0,0,2,6] [] [] t54300 = true := by
  decide +kernel
def t54299 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t54299_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,0,0,2,6] [9] [] t54299 = true := by
  decide +kernel
def t54298 : CertTree := (.dual 10 [(1,p 0x5d5447314398834518828c2),(2,p 0x89e318c)] [])
theorem t54298_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,0,9,2,6] [] [] t54298 = true := by
  decide +kernel
def t54297 : CertTree := (.branch false t90078 [(2,t90079),(5,t90080),(6,t90081),(8,t90082)])
theorem t54297_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,9,0,2,6] [] [] t54297 = true := by
  dsimp only [t54297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90078_ok,t90079_ok,t90080_ok,t90081_ok,t90082_ok]
  decide +kernel
def t54296 : CertTree := (.branch false t90073 [(2,t90074),(5,t90075),(7,t90076),(8,t90077)])
theorem t54296_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,9,0,0,2,6] [] [] t54296 = true := by
  dsimp only [t54296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90073_ok,t90074_ok,t90075_ok,t90076_ok,t90077_ok]
  decide +kernel
def t54295 : CertTree := (.branch false t90068 [(2,t90069),(6,t90070),(7,t90071),(8,t90072)])
theorem t54295_ok : checkTreeNode 12 85 10 [1,3,0,7,5,9,0,0,0,2,6] [] [] t54295 = true := by
  dsimp only [t54295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90068_ok,t90069_ok,t90070_ok,t90071_ok,t90072_ok]
  decide +kernel
def t54294 : CertTree := (.conflictDup 1 3 3 5)
theorem t54294_ok : checkTreeNode 12 85 10 [1,3,9,7,5,0,0,0,0,2,6] [] [] t54294 = true := by
  decide +kernel
def t54293 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t54293_ok : checkTreeNode 12 85 10 [1,3,0,7,5,0,0,0,0,2,6] [9] [] t54293 = true := by
  decide +kernel
def t51954 : CertTree := (.advance 5 7 t87921)
theorem t51954_ok : checkTreeNode 12 85 10 [1,4,0,0,0,8,2,0,7,6,3] [] [] t51954 = true := by
  dsimp only [t51954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87921_ok]
  decide +kernel
def t51953 : CertTree := (.branch false t87916 [(2,t87917),(3,t87918),(5,t87919),(7,t87920)])
theorem t51953_ok : checkTreeNode 12 85 10 [1,4,0,0,8,0,2,0,7,6,3] [] [] t51953 = true := by
  dsimp only [t51953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87916_ok,t87917_ok,t87918_ok,t87919_ok,t87920_ok]
  decide +kernel
def t51952 : CertTree := (.branch false t87911 [(2,t87912),(4,t87913),(5,t87914),(7,t87915)])
theorem t51952_ok : checkTreeNode 12 85 10 [1,4,0,8,0,0,2,0,7,6,3] [] [] t51952 = true := by
  dsimp only [t51952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87911_ok,t87912_ok,t87913_ok,t87914_ok,t87915_ok]
  decide +kernel
def t51951 : CertTree := (.branch false t87906 [(2,t87907),(3,t87908),(5,t87909),(7,t87910)])
theorem t51951_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,2,0,8,6,3] [] [] t51951 = true := by
  dsimp only [t51951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87906_ok,t87907_ok,t87908_ok,t87909_ok,t87910_ok]
  decide +kernel
def t51950 : CertTree := (.advance 6 8 t87905)
theorem t51950_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,2,8,0,6,3] [] [] t51950 = true := by
  dsimp only [t51950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87905_ok]
  decide +kernel
def t51949 : CertTree := (.advance 5 7 t87904)
theorem t51949_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,2,0,0,6,3] [] [] t51949 = true := by
  dsimp only [t51949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87904_ok]
  decide +kernel
def t51948 : CertTree := (.branch false t87899 [(2,t87900),(5,t87901),(7,t87902),(8,t87903)])
theorem t51948_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,2,0,0,6,3] [] [] t51948 = true := by
  dsimp only [t51948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87899_ok,t87900_ok,t87901_ok,t87902_ok,t87903_ok]
  decide +kernel
def t51947 : CertTree := (.branch false t87894 [(3,t87895),(5,t87896),(7,t87897),(8,t87898)])
theorem t51947_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,2,0,0,6,3] [] [] t51947 = true := by
  dsimp only [t51947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87894_ok,t87895_ok,t87896_ok,t87897_ok,t87898_ok]
  decide +kernel
def t28954 : CertTree := (.branch false t54299 [(2,t54300),(3,t54301),(6,t54302),(7,t54303),(8,t54304)])
theorem t28954_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,0,0,2,6] [] [] t28954 = true := by
  dsimp only [t28954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54299_ok,t54300_ok,t54301_ok,t54302_ok,t54303_ok,t54304_ok]
  decide +kernel
def t28953 : CertTree := (.branch false t54293 [(2,t54294),(5,t54295),(6,t54296),(7,t54297),(8,t54298)])
theorem t28953_ok : checkTreeNode 12 85 9 [1,3,0,7,5,0,0,0,0,2,6] [] [] t28953 = true := by
  dsimp only [t28953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54293_ok,t54294_ok,t54295_ok,t54296_ok,t54297_ok,t54298_ok]
  decide +kernel
def t27333 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t27333_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,2,8,7,6,3] [] [] t27333 = true := by
  decide +kernel
def t27332 : CertTree := (.advance 9 11 t51954)
theorem t27332_ok : checkTreeNode 12 85 9 [1,4,0,0,0,8,2,0,7,6,3] [] [] t27332 = true := by
  dsimp only [t27332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51954_ok]
  decide +kernel
def t27331 : CertTree := (.advance 9 11 t51953)
theorem t27331_ok : checkTreeNode 12 85 9 [1,4,0,0,8,0,2,0,7,6,3] [] [] t27331 = true := by
  dsimp only [t27331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51953_ok]
  decide +kernel
def t27330 : CertTree := (.advance 9 11 t51952)
theorem t27330_ok : checkTreeNode 12 85 9 [1,4,0,8,0,0,2,0,7,6,3] [] [] t27330 = true := by
  dsimp only [t27330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51952_ok]
  decide +kernel
def t27329 : CertTree := (.conflictDup 0 3 8 10)
theorem t27329_ok : checkTreeNode 12 85 9 [1,4,8,0,0,0,2,0,7,6,3] [] [] t27329 = true := by
  decide +kernel
def t27328 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t27328_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,2,0,7,6,3] [8] [] t27328 = true := by
  decide +kernel
def t27327 : CertTree := (.advance 9 11 t51951)
theorem t27327_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,0,8,6,3] [] [] t27327 = true := by
  dsimp only [t27327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51951_ok]
  decide +kernel
def t27326 : CertTree := (.advance 9 11 t51950)
theorem t27326_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,8,0,6,3] [] [] t27326 = true := by
  dsimp only [t27326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51950_ok]
  decide +kernel
def t27325 : CertTree := (.advance 9 11 t51949)
theorem t27325_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,2,0,0,6,3] [] [] t27325 = true := by
  dsimp only [t27325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51949_ok]
  decide +kernel
def t27324 : CertTree := (.advance 9 11 t51948)
theorem t27324_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,2,0,0,6,3] [] [] t27324 = true := by
  dsimp only [t27324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51948_ok]
  decide +kernel
def t27323 : CertTree := (.advance 9 11 t51947)
theorem t27323_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,2,0,0,6,3] [] [] t27323 = true := by
  dsimp only [t27323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51947_ok]
  decide +kernel
def t27322 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t27322_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,2,0,0,6,3] [8] [] t27322 = true := by
  decide +kernel
def t14699 : CertTree := (.advance 9 11 t28954)
theorem t14699_ok : checkTreeNode 12 85 8 [1,3,0,0,5,7,0,0,0,2,6] [] [] t14699 = true := by
  dsimp only [t14699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28954_ok]
  decide +kernel
def t14698 : CertTree := (.advance 9 11 t28953)
theorem t14698_ok : checkTreeNode 12 85 8 [1,3,0,7,5,0,0,0,0,2,6] [] [] t14698 = true := by
  dsimp only [t14698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28953_ok]
  decide +kernel
def t14697 : CertTree := (.dual 4 [(1,p 0x1544f3463142108),(1,p 0x5513c63182108),(1,p 0x113c63182108),(1,p 0x44739c2108)] [])
theorem t14697_ok : checkTreeNode 12 85 8 [1,3,7,0,5,0,0,0,0,2,6] [] [] t14697 = true := by
  decide +kernel
def t14696 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t14696_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,0,0,2,6] [7] [] t14696 = true := by
  decide +kernel
def t13671 : CertTree := (.branch false t27328 [(2,t27329),(3,t27330),(4,t27331),(5,t27332),(7,t27333)])
theorem t13671_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,0,7,6,3] [] [] t13671 = true := by
  dsimp only [t13671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27328_ok,t27329_ok,t27330_ok,t27331_ok,t27332_ok,t27333_ok]
  decide +kernel
def t13670 : CertTree := (.conflictDup 6 8 9 11)
theorem t13670_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,2,7,0,6,3] [] [] t13670 = true := by
  decide +kernel
def t13669 : CertTree := (.conflictDup 5 7 9 11)
theorem t13669_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,2,0,0,6,3] [] [] t13669 = true := by
  decide +kernel
def t13668 : CertTree := (.branch false t27322 [(2,t27323),(3,t27324),(5,t27325),(7,t27326),(8,t27327)])
theorem t13668_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,2,0,0,6,3] [] [] t13668 = true := by
  dsimp only [t13668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27322_ok,t27323_ok,t27324_ok,t27325_ok,t27326_ok,t27327_ok]
  decide +kernel
end Pure12L85
