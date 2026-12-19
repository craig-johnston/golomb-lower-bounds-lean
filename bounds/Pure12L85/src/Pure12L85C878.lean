import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209952 : CertTree := (.conflictDup 0 3 8 11)
theorem t209952_ok : checkTreeNode 12 85 16 [2,1,15,7,5,11,9,13,8,6,4] [] [] t209952 = true := by
  decide +kernel
def t209951 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209951_ok : checkTreeNode 12 85 16 [2,1,0,7,5,11,9,13,8,6,4] [15] [] t209951 = true := by
  decide +kernel
def t207080 : CertTree := (.conflictDup 4 7 7 9)
theorem t207080_ok : checkTreeNode 12 85 15 [2,1,0,8,5,7,11,14,9,6,4] [] [] t207080 = true := by
  decide +kernel
def t207079 : CertTree := (.conflictDup 1 3 8 10)
theorem t207079_ok : checkTreeNode 12 85 15 [2,1,14,8,5,7,11,0,9,6,4] [] [] t207079 = true := by
  decide +kernel
def t207078 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207078_ok : checkTreeNode 12 85 15 [2,1,0,8,5,7,11,0,9,6,4] [14] [] t207078 = true := by
  decide +kernel
def t207077 : CertTree := (.branch false t209951 [(2,t209952)])
theorem t207077_ok : checkTreeNode 12 85 15 [2,1,0,7,5,11,9,13,8,6,4] [] [] t207077 = true := by
  dsimp only [t207077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209951_ok,t209952_ok]
  decide +kernel
def t198791 : CertTree := (.conflictDup 4 7 8 11)
theorem t198791_ok : checkTreeNode 12 85 14 [2,1,0,9,5,7,11,8,13,6,4] [] [] t198791 = true := by
  decide +kernel
def t198790 : CertTree := (.conflictDup 1 4 4 7)
theorem t198790_ok : checkTreeNode 12 85 14 [2,1,13,9,5,7,11,8,0,6,4] [] [] t198790 = true := by
  decide +kernel
def t198789 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198789_ok : checkTreeNode 12 85 14 [2,1,0,9,5,7,11,8,0,6,4] [13] [] t198789 = true := by
  decide +kernel
def t198788 : CertTree := (.conflictDup 3 6 8 11)
theorem t198788_ok : checkTreeNode 12 85 14 [2,1,0,11,5,7,8,9,13,6,4] [] [] t198788 = true := by
  decide +kernel
def t198787 : CertTree := (.conflictDup 2 4 5 8)
theorem t198787_ok : checkTreeNode 12 85 14 [2,1,13,11,5,7,8,9,0,6,4] [] [] t198787 = true := by
  decide +kernel
def t198786 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198786_ok : checkTreeNode 12 85 14 [2,1,0,11,5,7,8,9,0,6,4] [13] [] t198786 = true := by
  decide +kernel
def t198785 : CertTree := (.conflictDup 6 8 8 10)
theorem t198785_ok : checkTreeNode 12 85 14 [2,1,0,9,5,7,8,11,13,6,4] [] [] t198785 = true := by
  decide +kernel
def t198784 : CertTree := (.conflictDup 1 3 3 5)
theorem t198784_ok : checkTreeNode 12 85 14 [2,1,13,9,5,7,8,11,0,6,4] [] [] t198784 = true := by
  decide +kernel
def t198783 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198783_ok : checkTreeNode 12 85 14 [2,1,0,9,5,7,8,11,0,6,4] [13] [] t198783 = true := by
  decide +kernel
def t198782 : CertTree := (.branch false t207078 [(2,t207079),(7,t207080)])
theorem t198782_ok : checkTreeNode 12 85 14 [2,1,0,8,5,7,11,0,9,6,4] [] [] t198782 = true := by
  dsimp only [t198782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207078_ok,t207079_ok,t207080_ok]
  decide +kernel
def t198781 : CertTree := (.conflictDup 4 6 8 11)
theorem t198781_ok : checkTreeNode 12 85 14 [2,1,0,7,5,13,11,9,8,6,4] [] [] t198781 = true := by
  decide +kernel
def t198780 : CertTree := (.conflictDup 1 3 8 10)
theorem t198780_ok : checkTreeNode 12 85 14 [2,1,13,7,5,0,11,9,8,6,4] [] [] t198780 = true := by
  decide +kernel
def t198779 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198779_ok : checkTreeNode 12 85 14 [2,1,0,7,5,0,11,9,8,6,4] [13] [] t198779 = true := by
  decide +kernel
def t198778 : CertTree := (.conflictDup 4 6 8 11)
theorem t198778_ok : checkTreeNode 12 85 14 [2,1,0,7,5,13,9,11,8,6,4] [] [] t198778 = true := by
  decide +kernel
def t198777 : CertTree := (.conflictDup 1 3 8 10)
theorem t198777_ok : checkTreeNode 12 85 14 [2,1,13,7,5,0,9,11,8,6,4] [] [] t198777 = true := by
  decide +kernel
def t198776 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198776_ok : checkTreeNode 12 85 14 [2,1,0,7,5,0,9,11,8,6,4] [13] [] t198776 = true := by
  decide +kernel
def t198775 : CertTree := (.advance 8 10 t207077)
theorem t198775_ok : checkTreeNode 12 85 14 [2,1,0,7,5,11,9,13,8,6,4] [] [] t198775 = true := by
  dsimp only [t198775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207077_ok]
  decide +kernel
def t198774 : CertTree := (.conflictDup 1 3 8 10)
theorem t198774_ok : checkTreeNode 12 85 14 [2,1,13,7,5,11,9,0,8,6,4] [] [] t198774 = true := by
  decide +kernel
def t198773 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198773_ok : checkTreeNode 12 85 14 [2,1,0,7,5,11,9,0,8,6,4] [13] [] t198773 = true := by
  decide +kernel
def t198772 : CertTree := (.conflictDup 3 6 8 11)
theorem t198772_ok : checkTreeNode 12 85 14 [2,1,0,7,5,11,9,8,13,6,4] [] [] t198772 = true := by
  decide +kernel
def t198771 : CertTree := (.conflictDup 0 5 5 8)
theorem t198771_ok : checkTreeNode 12 85 14 [2,1,13,7,5,11,9,8,0,6,4] [] [] t198771 = true := by
  decide +kernel
def t198770 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198770_ok : checkTreeNode 12 85 14 [2,1,0,7,5,11,9,8,0,6,4] [13] [] t198770 = true := by
  decide +kernel
def t198769 : CertTree := (.conflictDup 6 8 8 10)
theorem t198769_ok : checkTreeNode 12 85 14 [2,1,0,7,5,9,11,8,13,6,4] [] [] t198769 = true := by
  decide +kernel
def t198768 : CertTree := (.conflictDup 0 5 5 8)
theorem t198768_ok : checkTreeNode 12 85 14 [2,1,13,7,5,9,11,8,0,6,4] [] [] t198768 = true := by
  decide +kernel
def t198767 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198767_ok : checkTreeNode 12 85 14 [2,1,0,7,5,9,11,8,0,6,4] [13] [] t198767 = true := by
  decide +kernel
def t198766 : CertTree := (.conflictDup 3 6 8 11)
theorem t198766_ok : checkTreeNode 12 85 14 [2,1,0,7,5,11,8,9,13,6,4] [] [] t198766 = true := by
  decide +kernel
def t198765 : CertTree := (.conflictDup 0 5 5 8)
theorem t198765_ok : checkTreeNode 12 85 14 [2,1,13,7,5,11,8,9,0,6,4] [] [] t198765 = true := by
  decide +kernel
def t198764 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198764_ok : checkTreeNode 12 85 14 [2,1,0,7,5,11,8,9,0,6,4] [13] [] t198764 = true := by
  decide +kernel
def t198763 : CertTree := (.conflictDup 6 8 8 10)
theorem t198763_ok : checkTreeNode 12 85 14 [2,1,0,7,5,9,8,11,13,6,4] [] [] t198763 = true := by
  decide +kernel
def t198762 : CertTree := (.conflictDup 0 5 5 8)
theorem t198762_ok : checkTreeNode 12 85 14 [2,1,13,7,5,9,8,11,0,6,4] [] [] t198762 = true := by
  decide +kernel
def t198761 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198761_ok : checkTreeNode 12 85 14 [2,1,0,7,5,9,8,11,0,6,4] [13] [] t198761 = true := by
  decide +kernel
def t180300 : CertTree := (.conflictDup 4 6 8 10)
theorem t180300_ok : checkTreeNode 12 85 13 [2,1,0,9,5,12,7,8,11,6,4] [] [] t180300 = true := by
  decide +kernel
def t180299 : CertTree := (.conflictDup 2 4 8 11)
theorem t180299_ok : checkTreeNode 12 85 13 [2,1,12,9,5,0,7,8,11,6,4] [] [] t180299 = true := by
  decide +kernel
def t180298 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180298_ok : checkTreeNode 12 85 13 [2,1,0,9,5,0,7,8,11,6,4] [12] [] t180298 = true := by
  decide +kernel
def t180297 : CertTree := (.conflictDup 5 7 8 10)
theorem t180297_ok : checkTreeNode 12 85 13 [2,1,0,9,5,11,7,8,12,6,4] [] [] t180297 = true := by
  decide +kernel
def t180296 : CertTree := (.conflictDup 0 3 6 8)
theorem t180296_ok : checkTreeNode 12 85 13 [2,1,12,9,5,11,7,8,0,6,4] [] [] t180296 = true := by
  decide +kernel
def t180295 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180295_ok : checkTreeNode 12 85 13 [2,1,0,9,5,11,7,8,0,6,4] [12] [] t180295 = true := by
  decide +kernel
def t180294 : CertTree := (.conflictDup 3 7 7 10)
theorem t180294_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,7,12,11,6,4] [] [] t180294 = true := by
  decide +kernel
def t180293 : CertTree := (.conflictDup 2 4 8 11)
theorem t180293_ok : checkTreeNode 12 85 13 [2,1,12,9,5,8,7,0,11,6,4] [] [] t180293 = true := by
  decide +kernel
def t180292 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180292_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,7,0,11,6,4] [12] [] t180292 = true := by
  decide +kernel
def t180291 : CertTree := (.conflictDup 3 6 8 11)
theorem t180291_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,7,11,12,6,4] [] [] t180291 = true := by
  decide +kernel
def t180290 : CertTree := (.conflictDup 2 5 5 8)
theorem t180290_ok : checkTreeNode 12 85 13 [2,1,12,9,5,8,7,11,0,6,4] [] [] t180290 = true := by
  decide +kernel
def t180289 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180289_ok : checkTreeNode 12 85 13 [2,1,0,9,5,8,7,11,0,6,4] [12] [] t180289 = true := by
  decide +kernel
def t180288 : CertTree := (.conflictDup 5 7 8 11)
theorem t180288_ok : checkTreeNode 12 85 13 [2,1,0,8,5,12,7,11,9,6,4] [] [] t180288 = true := by
  decide +kernel
def t180287 : CertTree := (.conflictDup 0 3 8 10)
theorem t180287_ok : checkTreeNode 12 85 13 [2,1,12,8,5,0,7,11,9,6,4] [] [] t180287 = true := by
  decide +kernel
def t180286 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180286_ok : checkTreeNode 12 85 13 [2,1,0,8,5,0,7,11,9,6,4] [12] [] t180286 = true := by
  decide +kernel
def t180285 : CertTree := (.conflictDup 6 8 8 11)
theorem t180285_ok : checkTreeNode 12 85 13 [2,1,0,8,5,11,7,12,9,6,4] [] [] t180285 = true := by
  decide +kernel
def t180284 : CertTree := (.conflictDup 0 3 8 10)
theorem t180284_ok : checkTreeNode 12 85 13 [2,1,12,8,5,11,7,0,9,6,4] [] [] t180284 = true := by
  decide +kernel
def t180283 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180283_ok : checkTreeNode 12 85 13 [2,1,0,8,5,11,7,0,9,6,4] [12] [] t180283 = true := by
  decide +kernel
def t180282 : CertTree := (.conflictDup 4 6 8 10)
theorem t180282_ok : checkTreeNode 12 85 13 [2,1,0,8,5,12,7,9,11,6,4] [] [] t180282 = true := by
  decide +kernel
def t180281 : CertTree := (.conflictDup 1 4 8 11)
theorem t180281_ok : checkTreeNode 12 85 13 [2,1,12,8,5,0,7,9,11,6,4] [] [] t180281 = true := by
  decide +kernel
def t180280 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180280_ok : checkTreeNode 12 85 13 [2,1,0,8,5,0,7,9,11,6,4] [12] [] t180280 = true := by
  decide +kernel
def t180279 : CertTree := (.conflictDup 3 6 8 11)
theorem t180279_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,7,11,12,6,4] [] [] t180279 = true := by
  decide +kernel
def t180278 : CertTree := (.conflictDup 1 4 4 7)
theorem t180278_ok : checkTreeNode 12 85 13 [2,1,12,8,5,9,7,11,0,6,4] [] [] t180278 = true := by
  decide +kernel
def t180277 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180277_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,7,11,0,6,4] [12] [] t180277 = true := by
  decide +kernel
def t180276 : CertTree := (.branch false t198789 [(2,t198790),(8,t198791)])
theorem t180276_ok : checkTreeNode 12 85 13 [2,1,0,9,5,7,11,8,0,6,4] [] [] t180276 = true := by
  dsimp only [t180276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198789_ok,t198790_ok,t198791_ok]
  decide +kernel
def t180275 : CertTree := (.branch false t198786 [(2,t198787),(8,t198788)])
theorem t180275_ok : checkTreeNode 12 85 13 [2,1,0,11,5,7,8,9,0,6,4] [] [] t180275 = true := by
  dsimp only [t180275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198786_ok,t198787_ok,t198788_ok]
  decide +kernel
def t180274 : CertTree := (.branch false t198783 [(2,t198784),(8,t198785)])
theorem t180274_ok : checkTreeNode 12 85 13 [2,1,0,9,5,7,8,11,0,6,4] [] [] t180274 = true := by
  dsimp only [t180274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198783_ok,t198784_ok,t198785_ok]
  decide +kernel
def t180273 : CertTree := (.advance 3 5 t198782)
theorem t180273_ok : checkTreeNode 12 85 13 [2,1,0,8,5,7,11,0,9,6,4] [] [] t180273 = true := by
  dsimp only [t180273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198782_ok]
  decide +kernel
def t180272 : CertTree := (.branch false t198779 [(2,t198780),(5,t198781)])
theorem t180272_ok : checkTreeNode 12 85 13 [2,1,0,7,5,0,11,9,8,6,4] [] [] t180272 = true := by
  dsimp only [t180272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198779_ok,t198780_ok,t198781_ok]
  decide +kernel
def t180271 : CertTree := (.branch false t198776 [(2,t198777),(5,t198778)])
theorem t180271_ok : checkTreeNode 12 85 13 [2,1,0,7,5,0,9,11,8,6,4] [] [] t180271 = true := by
  dsimp only [t180271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198776_ok,t198777_ok,t198778_ok]
  decide +kernel
def t180270 : CertTree := (.branch false t198773 [(2,t198774),(7,t198775)])
theorem t180270_ok : checkTreeNode 12 85 13 [2,1,0,7,5,11,9,0,8,6,4] [] [] t180270 = true := by
  dsimp only [t180270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198773_ok,t198774_ok,t198775_ok]
  decide +kernel
def t180269 : CertTree := (.branch false t198770 [(2,t198771),(8,t198772)])
theorem t180269_ok : checkTreeNode 12 85 13 [2,1,0,7,5,11,9,8,0,6,4] [] [] t180269 = true := by
  dsimp only [t180269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198770_ok,t198771_ok,t198772_ok]
  decide +kernel
def t180268 : CertTree := (.branch false t198767 [(2,t198768),(8,t198769)])
theorem t180268_ok : checkTreeNode 12 85 13 [2,1,0,7,5,9,11,8,0,6,4] [] [] t180268 = true := by
  dsimp only [t180268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198767_ok,t198768_ok,t198769_ok]
  decide +kernel
def t180267 : CertTree := (.branch false t198764 [(2,t198765),(8,t198766)])
theorem t180267_ok : checkTreeNode 12 85 13 [2,1,0,7,5,11,8,9,0,6,4] [] [] t180267 = true := by
  dsimp only [t180267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198764_ok,t198765_ok,t198766_ok]
  decide +kernel
def t180266 : CertTree := (.branch false t198761 [(2,t198762),(8,t198763)])
theorem t180266_ok : checkTreeNode 12 85 13 [2,1,0,7,5,9,8,11,0,6,4] [] [] t180266 = true := by
  dsimp only [t180266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198761_ok,t198762_ok,t198763_ok]
  decide +kernel
def t180218 : CertTree := (.conflictDup 4 6 7 10)
theorem t180218_ok : checkTreeNode 12 85 13 [2,1,0,5,9,12,11,8,7,6,4] [] [] t180218 = true := by
  decide +kernel
def t180217 : CertTree := (.conflictDup 2 4 8 11)
theorem t180217_ok : checkTreeNode 12 85 13 [2,1,12,5,9,0,11,8,7,6,4] [] [] t180217 = true := by
  decide +kernel
def t180216 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180216_ok : checkTreeNode 12 85 13 [2,1,0,5,9,0,11,8,7,6,4] [12] [] t180216 = true := by
  decide +kernel
def t180215 : CertTree := (.conflictDup 3 6 6 9)
theorem t180215_ok : checkTreeNode 12 85 13 [2,1,0,5,9,12,8,11,7,6,4] [] [] t180215 = true := by
  decide +kernel
def t180214 : CertTree := (.conflictDup 2 4 8 11)
theorem t180214_ok : checkTreeNode 12 85 13 [2,1,12,5,9,0,8,11,7,6,4] [] [] t180214 = true := by
  decide +kernel
def t180213 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180213_ok : checkTreeNode 12 85 13 [2,1,0,5,9,0,8,11,7,6,4] [12] [] t180213 = true := by
  decide +kernel
def t180212 : CertTree := (.conflictDup 3 6 7 10)
theorem t180212_ok : checkTreeNode 12 85 13 [2,1,0,5,9,11,8,12,7,6,4] [] [] t180212 = true := by
  decide +kernel
def t180211 : CertTree := (.conflictDup 2 4 8 11)
theorem t180211_ok : checkTreeNode 12 85 13 [2,1,12,5,9,11,8,0,7,6,4] [] [] t180211 = true := by
  decide +kernel
def t180210 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180210_ok : checkTreeNode 12 85 13 [2,1,0,5,9,11,8,0,7,6,4] [12] [] t180210 = true := by
  decide +kernel
def t180209 : CertTree := (.conflictDup 3 5 8 11)
theorem t180209_ok : checkTreeNode 12 85 13 [2,1,0,5,12,8,11,9,7,6,4] [] [] t180209 = true := by
  decide +kernel
def t180208 : CertTree := (.conflictDup 2 4 8 11)
theorem t180208_ok : checkTreeNode 12 85 13 [2,1,12,5,0,8,11,9,7,6,4] [] [] t180208 = true := by
  decide +kernel
def t180207 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180207_ok : checkTreeNode 12 85 13 [2,1,0,5,0,8,11,9,7,6,4] [12] [] t180207 = true := by
  decide +kernel
def t148665 : CertTree := (.conflictDup 5 7 8 11)
theorem t148665_ok : checkTreeNode 12 85 12 [2,1,0,0,5,11,7,9,8,6,4] [] [] t148665 = true := by
  decide +kernel
def t148664 : CertTree := (.conflictDup 3 5 6 8)
theorem t148664_ok : checkTreeNode 12 85 12 [2,1,0,11,5,0,7,9,8,6,4] [] [] t148664 = true := by
  decide +kernel
def t148663 : CertTree := (.conflictDup 0 3 8 10)
theorem t148663_ok : checkTreeNode 12 85 12 [2,1,11,0,5,0,7,9,8,6,4] [] [] t148663 = true := by
  decide +kernel
def t148662 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148662_ok : checkTreeNode 12 85 12 [2,1,0,0,5,0,7,9,8,6,4] [11] [] t148662 = true := by
  decide +kernel
def t148661 : CertTree := (.conflictDup 4 7 8 11)
theorem t148661_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,7,8,11,6,4] [] [] t148661 = true := by
  decide +kernel
def t148660 : CertTree := (.conflictDup 3 5 5 7)
theorem t148660_ok : checkTreeNode 12 85 12 [2,1,0,11,5,9,7,8,0,6,4] [] [] t148660 = true := by
  decide +kernel
def t148659 : CertTree := (.conflictDup 0 3 4 6)
theorem t148659_ok : checkTreeNode 12 85 12 [2,1,11,0,5,9,7,8,0,6,4] [] [] t148659 = true := by
  decide +kernel
def t148658 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148658_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,7,8,0,6,4] [11] [] t148658 = true := by
  decide +kernel
def t148657 : CertTree := (.branch false t180298 [(2,t180299),(5,t180300)])
theorem t148657_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,7,8,11,6,4] [] [] t148657 = true := by
  dsimp only [t148657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180298_ok,t180299_ok,t180300_ok]
  decide +kernel
def t148656 : CertTree := (.branch false t180295 [(2,t180296),(8,t180297)])
theorem t148656_ok : checkTreeNode 12 85 12 [2,1,0,9,5,11,7,8,0,6,4] [] [] t148656 = true := by
  dsimp only [t148656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180295_ok,t180296_ok,t180297_ok]
  decide +kernel
def t148655 : CertTree := (.conflictDup 0 3 3 5)
theorem t148655_ok : checkTreeNode 12 85 12 [2,1,11,9,5,0,7,8,0,6,4] [] [] t148655 = true := by
  decide +kernel
def t148654 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148654_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,7,8,0,6,4] [11] [] t148654 = true := by
  decide +kernel
def t148653 : CertTree := (.conflictDup 4 7 7 9)
theorem t148653_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,7,9,11,6,4] [] [] t148653 = true := by
  decide +kernel
def t148652 : CertTree := (.conflictDup 3 5 6 8)
theorem t148652_ok : checkTreeNode 12 85 12 [2,1,0,11,5,8,7,9,0,6,4] [] [] t148652 = true := by
  decide +kernel
def t148651 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t148651_ok : checkTreeNode 12 85 12 [2,1,11,0,5,8,7,9,0,6,4] [] [] t148651 = true := by
  decide +kernel
def t148650 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148650_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,7,9,0,6,4] [11] [] t148650 = true := by
  decide +kernel
def t148649 : CertTree := (.branch false t180292 [(2,t180293),(7,t180294)])
theorem t148649_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,7,0,11,6,4] [] [] t148649 = true := by
  dsimp only [t148649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180292_ok,t180293_ok,t180294_ok]
  decide +kernel
def t148648 : CertTree := (.branch false t180289 [(2,t180290),(8,t180291)])
theorem t148648_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,7,11,0,6,4] [] [] t148648 = true := by
  dsimp only [t148648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180289_ok,t180290_ok,t180291_ok]
  decide +kernel
def t148647 : CertTree := (.conflictDup 2 4 4 7)
theorem t148647_ok : checkTreeNode 12 85 12 [2,1,11,9,5,8,7,0,0,6,4] [] [] t148647 = true := by
  decide +kernel
def t148646 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148646_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,7,0,0,6,4] [11] [] t148646 = true := by
  decide +kernel
def t148645 : CertTree := (.branch false t180286 [(2,t180287),(5,t180288)])
theorem t148645_ok : checkTreeNode 12 85 12 [2,1,0,8,5,0,7,11,9,6,4] [] [] t148645 = true := by
  dsimp only [t148645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180286_ok,t180287_ok,t180288_ok]
  decide +kernel
def t148644 : CertTree := (.branch false t180283 [(2,t180284),(7,t180285)])
theorem t148644_ok : checkTreeNode 12 85 12 [2,1,0,8,5,11,7,0,9,6,4] [] [] t148644 = true := by
  dsimp only [t148644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180283_ok,t180284_ok,t180285_ok]
  decide +kernel
def t148643 : CertTree := (.conflictDup 2 4 8 11)
theorem t148643_ok : checkTreeNode 12 85 12 [2,1,11,8,5,0,7,0,9,6,4] [] [] t148643 = true := by
  decide +kernel
def t148642 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148642_ok : checkTreeNode 12 85 12 [2,1,0,8,5,0,7,0,9,6,4] [11] [] t148642 = true := by
  decide +kernel
def t148641 : CertTree := (.branch false t180280 [(2,t180281),(5,t180282)])
theorem t148641_ok : checkTreeNode 12 85 12 [2,1,0,8,5,0,7,9,11,6,4] [] [] t148641 = true := by
  dsimp only [t148641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180280_ok,t180281_ok,t180282_ok]
  decide +kernel
def t148640 : CertTree := (.conflictDup 4 6 6 8)
theorem t148640_ok : checkTreeNode 12 85 12 [2,1,0,8,5,11,7,9,0,6,4] [] [] t148640 = true := by
  decide +kernel
def t148639 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t148639_ok : checkTreeNode 12 85 12 [2,1,11,8,5,0,7,9,0,6,4] [] [] t148639 = true := by
  decide +kernel
def t148638 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148638_ok : checkTreeNode 12 85 12 [2,1,0,8,5,0,7,9,0,6,4] [11] [] t148638 = true := by
  decide +kernel
def t148637 : CertTree := (.conflictDup 4 7 8 11)
theorem t148637_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,7,0,11,6,4] [] [] t148637 = true := by
  decide +kernel
def t148636 : CertTree := (.branch false t180277 [(2,t180278),(8,t180279)])
theorem t148636_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,7,11,0,6,4] [] [] t148636 = true := by
  dsimp only [t148636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180277_ok,t180278_ok,t180279_ok]
  decide +kernel
def t148635 : CertTree := (.conflictDup 0 3 4 6)
theorem t148635_ok : checkTreeNode 12 85 12 [2,1,11,8,5,9,7,0,0,6,4] [] [] t148635 = true := by
  decide +kernel
def t148634 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148634_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,7,0,0,6,4] [11] [] t148634 = true := by
  decide +kernel
def t148633 : CertTree := (.conflictDup 5 7 8 11)
theorem t148633_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,11,9,8,6,4] [] [] t148633 = true := by
  decide +kernel
def t148632 : CertTree := (.conflictDup 3 6 7 10)
theorem t148632_ok : checkTreeNode 12 85 12 [2,1,0,11,5,7,0,9,8,6,4] [] [] t148632 = true := by
  decide +kernel
def t148631 : CertTree := (.conflictDup 0 3 8 10)
theorem t148631_ok : checkTreeNode 12 85 12 [2,1,11,0,5,7,0,9,8,6,4] [] [] t148631 = true := by
  decide +kernel
def t148630 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148630_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,0,9,8,6,4] [11] [] t148630 = true := by
  decide +kernel
def t148629 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t148629_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,9,11,8,6,4] [] [] t148629 = true := by
  decide +kernel
def t148628 : CertTree := (.conflictDup 3 5 5 7)
theorem t148628_ok : checkTreeNode 12 85 12 [2,1,0,11,5,7,9,0,8,6,4] [] [] t148628 = true := by
  decide +kernel
def t148627 : CertTree := (.conflictDup 0 3 8 10)
theorem t148627_ok : checkTreeNode 12 85 12 [2,1,11,0,5,7,9,0,8,6,4] [] [] t148627 = true := by
  decide +kernel
def t148626 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t148626_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,9,0,8,6,4] [11] [] t148626 = true := by
  decide +kernel
def t148625 : CertTree := (.conflictDup 6 8 8 11)
theorem t148625_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,11,8,9,6,4] [] [] t148625 = true := by
  decide +kernel
def t148624 : CertTree := (.conflictDup 3 6 7 10)
theorem t148624_ok : checkTreeNode 12 85 12 [2,1,0,11,5,7,0,8,9,6,4] [] [] t148624 = true := by
  decide +kernel
def t148623 : CertTree := (.conflictDup 1 3 4 6)
theorem t148623_ok : checkTreeNode 12 85 12 [2,1,11,0,5,7,0,8,9,6,4] [] [] t148623 = true := by
  decide +kernel
def t148622 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148622_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,0,8,9,6,4] [11] [] t148622 = true := by
  decide +kernel
def t148621 : CertTree := (.conflictDup 4 7 8 11)
theorem t148621_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,9,8,11,6,4] [] [] t148621 = true := by
  decide +kernel
def t148620 : CertTree := (.conflictDup 3 5 5 7)
theorem t148620_ok : checkTreeNode 12 85 12 [2,1,0,11,5,7,9,8,0,6,4] [] [] t148620 = true := by
  decide +kernel
def t148619 : CertTree := (.conflictDup 1 3 4 6)
theorem t148619_ok : checkTreeNode 12 85 12 [2,1,11,0,5,7,9,8,0,6,4] [] [] t148619 = true := by
  decide +kernel
def t148618 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148618_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,9,8,0,6,4] [11] [] t148618 = true := by
  decide +kernel
def t148617 : CertTree := (.conflictDup 3 6 8 11)
theorem t148617_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,0,8,11,6,4] [] [] t148617 = true := by
  decide +kernel
def t148616 : CertTree := (.advance 4 6 t180276)
theorem t148616_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,11,8,0,6,4] [] [] t148616 = true := by
  dsimp only [t148616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180276_ok]
  decide +kernel
def t148615 : CertTree := (.conflictDup 1 3 4 6)
theorem t148615_ok : checkTreeNode 12 85 12 [2,1,11,9,5,7,0,8,0,6,4] [] [] t148615 = true := by
  decide +kernel
def t148614 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148614_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,0,8,0,6,4] [11] [] t148614 = true := by
  decide +kernel
def t148613 : CertTree := (.conflictDup 6 8 8 10)
theorem t148613_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,8,9,11,6,4] [] [] t148613 = true := by
  decide +kernel
def t148612 : CertTree := (.advance 4 6 t180275)
theorem t148612_ok : checkTreeNode 12 85 12 [2,1,0,11,5,7,8,9,0,6,4] [] [] t148612 = true := by
  dsimp only [t148612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180275_ok]
  decide +kernel
def t148611 : CertTree := (.conflictDup 1 3 4 6)
theorem t148611_ok : checkTreeNode 12 85 12 [2,1,11,0,5,7,8,9,0,6,4] [] [] t148611 = true := by
  decide +kernel
def t148610 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148610_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,8,9,0,6,4] [11] [] t148610 = true := by
  decide +kernel
def t148609 : CertTree := (.conflictDup 3 6 8 11)
theorem t148609_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,8,0,11,6,4] [] [] t148609 = true := by
  decide +kernel
def t148608 : CertTree := (.advance 4 6 t180274)
theorem t148608_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,8,11,0,6,4] [] [] t148608 = true := by
  dsimp only [t148608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180274_ok]
  decide +kernel
def t148607 : CertTree := (.conflictDup 2 4 4 7)
theorem t148607_ok : checkTreeNode 12 85 12 [2,1,11,9,5,7,8,0,0,6,4] [] [] t148607 = true := by
  decide +kernel
def t148606 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148606_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,8,0,0,6,4] [11] [] t148606 = true := by
  decide +kernel
def t148605 : CertTree := (.conflictDup 3 6 7 9)
theorem t148605_ok : checkTreeNode 12 85 12 [2,1,0,8,5,7,0,11,9,6,4] [] [] t148605 = true := by
  decide +kernel
def t148604 : CertTree := (.advance 4 6 t180273)
theorem t148604_ok : checkTreeNode 12 85 12 [2,1,0,8,5,7,11,0,9,6,4] [] [] t148604 = true := by
  dsimp only [t148604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180273_ok]
  decide +kernel
def t148603 : CertTree := (.conflictDup 2 4 8 11)
theorem t148603_ok : checkTreeNode 12 85 12 [2,1,11,8,5,7,0,0,9,6,4] [] [] t148603 = true := by
  decide +kernel
def t148602 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t148602_ok : checkTreeNode 12 85 12 [2,1,0,8,5,7,0,0,9,6,4] [11] [] t148602 = true := by
  decide +kernel
def t148601 : CertTree := (.conflictDup 3 6 7 9)
theorem t148601_ok : checkTreeNode 12 85 12 [2,1,0,8,5,7,0,9,11,6,4] [] [] t148601 = true := by
  decide +kernel
def t148600 : CertTree := (.conflictDup 3 6 6 8)
theorem t148600_ok : checkTreeNode 12 85 12 [2,1,0,8,5,7,11,9,0,6,4] [] [] t148600 = true := by
  decide +kernel
def t148599 : CertTree := (.conflictDup 1 3 4 6)
theorem t148599_ok : checkTreeNode 12 85 12 [2,1,11,8,5,7,0,9,0,6,4] [] [] t148599 = true := by
  decide +kernel
def t148598 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148598_ok : checkTreeNode 12 85 12 [2,1,0,8,5,7,0,9,0,6,4] [11] [] t148598 = true := by
  decide +kernel
def t148597 : CertTree := (.conflictDup 4 7 8 11)
theorem t148597_ok : checkTreeNode 12 85 12 [2,1,0,8,5,7,9,0,11,6,4] [] [] t148597 = true := by
  decide +kernel
def t148596 : CertTree := (.conflictDup 3 6 6 8)
theorem t148596_ok : checkTreeNode 12 85 12 [2,1,0,8,5,7,9,11,0,6,4] [] [] t148596 = true := by
  decide +kernel
def t148595 : CertTree := (.conflictDup 1 3 4 6)
theorem t148595_ok : checkTreeNode 12 85 12 [2,1,11,8,5,7,9,0,0,6,4] [] [] t148595 = true := by
  decide +kernel
def t148594 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148594_ok : checkTreeNode 12 85 12 [2,1,0,8,5,7,9,0,0,6,4] [11] [] t148594 = true := by
  decide +kernel
def t148593 : CertTree := (.advance 3 5 t180272)
theorem t148593_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,11,9,8,6,4] [] [] t148593 = true := by
  dsimp only [t148593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180272_ok]
  decide +kernel
def t148592 : CertTree := (.conflictDup 3 6 7 10)
theorem t148592_ok : checkTreeNode 12 85 12 [2,1,0,7,5,11,0,9,8,6,4] [] [] t148592 = true := by
  decide +kernel
def t148591 : CertTree := (.conflictDup 2 4 8 11)
theorem t148591_ok : checkTreeNode 12 85 12 [2,1,11,7,5,0,0,9,8,6,4] [] [] t148591 = true := by
  decide +kernel
def t148590 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148590_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,0,9,8,6,4] [11] [] t148590 = true := by
  decide +kernel
def t148589 : CertTree := (.advance 3 5 t180271)
theorem t148589_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,9,11,8,6,4] [] [] t148589 = true := by
  dsimp only [t148589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180271_ok]
  decide +kernel
def t148588 : CertTree := (.advance 3 5 t180270)
theorem t148588_ok : checkTreeNode 12 85 12 [2,1,0,7,5,11,9,0,8,6,4] [] [] t148588 = true := by
  dsimp only [t148588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180270_ok]
  decide +kernel
def t148587 : CertTree := (.conflictDup 2 4 8 11)
theorem t148587_ok : checkTreeNode 12 85 12 [2,1,11,7,5,0,9,0,8,6,4] [] [] t148587 = true := by
  decide +kernel
def t148586 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148586_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,9,0,8,6,4] [11] [] t148586 = true := by
  decide +kernel
def t148585 : CertTree := (.conflictDup 6 8 8 11)
theorem t148585_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,11,8,9,6,4] [] [] t148585 = true := by
  decide +kernel
def t148584 : CertTree := (.conflictDup 3 6 7 10)
theorem t148584_ok : checkTreeNode 12 85 12 [2,1,0,7,5,11,0,8,9,6,4] [] [] t148584 = true := by
  decide +kernel
def t148583 : CertTree := (.conflictDup 1 4 8 11)
theorem t148583_ok : checkTreeNode 12 85 12 [2,1,11,7,5,0,0,8,9,6,4] [] [] t148583 = true := by
  decide +kernel
def t148582 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148582_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,0,8,9,6,4] [11] [] t148582 = true := by
  decide +kernel
def t148581 : CertTree := (.conflictDup 6 8 8 10)
theorem t148581_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,9,8,11,6,4] [] [] t148581 = true := by
  decide +kernel
def t148580 : CertTree := (.advance 3 5 t180269)
theorem t148580_ok : checkTreeNode 12 85 12 [2,1,0,7,5,11,9,8,0,6,4] [] [] t148580 = true := by
  dsimp only [t148580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180269_ok]
  decide +kernel
def t148579 : CertTree := (.conflictDup 1 3 3 5)
theorem t148579_ok : checkTreeNode 12 85 12 [2,1,11,7,5,0,9,8,0,6,4] [] [] t148579 = true := by
  decide +kernel
def t148578 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148578_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,9,8,0,6,4] [11] [] t148578 = true := by
  decide +kernel
def t148577 : CertTree := (.conflictDup 3 6 8 11)
theorem t148577_ok : checkTreeNode 12 85 12 [2,1,0,7,5,9,0,8,11,6,4] [] [] t148577 = true := by
  decide +kernel
def t148576 : CertTree := (.advance 3 5 t180268)
theorem t148576_ok : checkTreeNode 12 85 12 [2,1,0,7,5,9,11,8,0,6,4] [] [] t148576 = true := by
  dsimp only [t148576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180268_ok]
  decide +kernel
def t148575 : CertTree := (.conflictDup 0 3 4 6)
theorem t148575_ok : checkTreeNode 12 85 12 [2,1,11,7,5,9,0,8,0,6,4] [] [] t148575 = true := by
  decide +kernel
def t148574 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148574_ok : checkTreeNode 12 85 12 [2,1,0,7,5,9,0,8,0,6,4] [11] [] t148574 = true := by
  decide +kernel
def t148573 : CertTree := (.conflictDup 6 8 8 11)
theorem t148573_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,8,11,9,6,4] [] [] t148573 = true := by
  decide +kernel
def t148572 : CertTree := (.conflictDup 5 7 8 11)
theorem t148572_ok : checkTreeNode 12 85 12 [2,1,0,7,5,11,8,0,9,6,4] [] [] t148572 = true := by
  decide +kernel
def t148571 : CertTree := (.conflictDup 1 4 8 11)
theorem t148571_ok : checkTreeNode 12 85 12 [2,1,11,7,5,0,8,0,9,6,4] [] [] t148571 = true := by
  decide +kernel
def t148570 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148570_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,8,0,9,6,4] [11] [] t148570 = true := by
  decide +kernel
def t148569 : CertTree := (.conflictDup 6 8 8 10)
theorem t148569_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,8,9,11,6,4] [] [] t148569 = true := by
  decide +kernel
def t148568 : CertTree := (.advance 3 5 t180267)
theorem t148568_ok : checkTreeNode 12 85 12 [2,1,0,7,5,11,8,9,0,6,4] [] [] t148568 = true := by
  dsimp only [t148568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180267_ok]
  decide +kernel
def t148567 : CertTree := (.conflictDup 1 3 3 5)
theorem t148567_ok : checkTreeNode 12 85 12 [2,1,11,7,5,0,8,9,0,6,4] [] [] t148567 = true := by
  decide +kernel
def t148566 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148566_ok : checkTreeNode 12 85 12 [2,1,0,7,5,0,8,9,0,6,4] [11] [] t148566 = true := by
  decide +kernel
def t148565 : CertTree := (.conflictDup 3 6 8 11)
theorem t148565_ok : checkTreeNode 12 85 12 [2,1,0,7,5,9,8,0,11,6,4] [] [] t148565 = true := by
  decide +kernel
def t148564 : CertTree := (.advance 3 5 t180266)
theorem t148564_ok : checkTreeNode 12 85 12 [2,1,0,7,5,9,8,11,0,6,4] [] [] t148564 = true := by
  dsimp only [t148564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180266_ok]
  decide +kernel
def t148563 : CertTree := (.conflictDup 0 3 4 6)
theorem t148563_ok : checkTreeNode 12 85 12 [2,1,11,7,5,9,8,0,0,6,4] [] [] t148563 = true := by
  decide +kernel
def t148562 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148562_ok : checkTreeNode 12 85 12 [2,1,0,7,5,9,8,0,0,6,4] [11] [] t148562 = true := by
  decide +kernel
def t148561 : CertTree := (.conflictDup 3 6 7 9)
theorem t148561_ok : checkTreeNode 12 85 12 [2,1,0,7,5,8,0,11,9,6,4] [] [] t148561 = true := by
  decide +kernel
def t148560 : CertTree := (.conflictDup 5 7 8 11)
theorem t148560_ok : checkTreeNode 12 85 12 [2,1,0,7,5,8,11,0,9,6,4] [] [] t148560 = true := by
  decide +kernel
def t148559 : CertTree := (.conflictDup 1 4 8 11)
theorem t148559_ok : checkTreeNode 12 85 12 [2,1,11,7,5,8,0,0,9,6,4] [] [] t148559 = true := by
  decide +kernel
def t148558 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t148558_ok : checkTreeNode 12 85 12 [2,1,0,7,5,8,0,0,9,6,4] [11] [] t148558 = true := by
  decide +kernel
def t148557 : CertTree := (.conflictDup 3 6 7 9)
theorem t148557_ok : checkTreeNode 12 85 12 [2,1,0,7,5,8,0,9,11,6,4] [] [] t148557 = true := by
  decide +kernel
def t148556 : CertTree := (.conflictDup 3 6 6 8)
theorem t148556_ok : checkTreeNode 12 85 12 [2,1,0,7,5,8,11,9,0,6,4] [] [] t148556 = true := by
  decide +kernel
def t148555 : CertTree := (.conflictDup 1 3 3 5)
theorem t148555_ok : checkTreeNode 12 85 12 [2,1,11,7,5,8,0,9,0,6,4] [] [] t148555 = true := by
  decide +kernel
def t148554 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148554_ok : checkTreeNode 12 85 12 [2,1,0,7,5,8,0,9,0,6,4] [11] [] t148554 = true := by
  decide +kernel
def t148553 : CertTree := (.conflictDup 5 7 8 10)
theorem t148553_ok : checkTreeNode 12 85 12 [2,1,0,7,5,8,9,0,11,6,4] [] [] t148553 = true := by
  decide +kernel
def t148552 : CertTree := (.conflictDup 3 6 6 8)
theorem t148552_ok : checkTreeNode 12 85 12 [2,1,0,7,5,8,9,11,0,6,4] [] [] t148552 = true := by
  decide +kernel
def t148551 : CertTree := (.conflictDup 1 3 3 5)
theorem t148551_ok : checkTreeNode 12 85 12 [2,1,11,7,5,8,9,0,0,6,4] [] [] t148551 = true := by
  decide +kernel
def t148550 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148550_ok : checkTreeNode 12 85 12 [2,1,0,7,5,8,9,0,0,6,4] [11] [] t148550 = true := by
  decide +kernel
def t148526 : CertTree := (.branch false t180216 [(2,t180217),(5,t180218)])
theorem t148526_ok : checkTreeNode 12 85 12 [2,1,0,5,9,0,11,8,7,6,4] [] [] t148526 = true := by
  dsimp only [t148526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180216_ok,t180217_ok,t180218_ok]
  decide +kernel
def t148525 : CertTree := (.conflictDup 3 6 7 11)
theorem t148525_ok : checkTreeNode 12 85 12 [2,1,0,5,9,11,0,8,7,6,4] [] [] t148525 = true := by
  decide +kernel
def t148524 : CertTree := (.conflictDup 1 4 8 11)
theorem t148524_ok : checkTreeNode 12 85 12 [2,1,11,5,9,0,0,8,7,6,4] [] [] t148524 = true := by
  decide +kernel
def t148523 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148523_ok : checkTreeNode 12 85 12 [2,1,0,5,9,0,0,8,7,6,4] [11] [] t148523 = true := by
  decide +kernel
def t148522 : CertTree := (.branch false t180213 [(2,t180214),(5,t180215)])
theorem t148522_ok : checkTreeNode 12 85 12 [2,1,0,5,9,0,8,11,7,6,4] [] [] t148522 = true := by
  dsimp only [t148522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180213_ok,t180214_ok,t180215_ok]
  decide +kernel
def t148521 : CertTree := (.branch false t180210 [(2,t180211),(7,t180212)])
theorem t148521_ok : checkTreeNode 12 85 12 [2,1,0,5,9,11,8,0,7,6,4] [] [] t148521 = true := by
  dsimp only [t148521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180210_ok,t180211_ok,t180212_ok]
  decide +kernel
def t148520 : CertTree := (.conflictDup 1 4 8 11)
theorem t148520_ok : checkTreeNode 12 85 12 [2,1,11,5,9,0,8,0,7,6,4] [] [] t148520 = true := by
  decide +kernel
def t148519 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148519_ok : checkTreeNode 12 85 12 [2,1,0,5,9,0,8,0,7,6,4] [11] [] t148519 = true := by
  decide +kernel
def t148518 : CertTree := (.branch false t180207 [(2,t180208),(4,t180209)])
theorem t148518_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,11,9,7,6,4] [] [] t148518 = true := by
  dsimp only [t148518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180207_ok,t180208_ok,t180209_ok]
  decide +kernel
def t148517 : CertTree := (.conflictDup 3 5 7 9)
theorem t148517_ok : checkTreeNode 12 85 12 [2,1,0,5,11,8,0,9,7,6,4] [] [] t148517 = true := by
  decide +kernel
def t148516 : CertTree := (.conflictDup 1 4 8 11)
theorem t148516_ok : checkTreeNode 12 85 12 [2,1,11,5,0,8,0,9,7,6,4] [] [] t148516 = true := by
  decide +kernel
def t148515 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148515_ok : checkTreeNode 12 85 12 [2,1,0,5,0,8,0,9,7,6,4] [11] [] t148515 = true := by
  decide +kernel
def t109084 : CertTree := (.branch false t148662 [(2,t148663),(3,t148664),(5,t148665)])
theorem t109084_ok : checkTreeNode 12 85 11 [2,1,0,0,5,0,7,9,8,6,4] [] [] t109084 = true := by
  dsimp only [t109084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148662_ok,t148663_ok,t148664_ok,t148665_ok]
  decide +kernel
def t109083 : CertTree := (.branch false t148658 [(2,t148659),(3,t148660),(8,t148661)])
theorem t109083_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,7,8,0,6,4] [] [] t109083 = true := by
  dsimp only [t109083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148658_ok,t148659_ok,t148660_ok,t148661_ok]
  decide +kernel
def t109082 : CertTree := (.branch false t148654 [(2,t148655),(5,t148656),(8,t148657)])
theorem t109082_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,7,8,0,6,4] [] [] t109082 = true := by
  dsimp only [t109082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148654_ok,t148655_ok,t148656_ok,t148657_ok]
  decide +kernel
def t109081 : CertTree := (.branch false t148650 [(2,t148651),(3,t148652),(8,t148653)])
theorem t109081_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,7,9,0,6,4] [] [] t109081 = true := by
  dsimp only [t109081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148650_ok,t148651_ok,t148652_ok,t148653_ok]
  decide +kernel
def t109080 : CertTree := (.branch false t148646 [(2,t148647),(7,t148648),(8,t148649)])
theorem t109080_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,7,0,0,6,4] [] [] t109080 = true := by
  dsimp only [t109080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148646_ok,t148647_ok,t148648_ok,t148649_ok]
  decide +kernel
def t109079 : CertTree := (.branch false t148642 [(2,t148643),(5,t148644),(7,t148645)])
theorem t109079_ok : checkTreeNode 12 85 11 [2,1,0,8,5,0,7,0,9,6,4] [] [] t109079 = true := by
  dsimp only [t109079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148642_ok,t148643_ok,t148644_ok,t148645_ok]
  decide +kernel
def t109078 : CertTree := (.branch false t148638 [(2,t148639),(5,t148640),(8,t148641)])
theorem t109078_ok : checkTreeNode 12 85 11 [2,1,0,8,5,0,7,9,0,6,4] [] [] t109078 = true := by
  dsimp only [t109078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148638_ok,t148639_ok,t148640_ok,t148641_ok]
  decide +kernel
def t109077 : CertTree := (.branch false t148634 [(2,t148635),(7,t148636),(8,t148637)])
theorem t109077_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,7,0,0,6,4] [] [] t109077 = true := by
  dsimp only [t109077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148634_ok,t148635_ok,t148636_ok,t148637_ok]
  decide +kernel
def t109076 : CertTree := (.branch false t148630 [(2,t148631),(3,t148632),(6,t148633)])
theorem t109076_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,0,9,8,6,4] [] [] t109076 = true := by
  dsimp only [t109076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148630_ok,t148631_ok,t148632_ok,t148633_ok]
  decide +kernel
def t109075 : CertTree := (.branch false t148626 [(2,t148627),(3,t148628),(7,t148629)])
theorem t109075_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,9,0,8,6,4] [] [] t109075 = true := by
  dsimp only [t109075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148626_ok,t148627_ok,t148628_ok,t148629_ok]
  decide +kernel
def t109074 : CertTree := (.branch false t148622 [(2,t148623),(3,t148624),(6,t148625)])
theorem t109074_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,0,8,9,6,4] [] [] t109074 = true := by
  dsimp only [t109074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148622_ok,t148623_ok,t148624_ok,t148625_ok]
  decide +kernel
def t109073 : CertTree := (.branch false t148618 [(2,t148619),(3,t148620),(8,t148621)])
theorem t109073_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,9,8,0,6,4] [] [] t109073 = true := by
  dsimp only [t109073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148618_ok,t148619_ok,t148620_ok,t148621_ok]
  decide +kernel
def t109072 : CertTree := (.branch false t148614 [(2,t148615),(6,t148616),(8,t148617)])
theorem t109072_ok : checkTreeNode 12 85 11 [2,1,0,9,5,7,0,8,0,6,4] [] [] t109072 = true := by
  dsimp only [t109072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148614_ok,t148615_ok,t148616_ok,t148617_ok]
  decide +kernel
def t109071 : CertTree := (.branch false t148610 [(2,t148611),(3,t148612),(8,t148613)])
theorem t109071_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,8,9,0,6,4] [] [] t109071 = true := by
  dsimp only [t109071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148610_ok,t148611_ok,t148612_ok,t148613_ok]
  decide +kernel
def t109070 : CertTree := (.branch false t148606 [(2,t148607),(7,t148608),(8,t148609)])
theorem t109070_ok : checkTreeNode 12 85 11 [2,1,0,9,5,7,8,0,0,6,4] [] [] t109070 = true := by
  dsimp only [t109070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148606_ok,t148607_ok,t148608_ok,t148609_ok]
  decide +kernel
def t109069 : CertTree := (.branch false t148602 [(2,t148603),(6,t148604),(7,t148605)])
theorem t109069_ok : checkTreeNode 12 85 11 [2,1,0,8,5,7,0,0,9,6,4] [] [] t109069 = true := by
  dsimp only [t109069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148602_ok,t148603_ok,t148604_ok,t148605_ok]
  decide +kernel
def t109068 : CertTree := (.branch false t148598 [(2,t148599),(6,t148600),(8,t148601)])
theorem t109068_ok : checkTreeNode 12 85 11 [2,1,0,8,5,7,0,9,0,6,4] [] [] t109068 = true := by
  dsimp only [t109068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148598_ok,t148599_ok,t148600_ok,t148601_ok]
  decide +kernel
def t109067 : CertTree := (.branch false t148594 [(2,t148595),(7,t148596),(8,t148597)])
theorem t109067_ok : checkTreeNode 12 85 11 [2,1,0,8,5,7,9,0,0,6,4] [] [] t109067 = true := by
  dsimp only [t109067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148594_ok,t148595_ok,t148596_ok,t148597_ok]
  decide +kernel
def t109066 : CertTree := (.branch false t148590 [(2,t148591),(5,t148592),(6,t148593)])
theorem t109066_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,0,9,8,6,4] [] [] t109066 = true := by
  dsimp only [t109066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148590_ok,t148591_ok,t148592_ok,t148593_ok]
  decide +kernel
def t109065 : CertTree := (.branch false t148586 [(2,t148587),(5,t148588),(7,t148589)])
theorem t109065_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,9,0,8,6,4] [] [] t109065 = true := by
  dsimp only [t109065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148586_ok,t148587_ok,t148588_ok,t148589_ok]
  decide +kernel
def t109064 : CertTree := (.branch false t148582 [(2,t148583),(5,t148584),(6,t148585)])
theorem t109064_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,0,8,9,6,4] [] [] t109064 = true := by
  dsimp only [t109064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148582_ok,t148583_ok,t148584_ok,t148585_ok]
  decide +kernel
def t109063 : CertTree := (.branch false t148578 [(2,t148579),(5,t148580),(8,t148581)])
theorem t109063_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,9,8,0,6,4] [] [] t109063 = true := by
  dsimp only [t109063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148578_ok,t148579_ok,t148580_ok,t148581_ok]
  decide +kernel
def t109062 : CertTree := (.branch false t148574 [(2,t148575),(6,t148576),(8,t148577)])
theorem t109062_ok : checkTreeNode 12 85 11 [2,1,0,7,5,9,0,8,0,6,4] [] [] t109062 = true := by
  dsimp only [t109062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148574_ok,t148575_ok,t148576_ok,t148577_ok]
  decide +kernel
def t109061 : CertTree := (.branch false t148570 [(2,t148571),(5,t148572),(7,t148573)])
theorem t109061_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,8,0,9,6,4] [] [] t109061 = true := by
  dsimp only [t109061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148570_ok,t148571_ok,t148572_ok,t148573_ok]
  decide +kernel
def t109060 : CertTree := (.branch false t148566 [(2,t148567),(5,t148568),(8,t148569)])
theorem t109060_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,8,9,0,6,4] [] [] t109060 = true := by
  dsimp only [t109060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148566_ok,t148567_ok,t148568_ok,t148569_ok]
  decide +kernel
def t109059 : CertTree := (.branch false t148562 [(2,t148563),(7,t148564),(8,t148565)])
theorem t109059_ok : checkTreeNode 12 85 11 [2,1,0,7,5,9,8,0,0,6,4] [] [] t109059 = true := by
  dsimp only [t109059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148562_ok,t148563_ok,t148564_ok,t148565_ok]
  decide +kernel
def t109058 : CertTree := (.branch false t148558 [(2,t148559),(6,t148560),(7,t148561)])
theorem t109058_ok : checkTreeNode 12 85 11 [2,1,0,7,5,8,0,0,9,6,4] [] [] t109058 = true := by
  dsimp only [t109058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148558_ok,t148559_ok,t148560_ok,t148561_ok]
  decide +kernel
def t109057 : CertTree := (.branch false t148554 [(2,t148555),(6,t148556),(8,t148557)])
theorem t109057_ok : checkTreeNode 12 85 11 [2,1,0,7,5,8,0,9,0,6,4] [] [] t109057 = true := by
  dsimp only [t109057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148554_ok,t148555_ok,t148556_ok,t148557_ok]
  decide +kernel
def t109056 : CertTree := (.branch false t148550 [(2,t148551),(7,t148552),(8,t148553)])
theorem t109056_ok : checkTreeNode 12 85 11 [2,1,0,7,5,8,9,0,0,6,4] [] [] t109056 = true := by
  dsimp only [t109056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148550_ok,t148551_ok,t148552_ok,t148553_ok]
  decide +kernel
def t108885 : CertTree := (.branch false t148523 [(2,t148524),(5,t148525),(6,t148526)])
theorem t108885_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,0,8,7,6,4] [] [] t108885 = true := by
  dsimp only [t108885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148523_ok,t148524_ok,t148525_ok,t148526_ok]
  decide +kernel
def t108884 : CertTree := (.branch false t148519 [(2,t148520),(5,t148521),(7,t148522)])
theorem t108884_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,8,0,7,6,4] [] [] t108884 = true := by
  dsimp only [t108884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148519_ok,t148520_ok,t148521_ok,t148522_ok]
  decide +kernel
def t108883 : CertTree := (.branch false t148515 [(2,t148516),(4,t148517),(6,t148518)])
theorem t108883_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,0,9,7,6,4] [] [] t108883 = true := by
  dsimp only [t108883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148515_ok,t148516_ok,t148517_ok,t148518_ok]
  decide +kernel
def t71168 : CertTree := (.advance 9 11 t109084)
theorem t71168_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,9,8,6,4] [] [] t71168 = true := by
  dsimp only [t71168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109084_ok]
  decide +kernel
def t71167 : CertTree := (.conflictDup 4 6 8 10)
theorem t71167_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,7,0,8,6,4] [] [] t71167 = true := by
  decide +kernel
def t71166 : CertTree := (.conflictDup 3 5 8 10)
theorem t71166_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,7,0,8,6,4] [] [] t71166 = true := by
  decide +kernel
def t71165 : CertTree := (.conflictDup 1 3 9 11)
theorem t71165_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,7,0,8,6,4] [] [] t71165 = true := by
  decide +kernel
def t71164 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71164_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,0,8,6,4] [9] [] t71164 = true := by
  decide +kernel
def t71163 : CertTree := (.conflictDup 6 8 8 10)
theorem t71163_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,8,9,6,4] [] [] t71163 = true := by
  decide +kernel
def t71162 : CertTree := (.advance 9 11 t109083)
theorem t71162_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,7,8,0,6,4] [] [] t71162 = true := by
  dsimp only [t71162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109083_ok]
  decide +kernel
def t71161 : CertTree := (.advance 9 11 t109082)
theorem t71161_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,7,8,0,6,4] [] [] t71161 = true := by
  dsimp only [t71161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109082_ok]
  decide +kernel
def t71160 : CertTree := (.conflictDup 1 3 9 11)
theorem t71160_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,7,8,0,6,4] [] [] t71160 = true := by
  decide +kernel
def t71159 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71159_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,8,0,6,4] [9] [] t71159 = true := by
  decide +kernel
def t71158 : CertTree := (.conflictDup 5 7 8 10)
theorem t71158_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,7,0,9,6,4] [] [] t71158 = true := by
  decide +kernel
def t71157 : CertTree := (.advance 9 11 t109081)
theorem t71157_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,7,9,0,6,4] [] [] t71157 = true := by
  dsimp only [t71157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109081_ok]
  decide +kernel
def t71156 : CertTree := (.advance 9 11 t109080)
theorem t71156_ok : checkTreeNode 12 85 10 [2,1,0,9,5,8,7,0,0,6,4] [] [] t71156 = true := by
  dsimp only [t71156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109080_ok]
  decide +kernel
def t71155 : CertTree := (.conflictDup 1 3 9 11)
theorem t71155_ok : checkTreeNode 12 85 10 [2,1,9,0,5,8,7,0,0,6,4] [] [] t71155 = true := by
  decide +kernel
def t71154 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t71154_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,7,0,0,6,4] [9] [] t71154 = true := by
  decide +kernel
def t71153 : CertTree := (.advance 9 11 t109079)
theorem t71153_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,7,0,9,6,4] [] [] t71153 = true := by
  dsimp only [t71153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109079_ok]
  decide +kernel
def t71152 : CertTree := (.advance 9 11 t109078)
theorem t71152_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,7,9,0,6,4] [] [] t71152 = true := by
  dsimp only [t71152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109078_ok]
  decide +kernel
def t71151 : CertTree := (.advance 9 11 t109077)
theorem t71151_ok : checkTreeNode 12 85 10 [2,1,0,8,5,9,7,0,0,6,4] [] [] t71151 = true := by
  dsimp only [t71151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109077_ok]
  decide +kernel
def t71150 : CertTree := (.conflictDup 1 3 9 11)
theorem t71150_ok : checkTreeNode 12 85 10 [2,1,9,8,5,0,7,0,0,6,4] [] [] t71150 = true := by
  decide +kernel
def t71149 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t71149_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,7,0,0,6,4] [9] [] t71149 = true := by
  decide +kernel
def t71148 : CertTree := (.advance 9 11 t109076)
theorem t71148_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,9,8,6,4] [] [] t71148 = true := by
  dsimp only [t71148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109076_ok]
  decide +kernel
def t71147 : CertTree := (.advance 9 11 t109075)
theorem t71147_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,9,0,8,6,4] [] [] t71147 = true := by
  dsimp only [t71147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109075_ok]
  decide +kernel
def t71146 : CertTree := (.conflictDup 3 5 8 10)
theorem t71146_ok : checkTreeNode 12 85 10 [2,1,0,9,5,7,0,0,8,6,4] [] [] t71146 = true := by
  decide +kernel
def t71145 : CertTree := (.conflictDup 1 3 9 11)
theorem t71145_ok : checkTreeNode 12 85 10 [2,1,9,0,5,7,0,0,8,6,4] [] [] t71145 = true := by
  decide +kernel
def t71144 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t71144_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,0,8,6,4] [9] [] t71144 = true := by
  decide +kernel
def t71143 : CertTree := (.advance 9 11 t109074)
theorem t71143_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,8,9,6,4] [] [] t71143 = true := by
  dsimp only [t71143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109074_ok]
  decide +kernel
def t71142 : CertTree := (.advance 9 11 t109073)
theorem t71142_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,9,8,0,6,4] [] [] t71142 = true := by
  dsimp only [t71142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109073_ok]
  decide +kernel
def t71141 : CertTree := (.advance 9 11 t109072)
theorem t71141_ok : checkTreeNode 12 85 10 [2,1,0,9,5,7,0,8,0,6,4] [] [] t71141 = true := by
  dsimp only [t71141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109072_ok]
  decide +kernel
def t71140 : CertTree := (.conflictDup 1 3 9 11)
theorem t71140_ok : checkTreeNode 12 85 10 [2,1,9,0,5,7,0,8,0,6,4] [] [] t71140 = true := by
  decide +kernel
def t71139 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71139_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,8,0,6,4] [9] [] t71139 = true := by
  decide +kernel
def t71138 : CertTree := (.conflictDup 5 7 8 10)
theorem t71138_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,8,0,9,6,4] [] [] t71138 = true := by
  decide +kernel
def t71137 : CertTree := (.advance 9 11 t109071)
theorem t71137_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,8,9,0,6,4] [] [] t71137 = true := by
  dsimp only [t71137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109071_ok]
  decide +kernel
def t71136 : CertTree := (.advance 9 11 t109070)
theorem t71136_ok : checkTreeNode 12 85 10 [2,1,0,9,5,7,8,0,0,6,4] [] [] t71136 = true := by
  dsimp only [t71136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109070_ok]
  decide +kernel
def t71135 : CertTree := (.conflictDup 1 3 9 11)
theorem t71135_ok : checkTreeNode 12 85 10 [2,1,9,0,5,7,8,0,0,6,4] [] [] t71135 = true := by
  decide +kernel
def t71134 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t71134_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,8,0,0,6,4] [9] [] t71134 = true := by
  decide +kernel
def t71133 : CertTree := (.advance 9 11 t109069)
theorem t71133_ok : checkTreeNode 12 85 10 [2,1,0,8,5,7,0,0,9,6,4] [] [] t71133 = true := by
  dsimp only [t71133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109069_ok]
  decide +kernel
def t71132 : CertTree := (.advance 9 11 t109068)
theorem t71132_ok : checkTreeNode 12 85 10 [2,1,0,8,5,7,0,9,0,6,4] [] [] t71132 = true := by
  dsimp only [t71132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109068_ok]
  decide +kernel
def t71131 : CertTree := (.advance 9 11 t109067)
theorem t71131_ok : checkTreeNode 12 85 10 [2,1,0,8,5,7,9,0,0,6,4] [] [] t71131 = true := by
  dsimp only [t71131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109067_ok]
  decide +kernel
def t71130 : CertTree := (.conflictDup 1 3 9 11)
theorem t71130_ok : checkTreeNode 12 85 10 [2,1,9,8,5,7,0,0,0,6,4] [] [] t71130 = true := by
  decide +kernel
def t71129 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t71129_ok : checkTreeNode 12 85 10 [2,1,0,8,5,7,0,0,0,6,4] [9] [] t71129 = true := by
  decide +kernel
def t71128 : CertTree := (.advance 9 11 t109066)
theorem t71128_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,0,9,8,6,4] [] [] t71128 = true := by
  dsimp only [t71128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109066_ok]
  decide +kernel
def t71127 : CertTree := (.advance 9 11 t109065)
theorem t71127_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,9,0,8,6,4] [] [] t71127 = true := by
  dsimp only [t71127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109065_ok]
  decide +kernel
def t71126 : CertTree := (.conflictDup 4 6 8 10)
theorem t71126_ok : checkTreeNode 12 85 10 [2,1,0,7,5,9,0,0,8,6,4] [] [] t71126 = true := by
  decide +kernel
def t71125 : CertTree := (.conflictDup 1 3 9 11)
theorem t71125_ok : checkTreeNode 12 85 10 [2,1,9,7,5,0,0,0,8,6,4] [] [] t71125 = true := by
  decide +kernel
def t71124 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t71124_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,0,0,8,6,4] [9] [] t71124 = true := by
  decide +kernel
def t71123 : CertTree := (.advance 9 11 t109064)
theorem t71123_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,0,8,9,6,4] [] [] t71123 = true := by
  dsimp only [t71123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109064_ok]
  decide +kernel
def t71122 : CertTree := (.advance 9 11 t109063)
theorem t71122_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,9,8,0,6,4] [] [] t71122 = true := by
  dsimp only [t71122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109063_ok]
  decide +kernel
def t71121 : CertTree := (.advance 9 11 t109062)
theorem t71121_ok : checkTreeNode 12 85 10 [2,1,0,7,5,9,0,8,0,6,4] [] [] t71121 = true := by
  dsimp only [t71121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109062_ok]
  decide +kernel
def t71120 : CertTree := (.conflictDup 1 3 9 11)
theorem t71120_ok : checkTreeNode 12 85 10 [2,1,9,7,5,0,0,8,0,6,4] [] [] t71120 = true := by
  decide +kernel
def t71119 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71119_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,0,8,0,6,4] [9] [] t71119 = true := by
  decide +kernel
def t71118 : CertTree := (.advance 9 11 t109061)
theorem t71118_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,8,0,9,6,4] [] [] t71118 = true := by
  dsimp only [t71118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109061_ok]
  decide +kernel
def t71117 : CertTree := (.advance 9 11 t109060)
theorem t71117_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,8,9,0,6,4] [] [] t71117 = true := by
  dsimp only [t71117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109060_ok]
  decide +kernel
def t71116 : CertTree := (.advance 9 11 t109059)
theorem t71116_ok : checkTreeNode 12 85 10 [2,1,0,7,5,9,8,0,0,6,4] [] [] t71116 = true := by
  dsimp only [t71116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109059_ok]
  decide +kernel
def t71115 : CertTree := (.conflictDup 1 3 9 11)
theorem t71115_ok : checkTreeNode 12 85 10 [2,1,9,7,5,0,8,0,0,6,4] [] [] t71115 = true := by
  decide +kernel
def t71114 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t71114_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,8,0,0,6,4] [9] [] t71114 = true := by
  decide +kernel
def t71113 : CertTree := (.advance 9 11 t109058)
theorem t71113_ok : checkTreeNode 12 85 10 [2,1,0,7,5,8,0,0,9,6,4] [] [] t71113 = true := by
  dsimp only [t71113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109058_ok]
  decide +kernel
def t71112 : CertTree := (.advance 9 11 t109057)
theorem t71112_ok : checkTreeNode 12 85 10 [2,1,0,7,5,8,0,9,0,6,4] [] [] t71112 = true := by
  dsimp only [t71112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109057_ok]
  decide +kernel
def t71111 : CertTree := (.advance 9 11 t109056)
theorem t71111_ok : checkTreeNode 12 85 10 [2,1,0,7,5,8,9,0,0,6,4] [] [] t71111 = true := by
  dsimp only [t71111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109056_ok]
  decide +kernel
def t71110 : CertTree := (.conflictDup 1 3 9 11)
theorem t71110_ok : checkTreeNode 12 85 10 [2,1,9,7,5,8,0,0,0,6,4] [] [] t71110 = true := by
  decide +kernel
def t71109 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t71109_ok : checkTreeNode 12 85 10 [2,1,0,7,5,8,0,0,0,6,4] [9] [] t71109 = true := by
  decide +kernel
def t70891 : CertTree := (.conflictDup 6 8 8 11)
theorem t70891_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,9,8,7,6,4] [] [] t70891 = true := by
  decide +kernel
def t70890 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t70890_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,0,8,7,6,4] [] [] t70890 = true := by
  decide +kernel
def t70889 : CertTree := (.advance 9 11 t108885)
theorem t70889_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,0,8,7,6,4] [] [] t70889 = true := by
  dsimp only [t70889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108885_ok]
  decide +kernel
def t70888 : CertTree := (.conflictDup 1 3 9 11)
theorem t70888_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,0,8,7,6,4] [] [] t70888 = true := by
  decide +kernel
def t70887 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t70887_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,0,8,7,6,4] [9] [] t70887 = true := by
  decide +kernel
def t70886 : CertTree := (.conflictDup 6 8 8 11)
theorem t70886_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,9,7,6,4] [] [] t70886 = true := by
  decide +kernel
def t70885 : CertTree := (.conflictDup 5 7 8 11)
theorem t70885_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,8,0,7,6,4] [] [] t70885 = true := by
  decide +kernel
def t70884 : CertTree := (.advance 9 11 t108884)
theorem t70884_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,8,0,7,6,4] [] [] t70884 = true := by
  dsimp only [t70884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108884_ok]
  decide +kernel
def t70883 : CertTree := (.conflictDup 1 3 9 11)
theorem t70883_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,8,0,7,6,4] [] [] t70883 = true := by
  decide +kernel
def t70882 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70882_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,0,7,6,4] [9] [] t70882 = true := by
  decide +kernel
def t70881 : CertTree := (.advance 9 11 t108883)
theorem t70881_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,9,7,6,4] [] [] t70881 = true := by
  dsimp only [t70881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108883_ok]
  decide +kernel
def t70880 : CertTree := (.conflictDup 5 7 8 11)
theorem t70880_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,9,0,7,6,4] [] [] t70880 = true := by
  decide +kernel
def t70879 : CertTree := (.conflictDup 4 6 8 11)
theorem t70879_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,0,0,7,6,4] [] [] t70879 = true := by
  decide +kernel
def t70878 : CertTree := (.conflictDup 1 3 9 11)
theorem t70878_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,0,0,7,6,4] [] [] t70878 = true := by
  decide +kernel
def t70877 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70877_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,0,7,6,4] [9] [] t70877 = true := by
  decide +kernel
def t38229 : CertTree := (.branch false t71164 [(2,t71165),(3,t71166),(5,t71167),(7,t71168)])
theorem t38229_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,0,8,6,4] [] [] t38229 = true := by
  dsimp only [t38229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71164_ok,t71165_ok,t71166_ok,t71167_ok,t71168_ok]
  decide +kernel
def t38228 : CertTree := (.branch false t71159 [(2,t71160),(3,t71161),(5,t71162),(8,t71163)])
theorem t38228_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,8,0,6,4] [] [] t38228 = true := by
  dsimp only [t38228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71159_ok,t71160_ok,t71161_ok,t71162_ok,t71163_ok]
  decide +kernel
def t38227 : CertTree := (.branch false t71154 [(2,t71155),(3,t71156),(7,t71157),(8,t71158)])
theorem t38227_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,7,0,0,6,4] [] [] t38227 = true := by
  dsimp only [t38227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71154_ok,t71155_ok,t71156_ok,t71157_ok,t71158_ok]
  decide +kernel
def t38226 : CertTree := (.branch false t71149 [(2,t71150),(5,t71151),(7,t71152),(8,t71153)])
theorem t38226_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,7,0,0,6,4] [] [] t38226 = true := by
  dsimp only [t38226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71149_ok,t71150_ok,t71151_ok,t71152_ok,t71153_ok]
  decide +kernel
def t38225 : CertTree := (.dual 10003 [(455,p 0xbaa420e3c731468a41852082902),(1818,p 0xba2420e3c63142908),(2272,p 0x99084063182108),(2273,p 0x4210)] [])
theorem t38225_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,7,0,0,6,4] [] [] t38225 = true := by
  decide +kernel
def t38224 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t38224_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,0,0,6,4] [8] [] t38224 = true := by
  decide +kernel
def t38223 : CertTree := (.branch false t71144 [(2,t71145),(3,t71146),(6,t71147),(7,t71148)])
theorem t38223_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,0,8,6,4] [] [] t38223 = true := by
  dsimp only [t38223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71144_ok,t71145_ok,t71146_ok,t71147_ok,t71148_ok]
  decide +kernel
def t38222 : CertTree := (.branch false t71139 [(2,t71140),(3,t71141),(6,t71142),(8,t71143)])
theorem t38222_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,8,0,6,4] [] [] t38222 = true := by
  dsimp only [t38222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71139_ok,t71140_ok,t71141_ok,t71142_ok,t71143_ok]
  decide +kernel
def t38221 : CertTree := (.branch false t71134 [(2,t71135),(3,t71136),(7,t71137),(8,t71138)])
theorem t38221_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,8,0,0,6,4] [] [] t38221 = true := by
  dsimp only [t38221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71134_ok,t71135_ok,t71136_ok,t71137_ok,t71138_ok]
  decide +kernel
def t38220 : CertTree := (.branch false t71129 [(2,t71130),(6,t71131),(7,t71132),(8,t71133)])
theorem t38220_ok : checkTreeNode 12 85 9 [2,1,0,8,5,7,0,0,0,6,4] [] [] t38220 = true := by
  dsimp only [t38220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71129_ok,t71130_ok,t71131_ok,t71132_ok,t71133_ok]
  decide +kernel
def t38219 : CertTree := (.dual 10000 [(526,p 0xbaa890730739468c41862083102),(3685,p 0x5513c73982108)] [])
theorem t38219_ok : checkTreeNode 12 85 9 [2,1,8,0,5,7,0,0,0,6,4] [] [] t38219 = true := by
  decide +kernel
def t38218 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t38218_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,0,0,6,4] [8] [] t38218 = true := by
  decide +kernel
def t38217 : CertTree := (.branch false t71124 [(2,t71125),(5,t71126),(6,t71127),(7,t71128)])
theorem t38217_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,0,0,8,6,4] [] [] t38217 = true := by
  dsimp only [t38217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71124_ok,t71125_ok,t71126_ok,t71127_ok,t71128_ok]
  decide +kernel
def t38216 : CertTree := (.branch false t71119 [(2,t71120),(5,t71121),(6,t71122),(8,t71123)])
theorem t38216_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,0,8,0,6,4] [] [] t38216 = true := by
  dsimp only [t38216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71119_ok,t71120_ok,t71121_ok,t71122_ok,t71123_ok]
  decide +kernel
def t38215 : CertTree := (.branch false t71114 [(2,t71115),(5,t71116),(7,t71117),(8,t71118)])
theorem t38215_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,8,0,0,6,4] [] [] t38215 = true := by
  dsimp only [t38215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71114_ok,t71115_ok,t71116_ok,t71117_ok,t71118_ok]
  decide +kernel
def t38214 : CertTree := (.branch false t71109 [(2,t71110),(6,t71111),(7,t71112),(8,t71113)])
theorem t38214_ok : checkTreeNode 12 85 9 [2,1,0,7,5,8,0,0,0,6,4] [] [] t38214 = true := by
  dsimp only [t38214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71109_ok,t71110_ok,t71111_ok,t71112_ok,t71113_ok]
  decide +kernel
def t38213 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t38213_ok : checkTreeNode 12 85 9 [2,1,8,7,5,0,0,0,0,6,4] [] [] t38213 = true := by
  decide +kernel
def t38212 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t38212_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,0,0,0,6,4] [8] [] t38212 = true := by
  decide +kernel
def t38085 : CertTree := (.branch false t70887 [(2,t70888),(4,t70889),(5,t70890),(6,t70891)])
theorem t38085_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,8,7,6,4] [] [] t38085 = true := by
  dsimp only [t38085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70887_ok,t70888_ok,t70889_ok,t70890_ok,t70891_ok]
  decide +kernel
def t38084 : CertTree := (.branch false t70882 [(2,t70883),(4,t70884),(5,t70885),(7,t70886)])
theorem t38084_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,8,0,7,6,4] [] [] t38084 = true := by
  dsimp only [t38084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70882_ok,t70883_ok,t70884_ok,t70885_ok,t70886_ok]
  decide +kernel
def t38083 : CertTree := (.branch false t70877 [(2,t70878),(4,t70879),(6,t70880),(7,t70881)])
theorem t38083_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,0,0,7,6,4] [] [] t38083 = true := by
  dsimp only [t38083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70877_ok,t70878_ok,t70879_ok,t70880_ok,t70881_ok]
  decide +kernel
def t38082 : CertTree := (.conflictDup 3 5 8 10)
theorem t38082_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,0,0,7,6,4] [] [] t38082 = true := by
  decide +kernel
def t38081 : CertTree := (.conflictDup 2 4 8 10)
theorem t38081_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,0,0,7,6,4] [] [] t38081 = true := by
  decide +kernel
def t38080 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t38080_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,0,7,6,4] [8] [] t38080 = true := by
  decide +kernel
def t19124 : CertTree := (.branch false t38224 [(2,t38225),(3,t38226),(5,t38227),(7,t38228),(8,t38229)])
theorem t19124_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,7,0,0,6,4] [] [] t19124 = true := by
  dsimp only [t19124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38224_ok,t38225_ok,t38226_ok,t38227_ok,t38228_ok,t38229_ok]
  decide +kernel
def t19123 : CertTree := (.branch false t38218 [(2,t38219),(3,t38220),(6,t38221),(7,t38222),(8,t38223)])
theorem t19123_ok : checkTreeNode 12 85 8 [2,1,0,0,5,7,0,0,0,6,4] [] [] t19123 = true := by
  dsimp only [t19123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38218_ok,t38219_ok,t38220_ok,t38221_ok,t38222_ok,t38223_ok]
  decide +kernel
def t19122 : CertTree := (.branch false t38212 [(2,t38213),(5,t38214),(6,t38215),(7,t38216),(8,t38217)])
theorem t19122_ok : checkTreeNode 12 85 8 [2,1,0,7,5,0,0,0,0,6,4] [] [] t19122 = true := by
  dsimp only [t19122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38212_ok,t38213_ok,t38214_ok,t38215_ok,t38216_ok,t38217_ok]
  decide +kernel
def t19121 : CertTree := (.conflictDup 0 3 9 11)
theorem t19121_ok : checkTreeNode 12 85 8 [2,1,7,0,5,0,0,0,0,6,4] [] [] t19121 = true := by
  decide +kernel
def t19120 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t19120_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,0,6,4] [7] [] t19120 = true := by
  decide +kernel
def t19084 : CertTree := (.branch false t38080 [(2,t38081),(4,t38082),(5,t38083),(6,t38084),(7,t38085)])
theorem t19084_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,0,7,6,4] [] [] t19084 = true := by
  dsimp only [t19084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38080_ok,t38081_ok,t38082_ok,t38083_ok,t38084_ok,t38085_ok]
  decide +kernel
end Pure12L85
