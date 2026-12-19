import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210207 : CertTree := (.conflictDup 0 3 8 11)
theorem t210207_ok : checkTreeNode 12 85 17 [1,2,16,11,6,7,8,12,10,4,5] [] [] t210207 = true := by
  decide +kernel
def t210206 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210206_ok : checkTreeNode 12 85 17 [1,2,0,11,6,7,8,12,10,4,5] [16] [] t210206 = true := by
  decide +kernel
def t210205 : CertTree := (.conflictDup 0 5 7 11)
theorem t210205_ok : checkTreeNode 12 85 17 [1,2,16,7,6,8,10,12,11,4,5] [] [] t210205 = true := by
  decide +kernel
def t210204 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210204_ok : checkTreeNode 12 85 17 [1,2,0,7,6,8,10,12,11,4,5] [16] [] t210204 = true := by
  decide +kernel
def t208171 : CertTree := (.branch false t210206 [(2,t210207)])
theorem t208171_ok : checkTreeNode 12 85 16 [1,2,0,11,6,7,8,12,10,4,5] [] [] t208171 = true := by
  dsimp only [t208171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210206_ok,t210207_ok]
  decide +kernel
def t208170 : CertTree := (.conflictDup 1 3 8 11)
theorem t208170_ok : checkTreeNode 12 85 16 [1,2,15,7,6,14,10,11,8,4,5] [] [] t208170 = true := by
  decide +kernel
def t208169 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208169_ok : checkTreeNode 12 85 16 [1,2,0,7,6,14,10,11,8,4,5] [15] [] t208169 = true := by
  decide +kernel
def t208168 : CertTree := (.conflictDup 1 3 8 11)
theorem t208168_ok : checkTreeNode 12 85 16 [1,2,15,7,6,10,11,14,8,4,5] [] [] t208168 = true := by
  decide +kernel
def t208167 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208167_ok : checkTreeNode 12 85 16 [1,2,0,7,6,10,11,14,8,4,5] [15] [] t208167 = true := by
  decide +kernel
def t208166 : CertTree := (.conflictDup 2 4 7 10)
theorem t208166_ok : checkTreeNode 12 85 16 [1,2,15,7,6,11,12,8,10,4,5] [] [] t208166 = true := by
  decide +kernel
def t208165 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208165_ok : checkTreeNode 12 85 16 [1,2,0,7,6,11,12,8,10,4,5] [15] [] t208165 = true := by
  decide +kernel
def t208164 : CertTree := (.branch false t210204 [(2,t210205)])
theorem t208164_ok : checkTreeNode 12 85 16 [1,2,0,7,6,8,10,12,11,4,5] [] [] t208164 = true := by
  dsimp only [t208164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210204_ok,t210205_ok]
  decide +kernel
def t201728 : CertTree := (.conflictDup 5 7 8 10)
theorem t201728_ok : checkTreeNode 12 85 15 [1,2,10,0,6,11,7,8,14,4,5] [] [] t201728 = true := by
  decide +kernel
def t201727 : CertTree := (.conflictDup 1 4 5 8)
theorem t201727_ok : checkTreeNode 12 85 15 [1,2,10,14,6,11,7,8,0,4,5] [] [] t201727 = true := by
  decide +kernel
def t201726 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201726_ok : checkTreeNode 12 85 15 [1,2,10,0,6,11,7,8,0,4,5] [14] [] t201726 = true := by
  decide +kernel
def t201725 : CertTree := (.conflictDup 1 4 8 11)
theorem t201725_ok : checkTreeNode 12 85 15 [1,2,10,11,6,0,7,8,14,4,5] [] [] t201725 = true := by
  decide +kernel
def t201724 : CertTree := (.conflictDup 1 5 5 8)
theorem t201724_ok : checkTreeNode 12 85 15 [1,2,10,11,6,14,7,8,0,4,5] [] [] t201724 = true := by
  decide +kernel
def t201723 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t201723_ok : checkTreeNode 12 85 15 [1,2,10,11,6,0,7,8,0,4,5] [14] [] t201723 = true := by
  decide +kernel
def t201722 : CertTree := (.advance 5 7 t208171)
theorem t201722_ok : checkTreeNode 12 85 15 [1,2,0,11,6,7,8,12,10,4,5] [] [] t201722 = true := by
  dsimp only [t201722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208171_ok]
  decide +kernel
def t201721 : CertTree := (.branch false t208169 [(2,t208170)])
theorem t201721_ok : checkTreeNode 12 85 15 [1,2,0,7,6,14,10,11,8,4,5] [] [] t201721 = true := by
  dsimp only [t201721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208169_ok,t208170_ok]
  decide +kernel
def t201720 : CertTree := (.conflictDup 0 3 8 11)
theorem t201720_ok : checkTreeNode 12 85 15 [1,2,14,7,6,0,10,11,8,4,5] [] [] t201720 = true := by
  decide +kernel
def t201719 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201719_ok : checkTreeNode 12 85 15 [1,2,0,7,6,0,10,11,8,4,5] [14] [] t201719 = true := by
  decide +kernel
def t201718 : CertTree := (.branch false t208167 [(2,t208168)])
theorem t201718_ok : checkTreeNode 12 85 15 [1,2,0,7,6,10,11,14,8,4,5] [] [] t201718 = true := by
  dsimp only [t201718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208167_ok,t208168_ok]
  decide +kernel
def t201717 : CertTree := (.conflictDup 0 3 8 11)
theorem t201717_ok : checkTreeNode 12 85 15 [1,2,14,7,6,10,11,0,8,4,5] [] [] t201717 = true := by
  decide +kernel
def t201716 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201716_ok : checkTreeNode 12 85 15 [1,2,0,7,6,10,11,0,8,4,5] [14] [] t201716 = true := by
  decide +kernel
def t201715 : CertTree := (.branch false t208165 [(2,t208166)])
theorem t201715_ok : checkTreeNode 12 85 15 [1,2,0,7,6,11,12,8,10,4,5] [] [] t201715 = true := by
  dsimp only [t201715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208165_ok,t208166_ok]
  decide +kernel
def t201714 : CertTree := (.conflictDup 2 4 8 11)
theorem t201714_ok : checkTreeNode 12 85 15 [1,2,14,7,6,11,8,10,12,4,5] [] [] t201714 = true := by
  decide +kernel
def t201713 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201713_ok : checkTreeNode 12 85 15 [1,2,0,7,6,11,8,10,12,4,5] [14] [] t201713 = true := by
  decide +kernel
def t201712 : CertTree := (.advance 8 10 t208164)
theorem t201712_ok : checkTreeNode 12 85 15 [1,2,0,7,6,8,10,12,11,4,5] [] [] t201712 = true := by
  dsimp only [t201712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208164_ok]
  decide +kernel
def t186866 : CertTree := (.conflictDup 4 6 7 9)
theorem t186866_ok : checkTreeNode 12 85 14 [1,2,0,10,6,13,7,11,8,4,5] [] [] t186866 = true := by
  decide +kernel
def t186865 : CertTree := (.conflictDup 2 4 7 10)
theorem t186865_ok : checkTreeNode 12 85 14 [1,2,13,10,6,0,7,11,8,4,5] [] [] t186865 = true := by
  decide +kernel
def t186864 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186864_ok : checkTreeNode 12 85 14 [1,2,0,10,6,0,7,11,8,4,5] [13] [] t186864 = true := by
  decide +kernel
def t186863 : CertTree := (.branch false t201726 [(3,t201727),(8,t201728)])
theorem t186863_ok : checkTreeNode 12 85 14 [1,2,10,0,6,11,7,8,0,4,5] [] [] t186863 = true := by
  dsimp only [t186863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201726_ok,t201727_ok,t201728_ok]
  decide +kernel
def t186862 : CertTree := (.branch false t201723 [(5,t201724),(8,t201725)])
theorem t186862_ok : checkTreeNode 12 85 14 [1,2,10,11,6,0,7,8,0,4,5] [] [] t186862 = true := by
  dsimp only [t186862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201723_ok,t201724_ok,t201725_ok]
  decide +kernel
def t186861 : CertTree := (.advance 8 10 t201722)
theorem t186861_ok : checkTreeNode 12 85 14 [1,2,0,11,6,7,8,12,10,4,5] [] [] t186861 = true := by
  dsimp only [t186861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201722_ok]
  decide +kernel
def t186860 : CertTree := (.branch false t201719 [(2,t201720),(5,t201721)])
theorem t186860_ok : checkTreeNode 12 85 14 [1,2,0,7,6,0,10,11,8,4,5] [] [] t186860 = true := by
  dsimp only [t186860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201719_ok,t201720_ok,t201721_ok]
  decide +kernel
def t186859 : CertTree := (.branch false t201716 [(2,t201717),(7,t201718)])
theorem t186859_ok : checkTreeNode 12 85 14 [1,2,0,7,6,10,11,0,8,4,5] [] [] t186859 = true := by
  dsimp only [t186859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201716_ok,t201717_ok,t201718_ok]
  decide +kernel
def t186858 : CertTree := (.advance 8 10 t201715)
theorem t186858_ok : checkTreeNode 12 85 14 [1,2,0,7,6,11,12,8,10,4,5] [] [] t186858 = true := by
  dsimp only [t186858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201715_ok]
  decide +kernel
def t186857 : CertTree := (.branch false t201713 [(2,t201714)])
theorem t186857_ok : checkTreeNode 12 85 14 [1,2,0,7,6,11,8,10,12,4,5] [] [] t186857 = true := by
  dsimp only [t186857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201713_ok,t201714_ok]
  decide +kernel
def t186856 : CertTree := (.advance 4 6 t201712)
theorem t186856_ok : checkTreeNode 12 85 14 [1,2,0,7,6,8,10,12,11,4,5] [] [] t186856 = true := by
  dsimp only [t186856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201712_ok]
  decide +kernel
def t158302 : CertTree := (.branch false t186864 [(2,t186865),(5,t186866)])
theorem t158302_ok : checkTreeNode 12 85 13 [1,2,0,10,6,0,7,11,8,4,5] [] [] t158302 = true := by
  dsimp only [t158302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186864_ok,t186865_ok,t186866_ok]
  decide +kernel
def t158301 : CertTree := (.conflictDup 5 7 8 11)
theorem t158301_ok : checkTreeNode 12 85 13 [1,2,0,11,6,12,7,8,10,4,5] [] [] t158301 = true := by
  decide +kernel
def t158300 : CertTree := (.conflictDup 1 3 8 10)
theorem t158300_ok : checkTreeNode 12 85 13 [1,2,12,11,6,0,7,8,10,4,5] [] [] t158300 = true := by
  decide +kernel
def t158299 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158299_ok : checkTreeNode 12 85 13 [1,2,0,11,6,0,7,8,10,4,5] [12] [] t158299 = true := by
  decide +kernel
def t158298 : CertTree := (.conflictDup 4 6 8 10)
theorem t158298_ok : checkTreeNode 12 85 13 [1,2,11,0,6,10,7,8,12,4,5] [] [] t158298 = true := by
  decide +kernel
def t158297 : CertTree := (.conflictDup 1 4 5 8)
theorem t158297_ok : checkTreeNode 12 85 13 [1,2,11,12,6,10,7,8,0,4,5] [] [] t158297 = true := by
  decide +kernel
def t158296 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t158296_ok : checkTreeNode 12 85 13 [1,2,11,0,6,10,7,8,0,4,5] [12] [] t158296 = true := by
  decide +kernel
def t158295 : CertTree := (.conflictDup 3 5 8 10)
theorem t158295_ok : checkTreeNode 12 85 13 [1,2,0,10,6,11,7,8,12,4,5] [] [] t158295 = true := by
  decide +kernel
def t158294 : CertTree := (.conflictDup 0 3 6 8)
theorem t158294_ok : checkTreeNode 12 85 13 [1,2,12,10,6,11,7,8,0,4,5] [] [] t158294 = true := by
  decide +kernel
def t158293 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158293_ok : checkTreeNode 12 85 13 [1,2,0,10,6,11,7,8,0,4,5] [12] [] t158293 = true := by
  decide +kernel
def t158292 : CertTree := (.conflictDup 2 4 8 11)
theorem t158292_ok : checkTreeNode 12 85 13 [1,2,11,10,6,0,7,8,12,4,5] [] [] t158292 = true := by
  decide +kernel
def t158291 : CertTree := (.conflictDup 2 5 5 8)
theorem t158291_ok : checkTreeNode 12 85 13 [1,2,11,10,6,12,7,8,0,4,5] [] [] t158291 = true := by
  decide +kernel
def t158290 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t158290_ok : checkTreeNode 12 85 13 [1,2,11,10,6,0,7,8,0,4,5] [12] [] t158290 = true := by
  decide +kernel
def t158289 : CertTree := (.advance 0 3 t186863)
theorem t158289_ok : checkTreeNode 12 85 13 [1,2,10,0,6,11,7,8,0,4,5] [] [] t158289 = true := by
  dsimp only [t158289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186863_ok]
  decide +kernel
def t158288 : CertTree := (.advance 0 3 t186862)
theorem t158288_ok : checkTreeNode 12 85 13 [1,2,10,11,6,0,7,8,0,4,5] [] [] t158288 = true := by
  dsimp only [t158288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186862_ok]
  decide +kernel
def t158287 : CertTree := (.conflictDup 4 7 8 11)
theorem t158287_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,7,11,12,4,5] [] [] t158287 = true := by
  decide +kernel
def t158286 : CertTree := (.conflictDup 0 3 5 7)
theorem t158286_ok : checkTreeNode 12 85 13 [1,2,12,10,6,8,7,11,0,4,5] [] [] t158286 = true := by
  decide +kernel
def t158285 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158285_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,7,11,0,4,5] [12] [] t158285 = true := by
  decide +kernel
def t158284 : CertTree := (.conflictDup 4 7 7 10)
theorem t158284_ok : checkTreeNode 12 85 13 [1,2,0,8,6,12,7,10,11,4,5] [] [] t158284 = true := by
  decide +kernel
def t158283 : CertTree := (.conflictDup 2 4 8 11)
theorem t158283_ok : checkTreeNode 12 85 13 [1,2,12,8,6,0,7,10,11,4,5] [] [] t158283 = true := by
  decide +kernel
def t158282 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158282_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,7,10,11,4,5] [12] [] t158282 = true := by
  decide +kernel
def t158281 : CertTree := (.conflictDup 4 7 7 9)
theorem t158281_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,7,12,11,4,5] [] [] t158281 = true := by
  decide +kernel
def t158280 : CertTree := (.conflictDup 2 4 8 11)
theorem t158280_ok : checkTreeNode 12 85 13 [1,2,12,8,6,10,7,0,11,4,5] [] [] t158280 = true := by
  decide +kernel
def t158279 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158279_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,7,0,11,4,5] [12] [] t158279 = true := by
  decide +kernel
def t158278 : CertTree := (.conflictDup 4 6 8 10)
theorem t158278_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,7,11,12,4,5] [] [] t158278 = true := by
  decide +kernel
def t158277 : CertTree := (.conflictDup 1 5 5 8)
theorem t158277_ok : checkTreeNode 12 85 13 [1,2,12,8,6,10,7,11,0,4,5] [] [] t158277 = true := by
  decide +kernel
def t158276 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158276_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,7,11,0,4,5] [12] [] t158276 = true := by
  decide +kernel
def t158275 : CertTree := (.conflictDup 5 7 8 11)
theorem t158275_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,12,8,10,4,5] [] [] t158275 = true := by
  decide +kernel
def t158274 : CertTree := (.conflictDup 1 3 8 10)
theorem t158274_ok : checkTreeNode 12 85 13 [1,2,12,11,6,7,0,8,10,4,5] [] [] t158274 = true := by
  decide +kernel
def t158273 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158273_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,0,8,10,4,5] [12] [] t158273 = true := by
  decide +kernel
def t158272 : CertTree := (.conflictDup 3 5 8 10)
theorem t158272_ok : checkTreeNode 12 85 13 [1,2,0,10,6,7,11,8,12,4,5] [] [] t158272 = true := by
  decide +kernel
def t158271 : CertTree := (.conflictDup 1 4 4 7)
theorem t158271_ok : checkTreeNode 12 85 13 [1,2,12,10,6,7,11,8,0,4,5] [] [] t158271 = true := by
  decide +kernel
def t158270 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158270_ok : checkTreeNode 12 85 13 [1,2,0,10,6,7,11,8,0,4,5] [12] [] t158270 = true := by
  decide +kernel
def t158269 : CertTree := (.advance 4 6 t186861)
theorem t158269_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,8,12,10,4,5] [] [] t158269 = true := by
  dsimp only [t158269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186861_ok]
  decide +kernel
def t158268 : CertTree := (.conflictDup 1 3 8 10)
theorem t158268_ok : checkTreeNode 12 85 13 [1,2,12,11,6,7,8,0,10,4,5] [] [] t158268 = true := by
  decide +kernel
def t158267 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158267_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,8,0,10,4,5] [12] [] t158267 = true := by
  decide +kernel
def t158266 : CertTree := (.conflictDup 4 7 8 11)
theorem t158266_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,8,10,12,4,5] [] [] t158266 = true := by
  decide +kernel
def t158265 : CertTree := (.conflictDup 1 4 5 8)
theorem t158265_ok : checkTreeNode 12 85 13 [1,2,12,11,6,7,8,10,0,4,5] [] [] t158265 = true := by
  decide +kernel
def t158264 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158264_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,8,10,0,4,5] [12] [] t158264 = true := by
  decide +kernel
def t158263 : CertTree := (.conflictDup 4 7 8 11)
theorem t158263_ok : checkTreeNode 12 85 13 [1,2,0,10,6,7,8,11,12,4,5] [] [] t158263 = true := by
  decide +kernel
def t158262 : CertTree := (.conflictDup 0 3 5 7)
theorem t158262_ok : checkTreeNode 12 85 13 [1,2,12,10,6,7,8,11,0,4,5] [] [] t158262 = true := by
  decide +kernel
def t158261 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158261_ok : checkTreeNode 12 85 13 [1,2,0,10,6,7,8,11,0,4,5] [12] [] t158261 = true := by
  decide +kernel
def t158260 : CertTree := (.conflictDup 4 7 7 9)
theorem t158260_ok : checkTreeNode 12 85 13 [1,2,0,8,6,7,10,12,11,4,5] [] [] t158260 = true := by
  decide +kernel
def t158259 : CertTree := (.conflictDup 2 4 8 11)
theorem t158259_ok : checkTreeNode 12 85 13 [1,2,12,8,6,7,10,0,11,4,5] [] [] t158259 = true := by
  decide +kernel
def t158258 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158258_ok : checkTreeNode 12 85 13 [1,2,0,8,6,7,10,0,11,4,5] [12] [] t158258 = true := by
  decide +kernel
def t158257 : CertTree := (.advance 3 5 t186860)
theorem t158257_ok : checkTreeNode 12 85 13 [1,2,0,7,6,0,10,11,8,4,5] [] [] t158257 = true := by
  dsimp only [t158257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186860_ok]
  decide +kernel
def t158256 : CertTree := (.advance 3 5 t186859)
theorem t158256_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,11,0,8,4,5] [] [] t158256 = true := by
  dsimp only [t158256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186859_ok]
  decide +kernel
def t158255 : CertTree := (.advance 3 5 t186858)
theorem t158255_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,12,8,10,4,5] [] [] t158255 = true := by
  dsimp only [t158255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186858_ok]
  decide +kernel
def t158254 : CertTree := (.conflictDup 2 4 8 11)
theorem t158254_ok : checkTreeNode 12 85 13 [1,2,12,7,6,11,0,8,10,4,5] [] [] t158254 = true := by
  decide +kernel
def t158253 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158253_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,0,8,10,4,5] [12] [] t158253 = true := by
  decide +kernel
def t158252 : CertTree := (.conflictDup 4 7 7 11)
theorem t158252_ok : checkTreeNode 12 85 13 [1,2,0,7,6,12,10,8,11,4,5] [] [] t158252 = true := by
  decide +kernel
def t158251 : CertTree := (.conflictDup 0 3 8 10)
theorem t158251_ok : checkTreeNode 12 85 13 [1,2,12,7,6,0,10,8,11,4,5] [] [] t158251 = true := by
  decide +kernel
def t158250 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158250_ok : checkTreeNode 12 85 13 [1,2,0,7,6,0,10,8,11,4,5] [12] [] t158250 = true := by
  decide +kernel
def t158249 : CertTree := (.conflictDup 5 7 8 11)
theorem t158249_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,10,8,12,4,5] [] [] t158249 = true := by
  decide +kernel
def t158248 : CertTree := (.conflictDup 1 4 5 7)
theorem t158248_ok : checkTreeNode 12 85 13 [1,2,12,7,6,11,10,8,0,4,5] [] [] t158248 = true := by
  decide +kernel
def t158247 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158247_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,10,8,0,4,5] [12] [] t158247 = true := by
  decide +kernel
def t158246 : CertTree := (.conflictDup 5 7 8 11)
theorem t158246_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,11,8,12,4,5] [] [] t158246 = true := by
  decide +kernel
def t158245 : CertTree := (.conflictDup 2 4 6 8)
theorem t158245_ok : checkTreeNode 12 85 13 [1,2,12,7,6,10,11,8,0,4,5] [] [] t158245 = true := by
  decide +kernel
def t158244 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158244_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,11,8,0,4,5] [12] [] t158244 = true := by
  decide +kernel
def t158243 : CertTree := (.conflictDup 5 7 8 11)
theorem t158243_ok : checkTreeNode 12 85 13 [1,2,0,7,6,12,8,10,11,4,5] [] [] t158243 = true := by
  decide +kernel
def t158242 : CertTree := (.conflictDup 0 3 8 10)
theorem t158242_ok : checkTreeNode 12 85 13 [1,2,12,7,6,0,8,10,11,4,5] [] [] t158242 = true := by
  decide +kernel
def t158241 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158241_ok : checkTreeNode 12 85 13 [1,2,0,7,6,0,8,10,11,4,5] [12] [] t158241 = true := by
  decide +kernel
def t158240 : CertTree := (.advance 3 5 t186857)
theorem t158240_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,8,10,12,4,5] [] [] t158240 = true := by
  dsimp only [t158240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186857_ok]
  decide +kernel
def t158239 : CertTree := (.conflictDup 2 4 5 7)
theorem t158239_ok : checkTreeNode 12 85 13 [1,2,12,7,6,11,8,10,0,4,5] [] [] t158239 = true := by
  decide +kernel
def t158238 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158238_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,8,10,0,4,5] [12] [] t158238 = true := by
  decide +kernel
def t158237 : CertTree := (.conflictDup 6 8 8 11)
theorem t158237_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,8,12,11,4,5] [] [] t158237 = true := by
  decide +kernel
def t158236 : CertTree := (.conflictDup 0 3 8 10)
theorem t158236_ok : checkTreeNode 12 85 13 [1,2,12,7,6,10,8,0,11,4,5] [] [] t158236 = true := by
  decide +kernel
def t158235 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158235_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,8,0,11,4,5] [12] [] t158235 = true := by
  decide +kernel
def t158234 : CertTree := (.conflictDup 4 6 8 10)
theorem t158234_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,8,11,12,4,5] [] [] t158234 = true := by
  decide +kernel
def t158233 : CertTree := (.conflictDup 2 4 6 8)
theorem t158233_ok : checkTreeNode 12 85 13 [1,2,12,7,6,10,8,11,0,4,5] [] [] t158233 = true := by
  decide +kernel
def t158232 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158232_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,8,11,0,4,5] [12] [] t158232 = true := by
  decide +kernel
def t158231 : CertTree := (.advance 3 5 t186856)
theorem t158231_ok : checkTreeNode 12 85 13 [1,2,0,7,6,8,10,12,11,4,5] [] [] t158231 = true := by
  dsimp only [t158231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186856_ok]
  decide +kernel
def t158230 : CertTree := (.conflictDup 0 3 8 10)
theorem t158230_ok : checkTreeNode 12 85 13 [1,2,12,7,6,8,10,0,11,4,5] [] [] t158230 = true := by
  decide +kernel
def t158229 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158229_ok : checkTreeNode 12 85 13 [1,2,0,7,6,8,10,0,11,4,5] [12] [] t158229 = true := by
  decide +kernel
def t118858 : CertTree := (.advance 8 10 t158302)
theorem t118858_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,7,11,8,4,5] [] [] t118858 = true := by
  dsimp only [t118858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158302_ok]
  decide +kernel
def t118857 : CertTree := (.conflictDup 4 6 8 11)
theorem t118857_ok : checkTreeNode 12 85 12 [1,2,0,10,6,11,7,0,8,4,5] [] [] t118857 = true := by
  decide +kernel
def t118856 : CertTree := (.dual 9999 [(769,p 0x2e520e3c73143188),(3077,p 0x21081a318a),(1539,p 0x4210)] [])
theorem t118856_ok : checkTreeNode 12 85 12 [1,2,11,10,6,0,7,0,8,4,5] [] [] t118856 = true := by
  decide +kernel
def t118855 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118855_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,7,0,8,4,5] [11] [] t118855 = true := by
  decide +kernel
def t118854 : CertTree := (.conflictDup 5 7 7 9)
theorem t118854_ok : checkTreeNode 12 85 12 [1,2,0,0,6,11,7,8,10,4,5] [] [] t118854 = true := by
  decide +kernel
def t118853 : CertTree := (.branch false t158299 [(2,t158300),(5,t158301)])
theorem t118853_ok : checkTreeNode 12 85 12 [1,2,0,11,6,0,7,8,10,4,5] [] [] t118853 = true := by
  dsimp only [t118853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158299_ok,t158300_ok,t158301_ok]
  decide +kernel
def t118852 : CertTree := (.conflictDup 0 3 8 10)
theorem t118852_ok : checkTreeNode 12 85 12 [1,2,11,0,6,0,7,8,10,4,5] [] [] t118852 = true := by
  decide +kernel
def t118851 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t118851_ok : checkTreeNode 12 85 12 [1,2,0,0,6,0,7,8,10,4,5] [11] [] t118851 = true := by
  decide +kernel
def t118850 : CertTree := (.conflictDup 6 8 8 10)
theorem t118850_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,7,8,11,4,5] [] [] t118850 = true := by
  decide +kernel
def t118849 : CertTree := (.conflictDup 3 5 5 7)
theorem t118849_ok : checkTreeNode 12 85 12 [1,2,0,11,6,10,7,8,0,4,5] [] [] t118849 = true := by
  decide +kernel
def t118848 : CertTree := (.branch false t158296 [(3,t158297),(8,t158298)])
theorem t118848_ok : checkTreeNode 12 85 12 [1,2,11,0,6,10,7,8,0,4,5] [] [] t118848 = true := by
  dsimp only [t118848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158296_ok,t158297_ok,t158298_ok]
  decide +kernel
def t118847 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118847_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,7,8,0,4,5] [11] [] t118847 = true := by
  decide +kernel
def t118846 : CertTree := (.conflictDup 6 8 8 10)
theorem t118846_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,7,8,11,4,5] [] [] t118846 = true := by
  decide +kernel
def t118845 : CertTree := (.branch false t158293 [(2,t158294),(8,t158295)])
theorem t118845_ok : checkTreeNode 12 85 12 [1,2,0,10,6,11,7,8,0,4,5] [] [] t118845 = true := by
  dsimp only [t118845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158293_ok,t158294_ok,t158295_ok]
  decide +kernel
def t118844 : CertTree := (.branch false t158290 [(5,t158291),(8,t158292)])
theorem t118844_ok : checkTreeNode 12 85 12 [1,2,11,10,6,0,7,8,0,4,5] [] [] t118844 = true := by
  dsimp only [t118844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158290_ok,t158291_ok,t158292_ok]
  decide +kernel
def t118843 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118843_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,7,8,0,4,5] [11] [] t118843 = true := by
  decide +kernel
def t118842 : CertTree := (.conflictDup 6 8 8 10)
theorem t118842_ok : checkTreeNode 12 85 12 [1,2,10,0,6,0,7,8,11,4,5] [] [] t118842 = true := by
  decide +kernel
def t118841 : CertTree := (.advance 1 3 t158289)
theorem t118841_ok : checkTreeNode 12 85 12 [1,2,10,0,6,11,7,8,0,4,5] [] [] t118841 = true := by
  dsimp only [t118841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158289_ok]
  decide +kernel
def t118840 : CertTree := (.advance 1 3 t158288)
theorem t118840_ok : checkTreeNode 12 85 12 [1,2,10,11,6,0,7,8,0,4,5] [] [] t118840 = true := by
  dsimp only [t118840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158288_ok]
  decide +kernel
def t118839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t118839_ok : checkTreeNode 12 85 12 [1,2,10,0,6,0,7,8,0,4,5] [11] [] t118839 = true := by
  decide +kernel
def t118838 : CertTree := (.conflictDup 5 7 8 10)
theorem t118838_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,7,10,11,4,5] [] [] t118838 = true := by
  decide +kernel
def t118837 : CertTree := (.conflictDup 3 5 6 8)
theorem t118837_ok : checkTreeNode 12 85 12 [1,2,0,11,6,8,7,10,0,4,5] [] [] t118837 = true := by
  decide +kernel
def t118836 : CertTree := (.conflictDup 0 3 4 6)
theorem t118836_ok : checkTreeNode 12 85 12 [1,2,11,0,6,8,7,10,0,4,5] [] [] t118836 = true := by
  decide +kernel
def t118835 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118835_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,7,10,0,4,5] [11] [] t118835 = true := by
  decide +kernel
def t118834 : CertTree := (.conflictDup 5 7 8 10)
theorem t118834_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,7,0,11,4,5] [] [] t118834 = true := by
  decide +kernel
def t118833 : CertTree := (.branch false t158285 [(2,t158286),(8,t158287)])
theorem t118833_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,7,11,0,4,5] [] [] t118833 = true := by
  dsimp only [t118833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158285_ok,t158286_ok,t158287_ok]
  decide +kernel
def t118832 : CertTree := (.conflictDup 2 4 4 7)
theorem t118832_ok : checkTreeNode 12 85 12 [1,2,11,10,6,8,7,0,0,4,5] [] [] t118832 = true := by
  decide +kernel
def t118831 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118831_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,7,0,0,4,5] [11] [] t118831 = true := by
  decide +kernel
def t118830 : CertTree := (.branch false t158282 [(2,t158283),(5,t158284)])
theorem t118830_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,7,10,11,4,5] [] [] t118830 = true := by
  dsimp only [t118830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158282_ok,t158283_ok,t158284_ok]
  decide +kernel
def t118829 : CertTree := (.conflictDup 4 6 6 8)
theorem t118829_ok : checkTreeNode 12 85 12 [1,2,0,8,6,11,7,10,0,4,5] [] [] t118829 = true := by
  decide +kernel
def t118828 : CertTree := (.conflictDup 0 3 3 5)
theorem t118828_ok : checkTreeNode 12 85 12 [1,2,11,8,6,0,7,10,0,4,5] [] [] t118828 = true := by
  decide +kernel
def t118827 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118827_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,7,10,0,4,5] [11] [] t118827 = true := by
  decide +kernel
def t118826 : CertTree := (.branch false t158279 [(2,t158280),(7,t158281)])
theorem t118826_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,7,0,11,4,5] [] [] t118826 = true := by
  dsimp only [t118826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158279_ok,t158280_ok,t158281_ok]
  decide +kernel
def t118825 : CertTree := (.branch false t158276 [(2,t158277),(8,t158278)])
theorem t118825_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,7,11,0,4,5] [] [] t118825 = true := by
  dsimp only [t118825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158276_ok,t158277_ok,t158278_ok]
  decide +kernel
def t118824 : CertTree := (.conflictDup 0 3 3 5)
theorem t118824_ok : checkTreeNode 12 85 12 [1,2,11,8,6,10,7,0,0,4,5] [] [] t118824 = true := by
  decide +kernel
def t118823 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118823_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,7,0,0,4,5] [11] [] t118823 = true := by
  decide +kernel
def t118822 : CertTree := (.conflictDup 5 7 7 9)
theorem t118822_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,11,10,8,4,5] [] [] t118822 = true := by
  decide +kernel
def t118821 : CertTree := (.conflictDup 3 5 8 11)
theorem t118821_ok : checkTreeNode 12 85 12 [1,2,0,11,6,7,0,10,8,4,5] [] [] t118821 = true := by
  decide +kernel
def t118820 : CertTree := (.conflictDup 1 3 4 6)
theorem t118820_ok : checkTreeNode 12 85 12 [1,2,11,0,6,7,0,10,8,4,5] [] [] t118820 = true := by
  decide +kernel
def t118819 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118819_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,0,10,8,4,5] [11] [] t118819 = true := by
  decide +kernel
def t118818 : CertTree := (.conflictDup 3 6 7 10)
theorem t118818_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,0,11,8,4,5] [] [] t118818 = true := by
  decide +kernel
def t118817 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t118817_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,11,0,8,4,5] [] [] t118817 = true := by
  decide +kernel
def t118816 : CertTree := (.conflictDup 1 3 4 6)
theorem t118816_ok : checkTreeNode 12 85 12 [1,2,11,10,6,7,0,0,8,4,5] [] [] t118816 = true := by
  decide +kernel
def t118815 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t118815_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,0,0,8,4,5] [11] [] t118815 = true := by
  decide +kernel
def t118814 : CertTree := (.conflictDup 6 8 8 11)
theorem t118814_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,11,8,10,4,5] [] [] t118814 = true := by
  decide +kernel
def t118813 : CertTree := (.branch false t158273 [(2,t158274),(6,t158275)])
theorem t118813_ok : checkTreeNode 12 85 12 [1,2,0,11,6,7,0,8,10,4,5] [] [] t118813 = true := by
  dsimp only [t118813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158273_ok,t158274_ok,t158275_ok]
  decide +kernel
def t118812 : CertTree := (.conflictDup 0 3 8 10)
theorem t118812_ok : checkTreeNode 12 85 12 [1,2,11,0,6,7,0,8,10,4,5] [] [] t118812 = true := by
  decide +kernel
def t118811 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118811_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,0,8,10,4,5] [11] [] t118811 = true := by
  decide +kernel
def t118810 : CertTree := (.conflictDup 4 7 7 10)
theorem t118810_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,10,8,11,4,5] [] [] t118810 = true := by
  decide +kernel
def t118809 : CertTree := (.conflictDup 3 5 5 7)
theorem t118809_ok : checkTreeNode 12 85 12 [1,2,0,11,6,7,10,8,0,4,5] [] [] t118809 = true := by
  decide +kernel
def t118808 : CertTree := (.conflictDup 1 3 4 6)
theorem t118808_ok : checkTreeNode 12 85 12 [1,2,11,0,6,7,10,8,0,4,5] [] [] t118808 = true := by
  decide +kernel
def t118807 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118807_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,10,8,0,4,5] [11] [] t118807 = true := by
  decide +kernel
def t118806 : CertTree := (.conflictDup 3 6 7 10)
theorem t118806_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,0,8,11,4,5] [] [] t118806 = true := by
  decide +kernel
def t118805 : CertTree := (.branch false t158270 [(2,t158271),(8,t158272)])
theorem t118805_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,11,8,0,4,5] [] [] t118805 = true := by
  dsimp only [t118805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158270_ok,t158271_ok,t158272_ok]
  decide +kernel
def t118804 : CertTree := (.conflictDup 1 3 4 6)
theorem t118804_ok : checkTreeNode 12 85 12 [1,2,11,10,6,7,0,8,0,4,5] [] [] t118804 = true := by
  decide +kernel
def t118803 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118803_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,0,8,0,4,5] [11] [] t118803 = true := by
  decide +kernel
def t118802 : CertTree := (.conflictDup 6 8 8 11)
theorem t118802_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,8,11,10,4,5] [] [] t118802 = true := by
  decide +kernel
def t118801 : CertTree := (.branch false t158267 [(2,t158268),(7,t158269)])
theorem t118801_ok : checkTreeNode 12 85 12 [1,2,0,11,6,7,8,0,10,4,5] [] [] t118801 = true := by
  dsimp only [t118801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158267_ok,t158268_ok,t158269_ok]
  decide +kernel
def t118800 : CertTree := (.conflictDup 0 3 8 10)
theorem t118800_ok : checkTreeNode 12 85 12 [1,2,11,0,6,7,8,0,10,4,5] [] [] t118800 = true := by
  decide +kernel
def t118799 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t118799_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,8,0,10,4,5] [11] [] t118799 = true := by
  decide +kernel
def t118798 : CertTree := (.conflictDup 5 7 8 10)
theorem t118798_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,8,10,11,4,5] [] [] t118798 = true := by
  decide +kernel
def t118797 : CertTree := (.branch false t158264 [(2,t158265),(8,t158266)])
theorem t118797_ok : checkTreeNode 12 85 12 [1,2,0,11,6,7,8,10,0,4,5] [] [] t118797 = true := by
  dsimp only [t118797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158264_ok,t158265_ok,t158266_ok]
  decide +kernel
def t118796 : CertTree := (.conflictDup 1 3 4 6)
theorem t118796_ok : checkTreeNode 12 85 12 [1,2,11,0,6,7,8,10,0,4,5] [] [] t118796 = true := by
  decide +kernel
def t118795 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118795_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,8,10,0,4,5] [11] [] t118795 = true := by
  decide +kernel
def t118794 : CertTree := (.conflictDup 5 7 8 10)
theorem t118794_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,8,0,11,4,5] [] [] t118794 = true := by
  decide +kernel
def t118793 : CertTree := (.branch false t158261 [(2,t158262),(8,t158263)])
theorem t118793_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,8,11,0,4,5] [] [] t118793 = true := by
  dsimp only [t118793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158261_ok,t158262_ok,t158263_ok]
  decide +kernel
def t118792 : CertTree := (.conflictDup 2 4 4 7)
theorem t118792_ok : checkTreeNode 12 85 12 [1,2,11,10,6,7,8,0,0,4,5] [] [] t118792 = true := by
  decide +kernel
def t118791 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118791_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,8,0,0,4,5] [11] [] t118791 = true := by
  decide +kernel
def t118790 : CertTree := (.conflictDup 3 6 7 9)
theorem t118790_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,0,10,11,4,5] [] [] t118790 = true := by
  decide +kernel
def t118789 : CertTree := (.conflictDup 3 6 6 8)
theorem t118789_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,11,10,0,4,5] [] [] t118789 = true := by
  decide +kernel
def t118788 : CertTree := (.conflictDup 1 3 4 6)
theorem t118788_ok : checkTreeNode 12 85 12 [1,2,11,8,6,7,0,10,0,4,5] [] [] t118788 = true := by
  decide +kernel
def t118787 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118787_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,0,10,0,4,5] [11] [] t118787 = true := by
  decide +kernel
def t118786 : CertTree := (.branch false t158258 [(2,t158259),(7,t158260)])
theorem t118786_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,10,0,11,4,5] [] [] t118786 = true := by
  dsimp only [t118786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158258_ok,t158259_ok,t158260_ok]
  decide +kernel
def t118785 : CertTree := (.conflictDup 3 6 6 8)
theorem t118785_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,10,11,0,4,5] [] [] t118785 = true := by
  decide +kernel
def t118784 : CertTree := (.conflictDup 1 3 4 6)
theorem t118784_ok : checkTreeNode 12 85 12 [1,2,11,8,6,7,10,0,0,4,5] [] [] t118784 = true := by
  decide +kernel
def t118783 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118783_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,10,0,0,4,5] [11] [] t118783 = true := by
  decide +kernel
def t118782 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2),(3,p 0x318c)] [])
theorem t118782_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,11,10,8,4,5] [] [] t118782 = true := by
  decide +kernel
def t118781 : CertTree := (.conflictDup 4 6 8 11)
theorem t118781_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,0,10,8,4,5] [] [] t118781 = true := by
  decide +kernel
def t118780 : CertTree := (.conflictDup 0 5 7 11)
theorem t118780_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,0,10,8,4,5] [] [] t118780 = true := by
  decide +kernel
def t118779 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t118779_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,0,10,8,4,5] [11] [] t118779 = true := by
  decide +kernel
def t118778 : CertTree := (.advance 8 10 t158257)
theorem t118778_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,10,11,8,4,5] [] [] t118778 = true := by
  dsimp only [t118778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158257_ok]
  decide +kernel
def t118777 : CertTree := (.conflictDup 4 6 8 11)
theorem t118777_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,10,0,8,4,5] [] [] t118777 = true := by
  decide +kernel
def t118776 : CertTree := (.conflictDup 1 3 3 5)
theorem t118776_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,10,0,8,4,5] [] [] t118776 = true := by
  decide +kernel
def t118775 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118775_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,10,0,8,4,5] [11] [] t118775 = true := by
  decide +kernel
def t118774 : CertTree := (.conflictDup 3 6 7 10)
theorem t118774_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,0,11,8,4,5] [] [] t118774 = true := by
  decide +kernel
def t118773 : CertTree := (.advance 8 10 t158256)
theorem t118773_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,11,0,8,4,5] [] [] t118773 = true := by
  dsimp only [t118773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158256_ok]
  decide +kernel
def t118772 : CertTree := (.conflictDup 1 3 3 5)
theorem t118772_ok : checkTreeNode 12 85 12 [1,2,11,7,6,10,0,0,8,4,5] [] [] t118772 = true := by
  decide +kernel
def t118771 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t118771_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,0,0,8,4,5] [11] [] t118771 = true := by
  decide +kernel
def t118770 : CertTree := (.conflictDup 6 8 8 11)
theorem t118770_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,11,8,10,4,5] [] [] t118770 = true := by
  decide +kernel
def t118769 : CertTree := (.branch false t158253 [(2,t158254),(6,t158255)])
theorem t118769_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,0,8,10,4,5] [] [] t118769 = true := by
  dsimp only [t118769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158253_ok,t158254_ok,t158255_ok]
  decide +kernel
def t118768 : CertTree := (.conflictDup 0 3 8 10)
theorem t118768_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,0,8,10,4,5] [] [] t118768 = true := by
  decide +kernel
def t118767 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t118767_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,0,8,10,4,5] [11] [] t118767 = true := by
  decide +kernel
def t118766 : CertTree := (.branch false t158250 [(2,t158251),(5,t158252)])
theorem t118766_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,10,8,11,4,5] [] [] t118766 = true := by
  dsimp only [t118766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158250_ok,t158251_ok,t158252_ok]
  decide +kernel
def t118765 : CertTree := (.branch false t158247 [(2,t158248),(8,t158249)])
theorem t118765_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,10,8,0,4,5] [] [] t118765 = true := by
  dsimp only [t118765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158247_ok,t158248_ok,t158249_ok]
  decide +kernel
def t118764 : CertTree := (.conflictDup 2 4 6 8)
theorem t118764_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,10,8,0,4,5] [] [] t118764 = true := by
  decide +kernel
def t118763 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118763_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,10,8,0,4,5] [11] [] t118763 = true := by
  decide +kernel
def t118762 : CertTree := (.conflictDup 3 6 7 10)
theorem t118762_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,0,8,11,4,5] [] [] t118762 = true := by
  decide +kernel
def t118761 : CertTree := (.branch false t158244 [(2,t158245),(8,t158246)])
theorem t118761_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,11,8,0,4,5] [] [] t118761 = true := by
  dsimp only [t118761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158244_ok,t158245_ok,t158246_ok]
  decide +kernel
def t118760 : CertTree := (.conflictDup 1 3 3 5)
theorem t118760_ok : checkTreeNode 12 85 12 [1,2,11,7,6,10,0,8,0,4,5] [] [] t118760 = true := by
  decide +kernel
def t118759 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118759_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,0,8,0,4,5] [11] [] t118759 = true := by
  decide +kernel
def t118758 : CertTree := (.conflictDup 6 8 8 11)
theorem t118758_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,8,11,10,4,5] [] [] t118758 = true := by
  decide +kernel
def t118757 : CertTree := (.conflictDup 5 7 8 11)
theorem t118757_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,8,0,10,4,5] [] [] t118757 = true := by
  decide +kernel
def t118756 : CertTree := (.conflictDup 0 3 8 10)
theorem t118756_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,8,0,10,4,5] [] [] t118756 = true := by
  decide +kernel
def t118755 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118755_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,8,0,10,4,5] [11] [] t118755 = true := by
  decide +kernel
def t118754 : CertTree := (.branch false t158241 [(2,t158242),(5,t158243)])
theorem t118754_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,8,10,11,4,5] [] [] t118754 = true := by
  dsimp only [t118754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158241_ok,t158242_ok,t158243_ok]
  decide +kernel
def t118753 : CertTree := (.branch false t158238 [(2,t158239),(8,t158240)])
theorem t118753_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,8,10,0,4,5] [] [] t118753 = true := by
  dsimp only [t118753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158238_ok,t158239_ok,t158240_ok]
  decide +kernel
def t118752 : CertTree := (.conflictDup 2 4 6 8)
theorem t118752_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,8,10,0,4,5] [] [] t118752 = true := by
  decide +kernel
def t118751 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t118751_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,8,10,0,4,5] [11] [] t118751 = true := by
  decide +kernel
def t118750 : CertTree := (.branch false t158235 [(2,t158236),(7,t158237)])
theorem t118750_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,8,0,11,4,5] [] [] t118750 = true := by
  dsimp only [t118750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158235_ok,t158236_ok,t158237_ok]
  decide +kernel
def t118749 : CertTree := (.branch false t158232 [(2,t158233),(8,t158234)])
theorem t118749_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,8,11,0,4,5] [] [] t118749 = true := by
  dsimp only [t118749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158232_ok,t158233_ok,t158234_ok]
  decide +kernel
def t118748 : CertTree := (.conflictDup 2 4 5 7)
theorem t118748_ok : checkTreeNode 12 85 12 [1,2,11,7,6,10,8,0,0,4,5] [] [] t118748 = true := by
  decide +kernel
def t118747 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118747_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,8,0,0,4,5] [11] [] t118747 = true := by
  decide +kernel
def t118746 : CertTree := (.conflictDup 3 6 7 9)
theorem t118746_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,0,10,11,4,5] [] [] t118746 = true := by
  decide +kernel
def t118745 : CertTree := (.conflictDup 3 6 6 8)
theorem t118745_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,11,10,0,4,5] [] [] t118745 = true := by
  decide +kernel
def t118744 : CertTree := (.conflictDup 0 3 4 6)
theorem t118744_ok : checkTreeNode 12 85 12 [1,2,11,7,6,8,0,10,0,4,5] [] [] t118744 = true := by
  decide +kernel
def t118743 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118743_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,0,10,0,4,5] [11] [] t118743 = true := by
  decide +kernel
def t118742 : CertTree := (.branch false t158229 [(2,t158230),(7,t158231)])
theorem t118742_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,10,0,11,4,5] [] [] t118742 = true := by
  dsimp only [t118742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158229_ok,t158230_ok,t158231_ok]
  decide +kernel
def t118741 : CertTree := (.conflictDup 3 6 6 8)
theorem t118741_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,10,11,0,4,5] [] [] t118741 = true := by
  decide +kernel
def t118740 : CertTree := (.conflictDup 2 4 5 7)
theorem t118740_ok : checkTreeNode 12 85 12 [1,2,11,7,6,8,10,0,0,4,5] [] [] t118740 = true := by
  decide +kernel
def t118739 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118739_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,10,0,0,4,5] [11] [] t118739 = true := by
  decide +kernel
def t81022 : CertTree := (.conflictDup 6 8 8 11)
theorem t81022_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,7,10,8,4,5] [] [] t81022 = true := by
  decide +kernel
def t81021 : CertTree := (.conflictDup 5 7 8 11)
theorem t81021_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,7,0,8,4,5] [] [] t81021 = true := by
  decide +kernel
def t81020 : CertTree := (.branch false t118855 [(2,t118856),(5,t118857),(7,t118858)])
theorem t81020_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,7,0,8,4,5] [] [] t81020 = true := by
  dsimp only [t81020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118855_ok,t118856_ok,t118857_ok,t118858_ok]
  decide +kernel
def t81019 : CertTree := (.conflictDup 1 3 8 10)
theorem t81019_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,7,0,8,4,5] [] [] t81019 = true := by
  decide +kernel
def t81018 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t81018_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,7,0,8,4,5] [10] [] t81018 = true := by
  decide +kernel
def t81017 : CertTree := (.branch false t118851 [(2,t118852),(3,t118853),(5,t118854)])
theorem t81017_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,7,8,10,4,5] [] [] t81017 = true := by
  dsimp only [t81017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118851_ok,t118852_ok,t118853_ok,t118854_ok]
  decide +kernel
def t81016 : CertTree := (.branch false t118847 [(2,t118848),(3,t118849),(8,t118850)])
theorem t81016_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,7,8,0,4,5] [] [] t81016 = true := by
  dsimp only [t81016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118847_ok,t118848_ok,t118849_ok,t118850_ok]
  decide +kernel
def t81015 : CertTree := (.branch false t118843 [(2,t118844),(5,t118845),(8,t118846)])
theorem t81015_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,7,8,0,4,5] [] [] t81015 = true := by
  dsimp only [t81015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118843_ok,t118844_ok,t118845_ok,t118846_ok]
  decide +kernel
def t81014 : CertTree := (.branch false t118839 [(3,t118840),(5,t118841),(8,t118842)])
theorem t81014_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,7,8,0,4,5] [] [] t81014 = true := by
  dsimp only [t81014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118839_ok,t118840_ok,t118841_ok,t118842_ok]
  decide +kernel
def t81013 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81013_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,7,8,0,4,5] [10] [] t81013 = true := by
  decide +kernel
def t81012 : CertTree := (.conflictDup 4 6 8 10)
theorem t81012_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,7,0,10,4,5] [] [] t81012 = true := by
  decide +kernel
def t81011 : CertTree := (.branch false t118835 [(2,t118836),(3,t118837),(8,t118838)])
theorem t81011_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,7,10,0,4,5] [] [] t81011 = true := by
  dsimp only [t81011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118835_ok,t118836_ok,t118837_ok,t118838_ok]
  decide +kernel
def t81010 : CertTree := (.branch false t118831 [(2,t118832),(7,t118833),(8,t118834)])
theorem t81010_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,7,0,0,4,5] [] [] t81010 = true := by
  dsimp only [t81010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118831_ok,t118832_ok,t118833_ok,t118834_ok]
  decide +kernel
def t81009 : CertTree := (.dual 10000 [(3333,p 0x5484202108),(3334,p 0x4c84202108),(3333,p 0x84202108)] [])
theorem t81009_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,7,0,0,4,5] [] [] t81009 = true := by
  decide +kernel
def t81008 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t81008_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,7,0,0,4,5] [10] [] t81008 = true := by
  decide +kernel
def t81007 : CertTree := (.conflictDup 3 5 8 10)
theorem t81007_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,7,0,10,4,5] [] [] t81007 = true := by
  decide +kernel
def t81006 : CertTree := (.branch false t118827 [(2,t118828),(5,t118829),(8,t118830)])
theorem t81006_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,7,10,0,4,5] [] [] t81006 = true := by
  dsimp only [t81006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118827_ok,t118828_ok,t118829_ok,t118830_ok]
  decide +kernel
def t81005 : CertTree := (.branch false t118823 [(2,t118824),(7,t118825),(8,t118826)])
theorem t81005_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,7,0,0,4,5] [] [] t81005 = true := by
  dsimp only [t81005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118823_ok,t118824_ok,t118825_ok,t118826_ok]
  decide +kernel
def t81004 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t81004_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,7,0,0,4,5] [] [] t81004 = true := by
  decide +kernel
def t81003 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81003_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,7,0,0,4,5] [10] [] t81003 = true := by
  decide +kernel
def t81002 : CertTree := (.branch false t118819 [(2,t118820),(3,t118821),(6,t118822)])
theorem t81002_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,0,10,8,4,5] [] [] t81002 = true := by
  dsimp only [t81002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118819_ok,t118820_ok,t118821_ok,t118822_ok]
  decide +kernel
def t81001 : CertTree := (.conflictDup 5 7 8 11)
theorem t81001_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,10,0,8,4,5] [] [] t81001 = true := by
  decide +kernel
def t81000 : CertTree := (.branch false t118815 [(2,t118816),(6,t118817),(7,t118818)])
theorem t81000_ok : checkTreeNode 12 85 11 [1,2,0,10,6,7,0,0,8,4,5] [] [] t81000 = true := by
  dsimp only [t81000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118815_ok,t118816_ok,t118817_ok,t118818_ok]
  decide +kernel
def t80999 : CertTree := (.conflictDup 1 3 8 10)
theorem t80999_ok : checkTreeNode 12 85 11 [1,2,10,0,6,7,0,0,8,4,5] [] [] t80999 = true := by
  decide +kernel
def t80998 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t80998_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,0,0,8,4,5] [10] [] t80998 = true := by
  decide +kernel
def t80997 : CertTree := (.branch false t118811 [(2,t118812),(3,t118813),(6,t118814)])
theorem t80997_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,0,8,10,4,5] [] [] t80997 = true := by
  dsimp only [t80997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118811_ok,t118812_ok,t118813_ok,t118814_ok]
  decide +kernel
def t80996 : CertTree := (.branch false t118807 [(2,t118808),(3,t118809),(8,t118810)])
theorem t80996_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,10,8,0,4,5] [] [] t80996 = true := by
  dsimp only [t80996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118807_ok,t118808_ok,t118809_ok,t118810_ok]
  decide +kernel
def t80995 : CertTree := (.branch false t118803 [(2,t118804),(6,t118805),(8,t118806)])
theorem t80995_ok : checkTreeNode 12 85 11 [1,2,0,10,6,7,0,8,0,4,5] [] [] t80995 = true := by
  dsimp only [t80995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118803_ok,t118804_ok,t118805_ok,t118806_ok]
  decide +kernel
def t80994 : CertTree := (.conflictDup 0 3 4 6)
theorem t80994_ok : checkTreeNode 12 85 11 [1,2,10,0,6,7,0,8,0,4,5] [] [] t80994 = true := by
  decide +kernel
def t80993 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80993_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,0,8,0,4,5] [10] [] t80993 = true := by
  decide +kernel
def t80992 : CertTree := (.branch false t118799 [(2,t118800),(3,t118801),(7,t118802)])
theorem t80992_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,8,0,10,4,5] [] [] t80992 = true := by
  dsimp only [t80992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118799_ok,t118800_ok,t118801_ok,t118802_ok]
  decide +kernel
def t80991 : CertTree := (.branch false t118795 [(2,t118796),(3,t118797),(8,t118798)])
theorem t80991_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,8,10,0,4,5] [] [] t80991 = true := by
  dsimp only [t80991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118795_ok,t118796_ok,t118797_ok,t118798_ok]
  decide +kernel
def t80990 : CertTree := (.branch false t118791 [(2,t118792),(7,t118793),(8,t118794)])
theorem t80990_ok : checkTreeNode 12 85 11 [1,2,0,10,6,7,8,0,0,4,5] [] [] t80990 = true := by
  dsimp only [t80990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118791_ok,t118792_ok,t118793_ok,t118794_ok]
  decide +kernel
def t80989 : CertTree := (.conflictDup 0 3 4 6)
theorem t80989_ok : checkTreeNode 12 85 11 [1,2,10,0,6,7,8,0,0,4,5] [] [] t80989 = true := by
  decide +kernel
def t80988 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t80988_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,8,0,0,4,5] [10] [] t80988 = true := by
  decide +kernel
def t80987 : CertTree := (.conflictDup 3 5 8 10)
theorem t80987_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,0,0,10,4,5] [] [] t80987 = true := by
  decide +kernel
def t80986 : CertTree := (.branch false t118787 [(2,t118788),(6,t118789),(8,t118790)])
theorem t80986_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,0,10,0,4,5] [] [] t80986 = true := by
  dsimp only [t80986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118787_ok,t118788_ok,t118789_ok,t118790_ok]
  decide +kernel
def t80985 : CertTree := (.branch false t118783 [(2,t118784),(7,t118785),(8,t118786)])
theorem t80985_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,10,0,0,4,5] [] [] t80985 = true := by
  dsimp only [t80985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118783_ok,t118784_ok,t118785_ok,t118786_ok]
  decide +kernel
def t80984 : CertTree := (.conflictDup 0 3 4 6)
theorem t80984_ok : checkTreeNode 12 85 11 [1,2,10,8,6,7,0,0,0,4,5] [] [] t80984 = true := by
  decide +kernel
def t80983 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80983_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,0,0,0,4,5] [10] [] t80983 = true := by
  decide +kernel
def t80982 : CertTree := (.branch false t118779 [(2,t118780),(5,t118781),(6,t118782)])
theorem t80982_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,0,10,8,4,5] [] [] t80982 = true := by
  dsimp only [t80982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118779_ok,t118780_ok,t118781_ok,t118782_ok]
  decide +kernel
def t80981 : CertTree := (.branch false t118775 [(2,t118776),(5,t118777),(7,t118778)])
theorem t80981_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,10,0,8,4,5] [] [] t80981 = true := by
  dsimp only [t80981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118775_ok,t118776_ok,t118777_ok,t118778_ok]
  decide +kernel
def t80980 : CertTree := (.branch false t118771 [(2,t118772),(6,t118773),(7,t118774)])
theorem t80980_ok : checkTreeNode 12 85 11 [1,2,0,7,6,10,0,0,8,4,5] [] [] t80980 = true := by
  dsimp only [t80980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118771_ok,t118772_ok,t118773_ok,t118774_ok]
  decide +kernel
def t80979 : CertTree := (.conflictDup 2 4 8 11)
theorem t80979_ok : checkTreeNode 12 85 11 [1,2,10,7,6,0,0,0,8,4,5] [] [] t80979 = true := by
  decide +kernel
def t80978 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t80978_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,0,0,8,4,5] [10] [] t80978 = true := by
  decide +kernel
def t80977 : CertTree := (.branch false t118767 [(2,t118768),(5,t118769),(6,t118770)])
theorem t80977_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,0,8,10,4,5] [] [] t80977 = true := by
  dsimp only [t80977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118767_ok,t118768_ok,t118769_ok,t118770_ok]
  decide +kernel
def t80976 : CertTree := (.branch false t118763 [(2,t118764),(5,t118765),(8,t118766)])
theorem t80976_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,10,8,0,4,5] [] [] t80976 = true := by
  dsimp only [t80976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118763_ok,t118764_ok,t118765_ok,t118766_ok]
  decide +kernel
def t80975 : CertTree := (.branch false t118759 [(2,t118760),(6,t118761),(8,t118762)])
theorem t80975_ok : checkTreeNode 12 85 11 [1,2,0,7,6,10,0,8,0,4,5] [] [] t80975 = true := by
  dsimp only [t80975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118759_ok,t118760_ok,t118761_ok,t118762_ok]
  decide +kernel
def t80974 : CertTree := (.conflictDup 0 3 3 5)
theorem t80974_ok : checkTreeNode 12 85 11 [1,2,10,7,6,0,0,8,0,4,5] [] [] t80974 = true := by
  decide +kernel
def t80973 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t80973_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,0,8,0,4,5] [10] [] t80973 = true := by
  decide +kernel
def t80972 : CertTree := (.branch false t118755 [(2,t118756),(5,t118757),(7,t118758)])
theorem t80972_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,8,0,10,4,5] [] [] t80972 = true := by
  dsimp only [t80972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118755_ok,t118756_ok,t118757_ok,t118758_ok]
  decide +kernel
def t80971 : CertTree := (.branch false t118751 [(2,t118752),(5,t118753),(8,t118754)])
theorem t80971_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,8,10,0,4,5] [] [] t80971 = true := by
  dsimp only [t80971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118751_ok,t118752_ok,t118753_ok,t118754_ok]
  decide +kernel
def t80970 : CertTree := (.branch false t118747 [(2,t118748),(7,t118749),(8,t118750)])
theorem t80970_ok : checkTreeNode 12 85 11 [1,2,0,7,6,10,8,0,0,4,5] [] [] t80970 = true := by
  dsimp only [t80970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118747_ok,t118748_ok,t118749_ok,t118750_ok]
  decide +kernel
def t80969 : CertTree := (.conflictDup 0 3 3 5)
theorem t80969_ok : checkTreeNode 12 85 11 [1,2,10,7,6,0,8,0,0,4,5] [] [] t80969 = true := by
  decide +kernel
def t80968 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80968_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,8,0,0,4,5] [10] [] t80968 = true := by
  decide +kernel
def t80967 : CertTree := (.conflictDup 4 6 8 10)
theorem t80967_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,0,0,10,4,5] [] [] t80967 = true := by
  decide +kernel
def t80966 : CertTree := (.branch false t118743 [(2,t118744),(6,t118745),(8,t118746)])
theorem t80966_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,0,10,0,4,5] [] [] t80966 = true := by
  dsimp only [t80966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118743_ok,t118744_ok,t118745_ok,t118746_ok]
  decide +kernel
def t80965 : CertTree := (.branch false t118739 [(2,t118740),(7,t118741),(8,t118742)])
theorem t80965_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,10,0,0,4,5] [] [] t80965 = true := by
  dsimp only [t80965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118739_ok,t118740_ok,t118741_ok,t118742_ok]
  decide +kernel
def t80964 : CertTree := (.conflictDup 0 3 3 5)
theorem t80964_ok : checkTreeNode 12 85 11 [1,2,10,7,6,8,0,0,0,4,5] [] [] t80964 = true := by
  decide +kernel
def t80963 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t80963_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,0,0,0,4,5] [10] [] t80963 = true := by
  decide +kernel
def t45400 : CertTree := (.branch false t81018 [(2,t81019),(3,t81020),(5,t81021),(7,t81022)])
theorem t45400_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,0,8,4,5] [] [] t45400 = true := by
  dsimp only [t45400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81018_ok,t81019_ok,t81020_ok,t81021_ok,t81022_ok]
  decide +kernel
def t45399 : CertTree := (.branch false t81013 [(2,t81014),(3,t81015),(5,t81016),(8,t81017)])
theorem t45399_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,8,0,4,5] [] [] t45399 = true := by
  dsimp only [t45399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81013_ok,t81014_ok,t81015_ok,t81016_ok,t81017_ok]
  decide +kernel
def t45398 : CertTree := (.branch false t81008 [(2,t81009),(3,t81010),(7,t81011),(8,t81012)])
theorem t45398_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,0,0,4,5] [] [] t45398 = true := by
  dsimp only [t45398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81008_ok,t81009_ok,t81010_ok,t81011_ok,t81012_ok]
  decide +kernel
def t45397 : CertTree := (.branch false t81003 [(2,t81004),(5,t81005),(7,t81006),(8,t81007)])
theorem t45397_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,7,0,0,4,5] [] [] t45397 = true := by
  dsimp only [t45397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81003_ok,t81004_ok,t81005_ok,t81006_ok,t81007_ok]
  decide +kernel
def t45396 : CertTree := (.branch false t80998 [(2,t80999),(3,t81000),(6,t81001),(7,t81002)])
theorem t45396_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,0,0,8,4,5] [] [] t45396 = true := by
  dsimp only [t45396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80998_ok,t80999_ok,t81000_ok,t81001_ok,t81002_ok]
  decide +kernel
def t45395 : CertTree := (.branch false t80993 [(2,t80994),(3,t80995),(6,t80996),(8,t80997)])
theorem t45395_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,0,8,0,4,5] [] [] t45395 = true := by
  dsimp only [t45395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80993_ok,t80994_ok,t80995_ok,t80996_ok,t80997_ok]
  decide +kernel
def t45394 : CertTree := (.branch false t80988 [(2,t80989),(3,t80990),(7,t80991),(8,t80992)])
theorem t45394_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,8,0,0,4,5] [] [] t45394 = true := by
  dsimp only [t45394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80988_ok,t80989_ok,t80990_ok,t80991_ok,t80992_ok]
  decide +kernel
def t45393 : CertTree := (.branch false t80983 [(2,t80984),(6,t80985),(7,t80986),(8,t80987)])
theorem t45393_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,0,0,4,5] [] [] t45393 = true := by
  dsimp only [t45393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80983_ok,t80984_ok,t80985_ok,t80986_ok,t80987_ok]
  decide +kernel
def t45392 : CertTree := (.branch false t80978 [(2,t80979),(5,t80980),(6,t80981),(7,t80982)])
theorem t45392_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,0,0,8,4,5] [] [] t45392 = true := by
  dsimp only [t45392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80978_ok,t80979_ok,t80980_ok,t80981_ok,t80982_ok]
  decide +kernel
def t45391 : CertTree := (.branch false t80973 [(2,t80974),(5,t80975),(6,t80976),(8,t80977)])
theorem t45391_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,0,8,0,4,5] [] [] t45391 = true := by
  dsimp only [t45391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80973_ok,t80974_ok,t80975_ok,t80976_ok,t80977_ok]
  decide +kernel
def t45390 : CertTree := (.branch false t80968 [(2,t80969),(5,t80970),(7,t80971),(8,t80972)])
theorem t45390_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,8,0,0,4,5] [] [] t45390 = true := by
  dsimp only [t45390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80968_ok,t80969_ok,t80970_ok,t80971_ok,t80972_ok]
  decide +kernel
def t45389 : CertTree := (.branch false t80963 [(2,t80964),(6,t80965),(7,t80966),(8,t80967)])
theorem t45389_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,0,0,4,5] [] [] t45389 = true := by
  dsimp only [t45389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80963_ok,t80964_ok,t80965_ok,t80966_ok,t80967_ok]
  decide +kernel
def t23048 : CertTree := (.advance 9 11 t45400)
theorem t23048_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,0,8,4,5] [] [] t23048 = true := by
  dsimp only [t23048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45400_ok]
  decide +kernel
def t23047 : CertTree := (.advance 9 11 t45399)
theorem t23047_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,8,0,4,5] [] [] t23047 = true := by
  dsimp only [t23047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45399_ok]
  decide +kernel
def t23046 : CertTree := (.advance 9 11 t45398)
theorem t23046_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,7,0,0,4,5] [] [] t23046 = true := by
  dsimp only [t23046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45398_ok]
  decide +kernel
def t23045 : CertTree := (.advance 9 11 t45397)
theorem t23045_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,7,0,0,4,5] [] [] t23045 = true := by
  dsimp only [t23045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45397_ok]
  decide +kernel
def t23044 : CertTree := (.dual 2 [(1,p 0xa9084063182108),(1,p 0x1084063182108)] [])
theorem t23044_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,7,0,0,4,5] [] [] t23044 = true := by
  decide +kernel
def t23043 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t23043_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,0,0,4,5] [8] [] t23043 = true := by
  decide +kernel
def t23042 : CertTree := (.advance 9 11 t45396)
theorem t23042_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,0,8,4,5] [] [] t23042 = true := by
  dsimp only [t23042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45396_ok]
  decide +kernel
def t23041 : CertTree := (.advance 9 11 t45395)
theorem t23041_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,8,0,4,5] [] [] t23041 = true := by
  dsimp only [t23041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45395_ok]
  decide +kernel
def t23040 : CertTree := (.advance 9 11 t45394)
theorem t23040_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,8,0,0,4,5] [] [] t23040 = true := by
  dsimp only [t23040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45394_ok]
  decide +kernel
def t23039 : CertTree := (.advance 9 11 t45393)
theorem t23039_ok : checkTreeNode 12 85 9 [1,2,0,8,6,7,0,0,0,4,5] [] [] t23039 = true := by
  dsimp only [t23039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45393_ok]
  decide +kernel
def t23038 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t23038_ok : checkTreeNode 12 85 9 [1,2,8,0,6,7,0,0,0,4,5] [] [] t23038 = true := by
  decide +kernel
def t23037 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t23037_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,0,0,4,5] [8] [] t23037 = true := by
  decide +kernel
def t23036 : CertTree := (.advance 9 11 t45392)
theorem t23036_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,0,8,4,5] [] [] t23036 = true := by
  dsimp only [t23036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45392_ok]
  decide +kernel
def t23035 : CertTree := (.advance 9 11 t45391)
theorem t23035_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,8,0,4,5] [] [] t23035 = true := by
  dsimp only [t23035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45391_ok]
  decide +kernel
def t23034 : CertTree := (.advance 9 11 t45390)
theorem t23034_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,8,0,0,4,5] [] [] t23034 = true := by
  dsimp only [t23034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45390_ok]
  decide +kernel
def t23033 : CertTree := (.advance 9 11 t45389)
theorem t23033_ok : checkTreeNode 12 85 9 [1,2,0,7,6,8,0,0,0,4,5] [] [] t23033 = true := by
  dsimp only [t23033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45389_ok]
  decide +kernel
def t23032 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t23032_ok : checkTreeNode 12 85 9 [1,2,8,7,6,0,0,0,0,4,5] [] [] t23032 = true := by
  decide +kernel
def t23031 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t23031_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,0,0,4,5] [8] [] t23031 = true := by
  decide +kernel
def t11180 : CertTree := (.branch false t23043 [(2,t23044),(3,t23045),(5,t23046),(7,t23047),(8,t23048)])
theorem t11180_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,7,0,0,4,5] [] [] t11180 = true := by
  dsimp only [t11180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23043_ok,t23044_ok,t23045_ok,t23046_ok,t23047_ok,t23048_ok]
  decide +kernel
def t11179 : CertTree := (.branch false t23037 [(2,t23038),(3,t23039),(6,t23040),(7,t23041),(8,t23042)])
theorem t11179_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,0,0,0,4,5] [] [] t11179 = true := by
  dsimp only [t11179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23037_ok,t23038_ok,t23039_ok,t23040_ok,t23041_ok,t23042_ok]
  decide +kernel
def t11178 : CertTree := (.branch false t23031 [(2,t23032),(5,t23033),(6,t23034),(7,t23035),(8,t23036)])
theorem t11178_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,0,0,0,4,5] [] [] t11178 = true := by
  dsimp only [t11178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23031_ok,t23032_ok,t23033_ok,t23034_ok,t23035_ok,t23036_ok]
  decide +kernel
end Pure12L85
