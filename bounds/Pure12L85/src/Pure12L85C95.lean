import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210830 : CertTree := (.conflictDup 2 4 7 10)
theorem t210830_ok : checkTreeNode 12 85 17 [6,1,16,10,4,8,9,11,13,2,3] [] [] t210830 = true := by
  decide +kernel
def t210829 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210829_ok : checkTreeNode 12 85 17 [6,1,0,10,4,8,9,11,13,2,3] [16] [] t210829 = true := by
  decide +kernel
def t209998 : CertTree := (.conflictDup 3 5 8 11)
theorem t209998_ok : checkTreeNode 12 85 16 [6,1,10,15,4,9,12,8,14,2,3] [] [] t209998 = true := by
  decide +kernel
def t209997 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209997_ok : checkTreeNode 12 85 16 [6,1,10,0,4,9,12,8,14,2,3] [15] [] t209997 = true := by
  decide +kernel
def t209996 : CertTree := (.branch false t210829 [(2,t210830)])
theorem t209996_ok : checkTreeNode 12 85 16 [6,1,0,10,4,8,9,11,13,2,3] [] [] t209996 = true := by
  dsimp only [t209996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210829_ok,t210830_ok]
  decide +kernel
def t207196 : CertTree := (.branch false t209997 [(3,t209998)])
theorem t207196_ok : checkTreeNode 12 85 15 [6,1,10,0,4,9,12,8,14,2,3] [] [] t207196 = true := by
  dsimp only [t207196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209997_ok,t209998_ok]
  decide +kernel
def t207195 : CertTree := (.conflictDup 1 5 5 8)
theorem t207195_ok : checkTreeNode 12 85 15 [6,1,10,14,4,9,12,8,0,2,3] [] [] t207195 = true := by
  decide +kernel
def t207194 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207194_ok : checkTreeNode 12 85 15 [6,1,10,0,4,9,12,8,0,2,3] [14] [] t207194 = true := by
  decide +kernel
def t207193 : CertTree := (.advance 8 10 t209996)
theorem t207193_ok : checkTreeNode 12 85 15 [6,1,0,10,4,8,9,11,13,2,3] [] [] t207193 = true := by
  dsimp only [t207193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209996_ok]
  decide +kernel
def t199338 : CertTree := (.conflictDup 0 3 8 11)
theorem t199338_ok : checkTreeNode 12 85 14 [6,1,11,0,4,10,9,8,13,2,3] [] [] t199338 = true := by
  decide +kernel
def t199337 : CertTree := (.conflictDup 3 5 6 8)
theorem t199337_ok : checkTreeNode 12 85 14 [6,1,11,13,4,10,9,8,0,2,3] [] [] t199337 = true := by
  decide +kernel
def t199336 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199336_ok : checkTreeNode 12 85 14 [6,1,11,0,4,10,9,8,0,2,3] [13] [] t199336 = true := by
  decide +kernel
def t199335 : CertTree := (.branch false t207194 [(3,t207195),(8,t207196)])
theorem t199335_ok : checkTreeNode 12 85 14 [6,1,10,0,4,9,12,8,0,2,3] [] [] t199335 = true := by
  dsimp only [t199335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207194_ok,t207195_ok,t207196_ok]
  decide +kernel
def t199334 : CertTree := (.conflictDup 5 7 8 11)
theorem t199334_ok : checkTreeNode 12 85 14 [6,1,0,11,4,8,10,9,13,2,3] [] [] t199334 = true := by
  decide +kernel
def t199333 : CertTree := (.conflictDup 0 4 4 8)
theorem t199333_ok : checkTreeNode 12 85 14 [6,1,13,11,4,8,10,9,0,2,3] [] [] t199333 = true := by
  decide +kernel
def t199332 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199332_ok : checkTreeNode 12 85 14 [6,1,0,11,4,8,10,9,0,2,3] [13] [] t199332 = true := by
  decide +kernel
def t199331 : CertTree := (.conflictDup 3 6 7 9)
theorem t199331_ok : checkTreeNode 12 85 14 [6,1,0,10,4,8,11,9,13,2,3] [] [] t199331 = true := by
  decide +kernel
def t199330 : CertTree := (.conflictDup 0 3 6 8)
theorem t199330_ok : checkTreeNode 12 85 14 [6,1,13,10,4,8,11,9,0,2,3] [] [] t199330 = true := by
  decide +kernel
def t199329 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199329_ok : checkTreeNode 12 85 14 [6,1,0,10,4,8,11,9,0,2,3] [13] [] t199329 = true := by
  decide +kernel
def t199328 : CertTree := (.conflictDup 3 5 8 10)
theorem t199328_ok : checkTreeNode 12 85 14 [6,1,0,11,4,8,9,10,13,2,3] [] [] t199328 = true := by
  decide +kernel
def t199327 : CertTree := (.conflictDup 0 4 4 8)
theorem t199327_ok : checkTreeNode 12 85 14 [6,1,13,11,4,8,9,10,0,2,3] [] [] t199327 = true := by
  decide +kernel
def t199326 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199326_ok : checkTreeNode 12 85 14 [6,1,0,11,4,8,9,10,0,2,3] [13] [] t199326 = true := by
  decide +kernel
def t199325 : CertTree := (.advance 3 5 t207193)
theorem t199325_ok : checkTreeNode 12 85 14 [6,1,0,10,4,8,9,11,13,2,3] [] [] t199325 = true := by
  dsimp only [t199325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207193_ok]
  decide +kernel
def t199324 : CertTree := (.conflictDup 0 3 6 8)
theorem t199324_ok : checkTreeNode 12 85 14 [6,1,13,10,4,8,9,11,0,2,3] [] [] t199324 = true := by
  decide +kernel
def t199323 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199323_ok : checkTreeNode 12 85 14 [6,1,0,10,4,8,9,11,0,2,3] [13] [] t199323 = true := by
  decide +kernel
def t181753 : CertTree := (.branch false t199336 [(3,t199337),(8,t199338)])
theorem t181753_ok : checkTreeNode 12 85 13 [6,1,11,0,4,10,9,8,0,2,3] [] [] t181753 = true := by
  dsimp only [t181753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199336_ok,t199337_ok,t199338_ok]
  decide +kernel
def t181752 : CertTree := (.dual 9999 [(3333,p 0x1c318818c2)] [])
theorem t181752_ok : checkTreeNode 12 85 13 [6,1,0,11,4,9,10,8,12,2,3] [] [] t181752 = true := by
  decide +kernel
def t181751 : CertTree := (.conflictDup 2 5 5 8)
theorem t181751_ok : checkTreeNode 12 85 13 [6,1,12,11,4,9,10,8,0,2,3] [] [] t181751 = true := by
  decide +kernel
def t181750 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181750_ok : checkTreeNode 12 85 13 [6,1,0,11,4,9,10,8,0,2,3] [12] [] t181750 = true := by
  decide +kernel
def t181749 : CertTree := (.conflictDup 3 5 8 10)
theorem t181749_ok : checkTreeNode 12 85 13 [6,1,0,10,4,9,11,8,12,2,3] [] [] t181749 = true := by
  decide +kernel
def t181748 : CertTree := (.conflictDup 0 3 6 8)
theorem t181748_ok : checkTreeNode 12 85 13 [6,1,12,10,4,9,11,8,0,2,3] [] [] t181748 = true := by
  decide +kernel
def t181747 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181747_ok : checkTreeNode 12 85 13 [6,1,0,10,4,9,11,8,0,2,3] [12] [] t181747 = true := by
  decide +kernel
def t181746 : CertTree := (.conflictDup 0 3 8 11)
theorem t181746_ok : checkTreeNode 12 85 13 [6,1,10,0,4,9,0,8,12,2,3] [] [] t181746 = true := by
  decide +kernel
def t181745 : CertTree := (.advance 4 6 t199335)
theorem t181745_ok : checkTreeNode 12 85 13 [6,1,10,0,4,9,12,8,0,2,3] [] [] t181745 = true := by
  dsimp only [t181745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199335_ok]
  decide +kernel
def t181744 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t181744_ok : checkTreeNode 12 85 13 [6,1,10,12,4,9,0,8,0,2,3] [] [] t181744 = true := by
  decide +kernel
def t181743 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t181743_ok : checkTreeNode 12 85 13 [6,1,10,0,4,9,0,8,0,2,3] [12] [] t181743 = true := by
  decide +kernel
def t181742 : CertTree := (.conflictDup 5 7 8 11)
theorem t181742_ok : checkTreeNode 12 85 13 [6,1,0,11,4,9,8,10,12,2,3] [] [] t181742 = true := by
  decide +kernel
def t181741 : CertTree := (.conflictDup 2 5 5 8)
theorem t181741_ok : checkTreeNode 12 85 13 [6,1,12,11,4,9,8,10,0,2,3] [] [] t181741 = true := by
  decide +kernel
def t181740 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181740_ok : checkTreeNode 12 85 13 [6,1,0,11,4,9,8,10,0,2,3] [12] [] t181740 = true := by
  decide +kernel
def t181739 : CertTree := (.conflictDup 5 7 8 11)
theorem t181739_ok : checkTreeNode 12 85 13 [6,1,0,10,4,9,8,11,12,2,3] [] [] t181739 = true := by
  decide +kernel
def t181738 : CertTree := (.conflictDup 0 3 6 8)
theorem t181738_ok : checkTreeNode 12 85 13 [6,1,12,10,4,9,8,11,0,2,3] [] [] t181738 = true := by
  decide +kernel
def t181737 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181737_ok : checkTreeNode 12 85 13 [6,1,0,10,4,9,8,11,0,2,3] [12] [] t181737 = true := by
  decide +kernel
def t181736 : CertTree := (.branch false t199332 [(2,t199333),(8,t199334)])
theorem t181736_ok : checkTreeNode 12 85 13 [6,1,0,11,4,8,10,9,0,2,3] [] [] t181736 = true := by
  dsimp only [t181736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199332_ok,t199333_ok,t199334_ok]
  decide +kernel
def t181735 : CertTree := (.branch false t199329 [(2,t199330),(8,t199331)])
theorem t181735_ok : checkTreeNode 12 85 13 [6,1,0,10,4,8,11,9,0,2,3] [] [] t181735 = true := by
  dsimp only [t181735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199329_ok,t199330_ok,t199331_ok]
  decide +kernel
def t181734 : CertTree := (.branch false t199326 [(2,t199327),(8,t199328)])
theorem t181734_ok : checkTreeNode 12 85 13 [6,1,0,11,4,8,9,10,0,2,3] [] [] t181734 = true := by
  dsimp only [t181734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199326_ok,t199327_ok,t199328_ok]
  decide +kernel
def t181733 : CertTree := (.branch false t199323 [(2,t199324),(8,t199325)])
theorem t181733_ok : checkTreeNode 12 85 13 [6,1,0,10,4,8,9,11,0,2,3] [] [] t181733 = true := by
  dsimp only [t181733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199323_ok,t199324_ok,t199325_ok]
  decide +kernel
def t151173 : CertTree := (.conflictDup 5 7 7 9)
theorem t151173_ok : checkTreeNode 12 85 12 [6,1,0,0,4,10,9,8,11,2,3] [] [] t151173 = true := by
  decide +kernel
def t151172 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t151172_ok : checkTreeNode 12 85 12 [6,1,0,11,4,10,9,8,0,2,3] [] [] t151172 = true := by
  decide +kernel
def t151171 : CertTree := (.advance 1 3 t181753)
theorem t151171_ok : checkTreeNode 12 85 12 [6,1,11,0,4,10,9,8,0,2,3] [] [] t151171 = true := by
  dsimp only [t151171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181753_ok]
  decide +kernel
def t151170 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151170_ok : checkTreeNode 12 85 12 [6,1,0,0,4,10,9,8,0,2,3] [11] [] t151170 = true := by
  decide +kernel
def t151169 : CertTree := (.conflictDup 4 6 8 10)
theorem t151169_ok : checkTreeNode 12 85 12 [6,1,0,0,4,9,10,8,11,2,3] [] [] t151169 = true := by
  decide +kernel
def t151168 : CertTree := (.branch false t181750 [(2,t181751),(8,t181752)])
theorem t151168_ok : checkTreeNode 12 85 12 [6,1,0,11,4,9,10,8,0,2,3] [] [] t151168 = true := by
  dsimp only [t151168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181750_ok,t181751_ok,t181752_ok]
  decide +kernel
def t151167 : CertTree := (.conflictDup 0 3 6 8)
theorem t151167_ok : checkTreeNode 12 85 12 [6,1,11,0,4,9,10,8,0,2,3] [] [] t151167 = true := by
  decide +kernel
def t151166 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151166_ok : checkTreeNode 12 85 12 [6,1,0,0,4,9,10,8,0,2,3] [11] [] t151166 = true := by
  decide +kernel
def t151165 : CertTree := (.conflictDup 4 6 8 10)
theorem t151165_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,0,8,11,2,3] [] [] t151165 = true := by
  decide +kernel
def t151164 : CertTree := (.branch false t181747 [(2,t181748),(8,t181749)])
theorem t151164_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,11,8,0,2,3] [] [] t151164 = true := by
  dsimp only [t151164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181747_ok,t181748_ok,t181749_ok]
  decide +kernel
def t151163 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t151163_ok : checkTreeNode 12 85 12 [6,1,11,10,4,9,0,8,0,2,3] [] [] t151163 = true := by
  decide +kernel
def t151162 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151162_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,0,8,0,2,3] [11] [] t151162 = true := by
  decide +kernel
def t151161 : CertTree := (.branch false t181743 [(3,t181744),(6,t181745),(8,t181746)])
theorem t151161_ok : checkTreeNode 12 85 12 [6,1,10,0,4,9,0,8,0,2,3] [] [] t151161 = true := by
  dsimp only [t151161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181743_ok,t181744_ok,t181745_ok,t181746_ok]
  decide +kernel
def t151160 : CertTree := (.conflictDup 3 5 8 10)
theorem t151160_ok : checkTreeNode 12 85 12 [6,1,0,9,4,10,0,8,11,2,3] [] [] t151160 = true := by
  decide +kernel
def t151159 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t151159_ok : checkTreeNode 12 85 12 [6,1,0,9,4,10,11,8,0,2,3] [] [] t151159 = true := by
  decide +kernel
def t151158 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t151158_ok : checkTreeNode 12 85 12 [6,1,11,9,4,10,0,8,0,2,3] [] [] t151158 = true := by
  decide +kernel
def t151157 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151157_ok : checkTreeNode 12 85 12 [6,1,0,9,4,10,0,8,0,2,3] [11] [] t151157 = true := by
  decide +kernel
def t151156 : CertTree := (.conflictDup 4 7 7 10)
theorem t151156_ok : checkTreeNode 12 85 12 [6,1,0,0,4,10,8,9,11,2,3] [] [] t151156 = true := by
  decide +kernel
def t151155 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t151155_ok : checkTreeNode 12 85 12 [6,1,0,11,4,10,8,9,0,2,3] [] [] t151155 = true := by
  decide +kernel
def t151154 : CertTree := (.conflictDup 0 3 5 7)
theorem t151154_ok : checkTreeNode 12 85 12 [6,1,11,0,4,10,8,9,0,2,3] [] [] t151154 = true := by
  decide +kernel
def t151153 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151153_ok : checkTreeNode 12 85 12 [6,1,0,0,4,10,8,9,0,2,3] [11] [] t151153 = true := by
  decide +kernel
def t151152 : CertTree := (.conflictDup 4 6 8 10)
theorem t151152_ok : checkTreeNode 12 85 12 [6,1,0,0,4,9,8,10,11,2,3] [] [] t151152 = true := by
  decide +kernel
def t151151 : CertTree := (.branch false t181740 [(2,t181741),(8,t181742)])
theorem t151151_ok : checkTreeNode 12 85 12 [6,1,0,11,4,9,8,10,0,2,3] [] [] t151151 = true := by
  dsimp only [t151151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181740_ok,t181741_ok,t181742_ok]
  decide +kernel
def t151150 : CertTree := (.conflictDup 0 3 6 8)
theorem t151150_ok : checkTreeNode 12 85 12 [6,1,11,0,4,9,8,10,0,2,3] [] [] t151150 = true := by
  decide +kernel
def t151149 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151149_ok : checkTreeNode 12 85 12 [6,1,0,0,4,9,8,10,0,2,3] [11] [] t151149 = true := by
  decide +kernel
def t151148 : CertTree := (.conflictDup 4 6 8 10)
theorem t151148_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,8,0,11,2,3] [] [] t151148 = true := by
  decide +kernel
def t151147 : CertTree := (.branch false t181737 [(2,t181738),(8,t181739)])
theorem t151147_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,8,11,0,2,3] [] [] t151147 = true := by
  dsimp only [t151147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181737_ok,t181738_ok,t181739_ok]
  decide +kernel
def t151146 : CertTree := (.conflictDup 2 4 4 7)
theorem t151146_ok : checkTreeNode 12 85 12 [6,1,11,10,4,9,8,0,0,2,3] [] [] t151146 = true := by
  decide +kernel
def t151145 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151145_ok : checkTreeNode 12 85 12 [6,1,0,10,4,9,8,0,0,2,3] [11] [] t151145 = true := by
  decide +kernel
def t151144 : CertTree := (.conflictDup 4 7 7 10)
theorem t151144_ok : checkTreeNode 12 85 12 [6,1,0,0,4,8,10,9,11,2,3] [] [] t151144 = true := by
  decide +kernel
def t151143 : CertTree := (.advance 4 6 t181736)
theorem t151143_ok : checkTreeNode 12 85 12 [6,1,0,11,4,8,10,9,0,2,3] [] [] t151143 = true := by
  dsimp only [t151143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181736_ok]
  decide +kernel
def t151142 : CertTree := (.conflictDup 0 3 5 7)
theorem t151142_ok : checkTreeNode 12 85 12 [6,1,11,0,4,8,10,9,0,2,3] [] [] t151142 = true := by
  decide +kernel
def t151141 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151141_ok : checkTreeNode 12 85 12 [6,1,0,0,4,8,10,9,0,2,3] [11] [] t151141 = true := by
  decide +kernel
def t151140 : CertTree := (.conflictDup 3 6 7 10)
theorem t151140_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,0,9,11,2,3] [] [] t151140 = true := by
  decide +kernel
def t151139 : CertTree := (.advance 4 6 t181735)
theorem t151139_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,11,9,0,2,3] [] [] t151139 = true := by
  dsimp only [t151139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181735_ok]
  decide +kernel
def t151138 : CertTree := (.conflictDup 1 3 4 6)
theorem t151138_ok : checkTreeNode 12 85 12 [6,1,11,10,4,8,0,9,0,2,3] [] [] t151138 = true := by
  decide +kernel
def t151137 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151137_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,0,9,0,2,3] [11] [] t151137 = true := by
  decide +kernel
def t151136 : CertTree := (.conflictDup 4 7 7 9)
theorem t151136_ok : checkTreeNode 12 85 12 [6,1,0,0,4,8,9,10,11,2,3] [] [] t151136 = true := by
  decide +kernel
def t151135 : CertTree := (.advance 4 6 t181734)
theorem t151135_ok : checkTreeNode 12 85 12 [6,1,0,11,4,8,9,10,0,2,3] [] [] t151135 = true := by
  dsimp only [t151135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181734_ok]
  decide +kernel
def t151134 : CertTree := (.conflictDup 1 3 4 6)
theorem t151134_ok : checkTreeNode 12 85 12 [6,1,11,0,4,8,9,10,0,2,3] [] [] t151134 = true := by
  decide +kernel
def t151133 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151133_ok : checkTreeNode 12 85 12 [6,1,0,0,4,8,9,10,0,2,3] [11] [] t151133 = true := by
  decide +kernel
def t151132 : CertTree := (.dual 10000 [(3333,p 0x22420e1c318818c2),(3334,p 0x4210)] [])
theorem t151132_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,9,0,11,2,3] [] [] t151132 = true := by
  decide +kernel
def t151131 : CertTree := (.advance 4 6 t181733)
theorem t151131_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,9,11,0,2,3] [] [] t151131 = true := by
  dsimp only [t151131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181733_ok]
  decide +kernel
def t151130 : CertTree := (.conflictDup 2 4 4 7)
theorem t151130_ok : checkTreeNode 12 85 12 [6,1,11,10,4,8,9,0,0,2,3] [] [] t151130 = true := by
  decide +kernel
def t151129 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151129_ok : checkTreeNode 12 85 12 [6,1,0,10,4,8,9,0,0,2,3] [11] [] t151129 = true := by
  decide +kernel
def t111468 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111468_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,9,8,10,2,3] [] [] t111468 = true := by
  decide +kernel
def t111467 : CertTree := (.branch false t151170 [(2,t151171),(3,t151172),(8,t151173)])
theorem t111467_ok : checkTreeNode 12 85 11 [6,1,0,0,4,10,9,8,0,2,3] [] [] t111467 = true := by
  dsimp only [t111467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151170_ok,t151171_ok,t151172_ok,t151173_ok]
  decide +kernel
def t111466 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t111466_ok : checkTreeNode 12 85 11 [6,1,0,10,4,0,9,8,0,2,3] [] [] t111466 = true := by
  decide +kernel
def t111465 : CertTree := (.conflictDup 0 3 6 8)
theorem t111465_ok : checkTreeNode 12 85 11 [6,1,10,0,4,0,9,8,0,2,3] [] [] t111465 = true := by
  decide +kernel
def t111464 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111464_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,9,8,0,2,3] [10] [] t111464 = true := by
  decide +kernel
def t111463 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t111463_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,0,8,10,2,3] [] [] t111463 = true := by
  decide +kernel
def t111462 : CertTree := (.branch false t151166 [(2,t151167),(3,t151168),(8,t151169)])
theorem t111462_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,10,8,0,2,3] [] [] t111462 = true := by
  dsimp only [t111462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151166_ok,t151167_ok,t151168_ok,t151169_ok]
  decide +kernel
def t111461 : CertTree := (.branch false t151162 [(2,t151163),(6,t151164),(8,t151165)])
theorem t111461_ok : checkTreeNode 12 85 11 [6,1,0,10,4,9,0,8,0,2,3] [] [] t111461 = true := by
  dsimp only [t111461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151162_ok,t151163_ok,t151164_ok,t151165_ok]
  decide +kernel
def t111460 : CertTree := (.advance 1 3 t151161)
theorem t111460_ok : checkTreeNode 12 85 11 [6,1,10,0,4,9,0,8,0,2,3] [] [] t111460 = true := by
  dsimp only [t111460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151161_ok]
  decide +kernel
def t111459 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111459_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,0,8,0,2,3] [10] [] t111459 = true := by
  decide +kernel
def t111458 : CertTree := (.dual 9 [(1,p 0x1544731431882c518828c2),(2,p 0x1e318c)] [])
theorem t111458_ok : checkTreeNode 12 85 11 [6,1,0,9,4,0,0,8,10,2,3] [] [] t111458 = true := by
  decide +kernel
def t111457 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t111457_ok : checkTreeNode 12 85 11 [6,1,0,9,4,0,10,8,0,2,3] [] [] t111457 = true := by
  decide +kernel
def t111456 : CertTree := (.branch false t151157 [(2,t151158),(6,t151159),(8,t151160)])
theorem t111456_ok : checkTreeNode 12 85 11 [6,1,0,9,4,10,0,8,0,2,3] [] [] t111456 = true := by
  dsimp only [t111456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151157_ok,t151158_ok,t151159_ok,t151160_ok]
  decide +kernel
def t111455 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t111455_ok : checkTreeNode 12 85 11 [6,1,10,9,4,0,0,8,0,2,3] [] [] t111455 = true := by
  decide +kernel
def t111454 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111454_ok : checkTreeNode 12 85 11 [6,1,0,9,4,0,0,8,0,2,3] [10] [] t111454 = true := by
  decide +kernel
def t111453 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t111453_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,8,9,10,2,3] [] [] t111453 = true := by
  decide +kernel
def t111452 : CertTree := (.branch false t151153 [(2,t151154),(3,t151155),(8,t151156)])
theorem t111452_ok : checkTreeNode 12 85 11 [6,1,0,0,4,10,8,9,0,2,3] [] [] t111452 = true := by
  dsimp only [t111452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151153_ok,t151154_ok,t151155_ok,t151156_ok]
  decide +kernel
def t111451 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t111451_ok : checkTreeNode 12 85 11 [6,1,0,10,4,0,8,9,0,2,3] [] [] t111451 = true := by
  decide +kernel
def t111450 : CertTree := (.conflictDup 0 3 6 8)
theorem t111450_ok : checkTreeNode 12 85 11 [6,1,10,0,4,0,8,9,0,2,3] [] [] t111450 = true := by
  decide +kernel
def t111449 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111449_ok : checkTreeNode 12 85 11 [6,1,0,0,4,0,8,9,0,2,3] [10] [] t111449 = true := by
  decide +kernel
def t111448 : CertTree := (.dual 2 [(1,p 0x842048e18c4),(1,p 0x84202108)] [])
theorem t111448_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,8,0,10,2,3] [] [] t111448 = true := by
  decide +kernel
def t111447 : CertTree := (.branch false t151149 [(2,t151150),(3,t151151),(8,t151152)])
theorem t111447_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,8,10,0,2,3] [] [] t111447 = true := by
  dsimp only [t111447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151149_ok,t151150_ok,t151151_ok,t151152_ok]
  decide +kernel
def t111446 : CertTree := (.branch false t151145 [(2,t151146),(7,t151147),(8,t151148)])
theorem t111446_ok : checkTreeNode 12 85 11 [6,1,0,10,4,9,8,0,0,2,3] [] [] t111446 = true := by
  dsimp only [t111446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151145_ok,t151146_ok,t151147_ok,t151148_ok]
  decide +kernel
def t111445 : CertTree := (.conflictDup 0 3 5 7)
theorem t111445_ok : checkTreeNode 12 85 11 [6,1,10,0,4,9,8,0,0,2,3] [] [] t111445 = true := by
  decide +kernel
def t111444 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111444_ok : checkTreeNode 12 85 11 [6,1,0,0,4,9,8,0,0,2,3] [10] [] t111444 = true := by
  decide +kernel
def t111443 : CertTree := (.conflictDup 4 6 8 10)
theorem t111443_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,0,9,10,2,3] [] [] t111443 = true := by
  decide +kernel
def t111442 : CertTree := (.branch false t151141 [(2,t151142),(3,t151143),(8,t151144)])
theorem t111442_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,10,9,0,2,3] [] [] t111442 = true := by
  dsimp only [t111442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151141_ok,t151142_ok,t151143_ok,t151144_ok]
  decide +kernel
def t111441 : CertTree := (.branch false t151137 [(2,t151138),(6,t151139),(8,t151140)])
theorem t111441_ok : checkTreeNode 12 85 11 [6,1,0,10,4,8,0,9,0,2,3] [] [] t111441 = true := by
  dsimp only [t111441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151137_ok,t151138_ok,t151139_ok,t151140_ok]
  decide +kernel
def t111440 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t111440_ok : checkTreeNode 12 85 11 [6,1,10,0,4,8,0,9,0,2,3] [] [] t111440 = true := by
  decide +kernel
def t111439 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111439_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,0,9,0,2,3] [10] [] t111439 = true := by
  decide +kernel
def t111438 : CertTree := (.conflictDup 4 6 8 10)
theorem t111438_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,9,0,10,2,3] [] [] t111438 = true := by
  decide +kernel
def t111437 : CertTree := (.branch false t151133 [(2,t151134),(3,t151135),(8,t151136)])
theorem t111437_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,9,10,0,2,3] [] [] t111437 = true := by
  dsimp only [t111437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151133_ok,t151134_ok,t151135_ok,t151136_ok]
  decide +kernel
def t111436 : CertTree := (.branch false t151129 [(2,t151130),(7,t151131),(8,t151132)])
theorem t111436_ok : checkTreeNode 12 85 11 [6,1,0,10,4,8,9,0,0,2,3] [] [] t111436 = true := by
  dsimp only [t111436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151129_ok,t151130_ok,t151131_ok,t151132_ok]
  decide +kernel
def t111435 : CertTree := (.conflictDup 0 3 5 7)
theorem t111435_ok : checkTreeNode 12 85 11 [6,1,10,0,4,8,9,0,0,2,3] [] [] t111435 = true := by
  decide +kernel
def t111434 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111434_ok : checkTreeNode 12 85 11 [6,1,0,0,4,8,9,0,0,2,3] [10] [] t111434 = true := by
  decide +kernel
def t73118 : CertTree := (.dual 33 [(2,p 0x2e890628f2c518828c2),(1,p 0x2278e628d1c318818c2),(2,p 0x2278c628b1c318818c2),(3,p 0xf34631458e18c4)] [])
theorem t73118_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,0,8,9,2,3] [] [] t73118 = true := by
  decide +kernel
def t73117 : CertTree := (.branch false t111464 [(2,t111465),(3,t111466),(5,t111467),(8,t111468)])
theorem t73117_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,9,8,0,2,3] [] [] t73117 = true := by
  dsimp only [t73117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111464_ok,t111465_ok,t111466_ok,t111467_ok,t111468_ok]
  decide +kernel
def t73116 : CertTree := (.branch false t111459 [(2,t111460),(3,t111461),(6,t111462),(8,t111463)])
theorem t73116_ok : checkTreeNode 12 85 10 [6,1,0,0,4,9,0,8,0,2,3] [] [] t73116 = true := by
  dsimp only [t73116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111459_ok,t111460_ok,t111461_ok,t111462_ok,t111463_ok]
  decide +kernel
def t73115 : CertTree := (.branch false t111454 [(2,t111455),(5,t111456),(6,t111457),(8,t111458)])
theorem t73115_ok : checkTreeNode 12 85 10 [6,1,0,9,4,0,0,8,0,2,3] [] [] t73115 = true := by
  dsimp only [t73115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111454_ok,t111455_ok,t111456_ok,t111457_ok,t111458_ok]
  decide +kernel
def t73114 : CertTree := (.dual 10003 [(435,p 0xb96941544831468a41852082902),(435,p 0xb96941144731468a41852082102),(1304,p 0x1694913463142908),(1739,p 0x1e318c)] [])
theorem t73114_ok : checkTreeNode 12 85 10 [6,1,9,0,4,0,0,8,0,2,3] [] [] t73114 = true := by
  decide +kernel
def t73113 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t73113_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,0,8,0,2,3] [9] [] t73113 = true := by
  decide +kernel
def t73112 : CertTree := (.dual 9998 [(588,p 0x5cb41c890628f2c518820c2),(588,p 0x54841c78c628b1c318818c2),(1765,p 0x421034631458e18c4)] [])
theorem t73112_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,8,0,9,2,3] [] [] t73112 = true := by
  decide +kernel
def t73111 : CertTree := (.branch false t111449 [(2,t111450),(3,t111451),(5,t111452),(8,t111453)])
theorem t73111_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,8,9,0,2,3] [] [] t73111 = true := by
  dsimp only [t73111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111449_ok,t111450_ok,t111451_ok,t111452_ok,t111453_ok]
  decide +kernel
def t73110 : CertTree := (.branch false t111444 [(2,t111445),(3,t111446),(7,t111447),(8,t111448)])
theorem t73110_ok : checkTreeNode 12 85 10 [6,1,0,0,4,9,8,0,0,2,3] [] [] t73110 = true := by
  dsimp only [t73110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111444_ok,t111445_ok,t111446_ok,t111447_ok,t111448_ok]
  decide +kernel
def t73109 : CertTree := (.dual 9999 [(238,p 0xbae5a0e448314398834618828c2),(714,p 0xbae5a0e44831439882c518828c2),(477,p 0xb90840f18c50e18c4)] [])
theorem t73109_ok : checkTreeNode 12 85 10 [6,1,0,9,4,0,8,0,0,2,3] [] [] t73109 = true := by
  decide +kernel
def t73108 : CertTree := (.dual 10000 [(769,p 0xbae4a0e44831468a41852082902),(1539,p 0xba2420e3c63142908),(769,p 0x4210)] [])
theorem t73108_ok : checkTreeNode 12 85 10 [6,1,9,0,4,0,8,0,0,2,3] [] [] t73108 = true := by
  decide +kernel
def t73107 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t73107_ok : checkTreeNode 12 85 10 [6,1,0,0,4,0,8,0,0,2,3] [9] [] t73107 = true := by
  decide +kernel
def t73106 : CertTree := (.dual 2 [(1,p 0x44739c48e18c4),(1,p 0x44739c2108)] [])
theorem t73106_ok : checkTreeNode 12 85 10 [6,1,0,0,4,8,0,0,9,2,3] [] [] t73106 = true := by
  decide +kernel
def t73105 : CertTree := (.branch false t111439 [(2,t111440),(3,t111441),(6,t111442),(8,t111443)])
theorem t73105_ok : checkTreeNode 12 85 10 [6,1,0,0,4,8,0,9,0,2,3] [] [] t73105 = true := by
  dsimp only [t73105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111439_ok,t111440_ok,t111441_ok,t111442_ok,t111443_ok]
  decide +kernel
def t73104 : CertTree := (.branch false t111434 [(2,t111435),(3,t111436),(7,t111437),(8,t111438)])
theorem t73104_ok : checkTreeNode 12 85 10 [6,1,0,0,4,8,9,0,0,2,3] [] [] t73104 = true := by
  dsimp only [t73104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111434_ok,t111435_ok,t111436_ok,t111437_ok,t111438_ok]
  decide +kernel
def t73103 : CertTree := (.dual 11 [(1,p 0xbaeb90730839439c834618828c2),(1,p 0xaa239ce)] [])
theorem t73103_ok : checkTreeNode 12 85 10 [6,1,0,9,4,8,0,0,0,2,3] [] [] t73103 = true := by
  decide +kernel
def t73102 : CertTree := (.dual 10001 [(1667,p 0x5d14473982908),(1666,p 0x1744739c2908),(3334,p 0x44739c2108)] [])
theorem t73102_ok : checkTreeNode 12 85 10 [6,1,9,0,4,8,0,0,0,2,3] [] [] t73102 = true := by
  decide +kernel
def t73101 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t73101_ok : checkTreeNode 12 85 10 [6,1,0,0,4,8,0,0,0,2,3] [9] [] t73101 = true := by
  decide +kernel
def t39480 : CertTree := (.dual 4 [(1,p 0x4d134631458e18c4),(1,p 0x44f34631458e18c4)] [])
theorem t39480_ok : checkTreeNode 12 85 9 [6,1,0,0,4,0,0,0,8,2,3] [] [] t39480 = true := by
  decide +kernel
def t39479 : CertTree := (.branch false t73113 [(2,t73114),(3,t73115),(5,t73116),(6,t73117),(8,t73118)])
theorem t39479_ok : checkTreeNode 12 85 9 [6,1,0,0,4,0,0,8,0,2,3] [] [] t39479 = true := by
  dsimp only [t39479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73113_ok,t73114_ok,t73115_ok,t73116_ok,t73117_ok,t73118_ok]
  decide +kernel
def t39478 : CertTree := (.branch false t73107 [(2,t73108),(3,t73109),(5,t73110),(7,t73111),(8,t73112)])
theorem t39478_ok : checkTreeNode 12 85 9 [6,1,0,0,4,0,8,0,0,2,3] [] [] t39478 = true := by
  dsimp only [t39478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73107_ok,t73108_ok,t73109_ok,t73110_ok,t73111_ok,t73112_ok]
  decide +kernel
def t39477 : CertTree := (.branch false t73101 [(2,t73102),(3,t73103),(6,t73104),(7,t73105),(8,t73106)])
theorem t39477_ok : checkTreeNode 12 85 9 [6,1,0,0,4,8,0,0,0,2,3] [] [] t39477 = true := by
  dsimp only [t39477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73101_ok,t73102_ok,t73103_ok,t73104_ok,t73105_ok,t73106_ok]
  decide +kernel
def t39476 : CertTree := (.dual 20 [(2,p 0x175d544831439882c518828c2),(1,p 0x5d13cd18c50e18c4),(1,p 0x9a279a318a)] [])
theorem t39476_ok : checkTreeNode 12 85 9 [6,1,0,8,4,0,0,0,0,2,3] [] [] t39476 = true := by
  decide +kernel
def t39475 : CertTree := (.dual 10000 [(3333,p 0x174513463142908),(3334,p 0x113c63182108)] [])
theorem t39475_ok : checkTreeNode 12 85 9 [6,1,8,0,4,0,0,0,0,2,3] [] [] t39475 = true := by
  decide +kernel
def t39474 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t39474_ok : checkTreeNode 12 85 9 [6,1,0,0,4,0,0,0,0,2,3] [8] [] t39474 = true := by
  decide +kernel
def t19606 : CertTree := (.branch false t39474 [(2,t39475),(3,t39476),(5,t39477),(6,t39478),(7,t39479),(8,t39480)])
theorem t19606_ok : checkTreeNode 12 85 8 [6,1,0,0,4,0,0,0,0,2,3] [] [] t19606 = true := by
  dsimp only [t19606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39474_ok,t39475_ok,t39476_ok,t39477_ok,t39478_ok,t39479_ok,t39480_ok]
  decide +kernel
def t9032 : CertTree := (.dual 10003 [(93,p 0x175d324c51e68a310b),(561,p 0x175d320c51e68a310b),(94,p 0x175d320c51e58a310b),(327,p 0x133cf1cc5163863107),(514,p 0x133cd18c5163863107),(93,p 0xf3463145863185),(94,p 0xe7385),(3271,p 0x3)] [])
theorem t9032_ok : checkTreeNode 12 85 7 [0,1,0,0,4,0,0,0,6,2,3] [] [] t9032 = true := by
  decide +kernel
def t9031 : CertTree := (.dual 10003 [(455,p 0x2e5a5055120c51a58a3109),(454,p 0x2e5a504d120c51a58a3109),(455,p 0x2e5a504d120c51a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t9031_ok : checkTreeNode 12 85 7 [0,1,0,0,4,0,0,6,0,2,3] [] [] t9031 = true := by
  decide +kernel
def t9030 : CertTree := (.dual 10000 [(106,p 0x2eb9683972cc52288e310f),(639,p 0x2eb96839120c51e58a310b),(851,p 0x2e890838f18c5163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t9030_ok : checkTreeNode 12 85 7 [0,1,0,0,4,0,6,0,0,2,3] [] [] t9030 = true := by
  decide +kernel
def t9029 : CertTree := (.dual 9997 [(161,p 0x2ebae59cc28e52278e310d),(645,p 0x2eba241cc20e51a58a3107),(323,p 0x2eba241cc1ce51a4883107),(323,p 0x174511ce6163863107),(322,p 0x1744f1ce6163863105)] [])
theorem t9029_ok : checkTreeNode 12 85 7 [0,1,0,0,4,6,0,0,0,2,3] [] [] t9029 = true := by
  decide +kernel
def t9028 : CertTree := (.dual 10003 [(81,p 0x2ebae990628731068c310d),(651,p 0x2ebae990628731068a310b),(81,p 0x2eba688e628731068a310b),(163,p 0x2eba688e62863105883109),(81,p 0x2ea9e78e62863105883109),(163,p 0x5a523cd18c50c6205),(4552,p 0x3)] [])
theorem t9028_ok : checkTreeNode 12 85 7 [0,1,0,6,4,0,0,0,0,2,3] [] [] t9028 = true := by
  decide +kernel
def t9027 : CertTree := (.dual 48 [(2,p 0x2ebae990628f18830a410b),(1,p 0x2eba688e628d1483084109),(2,p 0x2eba288e628d1083084109),(3,p 0x5d144f18c50a4207),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t9027_ok : checkTreeNode 12 85 7 [0,1,6,0,4,0,0,0,0,2,3] [] [] t9027 = true := by
  decide +kernel
def t9026 : CertTree := (.advance 0 2 t19606)
theorem t9026_ok : checkTreeNode 12 85 7 [6,1,0,0,4,0,0,0,0,2,3] [] [] t9026 = true := by
  dsimp only [t9026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19606_ok]
  decide +kernel
def t9025 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e68a310b),(1,p 0x5d74d11cc51a5883109),(2,p 0x5d74511cc51a4883109),(3,p 0x5d144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t9025_ok : checkTreeNode 12 85 7 [0,1,0,0,4,0,0,0,0,2,3] [6] [] t9025 = true := by
  decide +kernel
def t3415 : CertTree := (.branch false t9025 [(0,t9026),(2,t9027),(3,t9028),(5,t9029),(6,t9030),(7,t9031),(8,t9032)])
theorem t3415_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,0,0,0,2,3] [] [] t3415 = true := by
  dsimp only [t3415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9025_ok,t9026_ok,t9027_ok,t9028_ok,t9029_ok,t9030_ok,t9031_ok,t9032_ok]
  decide +kernel
def t1037 : CertTree := (.advance 9 11 t3415)
theorem t1037_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,0,0,0,2,3] [] [] t1037 = true := by
  dsimp only [t1037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3415_ok]
  decide +kernel
end Pure12L85
