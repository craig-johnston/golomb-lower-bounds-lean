import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202092 : CertTree := (.conflictDup 3 6 7 10)
theorem t202092_ok : checkTreeNode 12 85 15 [1,4,0,10,2,13,7,14,8,3,6] [] [] t202092 = true := by
  decide +kernel
def t202091 : CertTree := (.dual 8 [(1,p 0x5ca41c420c)] [])
theorem t202091_ok : checkTreeNode 12 85 15 [1,4,14,10,2,13,7,0,8,3,6] [] [] t202091 = true := by
  decide +kernel
def t202090 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202090_ok : checkTreeNode 12 85 15 [1,4,0,10,2,13,7,0,8,3,6] [14] [] t202090 = true := by
  decide +kernel
def t187896 : CertTree := (.conflictDup 6 8 8 11)
theorem t187896_ok : checkTreeNode 12 85 14 [1,4,12,0,2,8,13,7,11,3,6] [] [] t187896 = true := by
  decide +kernel
def t187895 : CertTree := (.conflictDup 2 5 7 11)
theorem t187895_ok : checkTreeNode 12 85 14 [1,4,12,13,2,8,0,7,11,3,6] [] [] t187895 = true := by
  decide +kernel
def t187894 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t187894_ok : checkTreeNode 12 85 14 [1,4,12,0,2,8,0,7,11,3,6] [13] [] t187894 = true := by
  decide +kernel
def t187893 : CertTree := (.conflictDup 1 3 8 10)
theorem t187893_ok : checkTreeNode 12 85 14 [1,4,12,0,2,8,11,7,13,3,6] [] [] t187893 = true := by
  decide +kernel
def t187892 : CertTree := (.dual 6 [(1,p 0x2e5a50)] [])
theorem t187892_ok : checkTreeNode 12 85 14 [1,4,12,13,2,8,11,7,0,3,6] [] [] t187892 = true := by
  decide +kernel
def t187891 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187891_ok : checkTreeNode 12 85 14 [1,4,12,0,2,8,11,7,0,3,6] [13] [] t187891 = true := by
  decide +kernel
def t187890 : CertTree := (.conflictDup 4 7 8 11)
theorem t187890_ok : checkTreeNode 12 85 14 [1,4,11,0,2,8,12,7,13,3,6] [] [] t187890 = true := by
  decide +kernel
def t187889 : CertTree := (.conflictDup 0 4 4 8)
theorem t187889_ok : checkTreeNode 12 85 14 [1,4,11,13,2,8,12,7,0,3,6] [] [] t187889 = true := by
  decide +kernel
def t187888 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187888_ok : checkTreeNode 12 85 14 [1,4,11,0,2,8,12,7,0,3,6] [13] [] t187888 = true := by
  decide +kernel
def t187887 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t187887_ok : checkTreeNode 12 85 14 [1,4,0,10,2,0,7,13,8,3,6] [] [] t187887 = true := by
  decide +kernel
def t187886 : CertTree := (.branch false t202090 [(2,t202091),(7,t202092)])
theorem t187886_ok : checkTreeNode 12 85 14 [1,4,0,10,2,13,7,0,8,3,6] [] [] t187886 = true := by
  dsimp only [t187886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202090_ok,t202091_ok,t202092_ok]
  decide +kernel
def t187885 : CertTree := (.conflictDup 1 3 8 11)
theorem t187885_ok : checkTreeNode 12 85 14 [1,4,13,10,2,0,7,0,8,3,6] [] [] t187885 = true := by
  decide +kernel
def t187884 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t187884_ok : checkTreeNode 12 85 14 [1,4,0,10,2,0,7,0,8,3,6] [13] [] t187884 = true := by
  decide +kernel
def t160604 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t160604_ok : checkTreeNode 12 85 13 [1,4,0,11,2,0,8,12,7,3,6] [] [] t160604 = true := by
  decide +kernel
def t160603 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t160603_ok : checkTreeNode 12 85 13 [1,4,0,11,2,12,8,0,7,3,6] [] [] t160603 = true := by
  decide +kernel
def t160602 : CertTree := (.conflictDup 1 3 8 11)
theorem t160602_ok : checkTreeNode 12 85 13 [1,4,12,11,2,0,8,0,7,3,6] [] [] t160602 = true := by
  decide +kernel
def t160601 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160601_ok : checkTreeNode 12 85 13 [1,4,0,11,2,0,8,0,7,3,6] [12] [] t160601 = true := by
  decide +kernel
def t160600 : CertTree := (.conflictDup 5 7 8 11)
theorem t160600_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,12,7,11,3,6] [] [] t160600 = true := by
  decide +kernel
def t160599 : CertTree := (.conflictDup 3 5 8 10)
theorem t160599_ok : checkTreeNode 12 85 13 [1,4,0,12,2,8,0,7,11,3,6] [] [] t160599 = true := by
  decide +kernel
def t160598 : CertTree := (.branch false t187894 [(3,t187895),(6,t187896)])
theorem t160598_ok : checkTreeNode 12 85 13 [1,4,12,0,2,8,0,7,11,3,6] [] [] t160598 = true := by
  dsimp only [t160598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187894_ok,t187895_ok,t187896_ok]
  decide +kernel
def t160597 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160597_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,0,7,11,3,6] [12] [] t160597 = true := by
  decide +kernel
def t160596 : CertTree := (.conflictDup 4 7 8 11)
theorem t160596_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,11,7,12,3,6] [] [] t160596 = true := by
  decide +kernel
def t160595 : CertTree := (.dual 34 [(2,p 0x172d2816938a498524a34618830c2),(1,p 0x5cb4a0524e34518828c2)] [])
theorem t160595_ok : checkTreeNode 12 85 13 [1,4,0,12,2,8,11,7,0,3,6] [] [] t160595 = true := by
  decide +kernel
def t160594 : CertTree := (.branch false t187891 [(3,t187892),(8,t187893)])
theorem t160594_ok : checkTreeNode 12 85 13 [1,4,12,0,2,8,11,7,0,3,6] [] [] t160594 = true := by
  dsimp only [t160594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187891_ok,t187892_ok,t187893_ok]
  decide +kernel
def t160593 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160593_ok : checkTreeNode 12 85 13 [1,4,0,0,2,8,11,7,0,3,6] [12] [] t160593 = true := by
  decide +kernel
def t160592 : CertTree := (.conflictDup 3 6 8 11)
theorem t160592_ok : checkTreeNode 12 85 13 [1,4,0,11,2,8,0,7,12,3,6] [] [] t160592 = true := by
  decide +kernel
def t160591 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e34518828c2),(2,p 0x4a52)] [])
theorem t160591_ok : checkTreeNode 12 85 13 [1,4,0,11,2,8,12,7,0,3,6] [] [] t160591 = true := by
  decide +kernel
def t160590 : CertTree := (.dual 9998 [(833,p 0x5cb4a0a90730839439c8),(1667,p 0xa4a439ce),(833,p 0x39ce)] [])
theorem t160590_ok : checkTreeNode 12 85 13 [1,4,12,11,2,8,0,7,0,3,6] [] [] t160590 = true := by
  decide +kernel
def t160589 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160589_ok : checkTreeNode 12 85 13 [1,4,0,11,2,8,0,7,0,3,6] [12] [] t160589 = true := by
  decide +kernel
def t160588 : CertTree := (.conflictDup 1 3 8 10)
theorem t160588_ok : checkTreeNode 12 85 13 [1,4,11,0,2,8,0,7,12,3,6] [] [] t160588 = true := by
  decide +kernel
def t160587 : CertTree := (.branch false t187888 [(3,t187889),(8,t187890)])
theorem t160587_ok : checkTreeNode 12 85 13 [1,4,11,0,2,8,12,7,0,3,6] [] [] t160587 = true := by
  dsimp only [t160587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187888_ok,t187889_ok,t187890_ok]
  decide +kernel
def t160586 : CertTree := (.dual 9998 [(833,p 0x5cb4a0a90730839439c8),(1667,p 0xa4a439ce),(833,p 0x39ce)] [])
theorem t160586_ok : checkTreeNode 12 85 13 [1,4,11,12,2,8,0,7,0,3,6] [] [] t160586 = true := by
  decide +kernel
def t160585 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160585_ok : checkTreeNode 12 85 13 [1,4,11,0,2,8,0,7,0,3,6] [12] [] t160585 = true := by
  decide +kernel
def t160584 : CertTree := (.branch false t187884 [(2,t187885),(5,t187886),(7,t187887)])
theorem t160584_ok : checkTreeNode 12 85 13 [1,4,0,10,2,0,7,0,8,3,6] [] [] t160584 = true := by
  dsimp only [t160584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187884_ok,t187885_ok,t187886_ok,t187887_ok]
  decide +kernel
def t122292 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t122292_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,8,11,7,3,6] [] [] t122292 = true := by
  decide +kernel
def t122291 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t122291_ok : checkTreeNode 12 85 12 [1,4,0,0,2,11,8,0,7,3,6] [] [] t122291 = true := by
  decide +kernel
def t122290 : CertTree := (.branch false t160601 [(2,t160602),(5,t160603),(7,t160604)])
theorem t122290_ok : checkTreeNode 12 85 12 [1,4,0,11,2,0,8,0,7,3,6] [] [] t122290 = true := by
  dsimp only [t122290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160601_ok,t160602_ok,t160603_ok,t160604_ok]
  decide +kernel
def t122289 : CertTree := (.conflictDup 0 3 8 11)
theorem t122289_ok : checkTreeNode 12 85 12 [1,4,11,0,2,0,8,0,7,3,6] [] [] t122289 = true := by
  decide +kernel
def t122288 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t122288_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,8,0,7,3,6] [11] [] t122288 = true := by
  decide +kernel
def t122287 : CertTree := (.conflictDup 4 7 8 11)
theorem t122287_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,8,7,11,3,6] [] [] t122287 = true := by
  decide +kernel
def t122286 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t122286_ok : checkTreeNode 12 85 12 [1,4,0,11,2,10,8,7,0,3,6] [] [] t122286 = true := by
  decide +kernel
def t122285 : CertTree := (.conflictDup 1 3 6 8)
theorem t122285_ok : checkTreeNode 12 85 12 [1,4,11,0,2,10,8,7,0,3,6] [] [] t122285 = true := by
  decide +kernel
def t122284 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122284_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,8,7,0,3,6] [11] [] t122284 = true := by
  decide +kernel
def t122283 : CertTree := (.branch false t160597 [(2,t160598),(3,t160599),(6,t160600)])
theorem t122283_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,0,7,11,3,6] [] [] t122283 = true := by
  dsimp only [t122283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160597_ok,t160598_ok,t160599_ok,t160600_ok]
  decide +kernel
def t122282 : CertTree := (.branch false t160593 [(2,t160594),(3,t160595),(8,t160596)])
theorem t122282_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,11,7,0,3,6] [] [] t122282 = true := by
  dsimp only [t122282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160593_ok,t160594_ok,t160595_ok,t160596_ok]
  decide +kernel
def t122281 : CertTree := (.branch false t160589 [(2,t160590),(6,t160591),(8,t160592)])
theorem t122281_ok : checkTreeNode 12 85 12 [1,4,0,11,2,8,0,7,0,3,6] [] [] t122281 = true := by
  dsimp only [t122281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160589_ok,t160590_ok,t160591_ok,t160592_ok]
  decide +kernel
def t122280 : CertTree := (.branch false t160585 [(3,t160586),(6,t160587),(8,t160588)])
theorem t122280_ok : checkTreeNode 12 85 12 [1,4,11,0,2,8,0,7,0,3,6] [] [] t122280 = true := by
  dsimp only [t122280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160585_ok,t160586_ok,t160587_ok,t160588_ok]
  decide +kernel
def t122279 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122279_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,0,7,0,3,6] [11] [] t122279 = true := by
  decide +kernel
def t122278 : CertTree := (.advance 3 5 t160584)
theorem t122278_ok : checkTreeNode 12 85 12 [1,4,0,10,2,0,7,0,8,3,6] [] [] t122278 = true := by
  dsimp only [t122278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160584_ok]
  decide +kernel
def t122277 : CertTree := (.conflictDup 4 7 7 9)
theorem t122277_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,7,8,11,3,6] [] [] t122277 = true := by
  decide +kernel
def t122276 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t122276_ok : checkTreeNode 12 85 12 [1,4,0,11,2,10,7,8,0,3,6] [] [] t122276 = true := by
  decide +kernel
def t122275 : CertTree := (.conflictDup 1 3 6 8)
theorem t122275_ok : checkTreeNode 12 85 12 [1,4,11,0,2,10,7,8,0,3,6] [] [] t122275 = true := by
  decide +kernel
def t122274 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122274_ok : checkTreeNode 12 85 12 [1,4,0,0,2,10,7,8,0,3,6] [11] [] t122274 = true := by
  decide +kernel
def t122273 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t122273_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,7,10,11,3,6] [] [] t122273 = true := by
  decide +kernel
def t122272 : CertTree := (.conflictDup 0 3 4 6)
theorem t122272_ok : checkTreeNode 12 85 12 [1,4,8,0,2,11,7,10,0,3,6] [] [] t122272 = true := by
  decide +kernel
def t122271 : CertTree := (.conflictDup 0 3 3 5)
theorem t122271_ok : checkTreeNode 12 85 12 [1,4,8,11,2,0,7,10,0,3,6] [] [] t122271 = true := by
  decide +kernel
def t122270 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122270_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,7,10,0,3,6] [11] [] t122270 = true := by
  decide +kernel
def t85325 : CertTree := (.branch false t122288 [(2,t122289),(3,t122290),(5,t122291),(7,t122292)])
theorem t85325_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,8,0,7,3,6] [] [] t85325 = true := by
  dsimp only [t85325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122288_ok,t122289_ok,t122290_ok,t122291_ok,t122292_ok]
  decide +kernel
def t85324 : CertTree := (.dual 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] [])
theorem t85324_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,8,7,10,3,6] [] [] t85324 = true := by
  decide +kernel
def t85323 : CertTree := (.branch false t122284 [(2,t122285),(3,t122286),(8,t122287)])
theorem t85323_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,8,7,0,3,6] [] [] t85323 = true := by
  dsimp only [t85323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122284_ok,t122285_ok,t122286_ok,t122287_ok]
  decide +kernel
def t85322 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85322_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,8,7,0,3,6] [] [] t85322 = true := by
  decide +kernel
def t85321 : CertTree := (.conflictDup 0 3 6 8)
theorem t85321_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,8,7,0,3,6] [] [] t85321 = true := by
  decide +kernel
def t85320 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85320_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,8,7,0,3,6] [10] [] t85320 = true := by
  decide +kernel
def t85319 : CertTree := (.branch false t122279 [(2,t122280),(3,t122281),(6,t122282),(8,t122283)])
theorem t85319_ok : checkTreeNode 12 85 11 [1,4,0,0,2,8,0,7,0,3,6] [] [] t85319 = true := by
  dsimp only [t85319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122279_ok,t122280_ok,t122281_ok,t122282_ok,t122283_ok]
  decide +kernel
def t85318 : CertTree := (.conflictDup 6 8 8 11)
theorem t85318_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,10,8,3,6] [] [] t85318 = true := by
  decide +kernel
def t85317 : CertTree := (.conflictDup 5 7 8 11)
theorem t85317_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,7,0,8,3,6] [] [] t85317 = true := by
  decide +kernel
def t85316 : CertTree := (.advance 8 10 t122278)
theorem t85316_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,7,0,8,3,6] [] [] t85316 = true := by
  dsimp only [t85316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122278_ok]
  decide +kernel
def t85315 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t85315_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,7,0,8,3,6] [] [] t85315 = true := by
  decide +kernel
def t85314 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85314_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,0,8,3,6] [10] [] t85314 = true := by
  decide +kernel
def t85313 : CertTree := (.dual 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] [])
theorem t85313_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,8,10,3,6] [] [] t85313 = true := by
  decide +kernel
def t85312 : CertTree := (.branch false t122274 [(2,t122275),(3,t122276),(8,t122277)])
theorem t85312_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,7,8,0,3,6] [] [] t85312 = true := by
  dsimp only [t85312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122274_ok,t122275_ok,t122276_ok,t122277_ok]
  decide +kernel
def t85311 : CertTree := (.dual 10002 [(968,p 0x5cb4a05a4e448314398834518828c2),(322,p 0x2a4a5034631418c6),(323,p 0x25291a318a)] [])
theorem t85311_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,7,8,0,3,6] [] [] t85311 = true := by
  decide +kernel
def t85310 : CertTree := (.conflictDup 0 3 6 8)
theorem t85310_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,7,8,0,3,6] [] [] t85310 = true := by
  decide +kernel
def t85309 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85309_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,8,0,3,6] [10] [] t85309 = true := by
  decide +kernel
def t85308 : CertTree := (.conflictDup 0 3 8 10)
theorem t85308_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,7,0,10,3,6] [] [] t85308 = true := by
  decide +kernel
def t85307 : CertTree := (.branch false t122270 [(3,t122271),(5,t122272),(8,t122273)])
theorem t85307_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,7,10,0,3,6] [] [] t85307 = true := by
  dsimp only [t85307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122270_ok,t122271_ok,t122272_ok,t122273_ok]
  decide +kernel
def t85306 : CertTree := (.conflictDup 1 3 4 6)
theorem t85306_ok : checkTreeNode 12 85 11 [1,4,8,0,2,10,7,0,0,3,6] [] [] t85306 = true := by
  decide +kernel
def t85305 : CertTree := (.conflictDup 1 3 3 5)
theorem t85305_ok : checkTreeNode 12 85 11 [1,4,8,10,2,0,7,0,0,3,6] [] [] t85305 = true := by
  decide +kernel
def t85304 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85304_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,7,0,0,3,6] [10] [] t85304 = true := by
  decide +kernel
def t49410 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49410_ok : checkTreeNode 12 85 10 [1,0,4,0,2,0,6,7,9,3,5] [] [] t49410 = true := by
  decide +kernel
def t49409 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2614929120831a3082),(277,p 0xb94940b14830e1882),(834,p 0x25290e1882)] [])
theorem t49409_ok : checkTreeNode 12 85 10 [1,0,4,0,2,9,6,7,0,3,5] [] [] t49409 = true := by
  decide +kernel
def t49408 : CertTree := (.conflictDup 2 4 6 8)
theorem t49408_ok : checkTreeNode 12 85 10 [1,0,4,9,2,0,6,7,0,3,5] [] [] t49408 = true := by
  decide +kernel
def t49407 : CertTree := (.conflictDup 1 3 6 8)
theorem t49407_ok : checkTreeNode 12 85 10 [1,9,4,0,2,0,6,7,0,3,5] [] [] t49407 = true := by
  decide +kernel
def t49406 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49406_ok : checkTreeNode 12 85 10 [1,0,4,0,2,0,6,7,0,3,5] [9] [] t49406 = true := by
  decide +kernel
def t49405 : CertTree := (.advance 8 10 t85325)
theorem t49405_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,8,0,7,3,6] [] [] t49405 = true := by
  dsimp only [t49405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85325_ok]
  decide +kernel
def t49404 : CertTree := (.branch false t85320 [(2,t85321),(3,t85322),(5,t85323),(8,t85324)])
theorem t49404_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,8,7,0,3,6] [] [] t49404 = true := by
  dsimp only [t49404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85320_ok,t85321_ok,t85322_ok,t85323_ok,t85324_ok]
  decide +kernel
def t49403 : CertTree := (.advance 4 6 t85319)
theorem t49403_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,0,7,0,3,6] [] [] t49403 = true := by
  dsimp only [t49403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85319_ok]
  decide +kernel
def t49402 : CertTree := (.branch false t85314 [(2,t85315),(3,t85316),(5,t85317),(7,t85318)])
theorem t49402_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,7,0,8,3,6] [] [] t49402 = true := by
  dsimp only [t49402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85314_ok,t85315_ok,t85316_ok,t85317_ok,t85318_ok]
  decide +kernel
def t49401 : CertTree := (.branch false t85309 [(2,t85310),(3,t85311),(5,t85312),(8,t85313)])
theorem t49401_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,7,8,0,3,6] [] [] t49401 = true := by
  dsimp only [t49401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85309_ok,t85310_ok,t85311_ok,t85312_ok,t85313_ok]
  decide +kernel
def t49400 : CertTree := (.branch false t85304 [(3,t85305),(5,t85306),(7,t85307),(8,t85308)])
theorem t49400_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,7,0,0,3,6] [] [] t49400 = true := by
  dsimp only [t49400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85304_ok,t85305_ok,t85306_ok,t85307_ok,t85308_ok]
  decide +kernel
def t25543 : CertTree := (.branch false t49406 [(1,t49407),(3,t49408),(5,t49409),(8,t49410)])
theorem t25543_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,6,7,0,3,5] [] [] t25543 = true := by
  dsimp only [t25543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49406_ok,t49407_ok,t49408_ok,t49409_ok,t49410_ok]
  decide +kernel
def t25542 : CertTree := (.dual 10002 [(417,p 0x2e990628f2c518828c2),(416,p 0x2278c628b1c318818c2),(1667,p 0x2268c628b1c318818c2),(833,p 0xf3463142908)] [])
theorem t25542_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,8,7,3,6] [] [] t25542 = true := by
  decide +kernel
def t25541 : CertTree := (.advance 9 11 t49405)
theorem t25541_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,8,0,7,3,6] [] [] t25541 = true := by
  dsimp only [t25541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49405_ok]
  decide +kernel
def t25540 : CertTree := (.conflictDup 4 6 8 10)
theorem t25540_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,0,0,7,3,6] [] [] t25540 = true := by
  decide +kernel
def t25539 : CertTree := (.conflictDup 3 5 8 10)
theorem t25539_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,0,0,7,3,6] [] [] t25539 = true := by
  decide +kernel
def t25538 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t25538_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,0,0,7,3,6] [] [] t25538 = true := by
  decide +kernel
def t25537 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25537_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,0,7,3,6] [8] [] t25537 = true := by
  decide +kernel
def t25536 : CertTree := (.dual 10002 [(417,p 0x2e990628f2c518828c2),(416,p 0x2278c628b1c318818c2),(1667,p 0x2268c628b1c318818c2),(833,p 0xf3463142908)] [])
theorem t25536_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,7,8,3,6] [] [] t25536 = true := by
  decide +kernel
def t25535 : CertTree := (.advance 9 11 t49404)
theorem t25535_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,8,7,0,3,6] [] [] t25535 = true := by
  dsimp only [t25535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49404_ok]
  decide +kernel
def t25534 : CertTree := (.advance 9 11 t49403)
theorem t25534_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,0,7,0,3,6] [] [] t25534 = true := by
  dsimp only [t25534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49403_ok]
  decide +kernel
def t25533 : CertTree := (.dual 10004 [(488,p 0xb9694174c8314398834518828c2),(488,p 0xb969415448314398834518828c2),(244,p 0xb92940f34631418c6),(121,p 0x29291a318a)] [])
theorem t25533_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,0,7,0,3,6] [] [] t25533 = true := by
  decide +kernel
def t25532 : CertTree := (.dual 10000 [(1111,p 0xb96941544831468a41852082902),(556,p 0xa4a479a318a),(555,p 0x79a318a)] [])
theorem t25532_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,0,7,0,3,6] [] [] t25532 = true := by
  decide +kernel
def t25531 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25531_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,7,0,3,6] [8] [] t25531 = true := by
  decide +kernel
def t25530 : CertTree := (.advance 9 11 t49402)
theorem t25530_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,0,8,3,6] [] [] t25530 = true := by
  dsimp only [t25530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49402_ok]
  decide +kernel
def t25529 : CertTree := (.advance 9 11 t49401)
theorem t25529_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,8,0,3,6] [] [] t25529 = true := by
  dsimp only [t25529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49401_ok]
  decide +kernel
def t25528 : CertTree := (.dual 25 [(1,p 0xbae5a0e29061482913c618830c2),(2,p 0x2e990838d1c318818c2),(2,p 0x2a890838b1c318818c2)] [])
theorem t25528_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,7,0,0,3,6] [] [] t25528 = true := by
  decide +kernel
def t25527 : CertTree := (.dual 10 [(1,p 0xbae520e448314398834518828c2),(1,p 0x548420318c)] [])
theorem t25527_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,7,0,0,3,6] [] [] t25527 = true := by
  decide +kernel
def t25526 : CertTree := (.advance 9 11 t49400)
theorem t25526_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,7,0,0,3,6] [] [] t25526 = true := by
  dsimp only [t25526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49400_ok]
  decide +kernel
def t25525 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25525_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,0,0,3,6] [8] [] t25525 = true := by
  decide +kernel
def t12549 : CertTree := (.dual 9998 [(294,p 0xbae51cc28e52279a3082),(294,p 0xbaa49cc24e51e69a3082),(294,p 0x9a239cc1ce51a38e1882),(294,p 0x99e39cc1ce51a38e1882),(883,p 0x842038a1082)] [])
theorem t12549_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,0,0,7,3,5] [] [] t12549 = true := by
  decide +kernel
def t12548 : CertTree := (.dual 10000 [(526,p 0x172d282e51cc28e52269a3082),(527,p 0x172d282239cc1ce51a58e1882),(1052,p 0x38a1082),(263,p 0xa1082)] [])
theorem t12548_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,0,7,0,3,5] [] [] t12548 = true := by
  decide +kernel
def t12547 : CertTree := (.dual 9998 [(294,p 0x175cb41c520c29052279a3082),(294,p 0x175ca41c4a0c25051e69a3082),(294,p 0x5d321071a38e1882),(294,p 0x1725081a38e1882),(883,p 0x4c842038a1082)] [])
theorem t12547_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,7,0,0,3,5] [] [] t12547 = true := by
  decide +kernel
def t12546 : CertTree := (.dual 9998 [(294,p 0x175d728e614728839079a3082),(294,p 0x175d524e612728739069a3082),(294,p 0xba688e730739438e1882),(294,p 0xba678e730739438e1882),(883,p 0x4c842038a1082)] [])
theorem t12546_ok : checkTreeNode 12 85 8 [1,0,0,7,2,4,0,0,0,3,5] [] [] t12546 = true := by
  decide +kernel
def t12545 : CertTree := (.dual 10 [(1,p 0x1755120e610728d14830e1882),(1,p 0x175511ce60e728d14830e1882),(1,p 0xa1082)] [])
theorem t12545_ok : checkTreeNode 12 85 8 [1,0,7,0,2,4,0,0,0,3,5] [] [] t12545 = true := by
  decide +kernel
def t12544 : CertTree := (.conflictDup 0 2 9 11)
theorem t12544_ok : checkTreeNode 12 85 8 [1,7,0,0,2,4,0,0,0,3,5] [] [] t12544 = true := by
  decide +kernel
def t12543 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t12543_ok : checkTreeNode 12 85 8 [1,0,0,0,2,4,0,0,0,3,5] [7] [] t12543 = true := by
  decide +kernel
def t12542 : CertTree := (.dual 9999 [(1111,p 0x2688e628d1483122082),(278,p 0x2688e628b14830e1882),(555,p 0x89e318a14840e1882)] [])
theorem t12542_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,0,6,7,3,5] [] [] t12542 = true := by
  decide +kernel
def t12541 : CertTree := (.dual 10000 [(909,p 0xb96940b49c890628d1883162882),(227,p 0xb94940949c890628b14830e1882),(455,p 0x12948f18c50e1882)] [])
theorem t12541_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,7,6,0,3,5] [] [] t12541 = true := by
  decide +kernel
def t12540 : CertTree := (.dual 10002 [(714,p 0xb96941520e610728d1883162882),(715,p 0xb96941120e610728b14830e1882),(714,p 0xa1082)] [])
theorem t12540_ok : checkTreeNode 12 85 8 [1,0,4,0,2,7,0,6,0,3,5] [] [] t12540 = true := by
  decide +kernel
def t12539 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t12539_ok : checkTreeNode 12 85 8 [1,0,4,7,2,0,0,6,0,3,5] [] [] t12539 = true := by
  decide +kernel
def t12538 : CertTree := (.conflictDup 0 2 9 11)
theorem t12538_ok : checkTreeNode 12 85 8 [1,7,4,0,2,0,0,6,0,3,5] [] [] t12538 = true := by
  decide +kernel
def t12537 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12537_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,0,6,0,3,5] [7] [] t12537 = true := by
  decide +kernel
def t12536 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12536_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,6,0,7,3,5] [] [] t12536 = true := by
  decide +kernel
def t12535 : CertTree := (.advance 9 11 t25543)
theorem t12535_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,6,7,0,3,5] [] [] t12535 = true := by
  dsimp only [t12535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25543_ok]
  decide +kernel
def t12534 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t12534_ok : checkTreeNode 12 85 8 [1,0,4,0,2,7,6,0,0,3,5] [] [] t12534 = true := by
  decide +kernel
def t12533 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t12533_ok : checkTreeNode 12 85 8 [1,0,4,7,2,0,6,0,0,3,5] [] [] t12533 = true := by
  decide +kernel
def t12532 : CertTree := (.conflictDup 0 2 9 11)
theorem t12532_ok : checkTreeNode 12 85 8 [1,7,4,0,2,0,6,0,0,3,5] [] [] t12532 = true := by
  decide +kernel
def t12531 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12531_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,6,0,0,3,5] [7] [] t12531 = true := by
  decide +kernel
def t12530 : CertTree := (.branch false t25537 [(2,t25538),(3,t25539),(5,t25540),(6,t25541),(7,t25542)])
theorem t12530_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,0,7,3,6] [] [] t12530 = true := by
  dsimp only [t12530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25537_ok,t25538_ok,t25539_ok,t25540_ok,t25541_ok,t25542_ok]
  decide +kernel
def t12529 : CertTree := (.branch false t25531 [(2,t25532),(3,t25533),(5,t25534),(6,t25535),(8,t25536)])
theorem t12529_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,7,0,3,6] [] [] t12529 = true := by
  dsimp only [t12529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25531_ok,t25532_ok,t25533_ok,t25534_ok,t25535_ok,t25536_ok]
  decide +kernel
def t12528 : CertTree := (.branch false t25525 [(2,t25526),(3,t25527),(5,t25528),(7,t25529),(8,t25530)])
theorem t12528_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,7,0,0,3,6] [] [] t12528 = true := by
  dsimp only [t12528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25525_ok,t25526_ok,t25527_ok,t25528_ok,t25529_ok,t25530_ok]
  decide +kernel
def t12527 : CertTree := (.conflictDup 4 6 9 11)
theorem t12527_ok : checkTreeNode 12 85 8 [1,4,0,0,2,7,0,0,0,3,6] [] [] t12527 = true := by
  decide +kernel
def t12526 : CertTree := (.conflictDup 3 5 9 11)
theorem t12526_ok : checkTreeNode 12 85 8 [1,4,0,7,2,0,0,0,0,3,6] [] [] t12526 = true := by
  decide +kernel
def t12525 : CertTree := (.dual 9999 [(833,p 0x175d544831468a41852082902),(834,p 0x154513c63142908),(416,p 0x1544f3463142908),(417,p 0xaa279a318a)] [])
theorem t12525_ok : checkTreeNode 12 85 8 [1,4,7,0,2,0,0,0,0,3,6] [] [] t12525 = true := by
  decide +kernel
def t12524 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t12524_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,0,0,3,6] [7] [] t12524 = true := by
  decide +kernel
def t5380 : CertTree := (.branch false t12543 [(1,t12544),(2,t12545),(3,t12546),(6,t12547),(7,t12548),(8,t12549)])
theorem t5380_ok : checkTreeNode 12 85 7 [1,0,0,0,2,4,0,0,0,3,5] [] [] t5380 = true := by
  dsimp only [t5380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12543_ok,t12544_ok,t12545_ok,t12546_ok,t12547_ok,t12548_ok,t12549_ok]
  decide +kernel
def t5379 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5379_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,0,6,3,5] [] [] t5379 = true := by
  decide +kernel
def t5378 : CertTree := (.branch false t12537 [(1,t12538),(3,t12539),(5,t12540),(6,t12541),(8,t12542)])
theorem t5378_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,6,0,3,5] [] [] t5378 = true := by
  dsimp only [t5378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12537_ok,t12538_ok,t12539_ok,t12540_ok,t12541_ok,t12542_ok]
  decide +kernel
def t5377 : CertTree := (.branch false t12531 [(1,t12532),(3,t12533),(5,t12534),(7,t12535),(8,t12536)])
theorem t5377_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,6,0,0,3,5] [] [] t5377 = true := by
  dsimp only [t5377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12531_ok,t12532_ok,t12533_ok,t12534_ok,t12535_ok,t12536_ok]
  decide +kernel
def t5376 : CertTree := (.conflictDup 4 6 9 11)
theorem t5376_ok : checkTreeNode 12 85 7 [1,0,4,0,2,6,0,0,0,3,5] [] [] t5376 = true := by
  decide +kernel
def t5375 : CertTree := (.conflictDup 3 5 9 11)
theorem t5375_ok : checkTreeNode 12 85 7 [1,0,4,6,2,0,0,0,0,3,5] [] [] t5375 = true := by
  decide +kernel
def t5374 : CertTree := (.dual 2 [(1,p 0x1544f3463142908),(1,p 0x2239ce)] [])
theorem t5374_ok : checkTreeNode 12 85 7 [1,6,4,0,2,0,0,0,0,3,5] [] [] t5374 = true := by
  decide +kernel
def t5373 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t5373_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,0,0,0,3,5] [6] [] t5373 = true := by
  decide +kernel
def t5372 : CertTree := (.branch false t12524 [(2,t12525),(3,t12526),(5,t12527),(6,t12528),(7,t12529),(8,t12530)])
theorem t5372_ok : checkTreeNode 12 85 7 [1,4,0,0,2,0,0,0,0,3,6] [] [] t5372 = true := by
  dsimp only [t5372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12524_ok,t12525_ok,t12526_ok,t12527_ok,t12528_ok,t12529_ok,t12530_ok]
  decide +kernel
def t5371 : CertTree := (.dual 10000 [(769,p 0xb96b50b5a4baa890628f2c518828c2),(257,p 0xb96b50b5a4aa278e628d1c318818c2),(256,p 0xb96b50b5a4aa278e628b1c318818c2),(513,p 0xb96b50b5a499e78c628b1c318818c2)] [])
theorem t5371_ok : checkTreeNode 12 85 7 [1,4,0,0,2,0,0,0,6,3,0] [] [] t5371 = true := by
  decide +kernel
def t5370 : CertTree := (.dual 10002 [(159,p 0xb96b5172d282ea94629134618830c2),(793,p 0xb96b5172d282a890628d2c518828c2),(318,p 0xb96b51729282278e628b1c318818c2),(635,p 0xb5ac318c)] [])
theorem t5370_ok : checkTreeNode 12 85 7 [1,4,0,0,2,0,0,6,0,3,0] [] [] t5370 = true := by
  decide +kernel
def t5369 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(834,p 0xb96b5174c841c78e628b1c318818c2)] [])
theorem t5369_ok : checkTreeNode 12 85 7 [1,4,0,0,2,0,6,0,0,3,0] [] [] t5369 = true := by
  decide +kernel
def t5368 : CertTree := (.dual 10003 [(417,p 0xb96b5175d728e614728f34618830c2),(250,p 0xb96b5175d524e610728f34618830c2),(333,p 0xb96b5175511ce60e728d1c318818c2),(333,p 0x172d6a2a88e73891c318818c2)] [])
theorem t5368_ok : checkTreeNode 12 85 7 [1,4,0,0,2,6,0,0,0,3,0] [] [] t5368 = true := by
  decide +kernel
def t5367 : CertTree := (.dual 10000 [(556,p 0xb96b5175d544831439882c518828c2),(555,p 0xb96b5175d544731439882c518828c2),(556,p 0x5cb5a8aa279a318a),(555,p 0xb5ac318c)] [])
theorem t5367_ok : checkTreeNode 12 85 7 [1,4,0,6,2,0,0,0,0,3,0] [] [] t5367 = true := by
  decide +kernel
def t5366 : CertTree := (.dual 10000 [(468,p 0xb96b5175d74c831478c41852082902),(292,p 0xb96b51755144731468a41852082902),(1345,p 0xb96b51544f3463142108),(877,p 0x2e5ad44d13c63182108),(293,p 0x5cb5a89a239ce),(877,p 0x172d6a2239ce)] [])
theorem t5366_ok : checkTreeNode 12 85 7 [1,4,6,0,2,0,0,0,0,3,0] [] [] t5366 = true := by
  decide +kernel
def t5365 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t5365_ok : checkTreeNode 12 85 7 [1,4,0,0,2,0,0,0,0,3,0] [6] [] t5365 = true := by
  decide +kernel
def t1938 : CertTree := (.advance 4 6 t5380)
theorem t1938_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,0,0,0,3,5] [] [] t1938 = true := by
  dsimp only [t1938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5380_ok]
  decide +kernel
def t1937 : CertTree := (.dual 10006 [(167,p 0xb96b50b5a4bae59cc2ce51e69a3082),(389,p 0xb96b50b5a4baa49cc24e51e69a3082),(833,p 0xb96b50b5a4a9e39cc1ce51a38e1882),(278,p 0x5cb5a85ad24cf1ce61238e1882)] [])
theorem t1937_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,0,0,5,3,0] [] [] t1937 = true := by
  decide +kernel
def t1936 : CertTree := (.dual 8 [(1,p 0xb96b5172d282649cc20e51a6922082),(2,p 0xb5ac1084)] [])
theorem t1936_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,0,5,0,3,0] [] [] t1936 = true := by
  decide +kernel
def t1935 : CertTree := (.dual 10005 [(333,p 0xb96b5175cb41c5a0c21051e7962882),(223,p 0xb96b5175cb41c520c21051e6922082),(1000,p 0x5cb5a8ba2420e21061648e1882),(555,p 0x2e5ad425291238a1082),(445,p 0x2e5ad410840a1082)] [])
theorem t1935_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,5,0,0,3,0] [] [] t1935 = true := by
  decide +kernel
def t1934 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e61072873906962882),(1,p 0x5cb5a8bae99073073945922082),(2,p 0x5cb5a8bae89073073944922082),(3,p 0x2e5ad45d144739838e1882),(1,p 0xb96b5111ce70a1082),(15,p 0x5ad6)] [])
theorem t1934_ok : checkTreeNode 12 85 6 [1,0,0,5,2,4,0,0,0,3,0] [] [] t1934 = true := by
  decide +kernel
def t1933 : CertTree := (.dual 10000 [(550,p 0xb96b5175d728e612728f1c831a3082),(207,p 0xb96b5175d320e610728d1883162882),(137,p 0x172d6a2e99e39cc10840e1882),(92,p 0x5cb5a8aa639ce10840e1882),(253,p 0x2e5ad45531ce70e1882),(137,p 0x2e5ad45511ce70e1882),(92,p 0x2e5ad44d11ce70e1882)] [])
theorem t1933_ok : checkTreeNode 12 85 6 [1,0,5,0,2,4,0,0,0,3,0] [] [] t1933 = true := by
  decide +kernel
def t1932 : CertTree := (.conflictDup 0 2 4 6)
theorem t1932_ok : checkTreeNode 12 85 6 [1,5,0,0,2,4,0,0,0,3,0] [] [] t1932 = true := by
  decide +kernel
def t1931 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc20e51e6962882),(1,p 0x172d6a2eba641cc1ce51a5922082),(2,p 0x172d6a2eba241cc1ce51a4922082),(3,p 0xb96b5174511ce61638e1882),(1,p 0x172d6a2239ce10840a1082),(15,p 0x5ad6)] [])
theorem t1931_ok : checkTreeNode 12 85 6 [1,0,0,0,2,4,0,0,0,3,0] [5] [] t1931 = true := by
  decide +kernel
def t1930 : CertTree := (.branch false t5373 [(1,t5374),(3,t5375),(5,t5376),(6,t5377),(7,t5378),(8,t5379)])
theorem t1930_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,0,0,0,3,5] [] [] t1930 = true := by
  dsimp only [t1930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5373_ok,t5374_ok,t5375_ok,t5376_ok,t5377_ok,t5378_ok,t5379_ok]
  decide +kernel
def t1929 : CertTree := (.dual 10000 [(323,p 0xb96b50b5a4bae890628d1883162882),(322,p 0xb96b50b5a4baa890628d1883162082),(323,p 0xb96b50b5a4aa288e628b14830e1882),(645,p 0xb96b50b5a49a278e628b14830e1882),(322,p 0xb96b5113cd18c50e1882)] [])
theorem t1929_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,0,0,5,3,0] [] [] t1929 = true := by
  decide +kernel
def t1928 : CertTree := (.dual 20 [(2,p 0xb96b5172d282e990628d1883162882),(1,p 0xb96b50d18c50e1882),(2,p 0x5ad6)] [])
theorem t1928_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,0,5,0,3,0] [] [] t1928 = true := by
  decide +kernel
def t1927 : CertTree := (.dual 10000 [(139,p 0xb96b5175cb41c990628f1883162882),(139,p 0xb96b5175cb41c890628f1883162882),(416,p 0xb96b5175cb41c890628d1883162882),(695,p 0xb96b5174c841c78e628b14830e1882),(417,p 0x172d6a2a890838f18c50e1882),(416,p 0x5ad6)] [])
theorem t1927_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,5,0,0,3,0] [] [] t1927 = true := by
  decide +kernel
def t1926 : CertTree := (.dual 10000 [(550,p 0xb96b5175d728e612728f1c831a3082),(207,p 0xb96b5175d320e610728d1883162882),(137,p 0x172d6a2e99e39cc10840e1882),(92,p 0x5cb5a8aa639ce10840e1882),(253,p 0x2e5ad45531ce70e1882),(137,p 0x2e5ad45511ce70e1882),(92,p 0x2e5ad44d11ce70e1882)] [])
theorem t1926_ok : checkTreeNode 12 85 6 [1,0,4,0,2,5,0,0,0,3,0] [] [] t1926 = true := by
  decide +kernel
def t1925 : CertTree := (.dual 48 [(2,p 0xb96b5175d74c8314398818c3162882),(1,p 0x5cb5a8bae9a2398a18c4122082),(2,p 0x5cb5a8bae8a2398a18c4122082),(3,p 0x2e5ad45d144f18c50e1882),(1,p 0x2e5ad444f18c60a1082),(15,p 0x5ad6)] [])
theorem t1925_ok : checkTreeNode 12 85 6 [1,0,4,5,2,0,0,0,0,3,0] [] [] t1925 = true := by
  decide +kernel
def t1924 : CertTree := (.dual 9998 [(588,p 0xb96b5175d74c831478c41852082902),(294,p 0xb96b5175d544831468c41852082902),(147,p 0x2e5ad45d144f1cc5162906),(368,p 0x5cb5a8ba279a318a),(221,p 0x5cb5a89a279a318a),(3382,p 0x5ad6)] [])
theorem t1924_ok : checkTreeNode 12 85 6 [1,5,4,0,2,0,0,0,0,3,0] [] [] t1924 = true := by
  decide +kernel
def t1923 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f1883162882),(1,p 0x172d6a2eba688e628d1483122082),(2,p 0x172d6a2eba288e628d1083122082),(3,p 0x5cb5a8ba289e318a14840e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1923_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,0,0,0,3,0] [5] [] t1923 = true := by
  decide +kernel
def t1922 : CertTree := (.branch false t5365 [(2,t5366),(3,t5367),(5,t5368),(6,t5369),(7,t5370),(8,t5371),(10,t5372)])
theorem t1922_ok : checkTreeNode 12 85 6 [1,4,0,0,2,0,0,0,0,3,0] [] [] t1922 = true := by
  dsimp only [t1922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5365_ok,t5366_ok,t5367_ok,t5368_ok,t5369_ok,t5370_ok,t5371_ok,t5372_ok]
  decide +kernel
def t540 : CertTree := (.branch false t1931 [(1,t1932),(2,t1933),(3,t1934),(6,t1935),(7,t1936),(8,t1937),(10,t1938)])
theorem t540_ok : checkTreeNode 12 85 5 [1,0,0,0,2,4,0,0,0,3,0] [] [] t540 = true := by
  dsimp only [t540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1931_ok,t1932_ok,t1933_ok,t1934_ok,t1935_ok,t1936_ok,t1937_ok,t1938_ok]
  decide +kernel
def t539 : CertTree := (.dual 10002 [(531,p 0x172d6a2ebae99062873106962882),(439,p 0x172d6a2eba688e62873106962882),(151,p 0x172d6a2ea9e68c628631048a1082),(19,p 0x5cb5a8ba679a318a18c40a1082),(15,p 0x5cb5a8aa679a318a18c40a1082),(19,p 0x5cb5a8aa279a318a18c40a1082),(351,p 0xb96b51544f18c60a1082),(195,p 0x2e5ad444f18c60a1082),(20,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t539_ok : checkTreeNode 12 85 5 [1,0,0,4,2,0,0,0,0,3,0] [] [] t539 = true := by
  decide +kernel
def t538 : CertTree := (.branch false t1923 [(1,t1924),(3,t1925),(5,t1926),(6,t1927),(7,t1928),(8,t1929),(10,t1930)])
theorem t538_ok : checkTreeNode 12 85 5 [1,0,4,0,2,0,0,0,0,3,0] [] [] t538 = true := by
  dsimp only [t538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1923_ok,t1924_ok,t1925_ok,t1926_ok,t1927_ok,t1928_ok,t1929_ok,t1930_ok]
  decide +kernel
def t537 : CertTree := (.advance 0 2 t1922)
theorem t537_ok : checkTreeNode 12 85 5 [1,4,0,0,2,0,0,0,0,3,0] [] [] t537 = true := by
  dsimp only [t537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1922_ok]
  decide +kernel
end Pure12L85
