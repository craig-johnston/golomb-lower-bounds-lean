import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211216 : CertTree := (.conflictDup 3 5 8 11)
theorem t211216_ok : checkTreeNode 12 85 20 [1,4,8,19,2,14,9,6,11,7,3] [] [] t211216 = true := by
  decide +kernel
def t211215 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211215_ok : checkTreeNode 12 85 20 [1,4,8,0,2,14,9,6,11,7,3] [19] [] t211215 = true := by
  decide +kernel
def t211131 : CertTree := (.branch false t211215 [(3,t211216)])
theorem t211131_ok : checkTreeNode 12 85 19 [1,4,8,0,2,14,9,6,11,7,3] [] [] t211131 = true := by
  dsimp only [t211131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211215_ok,t211216_ok]
  decide +kernel
def t210939 : CertTree := (.advance 8 10 t211131)
theorem t210939_ok : checkTreeNode 12 85 18 [1,4,8,0,2,14,9,6,11,7,3] [] [] t210939 = true := by
  dsimp only [t210939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211131_ok]
  decide +kernel
def t210258 : CertTree := (.advance 7 9 t210939)
theorem t210258_ok : checkTreeNode 12 85 17 [1,4,8,0,2,14,9,6,11,7,3] [] [] t210258 = true := by
  dsimp only [t210258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210939_ok]
  decide +kernel
def t208403 : CertTree := (.advance 4 6 t210258)
theorem t208403_ok : checkTreeNode 12 85 16 [1,4,8,0,2,14,9,6,11,7,3] [] [] t208403 = true := by
  dsimp only [t208403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210258_ok]
  decide +kernel
def t202157 : CertTree := (.advance 6 8 t208403)
theorem t202157_ok : checkTreeNode 12 85 15 [1,4,8,0,2,14,9,6,11,7,3] [] [] t202157 = true := by
  dsimp only [t202157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208403_ok]
  decide +kernel
def t202156 : CertTree := (.conflictDup 0 4 7 11)
theorem t202156_ok : checkTreeNode 12 85 15 [1,4,8,14,2,0,9,6,11,7,3] [] [] t202156 = true := by
  decide +kernel
def t202155 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202155_ok : checkTreeNode 12 85 15 [1,4,8,0,2,0,9,6,11,7,3] [14] [] t202155 = true := by
  decide +kernel
def t188082 : CertTree := (.branch false t202155 [(3,t202156),(5,t202157)])
theorem t188082_ok : checkTreeNode 12 85 14 [1,4,8,0,2,0,9,6,11,7,3] [] [] t188082 = true := by
  dsimp only [t188082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202155_ok,t202156_ok,t202157_ok]
  decide +kernel
def t188081 : CertTree := (.conflictDup 5 7 8 10)
theorem t188081_ok : checkTreeNode 12 85 14 [1,4,10,0,2,7,13,6,12,8,3] [] [] t188081 = true := by
  decide +kernel
def t188080 : CertTree := (.conflictDup 2 4 8 11)
theorem t188080_ok : checkTreeNode 12 85 14 [1,4,10,13,2,7,0,6,12,8,3] [] [] t188080 = true := by
  decide +kernel
def t188079 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188079_ok : checkTreeNode 12 85 14 [1,4,10,0,2,7,0,6,12,8,3] [13] [] t188079 = true := by
  decide +kernel
def t188078 : CertTree := (.conflictDup 4 7 8 10)
theorem t188078_ok : checkTreeNode 12 85 14 [1,4,10,0,2,7,12,6,13,8,3] [] [] t188078 = true := by
  decide +kernel
def t188077 : CertTree := (.conflictDup 2 5 5 8)
theorem t188077_ok : checkTreeNode 12 85 14 [1,4,10,13,2,7,12,6,0,8,3] [] [] t188077 = true := by
  decide +kernel
def t188076 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188076_ok : checkTreeNode 12 85 14 [1,4,10,0,2,7,12,6,0,8,3] [13] [] t188076 = true := by
  decide +kernel
def t160894 : CertTree := (.conflictDup 6 8 8 11)
theorem t160894_ok : checkTreeNode 12 85 13 [1,4,0,0,2,9,12,6,8,7,3] [] [] t160894 = true := by
  decide +kernel
def t160893 : CertTree := (.conflictDup 3 5 7 9)
theorem t160893_ok : checkTreeNode 12 85 13 [1,4,0,12,2,9,0,6,8,7,3] [] [] t160893 = true := by
  decide +kernel
def t160892 : CertTree := (.dual 4 [(1,p 0x4473982908),(1,p 0x739c2908)] [])
theorem t160892_ok : checkTreeNode 12 85 13 [1,4,12,0,2,9,0,6,8,7,3] [] [] t160892 = true := by
  decide +kernel
def t160891 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160891_ok : checkTreeNode 12 85 13 [1,4,0,0,2,9,0,6,8,7,3] [12] [] t160891 = true := by
  decide +kernel
def t160890 : CertTree := (.conflictDup 6 8 8 11)
theorem t160890_ok : checkTreeNode 12 85 13 [1,4,0,9,2,0,12,6,8,7,3] [] [] t160890 = true := by
  decide +kernel
def t160889 : CertTree := (.conflictDup 4 6 7 9)
theorem t160889_ok : checkTreeNode 12 85 13 [1,4,0,9,2,12,0,6,8,7,3] [] [] t160889 = true := by
  decide +kernel
def t160888 : CertTree := (.conflictDup 2 4 7 10)
theorem t160888_ok : checkTreeNode 12 85 13 [1,4,12,9,2,0,0,6,8,7,3] [] [] t160888 = true := by
  decide +kernel
def t160887 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160887_ok : checkTreeNode 12 85 13 [1,4,0,9,2,0,0,6,8,7,3] [12] [] t160887 = true := by
  decide +kernel
def t160886 : CertTree := (.conflictDup 4 7 8 10)
theorem t160886_ok : checkTreeNode 12 85 13 [1,4,0,0,2,9,8,6,12,7,3] [] [] t160886 = true := by
  decide +kernel
def t160885 : CertTree := (.conflictDup 3 5 6 8)
theorem t160885_ok : checkTreeNode 12 85 13 [1,4,0,12,2,9,8,6,0,7,3] [] [] t160885 = true := by
  decide +kernel
def t160884 : CertTree := (.conflictDup 0 3 5 7)
theorem t160884_ok : checkTreeNode 12 85 13 [1,4,12,0,2,9,8,6,0,7,3] [] [] t160884 = true := by
  decide +kernel
def t160883 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160883_ok : checkTreeNode 12 85 13 [1,4,0,0,2,9,8,6,0,7,3] [12] [] t160883 = true := by
  decide +kernel
def t160882 : CertTree := (.advance 0 3 t188082)
theorem t160882_ok : checkTreeNode 12 85 13 [1,4,8,0,2,0,9,6,11,7,3] [] [] t160882 = true := by
  dsimp only [t160882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188082_ok]
  decide +kernel
def t160881 : CertTree := (.conflictDup 4 7 8 11)
theorem t160881_ok : checkTreeNode 12 85 13 [1,4,0,0,2,7,12,6,10,8,3] [] [] t160881 = true := by
  decide +kernel
def t160880 : CertTree := (.conflictDup 3 6 8 11)
theorem t160880_ok : checkTreeNode 12 85 13 [1,4,0,12,2,7,0,6,10,8,3] [] [] t160880 = true := by
  decide +kernel
def t160879 : CertTree := (.conflictDup 1 3 7 9)
theorem t160879_ok : checkTreeNode 12 85 13 [1,4,12,0,2,7,0,6,10,8,3] [] [] t160879 = true := by
  decide +kernel
def t160878 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160878_ok : checkTreeNode 12 85 13 [1,4,0,0,2,7,0,6,10,8,3] [12] [] t160878 = true := by
  decide +kernel
def t160877 : CertTree := (.conflictDup 5 8 8 11)
theorem t160877_ok : checkTreeNode 12 85 13 [1,4,0,0,2,7,10,6,12,8,3] [] [] t160877 = true := by
  decide +kernel
def t160876 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t160876_ok : checkTreeNode 12 85 13 [1,4,0,12,2,7,10,6,0,8,3] [] [] t160876 = true := by
  decide +kernel
def t160875 : CertTree := (.conflictDup 1 3 6 8)
theorem t160875_ok : checkTreeNode 12 85 13 [1,4,12,0,2,7,10,6,0,8,3] [] [] t160875 = true := by
  decide +kernel
def t160874 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160874_ok : checkTreeNode 12 85 13 [1,4,0,0,2,7,10,6,0,8,3] [12] [] t160874 = true := by
  decide +kernel
def t160873 : CertTree := (.branch false t188079 [(3,t188080),(6,t188081)])
theorem t160873_ok : checkTreeNode 12 85 13 [1,4,10,0,2,7,0,6,12,8,3] [] [] t160873 = true := by
  dsimp only [t160873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188079_ok,t188080_ok,t188081_ok]
  decide +kernel
def t160872 : CertTree := (.branch false t188076 [(3,t188077),(8,t188078)])
theorem t160872_ok : checkTreeNode 12 85 13 [1,4,10,0,2,7,12,6,0,8,3] [] [] t160872 = true := by
  dsimp only [t160872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188076_ok,t188077_ok,t188078_ok]
  decide +kernel
def t160871 : CertTree := (.conflictDup 1 3 3 5)
theorem t160871_ok : checkTreeNode 12 85 13 [1,4,10,12,2,7,0,6,0,8,3] [] [] t160871 = true := by
  decide +kernel
def t160870 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160870_ok : checkTreeNode 12 85 13 [1,4,10,0,2,7,0,6,0,8,3] [12] [] t160870 = true := by
  decide +kernel
def t160869 : CertTree := (.conflictDup 4 7 8 11)
theorem t160869_ok : checkTreeNode 12 85 13 [1,4,11,0,2,7,12,6,8,10,3] [] [] t160869 = true := by
  decide +kernel
def t160868 : CertTree := (.conflictDup 3 6 8 11)
theorem t160868_ok : checkTreeNode 12 85 13 [1,4,11,12,2,7,0,6,8,10,3] [] [] t160868 = true := by
  decide +kernel
def t160867 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t160867_ok : checkTreeNode 12 85 13 [1,4,11,0,2,7,0,6,8,10,3] [12] [] t160867 = true := by
  decide +kernel
def t160866 : CertTree := (.conflictDup 6 8 8 10)
theorem t160866_ok : checkTreeNode 12 85 13 [1,4,0,7,2,0,12,6,10,8,3] [] [] t160866 = true := by
  decide +kernel
def t160865 : CertTree := (.conflictDup 3 6 8 11)
theorem t160865_ok : checkTreeNode 12 85 13 [1,4,0,7,2,12,0,6,10,8,3] [] [] t160865 = true := by
  decide +kernel
def t160864 : CertTree := (.conflictDup 2 5 8 11)
theorem t160864_ok : checkTreeNode 12 85 13 [1,4,12,7,2,0,0,6,10,8,3] [] [] t160864 = true := by
  decide +kernel
def t160863 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160863_ok : checkTreeNode 12 85 13 [1,4,0,7,2,0,0,6,10,8,3] [12] [] t160863 = true := by
  decide +kernel
def t122592 : CertTree := (.branch false t160891 [(2,t160892),(3,t160893),(6,t160894)])
theorem t122592_ok : checkTreeNode 12 85 12 [1,4,0,0,2,9,0,6,8,7,3] [] [] t122592 = true := by
  dsimp only [t122592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160891_ok,t160892_ok,t160893_ok,t160894_ok]
  decide +kernel
def t122591 : CertTree := (.branch false t160887 [(2,t160888),(5,t160889),(6,t160890)])
theorem t122591_ok : checkTreeNode 12 85 12 [1,4,0,9,2,0,0,6,8,7,3] [] [] t122591 = true := by
  dsimp only [t122591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160887_ok,t160888_ok,t160889_ok,t160890_ok]
  decide +kernel
def t122590 : CertTree := (.conflictDup 5 7 8 11)
theorem t122590_ok : checkTreeNode 12 85 12 [1,4,0,0,2,11,8,6,9,7,3] [] [] t122590 = true := by
  decide +kernel
def t122589 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t122589_ok : checkTreeNode 12 85 12 [1,4,0,11,2,0,8,6,9,7,3] [] [] t122589 = true := by
  decide +kernel
def t122588 : CertTree := (.conflictDup 0 3 8 10)
theorem t122588_ok : checkTreeNode 12 85 12 [1,4,11,0,2,0,8,6,9,7,3] [] [] t122588 = true := by
  decide +kernel
def t122587 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122587_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,8,6,9,7,3] [11] [] t122587 = true := by
  decide +kernel
def t122586 : CertTree := (.branch false t160883 [(2,t160884),(3,t160885),(8,t160886)])
theorem t122586_ok : checkTreeNode 12 85 12 [1,4,0,0,2,9,8,6,0,7,3] [] [] t122586 = true := by
  dsimp only [t122586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160883_ok,t160884_ok,t160885_ok,t160886_ok]
  decide +kernel
def t122585 : CertTree := (.advance 1 3 t160882)
theorem t122585_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,9,6,11,7,3] [] [] t122585 = true := by
  dsimp only [t122585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160882_ok]
  decide +kernel
def t122584 : CertTree := (.conflictDup 0 3 4 6)
theorem t122584_ok : checkTreeNode 12 85 12 [1,4,8,0,2,11,9,6,0,7,3] [] [] t122584 = true := by
  decide +kernel
def t122583 : CertTree := (.conflictDup 0 3 3 5)
theorem t122583_ok : checkTreeNode 12 85 12 [1,4,8,11,2,0,9,6,0,7,3] [] [] t122583 = true := by
  decide +kernel
def t122582 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122582_ok : checkTreeNode 12 85 12 [1,4,8,0,2,0,9,6,0,7,3] [11] [] t122582 = true := by
  decide +kernel
def t122581 : CertTree := (.conflictDup 5 7 8 11)
theorem t122581_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,11,6,7,9,3] [] [] t122581 = true := by
  decide +kernel
def t122580 : CertTree := (.conflictDup 3 5 7 9)
theorem t122580_ok : checkTreeNode 12 85 12 [1,4,0,11,2,8,0,6,7,9,3] [] [] t122580 = true := by
  decide +kernel
def t122579 : CertTree := (.conflictDup 0 3 8 10)
theorem t122579_ok : checkTreeNode 12 85 12 [1,4,11,0,2,8,0,6,7,9,3] [] [] t122579 = true := by
  decide +kernel
def t122578 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122578_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,0,6,7,9,3] [11] [] t122578 = true := by
  decide +kernel
def t122577 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t122577_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,11,6,7,9,3] [] [] t122577 = true := by
  decide +kernel
def t122576 : CertTree := (.conflictDup 4 6 7 9)
theorem t122576_ok : checkTreeNode 12 85 12 [1,4,0,8,2,11,0,6,7,9,3] [] [] t122576 = true := by
  decide +kernel
def t122575 : CertTree := (.conflictDup 2 4 8 11)
theorem t122575_ok : checkTreeNode 12 85 12 [1,4,11,8,2,0,0,6,7,9,3] [] [] t122575 = true := by
  decide +kernel
def t122574 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122574_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,0,6,7,9,3] [11] [] t122574 = true := by
  decide +kernel
def t122573 : CertTree := (.branch false t160878 [(2,t160879),(3,t160880),(6,t160881)])
theorem t122573_ok : checkTreeNode 12 85 12 [1,4,0,0,2,7,0,6,10,8,3] [] [] t122573 = true := by
  dsimp only [t122573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160878_ok,t160879_ok,t160880_ok,t160881_ok]
  decide +kernel
def t122572 : CertTree := (.branch false t160874 [(2,t160875),(3,t160876),(8,t160877)])
theorem t122572_ok : checkTreeNode 12 85 12 [1,4,0,0,2,7,10,6,0,8,3] [] [] t122572 = true := by
  dsimp only [t122572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160874_ok,t160875_ok,t160876_ok,t160877_ok]
  decide +kernel
def t122571 : CertTree := (.branch false t160870 [(3,t160871),(6,t160872),(8,t160873)])
theorem t122571_ok : checkTreeNode 12 85 12 [1,4,10,0,2,7,0,6,0,8,3] [] [] t122571 = true := by
  dsimp only [t122571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160870_ok,t160871_ok,t160872_ok,t160873_ok]
  decide +kernel
def t122570 : CertTree := (.conflictDup 5 7 8 10)
theorem t122570_ok : checkTreeNode 12 85 12 [1,4,0,0,2,7,11,6,8,10,3] [] [] t122570 = true := by
  decide +kernel
def t122569 : CertTree := (.conflictDup 3 5 9 11)
theorem t122569_ok : checkTreeNode 12 85 12 [1,4,0,11,2,7,0,6,8,10,3] [] [] t122569 = true := by
  decide +kernel
def t122568 : CertTree := (.branch false t160867 [(3,t160868),(6,t160869)])
theorem t122568_ok : checkTreeNode 12 85 12 [1,4,11,0,2,7,0,6,8,10,3] [] [] t122568 = true := by
  dsimp only [t122568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160867_ok,t160868_ok,t160869_ok]
  decide +kernel
def t122567 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122567_ok : checkTreeNode 12 85 12 [1,4,0,0,2,7,0,6,8,10,3] [11] [] t122567 = true := by
  decide +kernel
def t122566 : CertTree := (.branch false t160863 [(2,t160864),(5,t160865),(6,t160866)])
theorem t122566_ok : checkTreeNode 12 85 12 [1,4,0,7,2,0,0,6,10,8,3] [] [] t122566 = true := by
  dsimp only [t122566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160863_ok,t160864_ok,t160865_ok,t160866_ok]
  decide +kernel
def t85583 : CertTree := (.advance 4 6 t122592)
theorem t85583_ok : checkTreeNode 12 85 11 [1,4,0,0,2,9,0,6,8,7,3] [] [] t85583 = true := by
  dsimp only [t85583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122592_ok]
  decide +kernel
def t85582 : CertTree := (.advance 3 5 t122591)
theorem t85582_ok : checkTreeNode 12 85 11 [1,4,0,9,2,0,0,6,8,7,3] [] [] t85582 = true := by
  dsimp only [t85582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122591_ok]
  decide +kernel
def t85581 : CertTree := (.branch false t122587 [(2,t122588),(3,t122589),(5,t122590)])
theorem t85581_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,8,6,9,7,3] [] [] t85581 = true := by
  dsimp only [t85581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122587_ok,t122588_ok,t122589_ok,t122590_ok]
  decide +kernel
def t85580 : CertTree := (.advance 4 6 t122586)
theorem t85580_ok : checkTreeNode 12 85 11 [1,4,0,0,2,9,8,6,0,7,3] [] [] t85580 = true := by
  dsimp only [t85580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122586_ok]
  decide +kernel
def t85579 : CertTree := (.branch false t122582 [(3,t122583),(5,t122584),(8,t122585)])
theorem t85579_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,9,6,0,7,3] [] [] t85579 = true := by
  dsimp only [t85579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122582_ok,t122583_ok,t122584_ok,t122585_ok]
  decide +kernel
def t85578 : CertTree := (.branch false t122578 [(2,t122579),(3,t122580),(6,t122581)])
theorem t85578_ok : checkTreeNode 12 85 11 [1,4,0,0,2,8,0,6,7,9,3] [] [] t85578 = true := by
  dsimp only [t85578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122578_ok,t122579_ok,t122580_ok,t122581_ok]
  decide +kernel
def t85577 : CertTree := (.branch false t122574 [(2,t122575),(5,t122576),(6,t122577)])
theorem t85577_ok : checkTreeNode 12 85 11 [1,4,0,8,2,0,0,6,7,9,3] [] [] t85577 = true := by
  dsimp only [t85577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122574_ok,t122575_ok,t122576_ok,t122577_ok]
  decide +kernel
def t85576 : CertTree := (.conflictDup 5 7 8 10)
theorem t85576_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,7,6,9,8,3] [] [] t85576 = true := by
  decide +kernel
def t85575 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t85575_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,7,6,9,8,3] [] [] t85575 = true := by
  decide +kernel
def t85574 : CertTree := (.conflictDup 0 3 7 9)
theorem t85574_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,7,6,9,8,3] [] [] t85574 = true := by
  decide +kernel
def t85573 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85573_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,6,9,8,3] [10] [] t85573 = true := by
  decide +kernel
def t85572 : CertTree := (.advance 9 11 t122573)
theorem t85572_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,0,6,10,8,3] [] [] t85572 = true := by
  dsimp only [t85572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122573_ok]
  decide +kernel
def t85571 : CertTree := (.advance 9 11 t122572)
theorem t85571_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,10,6,0,8,3] [] [] t85571 = true := by
  dsimp only [t85571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122572_ok]
  decide +kernel
def t85570 : CertTree := (.dual 9997 [(588,p 0x5cb4a0b92730939441c834618830c2),(294,p 0x5cb4a0990730839439c834518828c2),(1471,p 0x4a52)] [])
theorem t85570_ok : checkTreeNode 12 85 11 [1,4,0,10,2,7,0,6,0,8,3] [] [] t85570 = true := by
  decide +kernel
def t85569 : CertTree := (.advance 9 11 t122571)
theorem t85569_ok : checkTreeNode 12 85 11 [1,4,10,0,2,7,0,6,0,8,3] [] [] t85569 = true := by
  dsimp only [t85569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122571_ok]
  decide +kernel
def t85568 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85568_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,0,6,0,8,3] [10] [] t85568 = true := by
  decide +kernel
def t85567 : CertTree := (.branch false t122567 [(2,t122568),(3,t122569),(6,t122570)])
theorem t85567_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,0,6,8,10,3] [] [] t85567 = true := by
  dsimp only [t85567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122567_ok,t122568_ok,t122569_ok,t122570_ok]
  decide +kernel
def t85566 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t85566_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,10,6,8,0,3] [] [] t85566 = true := by
  decide +kernel
def t85565 : CertTree := (.dual 33 [(2,p 0xb96a48b520b92730939441c834618830c2),(1,p 0xb96a48b520990730739439c82c518828c2)] [])
theorem t85565_ok : checkTreeNode 12 85 11 [1,4,0,10,2,7,0,6,8,0,3] [] [] t85565 = true := by
  decide +kernel
def t85564 : CertTree := (.conflictDup 1 3 7 9)
theorem t85564_ok : checkTreeNode 12 85 11 [1,4,10,0,2,7,0,6,8,0,3] [] [] t85564 = true := by
  decide +kernel
def t85563 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t85563_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,0,6,8,0,3] [10] [] t85563 = true := by
  decide +kernel
def t85562 : CertTree := (.advance 9 11 t122566)
theorem t85562_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,0,6,10,8,3] [] [] t85562 = true := by
  dsimp only [t85562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122566_ok]
  decide +kernel
def t85561 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e44831439882c518828c2),(555,p 0x5cb4a04a4e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t85561_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,10,6,0,8,3] [] [] t85561 = true := by
  decide +kernel
def t85560 : CertTree := (.dual 20 [(1,p 0x5cb4a0b90730839441c834518828c2),(1,p 0x5cb4a0a90730839439c834518828c2),(3,p 0x4a52)] [])
theorem t85560_ok : checkTreeNode 12 85 11 [1,4,0,7,2,10,0,6,0,8,3] [] [] t85560 = true := by
  decide +kernel
def t85559 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t85559_ok : checkTreeNode 12 85 11 [1,4,10,7,2,0,0,6,0,8,3] [] [] t85559 = true := by
  decide +kernel
def t85558 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t85558_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,0,6,0,8,3] [10] [] t85558 = true := by
  decide +kernel
def t49675 : CertTree := (.conflictDup 6 8 8 10)
theorem t49675_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,9,6,8,7,3] [] [] t49675 = true := by
  decide +kernel
def t49674 : CertTree := (.advance 9 11 t85583)
theorem t49674_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,0,6,8,7,3] [] [] t49674 = true := by
  dsimp only [t49674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85583_ok]
  decide +kernel
def t49673 : CertTree := (.advance 9 11 t85582)
theorem t49673_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,0,6,8,7,3] [] [] t49673 = true := by
  dsimp only [t49673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85582_ok]
  decide +kernel
def t49672 : CertTree := (.conflictDup 0 3 7 9)
theorem t49672_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,0,6,8,7,3] [] [] t49672 = true := by
  decide +kernel
def t49671 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49671_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,0,6,8,7,3] [9] [] t49671 = true := by
  decide +kernel
def t49670 : CertTree := (.advance 9 11 t85581)
theorem t49670_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,8,6,9,7,3] [] [] t49670 = true := by
  dsimp only [t49670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85581_ok]
  decide +kernel
def t49669 : CertTree := (.advance 9 11 t85580)
theorem t49669_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,8,6,0,7,3] [] [] t49669 = true := by
  dsimp only [t49669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85580_ok]
  decide +kernel
def t49668 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t49668_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,8,6,0,7,3] [] [] t49668 = true := by
  decide +kernel
def t49667 : CertTree := (.conflictDup 0 3 6 8)
theorem t49667_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,8,6,0,7,3] [] [] t49667 = true := by
  decide +kernel
def t49666 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49666_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,8,6,0,7,3] [9] [] t49666 = true := by
  decide +kernel
def t49665 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t49665_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,0,6,9,7,3] [] [] t49665 = true := by
  decide +kernel
def t49664 : CertTree := (.advance 9 11 t85579)
theorem t49664_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,9,6,0,7,3] [] [] t49664 = true := by
  dsimp only [t49664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85579_ok]
  decide +kernel
def t49663 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t49663_ok : checkTreeNode 12 85 10 [1,4,8,0,2,9,0,6,0,7,3] [] [] t49663 = true := by
  decide +kernel
def t49662 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t49662_ok : checkTreeNode 12 85 10 [1,4,8,9,2,0,0,6,0,7,3] [] [] t49662 = true := by
  decide +kernel
def t49661 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t49661_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,0,6,0,7,3] [9] [] t49661 = true := by
  decide +kernel
def t49660 : CertTree := (.conflictDup 6 8 8 10)
theorem t49660_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,9,6,7,8,3] [] [] t49660 = true := by
  decide +kernel
def t49659 : CertTree := (.conflictDup 4 6 9 11)
theorem t49659_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,0,6,7,8,3] [] [] t49659 = true := by
  decide +kernel
def t49658 : CertTree := (.conflictDup 3 5 9 11)
theorem t49658_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,0,6,7,8,3] [] [] t49658 = true := by
  decide +kernel
def t49657 : CertTree := (.conflictDup 1 3 7 9)
theorem t49657_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,0,6,7,8,3] [] [] t49657 = true := by
  decide +kernel
def t49656 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49656_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,0,6,7,8,3] [9] [] t49656 = true := by
  decide +kernel
def t49655 : CertTree := (.advance 4 6 t85578)
theorem t49655_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,0,6,7,9,3] [] [] t49655 = true := by
  dsimp only [t49655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85578_ok]
  decide +kernel
def t49654 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t49654_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,9,6,7,0,3] [] [] t49654 = true := by
  decide +kernel
def t49653 : CertTree := (.dual 9999 [(667,p 0xb96a48b520b92730939441c834618830c2),(166,p 0xb96a48b520990730839439c834618830c2),(1500,p 0x5294)] [])
theorem t49653_ok : checkTreeNode 12 85 10 [1,4,0,9,2,8,0,6,7,0,3] [] [] t49653 = true := by
  decide +kernel
def t49652 : CertTree := (.conflictDup 1 3 7 9)
theorem t49652_ok : checkTreeNode 12 85 10 [1,4,9,0,2,8,0,6,7,0,3] [] [] t49652 = true := by
  decide +kernel
def t49651 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t49651_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,0,6,7,0,3] [9] [] t49651 = true := by
  decide +kernel
def t49650 : CertTree := (.advance 3 5 t85577)
theorem t49650_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,0,6,7,9,3] [] [] t49650 = true := by
  dsimp only [t49650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85577_ok]
  decide +kernel
def t49649 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t49649_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,9,6,7,0,3] [] [] t49649 = true := by
  decide +kernel
def t49648 : CertTree := (.dual 9999 [(667,p 0xb96a48b520b92730939441c834618830c2),(166,p 0xb96a48b520990730839439c834618830c2),(1500,p 0x5294)] [])
theorem t49648_ok : checkTreeNode 12 85 10 [1,4,0,8,2,9,0,6,7,0,3] [] [] t49648 = true := by
  decide +kernel
def t49647 : CertTree := (.conflictDup 1 3 7 9)
theorem t49647_ok : checkTreeNode 12 85 10 [1,4,9,8,2,0,0,6,7,0,3] [] [] t49647 = true := by
  decide +kernel
def t49646 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t49646_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,0,6,7,0,3] [9] [] t49646 = true := by
  decide +kernel
def t49645 : CertTree := (.branch false t85573 [(2,t85574),(3,t85575),(5,t85576)])
theorem t49645_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,7,6,9,8,3] [] [] t49645 = true := by
  dsimp only [t49645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85573_ok,t85574_ok,t85575_ok,t85576_ok]
  decide +kernel
def t49644 : CertTree := (.conflictDup 4 6 9 11)
theorem t49644_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,7,6,0,8,3] [] [] t49644 = true := by
  decide +kernel
def t49643 : CertTree := (.conflictDup 3 5 9 11)
theorem t49643_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,7,6,0,8,3] [] [] t49643 = true := by
  decide +kernel
def t49642 : CertTree := (.conflictDup 1 3 6 8)
theorem t49642_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,7,6,0,8,3] [] [] t49642 = true := by
  decide +kernel
def t49641 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49641_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,7,6,0,8,3] [9] [] t49641 = true := by
  decide +kernel
def t49640 : CertTree := (.branch false t85568 [(2,t85569),(3,t85570),(6,t85571),(8,t85572)])
theorem t49640_ok : checkTreeNode 12 85 10 [1,4,0,0,2,7,0,6,0,8,3] [] [] t49640 = true := by
  dsimp only [t49640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85568_ok,t85569_ok,t85570_ok,t85571_ok,t85572_ok]
  decide +kernel
def t49639 : CertTree := (.branch false t85563 [(2,t85564),(3,t85565),(6,t85566),(9,t85567)])
theorem t49639_ok : checkTreeNode 12 85 10 [1,4,0,0,2,7,0,6,8,0,3] [] [] t49639 = true := by
  dsimp only [t49639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85563_ok,t85564_ok,t85565_ok,t85566_ok,t85567_ok]
  decide +kernel
def t49638 : CertTree := (.branch false t85558 [(2,t85559),(5,t85560),(6,t85561),(8,t85562)])
theorem t49638_ok : checkTreeNode 12 85 10 [1,4,0,7,2,0,0,6,0,8,3] [] [] t49638 = true := by
  dsimp only [t49638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85558_ok,t85559_ok,t85560_ok,t85561_ok,t85562_ok]
  decide +kernel
def t49637 : CertTree := (.conflictDup 0 3 9 11)
theorem t49637_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,0,6,8,9,3] [] [] t49637 = true := by
  decide +kernel
def t49636 : CertTree := (.dual 9 [(1,p 0xb96a48b520528e44831468a41852082902),(1,p 0x2d4a1a318a)] [])
theorem t49636_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,9,6,8,0,3] [] [] t49636 = true := by
  decide +kernel
def t49635 : CertTree := (.conflictDup 1 3 4 6)
theorem t49635_ok : checkTreeNode 12 85 10 [1,4,7,0,2,9,0,6,8,0,3] [] [] t49635 = true := by
  decide +kernel
def t49634 : CertTree := (.conflictDup 1 3 3 5)
theorem t49634_ok : checkTreeNode 12 85 10 [1,4,7,9,2,0,0,6,8,0,3] [] [] t49634 = true := by
  decide +kernel
def t49633 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t49633_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,0,6,8,0,3] [9] [] t49633 = true := by
  decide +kernel
def t49632 : CertTree := (.conflictDup 0 3 9 11)
theorem t49632_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,8,6,0,9,3] [] [] t49632 = true := by
  decide +kernel
def t49631 : CertTree := (.dual 9 [(1,p 0xb96a48b520528e44831468a41852082902),(1,p 0x2d4a1a318a)] [])
theorem t49631_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,8,6,9,0,3] [] [] t49631 = true := by
  decide +kernel
def t49630 : CertTree := (.conflictDup 1 3 4 6)
theorem t49630_ok : checkTreeNode 12 85 10 [1,4,7,0,2,9,8,6,0,0,3] [] [] t49630 = true := by
  decide +kernel
def t49629 : CertTree := (.conflictDup 1 3 3 5)
theorem t49629_ok : checkTreeNode 12 85 10 [1,4,7,9,2,0,8,6,0,0,3] [] [] t49629 = true := by
  decide +kernel
def t49628 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t49628_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,8,6,0,0,3] [9] [] t49628 = true := by
  decide +kernel
def t25685 : CertTree := (.branch false t49671 [(2,t49672),(3,t49673),(5,t49674),(6,t49675)])
theorem t25685_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,6,8,7,3] [] [] t25685 = true := by
  dsimp only [t25685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49671_ok,t49672_ok,t49673_ok,t49674_ok,t49675_ok]
  decide +kernel
def t25684 : CertTree := (.branch false t49666 [(2,t49667),(3,t49668),(5,t49669),(8,t49670)])
theorem t25684_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,8,6,0,7,3] [] [] t25684 = true := by
  dsimp only [t25684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49666_ok,t49667_ok,t49668_ok,t49669_ok,t49670_ok]
  decide +kernel
def t25683 : CertTree := (.conflictDup 4 6 9 11)
theorem t25683_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,0,6,0,7,3] [] [] t25683 = true := by
  decide +kernel
def t25682 : CertTree := (.conflictDup 3 5 9 11)
theorem t25682_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,0,6,0,7,3] [] [] t25682 = true := by
  decide +kernel
def t25681 : CertTree := (.branch false t49661 [(3,t49662),(5,t49663),(6,t49664),(8,t49665)])
theorem t25681_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,0,6,0,7,3] [] [] t25681 = true := by
  dsimp only [t25681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49661_ok,t49662_ok,t49663_ok,t49664_ok,t49665_ok]
  decide +kernel
def t25680 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25680_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,6,0,7,3] [8] [] t25680 = true := by
  decide +kernel
def t25679 : CertTree := (.branch false t49656 [(2,t49657),(3,t49658),(5,t49659),(6,t49660)])
theorem t25679_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,6,7,8,3] [] [] t25679 = true := by
  dsimp only [t25679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49656_ok,t49657_ok,t49658_ok,t49659_ok,t49660_ok]
  decide +kernel
def t25678 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25678_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,8,6,7,0,3] [] [] t25678 = true := by
  decide +kernel
def t25677 : CertTree := (.branch false t49651 [(2,t49652),(3,t49653),(6,t49654),(9,t49655)])
theorem t25677_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,0,6,7,0,3] [] [] t25677 = true := by
  dsimp only [t25677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49651_ok,t49652_ok,t49653_ok,t49654_ok,t49655_ok]
  decide +kernel
def t25676 : CertTree := (.branch false t49646 [(2,t49647),(5,t49648),(6,t49649),(9,t49650)])
theorem t25676_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,0,6,7,0,3] [] [] t25676 = true := by
  dsimp only [t25676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49646_ok,t49647_ok,t49648_ok,t49649_ok,t49650_ok]
  decide +kernel
def t25675 : CertTree := (.conflictDup 0 3 7 9)
theorem t25675_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,0,6,7,0,3] [] [] t25675 = true := by
  decide +kernel
def t25674 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t25674_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,6,7,0,3] [8] [] t25674 = true := by
  decide +kernel
def t25673 : CertTree := (.branch false t49641 [(2,t49642),(3,t49643),(5,t49644),(8,t49645)])
theorem t25673_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,6,0,8,3] [] [] t25673 = true := by
  dsimp only [t25673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49641_ok,t49642_ok,t49643_ok,t49644_ok,t49645_ok]
  decide +kernel
def t25672 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25672_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,6,8,0,3] [] [] t25672 = true := by
  decide +kernel
def t25671 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e292612929134518828c2),(2,p 0x2e992940b1c318818c2)] [])
theorem t25671_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,7,6,0,0,3] [] [] t25671 = true := by
  decide +kernel
def t25670 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t25670_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,7,6,0,0,3] [] [] t25670 = true := by
  decide +kernel
def t25669 : CertTree := (.conflictDup 0 3 6 8)
theorem t25669_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,7,6,0,0,3] [] [] t25669 = true := by
  decide +kernel
def t25668 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t25668_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,6,0,0,3] [8] [] t25668 = true := by
  decide +kernel
def t25667 : CertTree := (.advance 4 6 t49640)
theorem t25667_ok : checkTreeNode 12 85 9 [1,4,0,0,2,7,0,6,0,8,3] [] [] t25667 = true := by
  dsimp only [t25667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49640_ok]
  decide +kernel
def t25666 : CertTree := (.advance 4 6 t49639)
theorem t25666_ok : checkTreeNode 12 85 9 [1,4,0,0,2,7,0,6,8,0,3] [] [] t25666 = true := by
  dsimp only [t25666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49639_ok]
  decide +kernel
def t25665 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e292612929134518828c2),(2,p 0x2e992940b1c318818c2)] [])
theorem t25665_ok : checkTreeNode 12 85 9 [1,4,0,0,2,7,8,6,0,0,3] [] [] t25665 = true := by
  decide +kernel
def t25664 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t25664_ok : checkTreeNode 12 85 9 [1,4,0,8,2,7,0,6,0,0,3] [] [] t25664 = true := by
  decide +kernel
def t25663 : CertTree := (.dual 10001 [(357,p 0x175cb4a0b92730939478c41862083102),(536,p 0x175cb4a0990730839468c41852082902),(357,p 0x174c94a039ce),(1607,p 0x5c94a439ce)] [])
theorem t25663_ok : checkTreeNode 12 85 9 [1,4,8,0,2,7,0,6,0,0,3] [] [] t25663 = true := by
  decide +kernel
def t25662 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t25662_ok : checkTreeNode 12 85 9 [1,4,0,0,2,7,0,6,0,0,3] [8] [] t25662 = true := by
  decide +kernel
def t25661 : CertTree := (.advance 3 5 t49638)
theorem t25661_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,0,6,0,8,3] [] [] t25661 = true := by
  dsimp only [t25661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49638_ok]
  decide +kernel
def t25660 : CertTree := (.dual 10000 [(333,p 0x172d4916a4174c9314418834618830c2),(334,p 0x172d4916a41544831439882c518828c2),(333,p 0x172d4916a41344831439882c518828c2),(3000,p 0x5294)] [])
theorem t25660_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,0,6,8,0,3] [] [] t25660 = true := by
  decide +kernel
def t25659 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t25659_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,8,6,0,0,3] [] [] t25659 = true := by
  decide +kernel
def t25658 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t25658_ok : checkTreeNode 12 85 9 [1,4,0,7,2,8,0,6,0,0,3] [] [] t25658 = true := by
  decide +kernel
def t25657 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t25657_ok : checkTreeNode 12 85 9 [1,4,8,7,2,0,0,6,0,0,3] [] [] t25657 = true := by
  decide +kernel
def t25656 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t25656_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,0,6,0,0,3] [8] [] t25656 = true := by
  decide +kernel
def t25655 : CertTree := (.conflictDup 1 3 9 11)
theorem t25655_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,0,6,0,8,3] [] [] t25655 = true := by
  decide +kernel
def t25654 : CertTree := (.branch false t49633 [(3,t49634),(5,t49635),(6,t49636),(9,t49637)])
theorem t25654_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,0,6,8,0,3] [] [] t25654 = true := by
  dsimp only [t25654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49633_ok,t49634_ok,t49635_ok,t49636_ok,t49637_ok]
  decide +kernel
def t25653 : CertTree := (.branch false t49628 [(3,t49629),(5,t49630),(8,t49631),(9,t49632)])
theorem t25653_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,8,6,0,0,3] [] [] t25653 = true := by
  dsimp only [t25653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49628_ok,t49629_ok,t49630_ok,t49631_ok,t49632_ok]
  decide +kernel
def t25652 : CertTree := (.dual 10 [(1,p 0x175cb4a0990730839468a41852082902),(1,p 0x2e992940839c2108),(1,p 0x5c94a439ce)] [])
theorem t25652_ok : checkTreeNode 12 85 9 [1,4,7,0,2,8,0,6,0,0,3] [] [] t25652 = true := by
  decide +kernel
def t25651 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t25651_ok : checkTreeNode 12 85 9 [1,4,7,8,2,0,0,6,0,0,3] [] [] t25651 = true := by
  decide +kernel
def t25650 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t25650_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,0,6,0,0,3] [8] [] t25650 = true := by
  decide +kernel
def t12615 : CertTree := (.branch false t25680 [(2,t25681),(3,t25682),(5,t25683),(6,t25684),(8,t25685)])
theorem t12615_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,6,0,7,3] [] [] t12615 = true := by
  dsimp only [t12615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25680_ok,t25681_ok,t25682_ok,t25683_ok,t25684_ok,t25685_ok]
  decide +kernel
def t12614 : CertTree := (.branch false t25674 [(2,t25675),(3,t25676),(5,t25677),(6,t25678),(9,t25679)])
theorem t12614_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,6,7,0,3] [] [] t12614 = true := by
  dsimp only [t12614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25674_ok,t25675_ok,t25676_ok,t25677_ok,t25678_ok,t25679_ok]
  decide +kernel
def t12613 : CertTree := (.branch false t25668 [(2,t25669),(3,t25670),(5,t25671),(8,t25672),(9,t25673)])
theorem t12613_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,7,6,0,0,3] [] [] t12613 = true := by
  dsimp only [t12613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25668_ok,t25669_ok,t25670_ok,t25671_ok,t25672_ok,t25673_ok]
  decide +kernel
def t12612 : CertTree := (.branch false t25662 [(2,t25663),(3,t25664),(6,t25665),(8,t25666),(9,t25667)])
theorem t12612_ok : checkTreeNode 12 85 8 [1,4,0,0,2,7,0,6,0,0,3] [] [] t12612 = true := by
  dsimp only [t12612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25662_ok,t25663_ok,t25664_ok,t25665_ok,t25666_ok,t25667_ok]
  decide +kernel
def t12611 : CertTree := (.branch false t25656 [(2,t25657),(5,t25658),(6,t25659),(8,t25660),(9,t25661)])
theorem t12611_ok : checkTreeNode 12 85 8 [1,4,0,7,2,0,0,6,0,0,3] [] [] t12611 = true := by
  dsimp only [t12611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25656_ok,t25657_ok,t25658_ok,t25659_ok,t25660_ok,t25661_ok]
  decide +kernel
def t12610 : CertTree := (.branch false t25650 [(3,t25651),(5,t25652),(6,t25653),(8,t25654),(9,t25655)])
theorem t12610_ok : checkTreeNode 12 85 8 [1,4,7,0,2,0,0,6,0,0,3] [] [] t12610 = true := by
  dsimp only [t12610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25650_ok,t25651_ok,t25652_ok,t25653_ok,t25654_ok,t25655_ok]
  decide +kernel
def t12609 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t12609_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,6,0,0,3] [7] [] t12609 = true := by
  decide +kernel
def t5429 : CertTree := (.branch false t12609 [(2,t12610),(3,t12611),(5,t12612),(6,t12613),(8,t12614),(9,t12615)])
theorem t5429_ok : checkTreeNode 12 85 7 [1,4,0,0,2,0,0,6,0,0,3] [] [] t5429 = true := by
  dsimp only [t5429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12609_ok,t12610_ok,t12611_ok,t12612_ok,t12613_ok,t12614_ok,t12615_ok]
  decide +kernel
end Pure12L85
