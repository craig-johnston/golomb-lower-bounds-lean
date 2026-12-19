import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203715 : CertTree := (.conflictDup 3 6 7 10)
theorem t203715_ok : checkTreeNode 12 85 15 [1,8,0,7,4,14,6,13,10,2,3] [] [] t203715 = true := by
  decide +kernel
def t203714 : CertTree := (.conflictDup 2 5 7 10)
theorem t203714_ok : checkTreeNode 12 85 15 [1,8,14,7,4,0,6,13,10,2,3] [] [] t203714 = true := by
  decide +kernel
def t203713 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203713_ok : checkTreeNode 12 85 15 [1,8,0,7,4,0,6,13,10,2,3] [14] [] t203713 = true := by
  decide +kernel
def t203712 : CertTree := (.conflictDup 3 6 7 9)
theorem t203712_ok : checkTreeNode 12 85 15 [1,8,0,7,4,13,6,14,10,2,3] [] [] t203712 = true := by
  decide +kernel
def t203711 : CertTree := (.conflictDup 0 3 4 7)
theorem t203711_ok : checkTreeNode 12 85 15 [1,8,14,7,4,13,6,0,10,2,3] [] [] t203711 = true := by
  decide +kernel
def t203710 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203710_ok : checkTreeNode 12 85 15 [1,8,0,7,4,13,6,0,10,2,3] [14] [] t203710 = true := by
  decide +kernel
def t203709 : CertTree := (.conflictDup 0 4 7 11)
theorem t203709_ok : checkTreeNode 12 85 15 [1,8,13,7,4,0,6,14,10,2,3] [] [] t203709 = true := by
  decide +kernel
def t203708 : CertTree := (.conflictDup 2 4 5 7)
theorem t203708_ok : checkTreeNode 12 85 15 [1,8,13,7,4,14,6,0,10,2,3] [] [] t203708 = true := by
  decide +kernel
def t203707 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203707_ok : checkTreeNode 12 85 15 [1,8,13,7,4,0,6,0,10,2,3] [14] [] t203707 = true := by
  decide +kernel
def t203706 : CertTree := (.conflictDup 3 6 6 9)
theorem t203706_ok : checkTreeNode 12 85 15 [1,7,0,9,4,14,6,11,10,2,3] [] [] t203706 = true := by
  decide +kernel
def t203705 : CertTree := (.conflictDup 2 4 7 10)
theorem t203705_ok : checkTreeNode 12 85 15 [1,7,14,9,4,0,6,11,10,2,3] [] [] t203705 = true := by
  decide +kernel
def t203704 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203704_ok : checkTreeNode 12 85 15 [1,7,0,9,4,0,6,11,10,2,3] [14] [] t203704 = true := by
  decide +kernel
def t203703 : CertTree := (.conflictDup 2 5 7 9)
theorem t203703_ok : checkTreeNode 12 85 15 [1,7,11,9,4,0,6,14,10,2,3] [] [] t203703 = true := by
  decide +kernel
def t203702 : CertTree := (.conflictDup 2 4 5 7)
theorem t203702_ok : checkTreeNode 12 85 15 [1,7,11,9,4,14,6,0,10,2,3] [] [] t203702 = true := by
  decide +kernel
def t203701 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203701_ok : checkTreeNode 12 85 15 [1,7,11,9,4,0,6,0,10,2,3] [14] [] t203701 = true := by
  decide +kernel
def t203635 : CertTree := (.conflictDup 0 4 7 10)
theorem t203635_ok : checkTreeNode 12 85 15 [1,9,8,4,11,0,7,6,14,2,3] [] [] t203635 = true := by
  decide +kernel
def t203634 : CertTree := (.conflictDup 1 4 5 7)
theorem t203634_ok : checkTreeNode 12 85 15 [1,9,8,4,11,14,7,6,0,2,3] [] [] t203634 = true := by
  decide +kernel
def t203633 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t203633_ok : checkTreeNode 12 85 15 [1,9,8,4,11,0,7,6,0,2,3] [14] [] t203633 = true := by
  decide +kernel
def t191391 : CertTree := (.conflictDup 4 7 8 11)
theorem t191391_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,6,0,13,2,3] [] [] t191391 = true := by
  decide +kernel
def t191390 : CertTree := (.conflictDup 3 6 6 8)
theorem t191390_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,6,13,0,2,3] [] [] t191390 = true := by
  decide +kernel
def t191389 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t191389_ok : checkTreeNode 12 85 14 [1,9,13,7,4,8,6,0,0,2,3] [] [] t191389 = true := by
  decide +kernel
def t191388 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t191388_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,6,0,0,2,3] [13] [] t191388 = true := by
  decide +kernel
def t191387 : CertTree := (.branch false t203713 [(2,t203714),(5,t203715)])
theorem t191387_ok : checkTreeNode 12 85 14 [1,8,0,7,4,0,6,13,10,2,3] [] [] t191387 = true := by
  dsimp only [t191387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203713_ok,t203714_ok,t203715_ok]
  decide +kernel
def t191386 : CertTree := (.branch false t203710 [(2,t203711),(7,t203712)])
theorem t191386_ok : checkTreeNode 12 85 14 [1,8,0,7,4,13,6,0,10,2,3] [] [] t191386 = true := by
  dsimp only [t191386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203710_ok,t203711_ok,t203712_ok]
  decide +kernel
def t191385 : CertTree := (.branch false t203707 [(5,t203708),(7,t203709)])
theorem t191385_ok : checkTreeNode 12 85 14 [1,8,13,7,4,0,6,0,10,2,3] [] [] t191385 = true := by
  dsimp only [t191385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203707_ok,t203708_ok,t203709_ok]
  decide +kernel
def t191384 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t191384_ok : checkTreeNode 12 85 14 [1,8,0,7,4,0,6,0,10,2,3] [13] [] t191384 = true := by
  decide +kernel
def t191383 : CertTree := (.conflictDup 4 6 8 11)
theorem t191383_ok : checkTreeNode 12 85 14 [1,8,0,7,4,13,6,10,12,2,3] [] [] t191383 = true := by
  decide +kernel
def t191382 : CertTree := (.conflictDup 2 5 7 10)
theorem t191382_ok : checkTreeNode 12 85 14 [1,8,13,7,4,0,6,10,12,2,3] [] [] t191382 = true := by
  decide +kernel
def t191381 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191381_ok : checkTreeNode 12 85 14 [1,8,0,7,4,0,6,10,12,2,3] [13] [] t191381 = true := by
  decide +kernel
def t191380 : CertTree := (.conflictDup 0 4 7 11)
theorem t191380_ok : checkTreeNode 12 85 14 [1,8,12,7,4,0,6,10,13,2,3] [] [] t191380 = true := by
  decide +kernel
def t191379 : CertTree := (.conflictDup 2 4 5 7)
theorem t191379_ok : checkTreeNode 12 85 14 [1,8,12,7,4,13,6,10,0,2,3] [] [] t191379 = true := by
  decide +kernel
def t191378 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191378_ok : checkTreeNode 12 85 14 [1,8,12,7,4,0,6,10,0,2,3] [13] [] t191378 = true := by
  decide +kernel
def t191377 : CertTree := (.conflictDup 6 8 8 11)
theorem t191377_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,6,12,13,2,3] [] [] t191377 = true := by
  decide +kernel
def t191376 : CertTree := (.conflictDup 1 4 5 8)
theorem t191376_ok : checkTreeNode 12 85 14 [1,8,13,7,4,10,6,12,0,2,3] [] [] t191376 = true := by
  decide +kernel
def t191375 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191375_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,6,12,0,2,3] [13] [] t191375 = true := by
  decide +kernel
def t191374 : CertTree := (.conflictDup 2 4 7 9)
theorem t191374_ok : checkTreeNode 12 85 14 [1,7,10,12,4,0,6,13,9,2,3] [] [] t191374 = true := by
  decide +kernel
def t191373 : CertTree := (.conflictDup 1 3 4 6)
theorem t191373_ok : checkTreeNode 12 85 14 [1,7,10,12,4,13,6,0,9,2,3] [] [] t191373 = true := by
  decide +kernel
def t191372 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t191372_ok : checkTreeNode 12 85 14 [1,7,10,12,4,0,6,0,9,2,3] [13] [] t191372 = true := by
  decide +kernel
def t191371 : CertTree := (.branch false t203704 [(2,t203705),(5,t203706)])
theorem t191371_ok : checkTreeNode 12 85 14 [1,7,0,9,4,0,6,11,10,2,3] [] [] t191371 = true := by
  dsimp only [t191371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203704_ok,t203705_ok,t203706_ok]
  decide +kernel
def t191370 : CertTree := (.branch false t203701 [(5,t203702),(7,t203703)])
theorem t191370_ok : checkTreeNode 12 85 14 [1,7,11,9,4,0,6,0,10,2,3] [] [] t191370 = true := by
  dsimp only [t191370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203701_ok,t203702_ok,t203703_ok]
  decide +kernel
def t191207 : CertTree := (.branch false t203633 [(5,t203634),(8,t203635)])
theorem t191207_ok : checkTreeNode 12 85 14 [1,9,8,4,11,0,7,6,0,2,3] [] [] t191207 = true := by
  dsimp only [t191207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203633_ok,t203634_ok,t203635_ok]
  decide +kernel
def t166821 : CertTree := (.branch false t191388 [(2,t191389),(7,t191390),(8,t191391)])
theorem t166821_ok : checkTreeNode 12 85 13 [1,9,0,7,4,8,6,0,0,2,3] [] [] t166821 = true := by
  dsimp only [t166821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191388_ok,t191389_ok,t191390_ok,t191391_ok]
  decide +kernel
def t166820 : CertTree := (.branch false t191384 [(2,t191385),(5,t191386),(7,t191387)])
theorem t166820_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,6,0,10,2,3] [] [] t166820 = true := by
  dsimp only [t166820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191384_ok,t191385_ok,t191386_ok,t191387_ok]
  decide +kernel
def t166819 : CertTree := (.branch false t191381 [(2,t191382),(5,t191383)])
theorem t166819_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,6,10,12,2,3] [] [] t166819 = true := by
  dsimp only [t166819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191381_ok,t191382_ok,t191383_ok]
  decide +kernel
def t166818 : CertTree := (.conflictDup 4 6 6 8)
theorem t166818_ok : checkTreeNode 12 85 13 [1,8,0,7,4,12,6,10,0,2,3] [] [] t166818 = true := by
  decide +kernel
def t166817 : CertTree := (.branch false t191378 [(5,t191379),(8,t191380)])
theorem t166817_ok : checkTreeNode 12 85 13 [1,8,12,7,4,0,6,10,0,2,3] [] [] t166817 = true := by
  dsimp only [t166817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191378_ok,t191379_ok,t191380_ok]
  decide +kernel
def t166816 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166816_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,6,10,0,2,3] [12] [] t166816 = true := by
  decide +kernel
def t166815 : CertTree := (.conflictDup 4 6 8 10)
theorem t166815_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,6,0,12,2,3] [] [] t166815 = true := by
  decide +kernel
def t166814 : CertTree := (.branch false t191375 [(2,t191376),(8,t191377)])
theorem t166814_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,6,12,0,2,3] [] [] t166814 = true := by
  dsimp only [t166814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191375_ok,t191376_ok,t191377_ok]
  decide +kernel
def t166813 : CertTree := (.conflictDup 1 3 4 7)
theorem t166813_ok : checkTreeNode 12 85 13 [1,8,12,7,4,10,6,0,0,2,3] [] [] t166813 = true := by
  decide +kernel
def t166812 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166812_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,6,0,0,2,3] [12] [] t166812 = true := by
  decide +kernel
def t166811 : CertTree := (.conflictDup 2 4 8 11)
theorem t166811_ok : checkTreeNode 12 85 13 [1,8,10,7,4,0,6,0,12,2,3] [] [] t166811 = true := by
  decide +kernel
def t166810 : CertTree := (.conflictDup 1 3 6 8)
theorem t166810_ok : checkTreeNode 12 85 13 [1,8,10,7,4,0,6,12,0,2,3] [] [] t166810 = true := by
  decide +kernel
def t166809 : CertTree := (.conflictDup 1 3 5 7)
theorem t166809_ok : checkTreeNode 12 85 13 [1,8,10,7,4,12,6,0,0,2,3] [] [] t166809 = true := by
  decide +kernel
def t166808 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t166808_ok : checkTreeNode 12 85 13 [1,8,10,7,4,0,6,0,0,2,3] [12] [] t166808 = true := by
  decide +kernel
def t166807 : CertTree := (.conflictDup 1 3 8 11)
theorem t166807_ok : checkTreeNode 12 85 13 [1,10,7,0,4,9,6,8,12,2,3] [] [] t166807 = true := by
  decide +kernel
def t166806 : CertTree := (.conflictDup 2 5 5 8)
theorem t166806_ok : checkTreeNode 12 85 13 [1,10,7,12,4,9,6,8,0,2,3] [] [] t166806 = true := by
  decide +kernel
def t166805 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166805_ok : checkTreeNode 12 85 13 [1,10,7,0,4,9,6,8,0,2,3] [12] [] t166805 = true := by
  decide +kernel
def t166804 : CertTree := (.conflictDup 0 3 8 11)
theorem t166804_ok : checkTreeNode 12 85 13 [1,9,7,11,4,0,6,8,12,2,3] [] [] t166804 = true := by
  decide +kernel
def t166803 : CertTree := (.conflictDup 2 4 5 7)
theorem t166803_ok : checkTreeNode 12 85 13 [1,9,7,11,4,12,6,8,0,2,3] [] [] t166803 = true := by
  decide +kernel
def t166802 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166802_ok : checkTreeNode 12 85 13 [1,9,7,11,4,0,6,8,0,2,3] [12] [] t166802 = true := by
  decide +kernel
def t166801 : CertTree := (.conflictDup 4 6 6 8)
theorem t166801_ok : checkTreeNode 12 85 13 [1,7,0,0,4,12,6,10,9,2,3] [] [] t166801 = true := by
  decide +kernel
def t166800 : CertTree := (.conflictDup 3 5 6 8)
theorem t166800_ok : checkTreeNode 12 85 13 [1,7,0,12,4,0,6,10,9,2,3] [] [] t166800 = true := by
  decide +kernel
def t166799 : CertTree := (.conflictDup 1 3 7 9)
theorem t166799_ok : checkTreeNode 12 85 13 [1,7,12,0,4,0,6,10,9,2,3] [] [] t166799 = true := by
  decide +kernel
def t166798 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t166798_ok : checkTreeNode 12 85 13 [1,7,0,0,4,0,6,10,9,2,3] [12] [] t166798 = true := by
  decide +kernel
def t166797 : CertTree := (.conflictDup 0 3 6 8)
theorem t166797_ok : checkTreeNode 12 85 13 [1,7,10,0,4,0,6,12,9,2,3] [] [] t166797 = true := by
  decide +kernel
def t166796 : CertTree := (.conflictDup 0 3 5 7)
theorem t166796_ok : checkTreeNode 12 85 13 [1,7,10,0,4,12,6,0,9,2,3] [] [] t166796 = true := by
  decide +kernel
def t166795 : CertTree := (.branch false t191372 [(5,t191373),(7,t191374)])
theorem t166795_ok : checkTreeNode 12 85 13 [1,7,10,12,4,0,6,0,9,2,3] [] [] t166795 = true := by
  dsimp only [t166795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191372_ok,t191373_ok,t191374_ok]
  decide +kernel
def t166794 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t166794_ok : checkTreeNode 12 85 13 [1,7,10,0,4,0,6,0,9,2,3] [12] [] t166794 = true := by
  decide +kernel
def t166793 : CertTree := (.conflictDup 4 6 8 10)
theorem t166793_ok : checkTreeNode 12 85 13 [1,7,11,0,4,10,6,9,12,2,3] [] [] t166793 = true := by
  decide +kernel
def t166792 : CertTree := (.conflictDup 3 5 5 7)
theorem t166792_ok : checkTreeNode 12 85 13 [1,7,11,12,4,10,6,9,0,2,3] [] [] t166792 = true := by
  decide +kernel
def t166791 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166791_ok : checkTreeNode 12 85 13 [1,7,11,0,4,10,6,9,0,2,3] [12] [] t166791 = true := by
  decide +kernel
def t166790 : CertTree := (.conflictDup 4 6 8 11)
theorem t166790_ok : checkTreeNode 12 85 13 [1,7,0,10,4,12,6,9,11,2,3] [] [] t166790 = true := by
  decide +kernel
def t166789 : CertTree := (.conflictDup 2 4 7 10)
theorem t166789_ok : checkTreeNode 12 85 13 [1,7,12,10,4,0,6,9,11,2,3] [] [] t166789 = true := by
  decide +kernel
def t166788 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t166788_ok : checkTreeNode 12 85 13 [1,7,0,10,4,0,6,9,11,2,3] [12] [] t166788 = true := by
  decide +kernel
def t166787 : CertTree := (.conflictDup 3 5 8 10)
theorem t166787_ok : checkTreeNode 12 85 13 [1,7,11,10,4,0,6,9,12,2,3] [] [] t166787 = true := by
  decide +kernel
def t166786 : CertTree := (.conflictDup 1 3 5 7)
theorem t166786_ok : checkTreeNode 12 85 13 [1,7,11,10,4,12,6,9,0,2,3] [] [] t166786 = true := by
  decide +kernel
def t166785 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166785_ok : checkTreeNode 12 85 13 [1,7,11,10,4,0,6,9,0,2,3] [12] [] t166785 = true := by
  decide +kernel
def t166784 : CertTree := (.conflictDup 4 6 8 11)
theorem t166784_ok : checkTreeNode 12 85 13 [1,7,10,0,4,12,6,9,11,2,3] [] [] t166784 = true := by
  decide +kernel
def t166783 : CertTree := (.conflictDup 3 5 8 11)
theorem t166783_ok : checkTreeNode 12 85 13 [1,7,10,12,4,0,6,9,11,2,3] [] [] t166783 = true := by
  decide +kernel
def t166782 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t166782_ok : checkTreeNode 12 85 13 [1,7,10,0,4,0,6,9,11,2,3] [12] [] t166782 = true := by
  decide +kernel
def t166781 : CertTree := (.conflictDup 6 8 8 11)
theorem t166781_ok : checkTreeNode 12 85 13 [1,7,0,10,4,9,6,11,12,2,3] [] [] t166781 = true := by
  decide +kernel
def t166780 : CertTree := (.conflictDup 2 5 5 8)
theorem t166780_ok : checkTreeNode 12 85 13 [1,7,12,10,4,9,6,11,0,2,3] [] [] t166780 = true := by
  decide +kernel
def t166779 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166779_ok : checkTreeNode 12 85 13 [1,7,0,10,4,9,6,11,0,2,3] [12] [] t166779 = true := by
  decide +kernel
def t166778 : CertTree := (.advance 3 5 t191371)
theorem t166778_ok : checkTreeNode 12 85 13 [1,7,0,9,4,0,6,11,10,2,3] [] [] t166778 = true := by
  dsimp only [t166778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191371_ok]
  decide +kernel
def t166777 : CertTree := (.advance 3 5 t191370)
theorem t166777_ok : checkTreeNode 12 85 13 [1,7,11,9,4,0,6,0,10,2,3] [] [] t166777 = true := by
  dsimp only [t166777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191370_ok]
  decide +kernel
def t166776 : CertTree := (.conflictDup 5 7 8 11)
theorem t166776_ok : checkTreeNode 12 85 13 [1,7,0,9,4,11,6,10,12,2,3] [] [] t166776 = true := by
  decide +kernel
def t166775 : CertTree := (.conflictDup 2 4 4 7)
theorem t166775_ok : checkTreeNode 12 85 13 [1,7,12,9,4,11,6,10,0,2,3] [] [] t166775 = true := by
  decide +kernel
def t166774 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166774_ok : checkTreeNode 12 85 13 [1,7,0,9,4,11,6,10,0,2,3] [12] [] t166774 = true := by
  decide +kernel
def t166773 : CertTree := (.conflictDup 1 4 7 11)
theorem t166773_ok : checkTreeNode 12 85 13 [1,7,11,9,4,0,6,10,12,2,3] [] [] t166773 = true := by
  decide +kernel
def t166772 : CertTree := (.conflictDup 4 6 6 8)
theorem t166772_ok : checkTreeNode 12 85 13 [1,7,11,9,4,12,6,10,0,2,3] [] [] t166772 = true := by
  decide +kernel
def t166771 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166771_ok : checkTreeNode 12 85 13 [1,7,11,9,4,0,6,10,0,2,3] [12] [] t166771 = true := by
  decide +kernel
def t166770 : CertTree := (.conflictDup 6 8 8 11)
theorem t166770_ok : checkTreeNode 12 85 13 [1,7,0,9,4,10,6,11,12,2,3] [] [] t166770 = true := by
  decide +kernel
def t166769 : CertTree := (.conflictDup 0 3 4 7)
theorem t166769_ok : checkTreeNode 12 85 13 [1,7,12,9,4,10,6,11,0,2,3] [] [] t166769 = true := by
  decide +kernel
def t166768 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166768_ok : checkTreeNode 12 85 13 [1,7,0,9,4,10,6,11,0,2,3] [12] [] t166768 = true := by
  decide +kernel
def t166501 : CertTree := (.advance 6 8 t191207)
theorem t166501_ok : checkTreeNode 12 85 13 [1,9,8,4,11,0,7,6,0,2,3] [] [] t166501 = true := by
  dsimp only [t166501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191207_ok]
  decide +kernel
def t166500 : CertTree := (.conflictDup 5 7 8 11)
theorem t166500_ok : checkTreeNode 12 85 13 [1,8,0,4,11,10,7,6,12,2,3] [] [] t166500 = true := by
  decide +kernel
def t166499 : CertTree := (.conflictDup 0 3 4 6)
theorem t166499_ok : checkTreeNode 12 85 13 [1,8,12,4,11,10,7,6,0,2,3] [] [] t166499 = true := by
  decide +kernel
def t166498 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166498_ok : checkTreeNode 12 85 13 [1,8,0,4,11,10,7,6,0,2,3] [12] [] t166498 = true := by
  decide +kernel
def t166497 : CertTree := (.conflictDup 3 5 8 10)
theorem t166497_ok : checkTreeNode 12 85 13 [1,8,0,4,10,11,7,6,12,2,3] [] [] t166497 = true := by
  decide +kernel
def t166496 : CertTree := (.conflictDup 1 4 5 8)
theorem t166496_ok : checkTreeNode 12 85 13 [1,8,12,4,10,11,7,6,0,2,3] [] [] t166496 = true := by
  decide +kernel
def t166495 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166495_ok : checkTreeNode 12 85 13 [1,8,0,4,10,11,7,6,0,2,3] [12] [] t166495 = true := by
  decide +kernel
def t166494 : CertTree := (.conflictDup 3 5 8 10)
theorem t166494_ok : checkTreeNode 12 85 13 [1,8,11,4,10,0,7,6,12,2,3] [] [] t166494 = true := by
  decide +kernel
def t166493 : CertTree := (.conflictDup 2 5 5 8)
theorem t166493_ok : checkTreeNode 12 85 13 [1,8,11,4,10,12,7,6,0,2,3] [] [] t166493 = true := by
  decide +kernel
def t166492 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166492_ok : checkTreeNode 12 85 13 [1,8,11,4,10,0,7,6,0,2,3] [12] [] t166492 = true := by
  decide +kernel
def t166491 : CertTree := (.conflictDup 2 4 8 10)
theorem t166491_ok : checkTreeNode 12 85 13 [1,8,10,4,11,0,7,6,12,2,3] [] [] t166491 = true := by
  decide +kernel
def t166490 : CertTree := (.conflictDup 2 5 5 8)
theorem t166490_ok : checkTreeNode 12 85 13 [1,8,10,4,11,12,7,6,0,2,3] [] [] t166490 = true := by
  decide +kernel
def t166489 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166489_ok : checkTreeNode 12 85 13 [1,8,10,4,11,0,7,6,0,2,3] [12] [] t166489 = true := by
  decide +kernel
def t130925 : CertTree := (.advance 4 6 t166821)
theorem t130925_ok : checkTreeNode 12 85 12 [1,9,0,7,4,8,6,0,0,2,3] [] [] t130925 = true := by
  dsimp only [t130925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166821_ok]
  decide +kernel
def t130924 : CertTree := (.advance 8 10 t166820)
theorem t130924_ok : checkTreeNode 12 85 12 [1,8,0,7,4,0,6,0,10,2,3] [] [] t130924 = true := by
  dsimp only [t130924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166820_ok]
  decide +kernel
def t130923 : CertTree := (.branch false t166816 [(2,t166817),(5,t166818),(8,t166819)])
theorem t130923_ok : checkTreeNode 12 85 12 [1,8,0,7,4,0,6,10,0,2,3] [] [] t130923 = true := by
  dsimp only [t130923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166816_ok,t166817_ok,t166818_ok,t166819_ok]
  decide +kernel
def t130922 : CertTree := (.branch false t166812 [(2,t166813),(7,t166814),(8,t166815)])
theorem t130922_ok : checkTreeNode 12 85 12 [1,8,0,7,4,10,6,0,0,2,3] [] [] t130922 = true := by
  dsimp only [t130922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166812_ok,t166813_ok,t166814_ok,t166815_ok]
  decide +kernel
def t130921 : CertTree := (.branch false t166808 [(5,t166809),(7,t166810),(8,t166811)])
theorem t130921_ok : checkTreeNode 12 85 12 [1,8,10,7,4,0,6,0,0,2,3] [] [] t130921 = true := by
  dsimp only [t130921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166808_ok,t166809_ok,t166810_ok,t166811_ok]
  decide +kernel
def t130920 : CertTree := (.branch false t166805 [(3,t166806),(8,t166807)])
theorem t130920_ok : checkTreeNode 12 85 12 [1,10,7,0,4,9,6,8,0,2,3] [] [] t130920 = true := by
  dsimp only [t130920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166805_ok,t166806_ok,t166807_ok]
  decide +kernel
def t130919 : CertTree := (.conflictDup 1 3 8 11)
theorem t130919_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,6,8,11,2,3] [] [] t130919 = true := by
  decide +kernel
def t130918 : CertTree := (.conflictDup 0 3 5 7)
theorem t130918_ok : checkTreeNode 12 85 12 [1,9,7,0,4,11,6,8,0,2,3] [] [] t130918 = true := by
  decide +kernel
def t130917 : CertTree := (.branch false t166802 [(5,t166803),(8,t166804)])
theorem t130917_ok : checkTreeNode 12 85 12 [1,9,7,11,4,0,6,8,0,2,3] [] [] t130917 = true := by
  dsimp only [t130917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166802_ok,t166803_ok,t166804_ok]
  decide +kernel
def t130916 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130916_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,6,8,0,2,3] [11] [] t130916 = true := by
  decide +kernel
def t130915 : CertTree := (.conflictDup 1 3 8 11)
theorem t130915_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,6,0,11,2,3] [] [] t130915 = true := by
  decide +kernel
def t130914 : CertTree := (.conflictDup 0 3 6 8)
theorem t130914_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,6,11,0,2,3] [] [] t130914 = true := by
  decide +kernel
def t130913 : CertTree := (.conflictDup 2 4 4 7)
theorem t130913_ok : checkTreeNode 12 85 12 [1,9,7,11,4,8,6,0,0,2,3] [] [] t130913 = true := by
  decide +kernel
def t130912 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t130912_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,6,0,0,2,3] [11] [] t130912 = true := by
  decide +kernel
def t130911 : CertTree := (.conflictDup 0 3 8 11)
theorem t130911_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,6,0,11,2,3] [] [] t130911 = true := by
  decide +kernel
def t130910 : CertTree := (.conflictDup 2 4 6 8)
theorem t130910_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,6,11,0,2,3] [] [] t130910 = true := by
  decide +kernel
def t130909 : CertTree := (.conflictDup 2 4 5 7)
theorem t130909_ok : checkTreeNode 12 85 12 [1,8,7,10,4,11,6,0,0,2,3] [] [] t130909 = true := by
  decide +kernel
def t130908 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t130908_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,6,0,0,2,3] [11] [] t130908 = true := by
  decide +kernel
def t130907 : CertTree := (.branch false t166798 [(2,t166799),(3,t166800),(5,t166801)])
theorem t130907_ok : checkTreeNode 12 85 12 [1,7,0,0,4,0,6,10,9,2,3] [] [] t130907 = true := by
  dsimp only [t130907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166798_ok,t166799_ok,t166800_ok,t166801_ok]
  decide +kernel
def t130906 : CertTree := (.branch false t166794 [(3,t166795),(5,t166796),(7,t166797)])
theorem t130906_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,6,0,9,2,3] [] [] t130906 = true := by
  dsimp only [t130906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166794_ok,t166795_ok,t166796_ok,t166797_ok]
  decide +kernel
def t130905 : CertTree := (.conflictDup 5 7 8 11)
theorem t130905_ok : checkTreeNode 12 85 12 [1,7,0,0,4,10,6,9,11,2,3] [] [] t130905 = true := by
  decide +kernel
def t130904 : CertTree := (.conflictDup 3 5 6 8)
theorem t130904_ok : checkTreeNode 12 85 12 [1,7,0,11,4,10,6,9,0,2,3] [] [] t130904 = true := by
  decide +kernel
def t130903 : CertTree := (.branch false t166791 [(3,t166792),(8,t166793)])
theorem t130903_ok : checkTreeNode 12 85 12 [1,7,11,0,4,10,6,9,0,2,3] [] [] t130903 = true := by
  dsimp only [t130903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166791_ok,t166792_ok,t166793_ok]
  decide +kernel
def t130902 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130902_ok : checkTreeNode 12 85 12 [1,7,0,0,4,10,6,9,0,2,3] [11] [] t130902 = true := by
  decide +kernel
def t130901 : CertTree := (.branch false t166788 [(2,t166789),(5,t166790)])
theorem t130901_ok : checkTreeNode 12 85 12 [1,7,0,10,4,0,6,9,11,2,3] [] [] t130901 = true := by
  dsimp only [t130901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166788_ok,t166789_ok,t166790_ok]
  decide +kernel
def t130900 : CertTree := (.conflictDup 4 6 6 8)
theorem t130900_ok : checkTreeNode 12 85 12 [1,7,0,10,4,11,6,9,0,2,3] [] [] t130900 = true := by
  decide +kernel
def t130899 : CertTree := (.branch false t166785 [(5,t166786),(8,t166787)])
theorem t130899_ok : checkTreeNode 12 85 12 [1,7,11,10,4,0,6,9,0,2,3] [] [] t130899 = true := by
  dsimp only [t130899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166785_ok,t166786_ok,t166787_ok]
  decide +kernel
def t130898 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130898_ok : checkTreeNode 12 85 12 [1,7,0,10,4,0,6,9,0,2,3] [11] [] t130898 = true := by
  decide +kernel
def t130897 : CertTree := (.branch false t166782 [(3,t166783),(5,t166784)])
theorem t130897_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,6,9,11,2,3] [] [] t130897 = true := by
  dsimp only [t130897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166782_ok,t166783_ok,t166784_ok]
  decide +kernel
def t130896 : CertTree := (.conflictDup 4 6 6 8)
theorem t130896_ok : checkTreeNode 12 85 12 [1,7,10,0,4,11,6,9,0,2,3] [] [] t130896 = true := by
  decide +kernel
def t130895 : CertTree := (.conflictDup 3 5 6 8)
theorem t130895_ok : checkTreeNode 12 85 12 [1,7,10,11,4,0,6,9,0,2,3] [] [] t130895 = true := by
  decide +kernel
def t130894 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130894_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,6,9,0,2,3] [11] [] t130894 = true := by
  decide +kernel
def t130893 : CertTree := (.conflictDup 6 8 8 11)
theorem t130893_ok : checkTreeNode 12 85 12 [1,7,0,0,4,9,6,10,11,2,3] [] [] t130893 = true := by
  decide +kernel
def t130892 : CertTree := (.conflictDup 3 5 5 7)
theorem t130892_ok : checkTreeNode 12 85 12 [1,7,0,11,4,9,6,10,0,2,3] [] [] t130892 = true := by
  decide +kernel
def t130891 : CertTree := (.conflictDup 0 3 4 7)
theorem t130891_ok : checkTreeNode 12 85 12 [1,7,11,0,4,9,6,10,0,2,3] [] [] t130891 = true := by
  decide +kernel
def t130890 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130890_ok : checkTreeNode 12 85 12 [1,7,0,0,4,9,6,10,0,2,3] [11] [] t130890 = true := by
  decide +kernel
def t130889 : CertTree := (.conflictDup 4 6 8 10)
theorem t130889_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,6,0,11,2,3] [] [] t130889 = true := by
  decide +kernel
def t130888 : CertTree := (.branch false t166779 [(2,t166780),(8,t166781)])
theorem t130888_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,6,11,0,2,3] [] [] t130888 = true := by
  dsimp only [t130888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166779_ok,t166780_ok,t166781_ok]
  decide +kernel
def t130887 : CertTree := (.conflictDup 0 3 4 7)
theorem t130887_ok : checkTreeNode 12 85 12 [1,7,11,10,4,9,6,0,0,2,3] [] [] t130887 = true := by
  decide +kernel
def t130886 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130886_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,6,0,0,2,3] [11] [] t130886 = true := by
  decide +kernel
def t130885 : CertTree := (.conflictDup 4 6 8 10)
theorem t130885_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,6,0,11,2,3] [] [] t130885 = true := by
  decide +kernel
def t130884 : CertTree := (.conflictDup 1 3 6 8)
theorem t130884_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,6,11,0,2,3] [] [] t130884 = true := by
  decide +kernel
def t130883 : CertTree := (.conflictDup 3 5 5 7)
theorem t130883_ok : checkTreeNode 12 85 12 [1,7,10,11,4,9,6,0,0,2,3] [] [] t130883 = true := by
  decide +kernel
def t130882 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t130882_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,6,0,0,2,3] [11] [] t130882 = true := by
  decide +kernel
def t130881 : CertTree := (.advance 8 10 t166778)
theorem t130881_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,6,11,10,2,3] [] [] t130881 = true := by
  dsimp only [t130881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166778_ok]
  decide +kernel
def t130880 : CertTree := (.conflictDup 4 6 8 11)
theorem t130880_ok : checkTreeNode 12 85 12 [1,7,0,9,4,11,6,0,10,2,3] [] [] t130880 = true := by
  decide +kernel
def t130879 : CertTree := (.advance 8 10 t166777)
theorem t130879_ok : checkTreeNode 12 85 12 [1,7,11,9,4,0,6,0,10,2,3] [] [] t130879 = true := by
  dsimp only [t130879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166777_ok]
  decide +kernel
def t130878 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t130878_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,6,0,10,2,3] [11] [] t130878 = true := by
  decide +kernel
def t130877 : CertTree := (.conflictDup 6 8 8 11)
theorem t130877_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,6,10,11,2,3] [] [] t130877 = true := by
  decide +kernel
def t130876 : CertTree := (.branch false t166774 [(2,t166775),(8,t166776)])
theorem t130876_ok : checkTreeNode 12 85 12 [1,7,0,9,4,11,6,10,0,2,3] [] [] t130876 = true := by
  dsimp only [t130876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166774_ok,t166775_ok,t166776_ok]
  decide +kernel
def t130875 : CertTree := (.branch false t166771 [(5,t166772),(8,t166773)])
theorem t130875_ok : checkTreeNode 12 85 12 [1,7,11,9,4,0,6,10,0,2,3] [] [] t130875 = true := by
  dsimp only [t130875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166771_ok,t166772_ok,t166773_ok]
  decide +kernel
def t130874 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130874_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,6,10,0,2,3] [11] [] t130874 = true := by
  decide +kernel
def t130873 : CertTree := (.conflictDup 5 7 8 11)
theorem t130873_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,6,0,11,2,3] [] [] t130873 = true := by
  decide +kernel
def t130872 : CertTree := (.branch false t166768 [(2,t166769),(8,t166770)])
theorem t130872_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,6,11,0,2,3] [] [] t130872 = true := by
  dsimp only [t130872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166768_ok,t166769_ok,t166770_ok]
  decide +kernel
def t130871 : CertTree := (.conflictDup 2 4 4 7)
theorem t130871_ok : checkTreeNode 12 85 12 [1,7,11,9,4,10,6,0,0,2,3] [] [] t130871 = true := by
  decide +kernel
def t130870 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130870_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,6,0,0,2,3] [11] [] t130870 = true := by
  decide +kernel
def t130869 : CertTree := (.conflictDup 3 5 8 10)
theorem t130869_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,6,0,11,2,3] [] [] t130869 = true := by
  decide +kernel
def t130868 : CertTree := (.conflictDup 1 3 6 8)
theorem t130868_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,6,11,0,2,3] [] [] t130868 = true := by
  decide +kernel
def t130867 : CertTree := (.conflictDup 1 3 5 7)
theorem t130867_ok : checkTreeNode 12 85 12 [1,7,10,9,4,11,6,0,0,2,3] [] [] t130867 = true := by
  decide +kernel
def t130866 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t130866_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,6,0,0,2,3] [11] [] t130866 = true := by
  decide +kernel
def t130865 : CertTree := (.conflictDup 0 3 6 8)
theorem t130865_ok : checkTreeNode 12 85 12 [1,7,9,0,4,0,6,11,10,2,3] [] [] t130865 = true := by
  decide +kernel
def t130864 : CertTree := (.conflictDup 4 6 8 11)
theorem t130864_ok : checkTreeNode 12 85 12 [1,7,9,0,4,11,6,0,10,2,3] [] [] t130864 = true := by
  decide +kernel
def t130863 : CertTree := (.conflictDup 3 5 8 11)
theorem t130863_ok : checkTreeNode 12 85 12 [1,7,9,11,4,0,6,0,10,2,3] [] [] t130863 = true := by
  decide +kernel
def t130862 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t130862_ok : checkTreeNode 12 85 12 [1,7,9,0,4,0,6,0,10,2,3] [11] [] t130862 = true := by
  decide +kernel
def t130861 : CertTree := (.conflictDup 1 3 8 11)
theorem t130861_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,6,0,11,2,3] [] [] t130861 = true := by
  decide +kernel
def t130860 : CertTree := (.conflictDup 0 3 6 8)
theorem t130860_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,6,11,0,2,3] [] [] t130860 = true := by
  decide +kernel
def t130859 : CertTree := (.conflictDup 0 3 5 7)
theorem t130859_ok : checkTreeNode 12 85 12 [1,7,9,10,4,11,6,0,0,2,3] [] [] t130859 = true := by
  decide +kernel
def t130858 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t130858_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,6,0,0,2,3] [11] [] t130858 = true := by
  decide +kernel
def t130558 : CertTree := (.conflictDup 6 8 8 10)
theorem t130558_ok : checkTreeNode 12 85 12 [1,9,0,4,0,8,7,6,11,2,3] [] [] t130558 = true := by
  decide +kernel
def t130557 : CertTree := (.conflictDup 3 5 5 7)
theorem t130557_ok : checkTreeNode 12 85 12 [1,9,0,4,11,8,7,6,0,2,3] [] [] t130557 = true := by
  decide +kernel
def t130556 : CertTree := (.conflictDup 0 3 5 8)
theorem t130556_ok : checkTreeNode 12 85 12 [1,9,11,4,0,8,7,6,0,2,3] [] [] t130556 = true := by
  decide +kernel
def t130555 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130555_ok : checkTreeNode 12 85 12 [1,9,0,4,0,8,7,6,0,2,3] [11] [] t130555 = true := by
  decide +kernel
def t130554 : CertTree := (.conflictDup 6 8 8 10)
theorem t130554_ok : checkTreeNode 12 85 12 [1,9,8,4,0,0,7,6,11,2,3] [] [] t130554 = true := by
  decide +kernel
def t130553 : CertTree := (.conflictDup 0 3 5 7)
theorem t130553_ok : checkTreeNode 12 85 12 [1,9,8,4,0,11,7,6,0,2,3] [] [] t130553 = true := by
  decide +kernel
def t130552 : CertTree := (.advance 2 4 t166501)
theorem t130552_ok : checkTreeNode 12 85 12 [1,9,8,4,11,0,7,6,0,2,3] [] [] t130552 = true := by
  dsimp only [t130552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166501_ok]
  decide +kernel
def t130551 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t130551_ok : checkTreeNode 12 85 12 [1,9,8,4,0,0,7,6,0,2,3] [11] [] t130551 = true := by
  decide +kernel
def t130550 : CertTree := (.conflictDup 6 8 8 10)
theorem t130550_ok : checkTreeNode 12 85 12 [1,8,0,4,0,10,7,6,11,2,3] [] [] t130550 = true := by
  decide +kernel
def t130549 : CertTree := (.branch false t166498 [(2,t166499),(8,t166500)])
theorem t130549_ok : checkTreeNode 12 85 12 [1,8,0,4,11,10,7,6,0,2,3] [] [] t130549 = true := by
  dsimp only [t130549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166498_ok,t166499_ok,t166500_ok]
  decide +kernel
def t130548 : CertTree := (.conflictDup 1 4 5 8)
theorem t130548_ok : checkTreeNode 12 85 12 [1,8,11,4,0,10,7,6,0,2,3] [] [] t130548 = true := by
  decide +kernel
def t130547 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t130547_ok : checkTreeNode 12 85 12 [1,8,0,4,0,10,7,6,0,2,3] [11] [] t130547 = true := by
  decide +kernel
def t130546 : CertTree := (.conflictDup 6 8 8 10)
theorem t130546_ok : checkTreeNode 12 85 12 [1,8,0,4,10,0,7,6,11,2,3] [] [] t130546 = true := by
  decide +kernel
def t130545 : CertTree := (.branch false t166495 [(2,t166496),(8,t166497)])
theorem t130545_ok : checkTreeNode 12 85 12 [1,8,0,4,10,11,7,6,0,2,3] [] [] t130545 = true := by
  dsimp only [t130545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166495_ok,t166496_ok,t166497_ok]
  decide +kernel
def t130544 : CertTree := (.branch false t166492 [(5,t166493),(8,t166494)])
theorem t130544_ok : checkTreeNode 12 85 12 [1,8,11,4,10,0,7,6,0,2,3] [] [] t130544 = true := by
  dsimp only [t130544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166492_ok,t166493_ok,t166494_ok]
  decide +kernel
def t130543 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130543_ok : checkTreeNode 12 85 12 [1,8,0,4,10,0,7,6,0,2,3] [11] [] t130543 = true := by
  decide +kernel
def t130542 : CertTree := (.conflictDup 6 8 8 10)
theorem t130542_ok : checkTreeNode 12 85 12 [1,8,10,4,0,0,7,6,11,2,3] [] [] t130542 = true := by
  decide +kernel
def t130541 : CertTree := (.conflictDup 1 3 5 7)
theorem t130541_ok : checkTreeNode 12 85 12 [1,8,10,4,0,11,7,6,0,2,3] [] [] t130541 = true := by
  decide +kernel
def t130540 : CertTree := (.branch false t166489 [(5,t166490),(8,t166491)])
theorem t130540_ok : checkTreeNode 12 85 12 [1,8,10,4,11,0,7,6,0,2,3] [] [] t130540 = true := by
  dsimp only [t130540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166489_ok,t166490_ok,t166491_ok]
  decide +kernel
def t130539 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t130539_ok : checkTreeNode 12 85 12 [1,8,10,4,0,0,7,6,0,2,3] [11] [] t130539 = true := by
  decide +kernel
def t93002 : CertTree := (.advance 3 5 t130925)
theorem t93002_ok : checkTreeNode 12 85 11 [1,9,0,7,4,8,6,0,0,2,3] [] [] t93002 = true := by
  dsimp only [t93002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130925_ok]
  decide +kernel
def t93001 : CertTree := (.advance 3 5 t130924)
theorem t93001_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,6,0,10,2,3] [] [] t93001 = true := by
  dsimp only [t93001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130924_ok]
  decide +kernel
def t93000 : CertTree := (.advance 3 5 t130923)
theorem t93000_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,6,10,0,2,3] [] [] t93000 = true := by
  dsimp only [t93000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130923_ok]
  decide +kernel
def t92999 : CertTree := (.advance 3 5 t130922)
theorem t92999_ok : checkTreeNode 12 85 11 [1,8,0,7,4,10,6,0,0,2,3] [] [] t92999 = true := by
  dsimp only [t92999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130922_ok]
  decide +kernel
def t92998 : CertTree := (.advance 3 5 t130921)
theorem t92998_ok : checkTreeNode 12 85 11 [1,8,10,7,4,0,6,0,0,2,3] [] [] t92998 = true := by
  dsimp only [t92998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130921_ok]
  decide +kernel
def t92997 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t92997_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,6,0,0,2,3] [10] [] t92997 = true := by
  decide +kernel
def t92996 : CertTree := (.conflictDup 5 7 8 11)
theorem t92996_ok : checkTreeNode 12 85 11 [1,0,7,0,4,9,6,8,10,2,3] [] [] t92996 = true := by
  decide +kernel
def t92995 : CertTree := (.conflictDup 3 5 6 8)
theorem t92995_ok : checkTreeNode 12 85 11 [1,0,7,10,4,9,6,8,0,2,3] [] [] t92995 = true := by
  decide +kernel
def t92994 : CertTree := (.advance 0 2 t130920)
theorem t92994_ok : checkTreeNode 12 85 11 [1,10,7,0,4,9,6,8,0,2,3] [] [] t92994 = true := by
  dsimp only [t92994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130920_ok]
  decide +kernel
def t92993 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92993_ok : checkTreeNode 12 85 11 [1,0,7,0,4,9,6,8,0,2,3] [10] [] t92993 = true := by
  decide +kernel
def t92992 : CertTree := (.branch false t130916 [(3,t130917),(5,t130918),(8,t130919)])
theorem t92992_ok : checkTreeNode 12 85 11 [1,9,7,0,4,0,6,8,0,2,3] [] [] t92992 = true := by
  dsimp only [t92992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130916_ok,t130917_ok,t130918_ok,t130919_ok]
  decide +kernel
def t92991 : CertTree := (.conflictDup 6 8 8 11)
theorem t92991_ok : checkTreeNode 12 85 11 [1,0,7,0,4,8,6,9,10,2,3] [] [] t92991 = true := by
  decide +kernel
def t92990 : CertTree := (.conflictDup 3 5 5 7)
theorem t92990_ok : checkTreeNode 12 85 11 [1,0,7,10,4,8,6,9,0,2,3] [] [] t92990 = true := by
  decide +kernel
def t92989 : CertTree := (.conflictDup 0 3 4 7)
theorem t92989_ok : checkTreeNode 12 85 11 [1,10,7,0,4,8,6,9,0,2,3] [] [] t92989 = true := by
  decide +kernel
def t92988 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92988_ok : checkTreeNode 12 85 11 [1,0,7,0,4,8,6,9,0,2,3] [10] [] t92988 = true := by
  decide +kernel
def t92987 : CertTree := (.branch false t130912 [(3,t130913),(7,t130914),(8,t130915)])
theorem t92987_ok : checkTreeNode 12 85 11 [1,9,7,0,4,8,6,0,0,2,3] [] [] t92987 = true := by
  dsimp only [t92987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130912_ok,t130913_ok,t130914_ok,t130915_ok]
  decide +kernel
def t92986 : CertTree := (.conflictDup 1 3 8 11)
theorem t92986_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,6,0,10,2,3] [] [] t92986 = true := by
  decide +kernel
def t92985 : CertTree := (.conflictDup 0 3 6 8)
theorem t92985_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,6,10,0,2,3] [] [] t92985 = true := by
  decide +kernel
def t92984 : CertTree := (.conflictDup 0 3 5 7)
theorem t92984_ok : checkTreeNode 12 85 11 [1,8,7,0,4,10,6,0,0,2,3] [] [] t92984 = true := by
  decide +kernel
def t92983 : CertTree := (.branch false t130908 [(5,t130909),(7,t130910),(8,t130911)])
theorem t92983_ok : checkTreeNode 12 85 11 [1,8,7,10,4,0,6,0,0,2,3] [] [] t92983 = true := by
  dsimp only [t92983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130908_ok,t130909_ok,t130910_ok,t130911_ok]
  decide +kernel
def t92982 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92982_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,6,0,0,2,3] [10] [] t92982 = true := by
  decide +kernel
def t92981 : CertTree := (.advance 8 10 t130907)
theorem t92981_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,6,10,9,2,3] [] [] t92981 = true := by
  dsimp only [t92981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130907_ok]
  decide +kernel
def t92980 : CertTree := (.conflictDup 4 6 8 11)
theorem t92980_ok : checkTreeNode 12 85 11 [1,7,0,0,4,10,6,0,9,2,3] [] [] t92980 = true := by
  decide +kernel
def t92979 : CertTree := (.conflictDup 3 5 8 11)
theorem t92979_ok : checkTreeNode 12 85 11 [1,7,0,10,4,0,6,0,9,2,3] [] [] t92979 = true := by
  decide +kernel
def t92978 : CertTree := (.advance 8 10 t130906)
theorem t92978_ok : checkTreeNode 12 85 11 [1,7,10,0,4,0,6,0,9,2,3] [] [] t92978 = true := by
  dsimp only [t92978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130906_ok]
  decide +kernel
def t92977 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t92977_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,6,0,9,2,3] [10] [] t92977 = true := by
  decide +kernel
def t92976 : CertTree := (.conflictDup 6 8 8 11)
theorem t92976_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,6,9,10,2,3] [] [] t92976 = true := by
  decide +kernel
def t92975 : CertTree := (.branch false t130902 [(2,t130903),(3,t130904),(8,t130905)])
theorem t92975_ok : checkTreeNode 12 85 11 [1,7,0,0,4,10,6,9,0,2,3] [] [] t92975 = true := by
  dsimp only [t92975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130902_ok,t130903_ok,t130904_ok,t130905_ok]
  decide +kernel
def t92974 : CertTree := (.branch false t130898 [(2,t130899),(5,t130900),(8,t130901)])
theorem t92974_ok : checkTreeNode 12 85 11 [1,7,0,10,4,0,6,9,0,2,3] [] [] t92974 = true := by
  dsimp only [t92974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130898_ok,t130899_ok,t130900_ok,t130901_ok]
  decide +kernel
def t92973 : CertTree := (.branch false t130894 [(3,t130895),(5,t130896),(8,t130897)])
theorem t92973_ok : checkTreeNode 12 85 11 [1,7,10,0,4,0,6,9,0,2,3] [] [] t92973 = true := by
  dsimp only [t92973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130894_ok,t130895_ok,t130896_ok,t130897_ok]
  decide +kernel
def t92972 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t92972_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,6,9,0,2,3] [10] [] t92972 = true := by
  decide +kernel
def t92971 : CertTree := (.conflictDup 5 7 8 11)
theorem t92971_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,6,0,10,2,3] [] [] t92971 = true := by
  decide +kernel
def t92970 : CertTree := (.branch false t130890 [(2,t130891),(3,t130892),(8,t130893)])
theorem t92970_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,6,10,0,2,3] [] [] t92970 = true := by
  dsimp only [t92970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130890_ok,t130891_ok,t130892_ok,t130893_ok]
  decide +kernel
def t92969 : CertTree := (.branch false t130886 [(2,t130887),(7,t130888),(8,t130889)])
theorem t92969_ok : checkTreeNode 12 85 11 [1,7,0,10,4,9,6,0,0,2,3] [] [] t92969 = true := by
  dsimp only [t92969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130886_ok,t130887_ok,t130888_ok,t130889_ok]
  decide +kernel
def t92968 : CertTree := (.branch false t130882 [(3,t130883),(7,t130884),(8,t130885)])
theorem t92968_ok : checkTreeNode 12 85 11 [1,7,10,0,4,9,6,0,0,2,3] [] [] t92968 = true := by
  dsimp only [t92968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130882_ok,t130883_ok,t130884_ok,t130885_ok]
  decide +kernel
def t92967 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t92967_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,6,0,0,2,3] [10] [] t92967 = true := by
  decide +kernel
def t92966 : CertTree := (.branch false t130878 [(2,t130879),(5,t130880),(7,t130881)])
theorem t92966_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,6,0,10,2,3] [] [] t92966 = true := by
  dsimp only [t92966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130878_ok,t130879_ok,t130880_ok,t130881_ok]
  decide +kernel
def t92965 : CertTree := (.branch false t130874 [(2,t130875),(5,t130876),(8,t130877)])
theorem t92965_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,6,10,0,2,3] [] [] t92965 = true := by
  dsimp only [t92965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130874_ok,t130875_ok,t130876_ok,t130877_ok]
  decide +kernel
def t92964 : CertTree := (.branch false t130870 [(2,t130871),(7,t130872),(8,t130873)])
theorem t92964_ok : checkTreeNode 12 85 11 [1,7,0,9,4,10,6,0,0,2,3] [] [] t92964 = true := by
  dsimp only [t92964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130870_ok,t130871_ok,t130872_ok,t130873_ok]
  decide +kernel
def t92963 : CertTree := (.branch false t130866 [(5,t130867),(7,t130868),(8,t130869)])
theorem t92963_ok : checkTreeNode 12 85 11 [1,7,10,9,4,0,6,0,0,2,3] [] [] t92963 = true := by
  dsimp only [t92963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130866_ok,t130867_ok,t130868_ok,t130869_ok]
  decide +kernel
def t92962 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t92962_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,6,0,0,2,3] [10] [] t92962 = true := by
  decide +kernel
def t92961 : CertTree := (.branch false t130862 [(3,t130863),(5,t130864),(7,t130865)])
theorem t92961_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,6,0,10,2,3] [] [] t92961 = true := by
  dsimp only [t92961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130862_ok,t130863_ok,t130864_ok,t130865_ok]
  decide +kernel
def t92960 : CertTree := (.conflictDup 1 3 6 8)
theorem t92960_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,6,10,0,2,3] [] [] t92960 = true := by
  decide +kernel
def t92959 : CertTree := (.conflictDup 1 3 5 7)
theorem t92959_ok : checkTreeNode 12 85 11 [1,7,9,0,4,10,6,0,0,2,3] [] [] t92959 = true := by
  decide +kernel
def t92958 : CertTree := (.branch false t130858 [(5,t130859),(7,t130860),(8,t130861)])
theorem t92958_ok : checkTreeNode 12 85 11 [1,7,9,10,4,0,6,0,0,2,3] [] [] t92958 = true := by
  dsimp only [t92958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130858_ok,t130859_ok,t130860_ok,t130861_ok]
  decide +kernel
def t92957 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t92957_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,6,0,0,2,3] [10] [] t92957 = true := by
  decide +kernel
def t92774 : CertTree := (.branch false t130555 [(2,t130556),(4,t130557),(8,t130558)])
theorem t92774_ok : checkTreeNode 12 85 11 [1,9,0,4,0,8,7,6,0,2,3] [] [] t92774 = true := by
  dsimp only [t92774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130555_ok,t130556_ok,t130557_ok,t130558_ok]
  decide +kernel
def t92773 : CertTree := (.conflictDup 2 4 8 10)
theorem t92773_ok : checkTreeNode 12 85 11 [1,0,8,4,0,9,7,6,10,2,3] [] [] t92773 = true := by
  decide +kernel
def t92772 : CertTree := (.conflictDup 2 5 5 8)
theorem t92772_ok : checkTreeNode 12 85 11 [1,0,8,4,10,9,7,6,0,2,3] [] [] t92772 = true := by
  decide +kernel
def t92771 : CertTree := (.conflictDup 1 4 5 8)
theorem t92771_ok : checkTreeNode 12 85 11 [1,10,8,4,0,9,7,6,0,2,3] [] [] t92771 = true := by
  decide +kernel
def t92770 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t92770_ok : checkTreeNode 12 85 11 [1,0,8,4,0,9,7,6,0,2,3] [10] [] t92770 = true := by
  decide +kernel
def t92769 : CertTree := (.branch false t130551 [(4,t130552),(5,t130553),(8,t130554)])
theorem t92769_ok : checkTreeNode 12 85 11 [1,9,8,4,0,0,7,6,0,2,3] [] [] t92769 = true := by
  dsimp only [t92769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130551_ok,t130552_ok,t130553_ok,t130554_ok]
  decide +kernel
def t92768 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t92768_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,7,6,10,2,3] [] [] t92768 = true := by
  decide +kernel
def t92767 : CertTree := (.branch false t130547 [(2,t130548),(4,t130549),(8,t130550)])
theorem t92767_ok : checkTreeNode 12 85 11 [1,8,0,4,0,10,7,6,0,2,3] [] [] t92767 = true := by
  dsimp only [t92767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130547_ok,t130548_ok,t130549_ok,t130550_ok]
  decide +kernel
def t92766 : CertTree := (.branch false t130543 [(2,t130544),(5,t130545),(8,t130546)])
theorem t92766_ok : checkTreeNode 12 85 11 [1,8,0,4,10,0,7,6,0,2,3] [] [] t92766 = true := by
  dsimp only [t92766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130543_ok,t130544_ok,t130545_ok,t130546_ok]
  decide +kernel
def t92765 : CertTree := (.branch false t130539 [(4,t130540),(5,t130541),(8,t130542)])
theorem t92765_ok : checkTreeNode 12 85 11 [1,8,10,4,0,0,7,6,0,2,3] [] [] t92765 = true := by
  dsimp only [t92765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130539_ok,t130540_ok,t130541_ok,t130542_ok]
  decide +kernel
def t92764 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t92764_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,7,6,0,2,3] [10] [] t92764 = true := by
  decide +kernel
def t56415 : CertTree := (.dual 11 [(1,p 0x99062873106962882),(1,p 0x631838a1082)] [])
theorem t56415_ok : checkTreeNode 12 85 10 [1,0,0,7,4,0,6,9,8,2,3] [] [] t56415 = true := by
  decide +kernel
def t56414 : CertTree := (.conflictDup 4 6 8 11)
theorem t56414_ok : checkTreeNode 12 85 10 [1,0,0,7,4,9,6,0,8,2,3] [] [] t56414 = true := by
  decide +kernel
def t56413 : CertTree := (.dual 10 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x421018c60a1082)] [])
theorem t56413_ok : checkTreeNode 12 85 10 [1,0,9,7,4,0,6,0,8,2,3] [] [] t56413 = true := by
  decide +kernel
def t56412 : CertTree := (.conflictDup 0 2 8 10)
theorem t56412_ok : checkTreeNode 12 85 10 [1,9,0,7,4,0,6,0,8,2,3] [] [] t56412 = true := by
  decide +kernel
def t56411 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t56411_ok : checkTreeNode 12 85 10 [1,0,0,7,4,0,6,0,8,2,3] [9] [] t56411 = true := by
  decide +kernel
def t56410 : CertTree := (.conflictDup 5 7 8 11)
theorem t56410_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,6,0,9,2,3] [] [] t56410 = true := by
  decide +kernel
def t56409 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56409_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,6,9,0,2,3] [] [] t56409 = true := by
  decide +kernel
def t56408 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56408_ok : checkTreeNode 12 85 10 [1,0,9,7,4,8,6,0,0,2,3] [] [] t56408 = true := by
  decide +kernel
def t56407 : CertTree := (.advance 0 2 t93002)
theorem t56407_ok : checkTreeNode 12 85 10 [1,9,0,7,4,8,6,0,0,2,3] [] [] t56407 = true := by
  dsimp only [t56407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93002_ok]
  decide +kernel
def t56406 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56406_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,6,0,0,2,3] [9] [] t56406 = true := by
  decide +kernel
def t56405 : CertTree := (.branch false t92997 [(2,t92998),(5,t92999),(7,t93000),(8,t93001)])
theorem t56405_ok : checkTreeNode 12 85 10 [1,8,0,7,4,0,6,0,0,2,3] [] [] t56405 = true := by
  dsimp only [t56405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92997_ok,t92998_ok,t92999_ok,t93000_ok,t93001_ok]
  decide +kernel
def t56404 : CertTree := (.dual 9998 [(1129,p 0x88e628d1483122082),(161,p 0x88e628d14830e1882),(645,p 0x1e318a14840e1882)] [])
theorem t56404_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,6,9,8,2,3] [] [] t56404 = true := by
  decide +kernel
def t56403 : CertTree := (.conflictDup 4 6 8 11)
theorem t56403_ok : checkTreeNode 12 85 10 [1,0,7,0,4,9,6,0,8,2,3] [] [] t56403 = true := by
  decide +kernel
def t56402 : CertTree := (.conflictDup 3 5 8 11)
theorem t56402_ok : checkTreeNode 12 85 10 [1,0,7,9,4,0,6,0,8,2,3] [] [] t56402 = true := by
  decide +kernel
def t56401 : CertTree := (.conflictDup 0 2 8 10)
theorem t56401_ok : checkTreeNode 12 85 10 [1,9,7,0,4,0,6,0,8,2,3] [] [] t56401 = true := by
  decide +kernel
def t56400 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t56400_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,6,0,8,2,3] [9] [] t56400 = true := by
  decide +kernel
def t56399 : CertTree := (.conflictDup 6 8 8 11)
theorem t56399_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,6,8,9,2,3] [] [] t56399 = true := by
  decide +kernel
def t56398 : CertTree := (.branch false t92993 [(1,t92994),(3,t92995),(8,t92996)])
theorem t56398_ok : checkTreeNode 12 85 10 [1,0,7,0,4,9,6,8,0,2,3] [] [] t56398 = true := by
  dsimp only [t56398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92993_ok,t92994_ok,t92995_ok,t92996_ok]
  decide +kernel
def t56397 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t56397_ok : checkTreeNode 12 85 10 [1,0,7,9,4,0,6,8,0,2,3] [] [] t56397 = true := by
  decide +kernel
def t56396 : CertTree := (.advance 0 2 t92992)
theorem t56396_ok : checkTreeNode 12 85 10 [1,9,7,0,4,0,6,8,0,2,3] [] [] t56396 = true := by
  dsimp only [t56396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92992_ok]
  decide +kernel
def t56395 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56395_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,6,8,0,2,3] [9] [] t56395 = true := by
  decide +kernel
def t56394 : CertTree := (.conflictDup 5 7 8 11)
theorem t56394_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,6,0,9,2,3] [] [] t56394 = true := by
  decide +kernel
def t56393 : CertTree := (.branch false t92988 [(1,t92989),(3,t92990),(8,t92991)])
theorem t56393_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,6,9,0,2,3] [] [] t56393 = true := by
  dsimp only [t56393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92988_ok,t92989_ok,t92990_ok,t92991_ok]
  decide +kernel
def t56392 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t56392_ok : checkTreeNode 12 85 10 [1,0,7,9,4,8,6,0,0,2,3] [] [] t56392 = true := by
  decide +kernel
def t56391 : CertTree := (.advance 0 2 t92987)
theorem t56391_ok : checkTreeNode 12 85 10 [1,9,7,0,4,8,6,0,0,2,3] [] [] t56391 = true := by
  dsimp only [t56391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92987_ok]
  decide +kernel
def t56390 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56390_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,6,0,0,2,3] [9] [] t56390 = true := by
  decide +kernel
def t56389 : CertTree := (.branch false t92982 [(3,t92983),(5,t92984),(7,t92985),(8,t92986)])
theorem t56389_ok : checkTreeNode 12 85 10 [1,8,7,0,4,0,6,0,0,2,3] [] [] t56389 = true := by
  dsimp only [t56389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92982_ok,t92983_ok,t92984_ok,t92985_ok,t92986_ok]
  decide +kernel
def t56388 : CertTree := (.branch false t92977 [(2,t92978),(3,t92979),(5,t92980),(7,t92981)])
theorem t56388_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,6,0,9,2,3] [] [] t56388 = true := by
  dsimp only [t56388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92977_ok,t92978_ok,t92979_ok,t92980_ok,t92981_ok]
  decide +kernel
def t56387 : CertTree := (.branch false t92972 [(2,t92973),(3,t92974),(5,t92975),(8,t92976)])
theorem t56387_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,6,9,0,2,3] [] [] t56387 = true := by
  dsimp only [t56387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92972_ok,t92973_ok,t92974_ok,t92975_ok,t92976_ok]
  decide +kernel
def t56386 : CertTree := (.branch false t92967 [(2,t92968),(3,t92969),(7,t92970),(8,t92971)])
theorem t56386_ok : checkTreeNode 12 85 10 [1,7,0,0,4,9,6,0,0,2,3] [] [] t56386 = true := by
  dsimp only [t56386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92967_ok,t92968_ok,t92969_ok,t92970_ok,t92971_ok]
  decide +kernel
def t56385 : CertTree := (.branch false t92962 [(2,t92963),(5,t92964),(7,t92965),(8,t92966)])
theorem t56385_ok : checkTreeNode 12 85 10 [1,7,0,9,4,0,6,0,0,2,3] [] [] t56385 = true := by
  dsimp only [t56385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92962_ok,t92963_ok,t92964_ok,t92965_ok,t92966_ok]
  decide +kernel
def t56384 : CertTree := (.branch false t92957 [(3,t92958),(5,t92959),(7,t92960),(8,t92961)])
theorem t56384_ok : checkTreeNode 12 85 10 [1,7,9,0,4,0,6,0,0,2,3] [] [] t56384 = true := by
  dsimp only [t56384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92957_ok,t92958_ok,t92959_ok,t92960_ok,t92961_ok]
  decide +kernel
def t56383 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t56383_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,6,0,0,2,3] [9] [] t56383 = true := by
  decide +kernel
def t56239 : CertTree := (.conflictDup 5 7 7 9)
theorem t56239_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,7,6,9,2,3] [] [] t56239 = true := by
  decide +kernel
def t56238 : CertTree := (.conflictDup 3 5 6 8)
theorem t56238_ok : checkTreeNode 12 85 10 [1,0,0,4,9,8,7,6,0,2,3] [] [] t56238 = true := by
  decide +kernel
def t56237 : CertTree := (.conflictDup 2 4 6 8)
theorem t56237_ok : checkTreeNode 12 85 10 [1,0,9,4,0,8,7,6,0,2,3] [] [] t56237 = true := by
  decide +kernel
def t56236 : CertTree := (.advance 0 2 t92774)
theorem t56236_ok : checkTreeNode 12 85 10 [1,9,0,4,0,8,7,6,0,2,3] [] [] t56236 = true := by
  dsimp only [t56236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92774_ok]
  decide +kernel
def t56235 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56235_ok : checkTreeNode 12 85 10 [1,0,0,4,0,8,7,6,0,2,3] [9] [] t56235 = true := by
  decide +kernel
def t56234 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56234_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,7,6,9,2,3] [] [] t56234 = true := by
  decide +kernel
def t56233 : CertTree := (.branch false t92770 [(1,t92771),(4,t92772),(8,t92773)])
theorem t56233_ok : checkTreeNode 12 85 10 [1,0,8,4,0,9,7,6,0,2,3] [] [] t56233 = true := by
  dsimp only [t56233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92770_ok,t92771_ok,t92772_ok,t92773_ok]
  decide +kernel
def t56232 : CertTree := (.conflictDup 3 5 6 8)
theorem t56232_ok : checkTreeNode 12 85 10 [1,0,8,4,9,0,7,6,0,2,3] [] [] t56232 = true := by
  decide +kernel
def t56231 : CertTree := (.advance 0 2 t92769)
theorem t56231_ok : checkTreeNode 12 85 10 [1,9,8,4,0,0,7,6,0,2,3] [] [] t56231 = true := by
  dsimp only [t56231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92769_ok]
  decide +kernel
def t56230 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56230_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,7,6,0,2,3] [9] [] t56230 = true := by
  decide +kernel
def t56229 : CertTree := (.branch false t92764 [(2,t92765),(4,t92766),(5,t92767),(8,t92768)])
theorem t56229_ok : checkTreeNode 12 85 10 [1,8,0,4,0,0,7,6,0,2,3] [] [] t56229 = true := by
  dsimp only [t56229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92764_ok,t92765_ok,t92766_ok,t92767_ok,t92768_ok]
  decide +kernel
def t30180 : CertTree := (.branch false t56411 [(1,t56412),(2,t56413),(5,t56414),(7,t56415)])
theorem t30180_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,6,0,8,2,3] [] [] t30180 = true := by
  dsimp only [t30180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56411_ok,t56412_ok,t56413_ok,t56414_ok,t56415_ok]
  decide +kernel
def t30179 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30179_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,6,8,0,2,3] [] [] t30179 = true := by
  decide +kernel
def t30178 : CertTree := (.branch false t56406 [(1,t56407),(2,t56408),(7,t56409),(8,t56410)])
theorem t30178_ok : checkTreeNode 12 85 9 [1,0,0,7,4,8,6,0,0,2,3] [] [] t30178 = true := by
  dsimp only [t30178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56406_ok,t56407_ok,t56408_ok,t56409_ok,t56410_ok]
  decide +kernel
def t30177 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t30177_ok : checkTreeNode 12 85 9 [1,0,8,7,4,0,6,0,0,2,3] [] [] t30177 = true := by
  decide +kernel
def t30176 : CertTree := (.advance 0 2 t56405)
theorem t30176_ok : checkTreeNode 12 85 9 [1,8,0,7,4,0,6,0,0,2,3] [] [] t30176 = true := by
  dsimp only [t30176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56405_ok]
  decide +kernel
def t30175 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t30175_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,6,0,0,2,3] [8] [] t30175 = true := by
  decide +kernel
def t30174 : CertTree := (.branch false t56400 [(1,t56401),(3,t56402),(5,t56403),(7,t56404)])
theorem t30174_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,6,0,8,2,3] [] [] t30174 = true := by
  dsimp only [t30174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56400_ok,t56401_ok,t56402_ok,t56403_ok,t56404_ok]
  decide +kernel
def t30173 : CertTree := (.branch false t56395 [(1,t56396),(3,t56397),(5,t56398),(8,t56399)])
theorem t30173_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,6,8,0,2,3] [] [] t30173 = true := by
  dsimp only [t30173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56395_ok,t56396_ok,t56397_ok,t56398_ok,t56399_ok]
  decide +kernel
def t30172 : CertTree := (.branch false t56390 [(1,t56391),(3,t56392),(7,t56393),(8,t56394)])
theorem t30172_ok : checkTreeNode 12 85 9 [1,0,7,0,4,8,6,0,0,2,3] [] [] t30172 = true := by
  dsimp only [t30172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56390_ok,t56391_ok,t56392_ok,t56393_ok,t56394_ok]
  decide +kernel
def t30171 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t30171_ok : checkTreeNode 12 85 9 [1,0,7,8,4,0,6,0,0,2,3] [] [] t30171 = true := by
  decide +kernel
def t30170 : CertTree := (.advance 0 2 t56389)
theorem t30170_ok : checkTreeNode 12 85 9 [1,8,7,0,4,0,6,0,0,2,3] [] [] t30170 = true := by
  dsimp only [t30170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56389_ok]
  decide +kernel
def t30169 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t30169_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,6,0,0,2,3] [8] [] t30169 = true := by
  decide +kernel
def t30168 : CertTree := (.branch false t56383 [(2,t56384),(3,t56385),(5,t56386),(7,t56387),(8,t56388)])
theorem t30168_ok : checkTreeNode 12 85 9 [1,7,0,0,4,0,6,0,0,2,3] [] [] t30168 = true := by
  dsimp only [t30168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56383_ok,t56384_ok,t56385_ok,t56386_ok,t56387_ok,t56388_ok]
  decide +kernel
def t30090 : CertTree := (.conflictDup 6 8 8 11)
theorem t30090_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,7,6,8,2,3] [] [] t30090 = true := by
  decide +kernel
def t30089 : CertTree := (.branch false t56235 [(1,t56236),(2,t56237),(4,t56238),(8,t56239)])
theorem t30089_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,7,6,0,2,3] [] [] t30089 = true := by
  dsimp only [t30089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56235_ok,t56236_ok,t56237_ok,t56238_ok,t56239_ok]
  decide +kernel
def t30088 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30088_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,7,6,0,2,3] [] [] t30088 = true := by
  decide +kernel
def t30087 : CertTree := (.branch false t56230 [(1,t56231),(4,t56232),(5,t56233),(8,t56234)])
theorem t30087_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,7,6,0,2,3] [] [] t30087 = true := by
  dsimp only [t30087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56230_ok,t56231_ok,t56232_ok,t56233_ok,t56234_ok]
  decide +kernel
def t30086 : CertTree := (.advance 0 2 t56229)
theorem t30086_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,7,6,0,2,3] [] [] t30086 = true := by
  dsimp only [t30086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56229_ok]
  decide +kernel
def t30085 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t30085_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,7,6,0,2,3] [8] [] t30085 = true := by
  decide +kernel
def t15274 : CertTree := (.branch false t30175 [(1,t30176),(2,t30177),(5,t30178),(7,t30179),(8,t30180)])
theorem t15274_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,6,0,0,2,3] [] [] t15274 = true := by
  dsimp only [t15274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30175_ok,t30176_ok,t30177_ok,t30178_ok,t30179_ok,t30180_ok]
  decide +kernel
def t15273 : CertTree := (.branch false t30169 [(1,t30170),(3,t30171),(5,t30172),(7,t30173),(8,t30174)])
theorem t15273_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,6,0,0,2,3] [] [] t15273 = true := by
  dsimp only [t15273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30169_ok,t30170_ok,t30171_ok,t30172_ok,t30173_ok,t30174_ok]
  decide +kernel
def t15272 : CertTree := (.advance 0 2 t30168)
theorem t15272_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,6,0,0,2,3] [] [] t15272 = true := by
  dsimp only [t15272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30168_ok]
  decide +kernel
def t15271 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t15271_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,6,0,0,2,3] [7] [] t15271 = true := by
  decide +kernel
def t15241 : CertTree := (.dual 10001 [(234,p 0x5d73c72906922082),(351,p 0x54f3c62905922082),(351,p 0x4cf3c629058e1882),(204,p 0x4cf3c629048e1882),(410,p 0x3cf34529048e1882),(146,p 0x3cf34529048a1082),(29,p 0x3cf34529038a1082),(1140,p 0xf34529438a1082)] [])
theorem t15241_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,0,6,7,2,3] [] [] t15241 = true := by
  decide +kernel
def t15240 : CertTree := (.branch false t30085 [(1,t30086),(2,t30087),(4,t30088),(5,t30089),(8,t30090)])
theorem t15240_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,7,6,0,2,3] [] [] t15240 = true := by
  dsimp only [t15240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30085_ok,t30086_ok,t30087_ok,t30088_ok,t30089_ok,t30090_ok]
  decide +kernel
end Pure12L85
