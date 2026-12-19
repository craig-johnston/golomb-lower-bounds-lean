import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203924 : CertTree := (.conflictDup 1 4 7 11)
theorem t203924_ok : checkTreeNode 12 85 15 [1,11,7,9,6,0,4,14,8,2,3] [] [] t203924 = true := by
  decide +kernel
def t203923 : CertTree := (.conflictDup 1 3 5 7)
theorem t203923_ok : checkTreeNode 12 85 15 [1,11,7,9,6,14,4,0,8,2,3] [] [] t203923 = true := by
  decide +kernel
def t203922 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203922_ok : checkTreeNode 12 85 15 [1,11,7,9,6,0,4,0,8,2,3] [14] [] t203922 = true := by
  decide +kernel
def t203921 : CertTree := (.conflictDup 4 7 8 11)
theorem t203921_ok : checkTreeNode 12 85 15 [1,10,7,0,6,9,4,8,14,2,3] [] [] t203921 = true := by
  decide +kernel
def t203920 : CertTree := (.conflictDup 2 4 5 8)
theorem t203920_ok : checkTreeNode 12 85 15 [1,10,7,14,6,9,4,8,0,2,3] [] [] t203920 = true := by
  decide +kernel
def t203919 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203919_ok : checkTreeNode 12 85 15 [1,10,7,0,6,9,4,8,0,2,3] [14] [] t203919 = true := by
  decide +kernel
def t191863 : CertTree := (.branch false t203922 [(5,t203923),(7,t203924)])
theorem t191863_ok : checkTreeNode 12 85 14 [1,11,7,9,6,0,4,0,8,2,3] [] [] t191863 = true := by
  dsimp only [t191863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203922_ok,t203923_ok,t203924_ok]
  decide +kernel
def t191862 : CertTree := (.branch false t203919 [(3,t203920),(8,t203921)])
theorem t191862_ok : checkTreeNode 12 85 14 [1,10,7,0,6,9,4,8,0,2,3] [] [] t191862 = true := by
  dsimp only [t191862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203919_ok,t203920_ok,t203921_ok]
  decide +kernel
def t191861 : CertTree := (.conflictDup 4 7 8 11)
theorem t191861_ok : checkTreeNode 12 85 14 [1,9,7,0,6,8,4,11,13,2,3] [] [] t191861 = true := by
  decide +kernel
def t191860 : CertTree := (.conflictDup 1 4 4 8)
theorem t191860_ok : checkTreeNode 12 85 14 [1,9,7,13,6,8,4,11,0,2,3] [] [] t191860 = true := by
  decide +kernel
def t191859 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191859_ok : checkTreeNode 12 85 14 [1,9,7,0,6,8,4,11,0,2,3] [13] [] t191859 = true := by
  decide +kernel
def t191858 : CertTree := (.conflictDup 2 4 7 9)
theorem t191858_ok : checkTreeNode 12 85 14 [1,7,12,10,6,0,4,13,9,2,3] [] [] t191858 = true := by
  decide +kernel
def t191857 : CertTree := (.conflictDup 1 3 4 6)
theorem t191857_ok : checkTreeNode 12 85 14 [1,7,12,10,6,13,4,0,9,2,3] [] [] t191857 = true := by
  decide +kernel
def t191856 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t191856_ok : checkTreeNode 12 85 14 [1,7,12,10,6,0,4,0,9,2,3] [13] [] t191856 = true := by
  decide +kernel
def t191855 : CertTree := (.conflictDup 4 7 7 10)
theorem t191855_ok : checkTreeNode 12 85 14 [1,7,10,0,6,13,4,12,9,2,3] [] [] t191855 = true := by
  decide +kernel
def t191854 : CertTree := (.conflictDup 2 4 7 10)
theorem t191854_ok : checkTreeNode 12 85 14 [1,7,10,13,6,0,4,12,9,2,3] [] [] t191854 = true := by
  decide +kernel
def t191853 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t191853_ok : checkTreeNode 12 85 14 [1,7,10,0,6,0,4,12,9,2,3] [13] [] t191853 = true := by
  decide +kernel
def t191852 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191852_ok : checkTreeNode 12 85 14 [1,9,0,6,0,8,4,7,13,2,3] [] [] t191852 = true := by
  decide +kernel
def t191851 : CertTree := (.conflictDup 3 5 5 8)
theorem t191851_ok : checkTreeNode 12 85 14 [1,9,0,6,13,8,4,7,0,2,3] [] [] t191851 = true := by
  decide +kernel
def t191850 : CertTree := (.conflictDup 2 4 5 8)
theorem t191850_ok : checkTreeNode 12 85 14 [1,9,13,6,0,8,4,7,0,2,3] [] [] t191850 = true := by
  decide +kernel
def t191849 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t191849_ok : checkTreeNode 12 85 14 [1,9,0,6,0,8,4,7,0,2,3] [13] [] t191849 = true := by
  decide +kernel
def t191848 : CertTree := (.conflictDup 3 5 8 11)
theorem t191848_ok : checkTreeNode 12 85 14 [1,8,0,6,12,10,4,7,13,2,3] [] [] t191848 = true := by
  decide +kernel
def t191847 : CertTree := (.conflictDup 1 3 5 8)
theorem t191847_ok : checkTreeNode 12 85 14 [1,8,13,6,12,10,4,7,0,2,3] [] [] t191847 = true := by
  decide +kernel
def t191846 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191846_ok : checkTreeNode 12 85 14 [1,8,0,6,12,10,4,7,0,2,3] [13] [] t191846 = true := by
  decide +kernel
def t191845 : CertTree := (.conflictDup 2 4 8 11)
theorem t191845_ok : checkTreeNode 12 85 14 [1,8,12,6,10,0,4,7,13,2,3] [] [] t191845 = true := by
  decide +kernel
def t191844 : CertTree := (.conflictDup 0 4 4 7)
theorem t191844_ok : checkTreeNode 12 85 14 [1,8,12,6,10,13,4,7,0,2,3] [] [] t191844 = true := by
  decide +kernel
def t191843 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191843_ok : checkTreeNode 12 85 14 [1,8,12,6,10,0,4,7,0,2,3] [13] [] t191843 = true := by
  decide +kernel
def t167651 : CertTree := (.advance 8 11 t191863)
theorem t167651_ok : checkTreeNode 12 85 13 [1,11,7,9,6,0,4,0,8,2,3] [] [] t167651 = true := by
  dsimp only [t167651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191863_ok]
  decide +kernel
def t167650 : CertTree := (.advance 5 7 t191862)
theorem t167650_ok : checkTreeNode 12 85 13 [1,10,7,0,6,9,4,8,0,2,3] [] [] t167650 = true := by
  dsimp only [t167650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191862_ok]
  decide +kernel
def t167649 : CertTree := (.branch false t191859 [(3,t191860),(8,t191861)])
theorem t167649_ok : checkTreeNode 12 85 13 [1,9,7,0,6,8,4,11,0,2,3] [] [] t167649 = true := by
  dsimp only [t167649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191859_ok,t191860_ok,t191861_ok]
  decide +kernel
def t167648 : CertTree := (.conflictDup 3 5 8 11)
theorem t167648_ok : checkTreeNode 12 85 13 [1,8,7,11,6,0,4,10,12,2,3] [] [] t167648 = true := by
  decide +kernel
def t167647 : CertTree := (.conflictDup 1 4 5 8)
theorem t167647_ok : checkTreeNode 12 85 13 [1,8,7,11,6,12,4,10,0,2,3] [] [] t167647 = true := by
  decide +kernel
def t167646 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167646_ok : checkTreeNode 12 85 13 [1,8,7,11,6,0,4,10,0,2,3] [12] [] t167646 = true := by
  decide +kernel
def t167645 : CertTree := (.conflictDup 3 5 6 8)
theorem t167645_ok : checkTreeNode 12 85 13 [1,7,0,10,6,0,4,12,9,2,3] [] [] t167645 = true := by
  decide +kernel
def t167644 : CertTree := (.conflictDup 3 5 5 7)
theorem t167644_ok : checkTreeNode 12 85 13 [1,7,0,10,6,12,4,0,9,2,3] [] [] t167644 = true := by
  decide +kernel
def t167643 : CertTree := (.branch false t191856 [(5,t191857),(7,t191858)])
theorem t167643_ok : checkTreeNode 12 85 13 [1,7,12,10,6,0,4,0,9,2,3] [] [] t167643 = true := by
  dsimp only [t167643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191856_ok,t191857_ok,t191858_ok]
  decide +kernel
def t167642 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t167642_ok : checkTreeNode 12 85 13 [1,7,0,10,6,0,4,0,9,2,3] [12] [] t167642 = true := by
  decide +kernel
def t167641 : CertTree := (.branch false t191853 [(3,t191854),(5,t191855)])
theorem t167641_ok : checkTreeNode 12 85 13 [1,7,10,0,6,0,4,12,9,2,3] [] [] t167641 = true := by
  dsimp only [t167641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191853_ok,t191854_ok,t191855_ok]
  decide +kernel
def t167640 : CertTree := (.conflictDup 0 3 4 6)
theorem t167640_ok : checkTreeNode 12 85 13 [1,7,10,0,6,12,4,0,9,2,3] [] [] t167640 = true := by
  decide +kernel
def t167639 : CertTree := (.conflictDup 0 3 3 5)
theorem t167639_ok : checkTreeNode 12 85 13 [1,7,10,12,6,0,4,0,9,2,3] [] [] t167639 = true := by
  decide +kernel
def t167638 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t167638_ok : checkTreeNode 12 85 13 [1,7,10,0,6,0,4,0,9,2,3] [12] [] t167638 = true := by
  decide +kernel
def t167637 : CertTree := (.conflictDup 3 5 8 11)
theorem t167637_ok : checkTreeNode 12 85 13 [1,7,0,11,6,10,4,9,12,2,3] [] [] t167637 = true := by
  decide +kernel
def t167636 : CertTree := (.conflictDup 2 4 5 8)
theorem t167636_ok : checkTreeNode 12 85 13 [1,7,12,11,6,10,4,9,0,2,3] [] [] t167636 = true := by
  decide +kernel
def t167635 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167635_ok : checkTreeNode 12 85 13 [1,7,0,11,6,10,4,9,0,2,3] [12] [] t167635 = true := by
  decide +kernel
def t167634 : CertTree := (.conflictDup 5 7 8 10)
theorem t167634_ok : checkTreeNode 12 85 13 [1,7,11,0,6,10,4,9,12,2,3] [] [] t167634 = true := by
  decide +kernel
def t167633 : CertTree := (.conflictDup 2 4 5 8)
theorem t167633_ok : checkTreeNode 12 85 13 [1,7,11,12,6,10,4,9,0,2,3] [] [] t167633 = true := by
  decide +kernel
def t167632 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t167632_ok : checkTreeNode 12 85 13 [1,7,11,0,6,10,4,9,0,2,3] [12] [] t167632 = true := by
  decide +kernel
def t167631 : CertTree := (.conflictDup 4 6 8 11)
theorem t167631_ok : checkTreeNode 12 85 13 [1,7,0,10,6,11,4,9,12,2,3] [] [] t167631 = true := by
  decide +kernel
def t167630 : CertTree := (.conflictDup 0 4 4 8)
theorem t167630_ok : checkTreeNode 12 85 13 [1,7,12,10,6,11,4,9,0,2,3] [] [] t167630 = true := by
  decide +kernel
def t167629 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167629_ok : checkTreeNode 12 85 13 [1,7,0,10,6,11,4,9,0,2,3] [12] [] t167629 = true := by
  decide +kernel
def t167628 : CertTree := (.conflictDup 2 4 7 9)
theorem t167628_ok : checkTreeNode 12 85 13 [1,7,11,10,6,0,4,9,12,2,3] [] [] t167628 = true := by
  decide +kernel
def t167627 : CertTree := (.conflictDup 3 5 5 7)
theorem t167627_ok : checkTreeNode 12 85 13 [1,7,11,10,6,12,4,9,0,2,3] [] [] t167627 = true := by
  decide +kernel
def t167626 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167626_ok : checkTreeNode 12 85 13 [1,7,11,10,6,0,4,9,0,2,3] [12] [] t167626 = true := by
  decide +kernel
def t167625 : CertTree := (.conflictDup 3 5 8 11)
theorem t167625_ok : checkTreeNode 12 85 13 [1,7,0,11,6,9,4,10,12,2,3] [] [] t167625 = true := by
  decide +kernel
def t167624 : CertTree := (.conflictDup 2 4 5 8)
theorem t167624_ok : checkTreeNode 12 85 13 [1,7,12,11,6,9,4,10,0,2,3] [] [] t167624 = true := by
  decide +kernel
def t167623 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167623_ok : checkTreeNode 12 85 13 [1,7,0,11,6,9,4,10,0,2,3] [12] [] t167623 = true := by
  decide +kernel
def t167622 : CertTree := (.conflictDup 5 7 8 11)
theorem t167622_ok : checkTreeNode 12 85 13 [1,7,0,9,6,12,4,10,11,2,3] [] [] t167622 = true := by
  decide +kernel
def t167621 : CertTree := (.conflictDup 2 4 7 9)
theorem t167621_ok : checkTreeNode 12 85 13 [1,7,12,9,6,0,4,10,11,2,3] [] [] t167621 = true := by
  decide +kernel
def t167620 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t167620_ok : checkTreeNode 12 85 13 [1,7,0,9,6,0,4,10,11,2,3] [12] [] t167620 = true := by
  decide +kernel
def t167619 : CertTree := (.conflictDup 6 8 8 10)
theorem t167619_ok : checkTreeNode 12 85 13 [1,7,11,9,6,0,4,10,12,2,3] [] [] t167619 = true := by
  decide +kernel
def t167618 : CertTree := (.conflictDup 2 5 5 8)
theorem t167618_ok : checkTreeNode 12 85 13 [1,7,11,9,6,12,4,10,0,2,3] [] [] t167618 = true := by
  decide +kernel
def t167617 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167617_ok : checkTreeNode 12 85 13 [1,7,11,9,6,0,4,10,0,2,3] [12] [] t167617 = true := by
  decide +kernel
def t167616 : CertTree := (.conflictDup 6 8 8 11)
theorem t167616_ok : checkTreeNode 12 85 13 [1,7,10,9,6,0,4,12,11,2,3] [] [] t167616 = true := by
  decide +kernel
def t167615 : CertTree := (.conflictDup 5 7 8 11)
theorem t167615_ok : checkTreeNode 12 85 13 [1,7,10,9,6,12,4,0,11,2,3] [] [] t167615 = true := by
  decide +kernel
def t167614 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t167614_ok : checkTreeNode 12 85 13 [1,7,10,9,6,0,4,0,11,2,3] [12] [] t167614 = true := by
  decide +kernel
def t167613 : CertTree := (.branch false t191849 [(2,t191850),(4,t191851),(8,t191852)])
theorem t167613_ok : checkTreeNode 12 85 13 [1,9,0,6,0,8,4,7,0,2,3] [] [] t167613 = true := by
  dsimp only [t167613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191849_ok,t191850_ok,t191851_ok,t191852_ok]
  decide +kernel
def t167612 : CertTree := (.conflictDup 1 3 8 11)
theorem t167612_ok : checkTreeNode 12 85 13 [1,9,8,6,0,0,4,7,12,2,3] [] [] t167612 = true := by
  decide +kernel
def t167611 : CertTree := (.conflictDup 1 4 5 8)
theorem t167611_ok : checkTreeNode 12 85 13 [1,9,8,6,0,12,4,7,0,2,3] [] [] t167611 = true := by
  decide +kernel
def t167610 : CertTree := (.conflictDup 0 3 3 5)
theorem t167610_ok : checkTreeNode 12 85 13 [1,9,8,6,12,0,4,7,0,2,3] [] [] t167610 = true := by
  decide +kernel
def t167609 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t167609_ok : checkTreeNode 12 85 13 [1,9,8,6,0,0,4,7,0,2,3] [12] [] t167609 = true := by
  decide +kernel
def t167608 : CertTree := (.conflictDup 5 7 8 10)
theorem t167608_ok : checkTreeNode 12 85 13 [1,8,0,6,0,10,4,7,12,2,3] [] [] t167608 = true := by
  decide +kernel
def t167607 : CertTree := (.branch false t191846 [(2,t191847),(8,t191848)])
theorem t167607_ok : checkTreeNode 12 85 13 [1,8,0,6,12,10,4,7,0,2,3] [] [] t167607 = true := by
  dsimp only [t167607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191846_ok,t191847_ok,t191848_ok]
  decide +kernel
def t167606 : CertTree := (.conflictDup 0 3 5 8)
theorem t167606_ok : checkTreeNode 12 85 13 [1,8,12,6,0,10,4,7,0,2,3] [] [] t167606 = true := by
  decide +kernel
def t167605 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167605_ok : checkTreeNode 12 85 13 [1,8,0,6,0,10,4,7,0,2,3] [12] [] t167605 = true := by
  decide +kernel
def t167604 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t167604_ok : checkTreeNode 12 85 13 [1,8,0,6,10,0,4,7,12,2,3] [] [] t167604 = true := by
  decide +kernel
def t167603 : CertTree := (.conflictDup 3 5 5 7)
theorem t167603_ok : checkTreeNode 12 85 13 [1,8,0,6,10,12,4,7,0,2,3] [] [] t167603 = true := by
  decide +kernel
def t167602 : CertTree := (.branch false t191843 [(5,t191844),(8,t191845)])
theorem t167602_ok : checkTreeNode 12 85 13 [1,8,12,6,10,0,4,7,0,2,3] [] [] t167602 = true := by
  dsimp only [t167602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191843_ok,t191844_ok,t191845_ok]
  decide +kernel
def t167601 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t167601_ok : checkTreeNode 12 85 13 [1,8,0,6,10,0,4,7,0,2,3] [12] [] t167601 = true := by
  decide +kernel
def t167600 : CertTree := (.conflictDup 1 4 7 11)
theorem t167600_ok : checkTreeNode 12 85 13 [1,8,10,6,0,0,4,7,12,2,3] [] [] t167600 = true := by
  decide +kernel
def t167599 : CertTree := (.conflictDup 2 4 5 7)
theorem t167599_ok : checkTreeNode 12 85 13 [1,8,10,6,0,12,4,7,0,2,3] [] [] t167599 = true := by
  decide +kernel
def t167598 : CertTree := (.conflictDup 1 3 3 5)
theorem t167598_ok : checkTreeNode 12 85 13 [1,8,10,6,12,0,4,7,0,2,3] [] [] t167598 = true := by
  decide +kernel
def t167597 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t167597_ok : checkTreeNode 12 85 13 [1,8,10,6,0,0,4,7,0,2,3] [12] [] t167597 = true := by
  decide +kernel
def t132057 : CertTree := (.conflictDup 3 5 6 8)
theorem t132057_ok : checkTreeNode 12 85 12 [1,0,7,9,6,0,4,11,8,2,3] [] [] t132057 = true := by
  decide +kernel
def t132056 : CertTree := (.conflictDup 3 5 5 7)
theorem t132056_ok : checkTreeNode 12 85 12 [1,0,7,9,6,11,4,0,8,2,3] [] [] t132056 = true := by
  decide +kernel
def t132055 : CertTree := (.advance 0 2 t167651)
theorem t132055_ok : checkTreeNode 12 85 12 [1,11,7,9,6,0,4,0,8,2,3] [] [] t132055 = true := by
  dsimp only [t132055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167651_ok]
  decide +kernel
def t132054 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t132054_ok : checkTreeNode 12 85 12 [1,0,7,9,6,0,4,0,8,2,3] [11] [] t132054 = true := by
  decide +kernel
def t132053 : CertTree := (.advance 6 8 t167650)
theorem t132053_ok : checkTreeNode 12 85 12 [1,10,7,0,6,9,4,8,0,2,3] [] [] t132053 = true := by
  dsimp only [t132053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167650_ok]
  decide +kernel
def t132052 : CertTree := (.conflictDup 1 3 8 11)
theorem t132052_ok : checkTreeNode 12 85 12 [1,9,7,0,6,0,4,8,11,2,3] [] [] t132052 = true := by
  decide +kernel
def t132051 : CertTree := (.conflictDup 0 3 4 6)
theorem t132051_ok : checkTreeNode 12 85 12 [1,9,7,0,6,11,4,8,0,2,3] [] [] t132051 = true := by
  decide +kernel
def t132050 : CertTree := (.conflictDup 0 3 3 5)
theorem t132050_ok : checkTreeNode 12 85 12 [1,9,7,11,6,0,4,8,0,2,3] [] [] t132050 = true := by
  decide +kernel
def t132049 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132049_ok : checkTreeNode 12 85 12 [1,9,7,0,6,0,4,8,0,2,3] [11] [] t132049 = true := by
  decide +kernel
def t132048 : CertTree := (.conflictDup 1 3 8 11)
theorem t132048_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,4,0,11,2,3] [] [] t132048 = true := by
  decide +kernel
def t132047 : CertTree := (.advance 5 7 t167649)
theorem t132047_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,4,11,0,2,3] [] [] t132047 = true := by
  dsimp only [t132047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167649_ok]
  decide +kernel
def t132046 : CertTree := (.conflictDup 2 4 4 7)
theorem t132046_ok : checkTreeNode 12 85 12 [1,9,7,11,6,8,4,0,0,2,3] [] [] t132046 = true := by
  decide +kernel
def t132045 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t132045_ok : checkTreeNode 12 85 12 [1,9,7,0,6,8,4,0,0,2,3] [11] [] t132045 = true := by
  decide +kernel
def t132044 : CertTree := (.conflictDup 1 3 8 11)
theorem t132044_ok : checkTreeNode 12 85 12 [1,9,7,8,6,0,4,0,11,2,3] [] [] t132044 = true := by
  decide +kernel
def t132043 : CertTree := (.conflictDup 2 4 6 8)
theorem t132043_ok : checkTreeNode 12 85 12 [1,9,7,8,6,0,4,11,0,2,3] [] [] t132043 = true := by
  decide +kernel
def t132042 : CertTree := (.conflictDup 2 4 5 7)
theorem t132042_ok : checkTreeNode 12 85 12 [1,9,7,8,6,11,4,0,0,2,3] [] [] t132042 = true := by
  decide +kernel
def t132041 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t132041_ok : checkTreeNode 12 85 12 [1,9,7,8,6,0,4,0,0,2,3] [11] [] t132041 = true := by
  decide +kernel
def t132040 : CertTree := (.conflictDup 0 3 8 11)
theorem t132040_ok : checkTreeNode 12 85 12 [1,8,7,0,6,0,4,10,11,2,3] [] [] t132040 = true := by
  decide +kernel
def t132039 : CertTree := (.conflictDup 1 3 5 7)
theorem t132039_ok : checkTreeNode 12 85 12 [1,8,7,0,6,11,4,10,0,2,3] [] [] t132039 = true := by
  decide +kernel
def t132038 : CertTree := (.branch false t167646 [(5,t167647),(8,t167648)])
theorem t132038_ok : checkTreeNode 12 85 12 [1,8,7,11,6,0,4,10,0,2,3] [] [] t132038 = true := by
  dsimp only [t132038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167646_ok,t167647_ok,t167648_ok]
  decide +kernel
def t132037 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132037_ok : checkTreeNode 12 85 12 [1,8,7,0,6,0,4,10,0,2,3] [11] [] t132037 = true := by
  decide +kernel
def t132036 : CertTree := (.branch false t167642 [(2,t167643),(5,t167644),(7,t167645)])
theorem t132036_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,4,0,9,2,3] [] [] t132036 = true := by
  dsimp only [t132036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167642_ok,t167643_ok,t167644_ok,t167645_ok]
  decide +kernel
def t132035 : CertTree := (.branch false t167638 [(3,t167639),(5,t167640),(7,t167641)])
theorem t132035_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,4,0,9,2,3] [] [] t132035 = true := by
  dsimp only [t132035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167638_ok,t167639_ok,t167640_ok,t167641_ok]
  decide +kernel
def t132034 : CertTree := (.conflictDup 4 6 8 11)
theorem t132034_ok : checkTreeNode 12 85 12 [1,7,0,0,6,10,4,9,11,2,3] [] [] t132034 = true := by
  decide +kernel
def t132033 : CertTree := (.branch false t167635 [(2,t167636),(8,t167637)])
theorem t132033_ok : checkTreeNode 12 85 12 [1,7,0,11,6,10,4,9,0,2,3] [] [] t132033 = true := by
  dsimp only [t132033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167635_ok,t167636_ok,t167637_ok]
  decide +kernel
def t132032 : CertTree := (.branch false t167632 [(3,t167633),(8,t167634)])
theorem t132032_ok : checkTreeNode 12 85 12 [1,7,11,0,6,10,4,9,0,2,3] [] [] t132032 = true := by
  dsimp only [t132032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167632_ok,t167633_ok,t167634_ok]
  decide +kernel
def t132031 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132031_ok : checkTreeNode 12 85 12 [1,7,0,0,6,10,4,9,0,2,3] [11] [] t132031 = true := by
  decide +kernel
def t132030 : CertTree := (.conflictDup 3 5 8 11)
theorem t132030_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,4,9,11,2,3] [] [] t132030 = true := by
  decide +kernel
def t132029 : CertTree := (.branch false t167629 [(2,t167630),(8,t167631)])
theorem t132029_ok : checkTreeNode 12 85 12 [1,7,0,10,6,11,4,9,0,2,3] [] [] t132029 = true := by
  dsimp only [t132029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167629_ok,t167630_ok,t167631_ok]
  decide +kernel
def t132028 : CertTree := (.branch false t167626 [(5,t167627),(8,t167628)])
theorem t132028_ok : checkTreeNode 12 85 12 [1,7,11,10,6,0,4,9,0,2,3] [] [] t132028 = true := by
  dsimp only [t132028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167626_ok,t167627_ok,t167628_ok]
  decide +kernel
def t132027 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132027_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,4,9,0,2,3] [11] [] t132027 = true := by
  decide +kernel
def t132026 : CertTree := (.conflictDup 6 8 8 10)
theorem t132026_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,4,9,11,2,3] [] [] t132026 = true := by
  decide +kernel
def t132025 : CertTree := (.conflictDup 1 3 4 6)
theorem t132025_ok : checkTreeNode 12 85 12 [1,7,10,0,6,11,4,9,0,2,3] [] [] t132025 = true := by
  decide +kernel
def t132024 : CertTree := (.conflictDup 1 3 3 5)
theorem t132024_ok : checkTreeNode 12 85 12 [1,7,10,11,6,0,4,9,0,2,3] [] [] t132024 = true := by
  decide +kernel
def t132023 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132023_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,4,9,0,2,3] [11] [] t132023 = true := by
  decide +kernel
def t132022 : CertTree := (.conflictDup 5 7 8 10)
theorem t132022_ok : checkTreeNode 12 85 12 [1,7,0,0,6,9,4,10,11,2,3] [] [] t132022 = true := by
  decide +kernel
def t132021 : CertTree := (.branch false t167623 [(2,t167624),(8,t167625)])
theorem t132021_ok : checkTreeNode 12 85 12 [1,7,0,11,6,9,4,10,0,2,3] [] [] t132021 = true := by
  dsimp only [t132021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167623_ok,t167624_ok,t167625_ok]
  decide +kernel
def t132020 : CertTree := (.conflictDup 0 3 4 7)
theorem t132020_ok : checkTreeNode 12 85 12 [1,7,11,0,6,9,4,10,0,2,3] [] [] t132020 = true := by
  decide +kernel
def t132019 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132019_ok : checkTreeNode 12 85 12 [1,7,0,0,6,9,4,10,0,2,3] [11] [] t132019 = true := by
  decide +kernel
def t132018 : CertTree := (.conflictDup 3 5 8 11)
theorem t132018_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,4,0,11,2,3] [] [] t132018 = true := by
  decide +kernel
def t132017 : CertTree := (.conflictDup 4 6 6 8)
theorem t132017_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,4,11,0,2,3] [] [] t132017 = true := by
  decide +kernel
def t132016 : CertTree := (.conflictDup 0 3 4 7)
theorem t132016_ok : checkTreeNode 12 85 12 [1,7,11,10,6,9,4,0,0,2,3] [] [] t132016 = true := by
  decide +kernel
def t132015 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t132015_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,4,0,0,2,3] [11] [] t132015 = true := by
  decide +kernel
def t132014 : CertTree := (.conflictDup 5 7 8 10)
theorem t132014_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,4,0,11,2,3] [] [] t132014 = true := by
  decide +kernel
def t132013 : CertTree := (.conflictDup 4 6 6 8)
theorem t132013_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,4,11,0,2,3] [] [] t132013 = true := by
  decide +kernel
def t132012 : CertTree := (.conflictDup 1 3 3 5)
theorem t132012_ok : checkTreeNode 12 85 12 [1,7,10,11,6,9,4,0,0,2,3] [] [] t132012 = true := by
  decide +kernel
def t132011 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t132011_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,4,0,0,2,3] [11] [] t132011 = true := by
  decide +kernel
def t132010 : CertTree := (.branch false t167620 [(2,t167621),(5,t167622)])
theorem t132010_ok : checkTreeNode 12 85 12 [1,7,0,9,6,0,4,10,11,2,3] [] [] t132010 = true := by
  dsimp only [t132010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167620_ok,t167621_ok,t167622_ok]
  decide +kernel
def t132009 : CertTree := (.conflictDup 3 5 5 7)
theorem t132009_ok : checkTreeNode 12 85 12 [1,7,0,9,6,11,4,10,0,2,3] [] [] t132009 = true := by
  decide +kernel
def t132008 : CertTree := (.branch false t167617 [(5,t167618),(8,t167619)])
theorem t132008_ok : checkTreeNode 12 85 12 [1,7,11,9,6,0,4,10,0,2,3] [] [] t132008 = true := by
  dsimp only [t132008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167617_ok,t167618_ok,t167619_ok]
  decide +kernel
def t132007 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132007_ok : checkTreeNode 12 85 12 [1,7,0,9,6,0,4,10,0,2,3] [11] [] t132007 = true := by
  decide +kernel
def t132006 : CertTree := (.conflictDup 4 6 8 11)
theorem t132006_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,4,0,11,2,3] [] [] t132006 = true := by
  decide +kernel
def t132005 : CertTree := (.conflictDup 3 5 6 8)
theorem t132005_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,4,11,0,2,3] [] [] t132005 = true := by
  decide +kernel
def t132004 : CertTree := (.conflictDup 2 4 4 7)
theorem t132004_ok : checkTreeNode 12 85 12 [1,7,11,9,6,10,4,0,0,2,3] [] [] t132004 = true := by
  decide +kernel
def t132003 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t132003_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,4,0,0,2,3] [11] [] t132003 = true := by
  decide +kernel
def t132002 : CertTree := (.branch false t167614 [(5,t167615),(7,t167616)])
theorem t132002_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,4,0,11,2,3] [] [] t132002 = true := by
  dsimp only [t132002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167614_ok,t167615_ok,t167616_ok]
  decide +kernel
def t132001 : CertTree := (.conflictDup 3 5 6 8)
theorem t132001_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,4,11,0,2,3] [] [] t132001 = true := by
  decide +kernel
def t132000 : CertTree := (.conflictDup 3 5 5 7)
theorem t132000_ok : checkTreeNode 12 85 12 [1,7,10,9,6,11,4,0,0,2,3] [] [] t132000 = true := by
  decide +kernel
def t131999 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131999_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,4,0,0,2,3] [11] [] t131999 = true := by
  decide +kernel
def t131998 : CertTree := (.conflictDup 6 8 8 11)
theorem t131998_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,4,11,10,2,3] [] [] t131998 = true := by
  decide +kernel
def t131997 : CertTree := (.conflictDup 5 7 8 11)
theorem t131997_ok : checkTreeNode 12 85 12 [1,7,9,0,6,11,4,0,10,2,3] [] [] t131997 = true := by
  decide +kernel
def t131996 : CertTree := (.conflictDup 0 3 3 5)
theorem t131996_ok : checkTreeNode 12 85 12 [1,7,9,11,6,0,4,0,10,2,3] [] [] t131996 = true := by
  decide +kernel
def t131995 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t131995_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,4,0,10,2,3] [11] [] t131995 = true := by
  decide +kernel
def t131994 : CertTree := (.conflictDup 1 3 8 11)
theorem t131994_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,4,10,11,2,3] [] [] t131994 = true := by
  decide +kernel
def t131993 : CertTree := (.conflictDup 0 3 4 6)
theorem t131993_ok : checkTreeNode 12 85 12 [1,7,9,0,6,11,4,10,0,2,3] [] [] t131993 = true := by
  decide +kernel
def t131992 : CertTree := (.conflictDup 0 3 3 5)
theorem t131992_ok : checkTreeNode 12 85 12 [1,7,9,11,6,0,4,10,0,2,3] [] [] t131992 = true := by
  decide +kernel
def t131991 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131991_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,4,10,0,2,3] [11] [] t131991 = true := by
  decide +kernel
def t131990 : CertTree := (.conflictDup 2 5 6 10)
theorem t131990_ok : checkTreeNode 12 85 12 [1,0,10,6,8,0,4,11,7,2,3] [] [] t131990 = true := by
  decide +kernel
def t131989 : CertTree := (.dual 9998 [(833,p 0x2e5a0e2106122082),(2500,p 0x21080a1082)] [])
theorem t131989_ok : checkTreeNode 12 85 12 [1,0,10,6,8,11,4,0,7,2,3] [] [] t131989 = true := by
  decide +kernel
def t131988 : CertTree := (.conflictDup 0 2 8 11)
theorem t131988_ok : checkTreeNode 12 85 12 [1,11,10,6,8,0,4,0,7,2,3] [] [] t131988 = true := by
  decide +kernel
def t131987 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t131987_ok : checkTreeNode 12 85 12 [1,0,10,6,8,0,4,0,7,2,3] [11] [] t131987 = true := by
  decide +kernel
def t131986 : CertTree := (.conflictDup 2 5 6 10)
theorem t131986_ok : checkTreeNode 12 85 12 [1,0,8,6,10,0,4,11,7,2,3] [] [] t131986 = true := by
  decide +kernel
def t131985 : CertTree := (.dual 9998 [(833,p 0x2e5a0e2106122082),(2500,p 0x21080a1082)] [])
theorem t131985_ok : checkTreeNode 12 85 12 [1,0,8,6,10,11,4,0,7,2,3] [] [] t131985 = true := by
  decide +kernel
def t131984 : CertTree := (.conflictDup 0 2 8 11)
theorem t131984_ok : checkTreeNode 12 85 12 [1,11,8,6,10,0,4,0,7,2,3] [] [] t131984 = true := by
  decide +kernel
def t131983 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t131983_ok : checkTreeNode 12 85 12 [1,0,8,6,10,0,4,0,7,2,3] [11] [] t131983 = true := by
  decide +kernel
def t131982 : CertTree := (.advance 5 7 t167613)
theorem t131982_ok : checkTreeNode 12 85 12 [1,9,0,6,0,8,4,7,0,2,3] [] [] t131982 = true := by
  dsimp only [t131982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167613_ok]
  decide +kernel
def t131981 : CertTree := (.branch false t167609 [(4,t167610),(5,t167611),(8,t167612)])
theorem t131981_ok : checkTreeNode 12 85 12 [1,9,8,6,0,0,4,7,0,2,3] [] [] t131981 = true := by
  dsimp only [t131981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167609_ok,t167610_ok,t167611_ok,t167612_ok]
  decide +kernel
def t131980 : CertTree := (.branch false t167605 [(2,t167606),(4,t167607),(8,t167608)])
theorem t131980_ok : checkTreeNode 12 85 12 [1,8,0,6,0,10,4,7,0,2,3] [] [] t131980 = true := by
  dsimp only [t131980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167605_ok,t167606_ok,t167607_ok,t167608_ok]
  decide +kernel
def t131979 : CertTree := (.branch false t167601 [(2,t167602),(5,t167603),(8,t167604)])
theorem t131979_ok : checkTreeNode 12 85 12 [1,8,0,6,10,0,4,7,0,2,3] [] [] t131979 = true := by
  dsimp only [t131979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167601_ok,t167602_ok,t167603_ok,t167604_ok]
  decide +kernel
def t131978 : CertTree := (.branch false t167597 [(4,t167598),(5,t167599),(8,t167600)])
theorem t131978_ok : checkTreeNode 12 85 12 [1,8,10,6,0,0,4,7,0,2,3] [] [] t131978 = true := by
  dsimp only [t131978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167597_ok,t167598_ok,t167599_ok,t167600_ok]
  decide +kernel
def t93805 : CertTree := (.branch false t132054 [(1,t132055),(5,t132056),(7,t132057)])
theorem t93805_ok : checkTreeNode 12 85 11 [1,0,7,9,6,0,4,0,8,2,3] [] [] t93805 = true := by
  dsimp only [t93805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132054_ok,t132055_ok,t132056_ok,t132057_ok]
  decide +kernel
def t93804 : CertTree := (.conflictDup 4 6 8 11)
theorem t93804_ok : checkTreeNode 12 85 11 [1,0,7,0,6,9,4,8,10,2,3] [] [] t93804 = true := by
  decide +kernel
def t93803 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93803_ok : checkTreeNode 12 85 11 [1,0,7,10,6,9,4,8,0,2,3] [] [] t93803 = true := by
  decide +kernel
def t93802 : CertTree := (.advance 0 2 t132053)
theorem t93802_ok : checkTreeNode 12 85 11 [1,10,7,0,6,9,4,8,0,2,3] [] [] t93802 = true := by
  dsimp only [t93802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132053_ok]
  decide +kernel
def t93801 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93801_ok : checkTreeNode 12 85 11 [1,0,7,0,6,9,4,8,0,2,3] [10] [] t93801 = true := by
  decide +kernel
def t93800 : CertTree := (.branch false t132049 [(3,t132050),(5,t132051),(8,t132052)])
theorem t93800_ok : checkTreeNode 12 85 11 [1,9,7,0,6,0,4,8,0,2,3] [] [] t93800 = true := by
  dsimp only [t93800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132049_ok,t132050_ok,t132051_ok,t132052_ok]
  decide +kernel
def t93799 : CertTree := (.conflictDup 5 7 8 10)
theorem t93799_ok : checkTreeNode 12 85 11 [1,0,7,0,6,8,4,9,10,2,3] [] [] t93799 = true := by
  decide +kernel
def t93798 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93798_ok : checkTreeNode 12 85 11 [1,0,7,10,6,8,4,9,0,2,3] [] [] t93798 = true := by
  decide +kernel
def t93797 : CertTree := (.conflictDup 0 3 4 7)
theorem t93797_ok : checkTreeNode 12 85 11 [1,10,7,0,6,8,4,9,0,2,3] [] [] t93797 = true := by
  decide +kernel
def t93796 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93796_ok : checkTreeNode 12 85 11 [1,0,7,0,6,8,4,9,0,2,3] [10] [] t93796 = true := by
  decide +kernel
def t93795 : CertTree := (.branch false t132045 [(3,t132046),(7,t132047),(8,t132048)])
theorem t93795_ok : checkTreeNode 12 85 11 [1,9,7,0,6,8,4,0,0,2,3] [] [] t93795 = true := by
  dsimp only [t93795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132045_ok,t132046_ok,t132047_ok,t132048_ok]
  decide +kernel
def t93794 : CertTree := (.branch false t132041 [(5,t132042),(7,t132043),(8,t132044)])
theorem t93794_ok : checkTreeNode 12 85 11 [1,9,7,8,6,0,4,0,0,2,3] [] [] t93794 = true := by
  dsimp only [t93794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132041_ok,t132042_ok,t132043_ok,t132044_ok]
  decide +kernel
def t93793 : CertTree := (.conflictDup 1 3 8 11)
theorem t93793_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,4,0,10,2,3] [] [] t93793 = true := by
  decide +kernel
def t93792 : CertTree := (.branch false t132037 [(3,t132038),(5,t132039),(8,t132040)])
theorem t93792_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,4,10,0,2,3] [] [] t93792 = true := by
  dsimp only [t93792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132037_ok,t132038_ok,t132039_ok,t132040_ok]
  decide +kernel
def t93791 : CertTree := (.conflictDup 0 3 4 6)
theorem t93791_ok : checkTreeNode 12 85 11 [1,8,7,0,6,10,4,0,0,2,3] [] [] t93791 = true := by
  decide +kernel
def t93790 : CertTree := (.conflictDup 0 3 3 5)
theorem t93790_ok : checkTreeNode 12 85 11 [1,8,7,10,6,0,4,0,0,2,3] [] [] t93790 = true := by
  decide +kernel
def t93789 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t93789_ok : checkTreeNode 12 85 11 [1,8,7,0,6,0,4,0,0,2,3] [10] [] t93789 = true := by
  decide +kernel
def t93788 : CertTree := (.conflictDup 6 8 8 11)
theorem t93788_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,4,10,9,2,3] [] [] t93788 = true := by
  decide +kernel
def t93787 : CertTree := (.conflictDup 5 7 8 11)
theorem t93787_ok : checkTreeNode 12 85 11 [1,7,0,0,6,10,4,0,9,2,3] [] [] t93787 = true := by
  decide +kernel
def t93786 : CertTree := (.advance 8 10 t132036)
theorem t93786_ok : checkTreeNode 12 85 11 [1,7,0,10,6,0,4,0,9,2,3] [] [] t93786 = true := by
  dsimp only [t93786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132036_ok]
  decide +kernel
def t93785 : CertTree := (.advance 8 10 t132035)
theorem t93785_ok : checkTreeNode 12 85 11 [1,7,10,0,6,0,4,0,9,2,3] [] [] t93785 = true := by
  dsimp only [t93785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132035_ok]
  decide +kernel
def t93784 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t93784_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,4,0,9,2,3] [10] [] t93784 = true := by
  decide +kernel
def t93783 : CertTree := (.dual 7 [(1,p 0x890628d2c418820c2)] [])
theorem t93783_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,4,9,10,2,3] [] [] t93783 = true := by
  decide +kernel
def t93782 : CertTree := (.branch false t132031 [(2,t132032),(3,t132033),(8,t132034)])
theorem t93782_ok : checkTreeNode 12 85 11 [1,7,0,0,6,10,4,9,0,2,3] [] [] t93782 = true := by
  dsimp only [t93782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132031_ok,t132032_ok,t132033_ok,t132034_ok]
  decide +kernel
def t93781 : CertTree := (.branch false t132027 [(2,t132028),(5,t132029),(8,t132030)])
theorem t93781_ok : checkTreeNode 12 85 11 [1,7,0,10,6,0,4,9,0,2,3] [] [] t93781 = true := by
  dsimp only [t93781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132027_ok,t132028_ok,t132029_ok,t132030_ok]
  decide +kernel
def t93780 : CertTree := (.branch false t132023 [(3,t132024),(5,t132025),(8,t132026)])
theorem t93780_ok : checkTreeNode 12 85 11 [1,7,10,0,6,0,4,9,0,2,3] [] [] t93780 = true := by
  dsimp only [t93780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132023_ok,t132024_ok,t132025_ok,t132026_ok]
  decide +kernel
def t93779 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93779_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,4,9,0,2,3] [10] [] t93779 = true := by
  decide +kernel
def t93778 : CertTree := (.conflictDup 4 6 8 11)
theorem t93778_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,4,0,10,2,3] [] [] t93778 = true := by
  decide +kernel
def t93777 : CertTree := (.branch false t132019 [(2,t132020),(3,t132021),(8,t132022)])
theorem t93777_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,4,10,0,2,3] [] [] t93777 = true := by
  dsimp only [t93777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132019_ok,t132020_ok,t132021_ok,t132022_ok]
  decide +kernel
def t93776 : CertTree := (.branch false t132015 [(2,t132016),(7,t132017),(8,t132018)])
theorem t93776_ok : checkTreeNode 12 85 11 [1,7,0,10,6,9,4,0,0,2,3] [] [] t93776 = true := by
  dsimp only [t93776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132015_ok,t132016_ok,t132017_ok,t132018_ok]
  decide +kernel
def t93775 : CertTree := (.branch false t132011 [(3,t132012),(7,t132013),(8,t132014)])
theorem t93775_ok : checkTreeNode 12 85 11 [1,7,10,0,6,9,4,0,0,2,3] [] [] t93775 = true := by
  dsimp only [t93775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132011_ok,t132012_ok,t132013_ok,t132014_ok]
  decide +kernel
def t93774 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t93774_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,4,0,0,2,3] [10] [] t93774 = true := by
  decide +kernel
def t93773 : CertTree := (.conflictDup 3 5 8 11)
theorem t93773_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,4,0,10,2,3] [] [] t93773 = true := by
  decide +kernel
def t93772 : CertTree := (.branch false t132007 [(2,t132008),(5,t132009),(8,t132010)])
theorem t93772_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,4,10,0,2,3] [] [] t93772 = true := by
  dsimp only [t93772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132007_ok,t132008_ok,t132009_ok,t132010_ok]
  decide +kernel
def t93771 : CertTree := (.branch false t132003 [(2,t132004),(7,t132005),(8,t132006)])
theorem t93771_ok : checkTreeNode 12 85 11 [1,7,0,9,6,10,4,0,0,2,3] [] [] t93771 = true := by
  dsimp only [t93771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132003_ok,t132004_ok,t132005_ok,t132006_ok]
  decide +kernel
def t93770 : CertTree := (.branch false t131999 [(5,t132000),(7,t132001),(8,t132002)])
theorem t93770_ok : checkTreeNode 12 85 11 [1,7,10,9,6,0,4,0,0,2,3] [] [] t93770 = true := by
  dsimp only [t93770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131999_ok,t132000_ok,t132001_ok,t132002_ok]
  decide +kernel
def t93769 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t93769_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,4,0,0,2,3] [10] [] t93769 = true := by
  decide +kernel
def t93768 : CertTree := (.branch false t131995 [(3,t131996),(5,t131997),(7,t131998)])
theorem t93768_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,4,0,10,2,3] [] [] t93768 = true := by
  dsimp only [t93768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131995_ok,t131996_ok,t131997_ok,t131998_ok]
  decide +kernel
def t93767 : CertTree := (.branch false t131991 [(3,t131992),(5,t131993),(8,t131994)])
theorem t93767_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,4,10,0,2,3] [] [] t93767 = true := by
  dsimp only [t93767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131991_ok,t131992_ok,t131993_ok,t131994_ok]
  decide +kernel
def t93766 : CertTree := (.conflictDup 1 3 4 6)
theorem t93766_ok : checkTreeNode 12 85 11 [1,7,9,0,6,10,4,0,0,2,3] [] [] t93766 = true := by
  decide +kernel
def t93765 : CertTree := (.conflictDup 1 3 3 5)
theorem t93765_ok : checkTreeNode 12 85 11 [1,7,9,10,6,0,4,0,0,2,3] [] [] t93765 = true := by
  decide +kernel
def t93764 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t93764_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,4,0,0,2,3] [10] [] t93764 = true := by
  decide +kernel
def t93763 : CertTree := (.conflictDup 3 5 6 8)
theorem t93763_ok : checkTreeNode 12 85 11 [1,0,0,6,8,0,4,10,7,2,3] [] [] t93763 = true := by
  decide +kernel
def t93762 : CertTree := (.conflictDup 3 5 5 7)
theorem t93762_ok : checkTreeNode 12 85 11 [1,0,0,6,8,10,4,0,7,2,3] [] [] t93762 = true := by
  decide +kernel
def t93761 : CertTree := (.branch false t131987 [(1,t131988),(5,t131989),(7,t131990)])
theorem t93761_ok : checkTreeNode 12 85 11 [1,0,10,6,8,0,4,0,7,2,3] [] [] t93761 = true := by
  dsimp only [t93761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131987_ok,t131988_ok,t131989_ok,t131990_ok]
  decide +kernel
def t93760 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439882c418820c2),(2,p 0x631818c6)] [])
theorem t93760_ok : checkTreeNode 12 85 11 [1,10,0,6,8,0,4,0,7,2,3] [] [] t93760 = true := by
  decide +kernel
def t93759 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t93759_ok : checkTreeNode 12 85 11 [1,0,0,6,8,0,4,0,7,2,3] [10] [] t93759 = true := by
  decide +kernel
def t93758 : CertTree := (.conflictDup 2 4 6 8)
theorem t93758_ok : checkTreeNode 12 85 11 [1,0,8,6,0,0,4,10,7,2,3] [] [] t93758 = true := by
  decide +kernel
def t93757 : CertTree := (.conflictDup 2 4 5 7)
theorem t93757_ok : checkTreeNode 12 85 11 [1,0,8,6,0,10,4,0,7,2,3] [] [] t93757 = true := by
  decide +kernel
def t93756 : CertTree := (.branch false t131983 [(1,t131984),(5,t131985),(7,t131986)])
theorem t93756_ok : checkTreeNode 12 85 11 [1,0,8,6,10,0,4,0,7,2,3] [] [] t93756 = true := by
  dsimp only [t93756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131983_ok,t131984_ok,t131985_ok,t131986_ok]
  decide +kernel
def t93755 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t93755_ok : checkTreeNode 12 85 11 [1,10,8,6,0,0,4,0,7,2,3] [] [] t93755 = true := by
  decide +kernel
def t93754 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t93754_ok : checkTreeNode 12 85 11 [1,0,8,6,0,0,4,0,7,2,3] [10] [] t93754 = true := by
  decide +kernel
def t93753 : CertTree := (.conflictDup 2 4 8 11)
theorem t93753_ok : checkTreeNode 12 85 11 [1,0,9,6,0,8,4,7,10,2,3] [] [] t93753 = true := by
  decide +kernel
def t93752 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93752_ok : checkTreeNode 12 85 11 [1,0,9,6,10,8,4,7,0,2,3] [] [] t93752 = true := by
  decide +kernel
def t93751 : CertTree := (.conflictDup 0 2 6 8)
theorem t93751_ok : checkTreeNode 12 85 11 [1,10,9,6,0,8,4,7,0,2,3] [] [] t93751 = true := by
  decide +kernel
def t93750 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93750_ok : checkTreeNode 12 85 11 [1,0,9,6,0,8,4,7,0,2,3] [10] [] t93750 = true := by
  decide +kernel
def t93749 : CertTree := (.advance 6 8 t131982)
theorem t93749_ok : checkTreeNode 12 85 11 [1,9,0,6,0,8,4,7,0,2,3] [] [] t93749 = true := by
  dsimp only [t93749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131982_ok]
  decide +kernel
def t93748 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93748_ok : checkTreeNode 12 85 11 [1,0,8,6,0,9,4,7,10,2,3] [] [] t93748 = true := by
  decide +kernel
def t93747 : CertTree := (.dual 9999 [(909,p 0x5cb4a05a4e29261a3082),(227,p 0xe1882)] [])
theorem t93747_ok : checkTreeNode 12 85 11 [1,0,8,6,10,9,4,7,0,2,3] [] [] t93747 = true := by
  decide +kernel
def t93746 : CertTree := (.conflictDup 0 2 6 8)
theorem t93746_ok : checkTreeNode 12 85 11 [1,10,8,6,0,9,4,7,0,2,3] [] [] t93746 = true := by
  decide +kernel
def t93745 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93745_ok : checkTreeNode 12 85 11 [1,0,8,6,0,9,4,7,0,2,3] [10] [] t93745 = true := by
  decide +kernel
def t93744 : CertTree := (.advance 6 8 t131981)
theorem t93744_ok : checkTreeNode 12 85 11 [1,9,8,6,0,0,4,7,0,2,3] [] [] t93744 = true := by
  dsimp only [t93744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131981_ok]
  decide +kernel
def t93743 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93743_ok : checkTreeNode 12 85 11 [1,8,0,6,0,0,4,7,10,2,3] [] [] t93743 = true := by
  decide +kernel
def t93742 : CertTree := (.advance 6 8 t131980)
theorem t93742_ok : checkTreeNode 12 85 11 [1,8,0,6,0,10,4,7,0,2,3] [] [] t93742 = true := by
  dsimp only [t93742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131980_ok]
  decide +kernel
def t93741 : CertTree := (.advance 6 8 t131979)
theorem t93741_ok : checkTreeNode 12 85 11 [1,8,0,6,10,0,4,7,0,2,3] [] [] t93741 = true := by
  dsimp only [t93741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131979_ok]
  decide +kernel
def t93740 : CertTree := (.advance 6 8 t131978)
theorem t93740_ok : checkTreeNode 12 85 11 [1,8,10,6,0,0,4,7,0,2,3] [] [] t93740 = true := by
  dsimp only [t93740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131978_ok]
  decide +kernel
def t93739 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93739_ok : checkTreeNode 12 85 11 [1,8,0,6,0,0,4,7,0,2,3] [10] [] t93739 = true := by
  decide +kernel
def t57023 : CertTree := (.conflictDup 6 8 8 11)
theorem t57023_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,4,9,8,2,3] [] [] t57023 = true := by
  decide +kernel
def t57022 : CertTree := (.conflictDup 5 7 8 11)
theorem t57022_ok : checkTreeNode 12 85 10 [1,0,7,0,6,9,4,0,8,2,3] [] [] t57022 = true := by
  decide +kernel
def t57021 : CertTree := (.advance 8 10 t93805)
theorem t57021_ok : checkTreeNode 12 85 10 [1,0,7,9,6,0,4,0,8,2,3] [] [] t57021 = true := by
  dsimp only [t57021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93805_ok]
  decide +kernel
def t57020 : CertTree := (.conflictDup 0 2 8 10)
theorem t57020_ok : checkTreeNode 12 85 10 [1,9,7,0,6,0,4,0,8,2,3] [] [] t57020 = true := by
  decide +kernel
def t57019 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t57019_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,4,0,8,2,3] [9] [] t57019 = true := by
  decide +kernel
def t57018 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57018_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,4,8,9,2,3] [] [] t57018 = true := by
  decide +kernel
def t57017 : CertTree := (.branch false t93801 [(1,t93802),(3,t93803),(8,t93804)])
theorem t57017_ok : checkTreeNode 12 85 10 [1,0,7,0,6,9,4,8,0,2,3] [] [] t57017 = true := by
  dsimp only [t57017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93801_ok,t93802_ok,t93803_ok,t93804_ok]
  decide +kernel
def t57016 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57016_ok : checkTreeNode 12 85 10 [1,0,7,9,6,0,4,8,0,2,3] [] [] t57016 = true := by
  decide +kernel
def t57015 : CertTree := (.advance 0 2 t93800)
theorem t57015_ok : checkTreeNode 12 85 10 [1,9,7,0,6,0,4,8,0,2,3] [] [] t57015 = true := by
  dsimp only [t57015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93800_ok]
  decide +kernel
def t57014 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57014_ok : checkTreeNode 12 85 10 [1,0,7,0,6,0,4,8,0,2,3] [9] [] t57014 = true := by
  decide +kernel
def t57013 : CertTree := (.conflictDup 4 6 8 11)
theorem t57013_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,4,0,9,2,3] [] [] t57013 = true := by
  decide +kernel
def t57012 : CertTree := (.branch false t93796 [(1,t93797),(3,t93798),(8,t93799)])
theorem t57012_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,4,9,0,2,3] [] [] t57012 = true := by
  dsimp only [t57012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93796_ok,t93797_ok,t93798_ok,t93799_ok]
  decide +kernel
def t57011 : CertTree := (.dual 10000 [(714,p 0x175cb41c4a0c2105162882),(238,p 0xba2420e2106122082),(715,p 0x5d121070e1882)] [])
theorem t57011_ok : checkTreeNode 12 85 10 [1,0,7,9,6,8,4,0,0,2,3] [] [] t57011 = true := by
  decide +kernel
def t57010 : CertTree := (.advance 0 2 t93795)
theorem t57010_ok : checkTreeNode 12 85 10 [1,9,7,0,6,8,4,0,0,2,3] [] [] t57010 = true := by
  dsimp only [t57010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93795_ok]
  decide +kernel
def t57009 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t57009_ok : checkTreeNode 12 85 10 [1,0,7,0,6,8,4,0,0,2,3] [9] [] t57009 = true := by
  decide +kernel
def t57008 : CertTree := (.conflictDup 3 5 8 11)
theorem t57008_ok : checkTreeNode 12 85 10 [1,0,7,8,6,0,4,0,9,2,3] [] [] t57008 = true := by
  decide +kernel
def t57007 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57007_ok : checkTreeNode 12 85 10 [1,0,7,8,6,0,4,9,0,2,3] [] [] t57007 = true := by
  decide +kernel
def t57006 : CertTree := (.conflictDup 2 4 4 6)
theorem t57006_ok : checkTreeNode 12 85 10 [1,0,7,8,6,9,4,0,0,2,3] [] [] t57006 = true := by
  decide +kernel
def t57005 : CertTree := (.advance 0 2 t93794)
theorem t57005_ok : checkTreeNode 12 85 10 [1,9,7,8,6,0,4,0,0,2,3] [] [] t57005 = true := by
  dsimp only [t57005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93794_ok]
  decide +kernel
def t57004 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t57004_ok : checkTreeNode 12 85 10 [1,0,7,8,6,0,4,0,0,2,3] [9] [] t57004 = true := by
  decide +kernel
def t57003 : CertTree := (.branch false t93789 [(3,t93790),(5,t93791),(7,t93792),(8,t93793)])
theorem t57003_ok : checkTreeNode 12 85 10 [1,8,7,0,6,0,4,0,0,2,3] [] [] t57003 = true := by
  dsimp only [t57003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93789_ok,t93790_ok,t93791_ok,t93792_ok,t93793_ok]
  decide +kernel
def t57002 : CertTree := (.branch false t93784 [(2,t93785),(3,t93786),(5,t93787),(7,t93788)])
theorem t57002_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,4,0,9,2,3] [] [] t57002 = true := by
  dsimp only [t57002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93784_ok,t93785_ok,t93786_ok,t93787_ok,t93788_ok]
  decide +kernel
def t57001 : CertTree := (.branch false t93779 [(2,t93780),(3,t93781),(5,t93782),(8,t93783)])
theorem t57001_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,4,9,0,2,3] [] [] t57001 = true := by
  dsimp only [t57001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93779_ok,t93780_ok,t93781_ok,t93782_ok,t93783_ok]
  decide +kernel
def t57000 : CertTree := (.branch false t93774 [(2,t93775),(3,t93776),(7,t93777),(8,t93778)])
theorem t57000_ok : checkTreeNode 12 85 10 [1,7,0,0,6,9,4,0,0,2,3] [] [] t57000 = true := by
  dsimp only [t57000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93774_ok,t93775_ok,t93776_ok,t93777_ok,t93778_ok]
  decide +kernel
def t56999 : CertTree := (.branch false t93769 [(2,t93770),(5,t93771),(7,t93772),(8,t93773)])
theorem t56999_ok : checkTreeNode 12 85 10 [1,7,0,9,6,0,4,0,0,2,3] [] [] t56999 = true := by
  dsimp only [t56999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93769_ok,t93770_ok,t93771_ok,t93772_ok,t93773_ok]
  decide +kernel
def t56998 : CertTree := (.branch false t93764 [(3,t93765),(5,t93766),(7,t93767),(8,t93768)])
theorem t56998_ok : checkTreeNode 12 85 10 [1,7,9,0,6,0,4,0,0,2,3] [] [] t56998 = true := by
  dsimp only [t56998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93764_ok,t93765_ok,t93766_ok,t93767_ok,t93768_ok]
  decide +kernel
def t56997 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t56997_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,4,0,0,2,3] [9] [] t56997 = true := by
  decide +kernel
def t56996 : CertTree := (.branch false t93759 [(1,t93760),(2,t93761),(5,t93762),(7,t93763)])
theorem t56996_ok : checkTreeNode 12 85 10 [1,0,0,6,8,0,4,0,7,2,3] [] [] t56996 = true := by
  dsimp only [t56996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93759_ok,t93760_ok,t93761_ok,t93762_ok,t93763_ok]
  decide +kernel
def t56995 : CertTree := (.branch false t93754 [(1,t93755),(4,t93756),(5,t93757),(7,t93758)])
theorem t56995_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,4,0,7,2,3] [] [] t56995 = true := by
  dsimp only [t56995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93754_ok,t93755_ok,t93756_ok,t93757_ok,t93758_ok]
  decide +kernel
def t56994 : CertTree := (.conflictDup 6 8 8 10)
theorem t56994_ok : checkTreeNode 12 85 10 [1,0,0,6,0,8,4,7,9,2,3] [] [] t56994 = true := by
  decide +kernel
def t56993 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56993_ok : checkTreeNode 12 85 10 [1,0,0,6,9,8,4,7,0,2,3] [] [] t56993 = true := by
  decide +kernel
def t56992 : CertTree := (.branch false t93750 [(1,t93751),(4,t93752),(8,t93753)])
theorem t56992_ok : checkTreeNode 12 85 10 [1,0,9,6,0,8,4,7,0,2,3] [] [] t56992 = true := by
  dsimp only [t56992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93750_ok,t93751_ok,t93752_ok,t93753_ok]
  decide +kernel
def t56991 : CertTree := (.advance 0 2 t93749)
theorem t56991_ok : checkTreeNode 12 85 10 [1,9,0,6,0,8,4,7,0,2,3] [] [] t56991 = true := by
  dsimp only [t56991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93749_ok]
  decide +kernel
def t56990 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56990_ok : checkTreeNode 12 85 10 [1,0,0,6,0,8,4,7,0,2,3] [9] [] t56990 = true := by
  decide +kernel
def t56989 : CertTree := (.conflictDup 2 4 8 11)
theorem t56989_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,4,7,9,2,3] [] [] t56989 = true := by
  decide +kernel
def t56988 : CertTree := (.branch false t93745 [(1,t93746),(4,t93747),(8,t93748)])
theorem t56988_ok : checkTreeNode 12 85 10 [1,0,8,6,0,9,4,7,0,2,3] [] [] t56988 = true := by
  dsimp only [t56988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93745_ok,t93746_ok,t93747_ok,t93748_ok]
  decide +kernel
def t56987 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t56987_ok : checkTreeNode 12 85 10 [1,0,8,6,9,0,4,7,0,2,3] [] [] t56987 = true := by
  decide +kernel
def t56986 : CertTree := (.advance 0 2 t93744)
theorem t56986_ok : checkTreeNode 12 85 10 [1,9,8,6,0,0,4,7,0,2,3] [] [] t56986 = true := by
  dsimp only [t56986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93744_ok]
  decide +kernel
def t56985 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56985_ok : checkTreeNode 12 85 10 [1,0,8,6,0,0,4,7,0,2,3] [9] [] t56985 = true := by
  decide +kernel
def t56984 : CertTree := (.branch false t93739 [(2,t93740),(4,t93741),(5,t93742),(8,t93743)])
theorem t56984_ok : checkTreeNode 12 85 10 [1,8,0,6,0,0,4,7,0,2,3] [] [] t56984 = true := by
  dsimp only [t56984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93739_ok,t93740_ok,t93741_ok,t93742_ok,t93743_ok]
  decide +kernel
def t30447 : CertTree := (.branch false t57019 [(1,t57020),(3,t57021),(5,t57022),(7,t57023)])
theorem t30447_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,4,0,8,2,3] [] [] t30447 = true := by
  dsimp only [t30447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57019_ok,t57020_ok,t57021_ok,t57022_ok,t57023_ok]
  decide +kernel
def t30446 : CertTree := (.branch false t57014 [(1,t57015),(3,t57016),(5,t57017),(8,t57018)])
theorem t30446_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,4,8,0,2,3] [] [] t30446 = true := by
  dsimp only [t30446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57014_ok,t57015_ok,t57016_ok,t57017_ok,t57018_ok]
  decide +kernel
def t30445 : CertTree := (.branch false t57009 [(1,t57010),(3,t57011),(7,t57012),(8,t57013)])
theorem t30445_ok : checkTreeNode 12 85 9 [1,0,7,0,6,8,4,0,0,2,3] [] [] t30445 = true := by
  dsimp only [t30445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57009_ok,t57010_ok,t57011_ok,t57012_ok,t57013_ok]
  decide +kernel
def t30444 : CertTree := (.branch false t57004 [(1,t57005),(5,t57006),(7,t57007),(8,t57008)])
theorem t30444_ok : checkTreeNode 12 85 9 [1,0,7,8,6,0,4,0,0,2,3] [] [] t30444 = true := by
  dsimp only [t30444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57004_ok,t57005_ok,t57006_ok,t57007_ok,t57008_ok]
  decide +kernel
def t30443 : CertTree := (.advance 0 2 t57003)
theorem t30443_ok : checkTreeNode 12 85 9 [1,8,7,0,6,0,4,0,0,2,3] [] [] t30443 = true := by
  dsimp only [t30443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57003_ok]
  decide +kernel
def t30442 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t30442_ok : checkTreeNode 12 85 9 [1,0,7,0,6,0,4,0,0,2,3] [8] [] t30442 = true := by
  decide +kernel
def t30441 : CertTree := (.branch false t56997 [(2,t56998),(3,t56999),(5,t57000),(7,t57001),(8,t57002)])
theorem t30441_ok : checkTreeNode 12 85 9 [1,7,0,0,6,0,4,0,0,2,3] [] [] t30441 = true := by
  dsimp only [t30441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56997_ok,t56998_ok,t56999_ok,t57000_ok,t57001_ok,t57002_ok]
  decide +kernel
def t30440 : CertTree := (.conflictDup 6 8 8 11)
theorem t30440_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,4,8,7,2,3] [] [] t30440 = true := by
  decide +kernel
def t30439 : CertTree := (.conflictDup 5 7 8 11)
theorem t30439_ok : checkTreeNode 12 85 9 [1,0,0,6,0,8,4,0,7,2,3] [] [] t30439 = true := by
  decide +kernel
def t30438 : CertTree := (.advance 8 10 t56996)
theorem t30438_ok : checkTreeNode 12 85 9 [1,0,0,6,8,0,4,0,7,2,3] [] [] t30438 = true := by
  dsimp only [t30438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56996_ok]
  decide +kernel
def t30437 : CertTree := (.advance 8 10 t56995)
theorem t30437_ok : checkTreeNode 12 85 9 [1,0,8,6,0,0,4,0,7,2,3] [] [] t30437 = true := by
  dsimp only [t30437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56995_ok]
  decide +kernel
def t30436 : CertTree := (.conflictDup 0 2 8 10)
theorem t30436_ok : checkTreeNode 12 85 9 [1,8,0,6,0,0,4,0,7,2,3] [] [] t30436 = true := by
  decide +kernel
def t30435 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t30435_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,4,0,7,2,3] [8] [] t30435 = true := by
  decide +kernel
def t30434 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t30434_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,4,7,8,2,3] [] [] t30434 = true := by
  decide +kernel
def t30433 : CertTree := (.branch false t56990 [(1,t56991),(2,t56992),(4,t56993),(8,t56994)])
theorem t30433_ok : checkTreeNode 12 85 9 [1,0,0,6,0,8,4,7,0,2,3] [] [] t30433 = true := by
  dsimp only [t30433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56990_ok,t56991_ok,t56992_ok,t56993_ok,t56994_ok]
  decide +kernel
def t30432 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30432_ok : checkTreeNode 12 85 9 [1,0,0,6,8,0,4,7,0,2,3] [] [] t30432 = true := by
  decide +kernel
def t30431 : CertTree := (.branch false t56985 [(1,t56986),(4,t56987),(5,t56988),(8,t56989)])
theorem t30431_ok : checkTreeNode 12 85 9 [1,0,8,6,0,0,4,7,0,2,3] [] [] t30431 = true := by
  dsimp only [t30431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56985_ok,t56986_ok,t56987_ok,t56988_ok,t56989_ok]
  decide +kernel
def t30430 : CertTree := (.advance 0 2 t56984)
theorem t30430_ok : checkTreeNode 12 85 9 [1,8,0,6,0,0,4,7,0,2,3] [] [] t30430 = true := by
  dsimp only [t30430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56984_ok]
  decide +kernel
def t30429 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t30429_ok : checkTreeNode 12 85 9 [1,0,0,6,0,0,4,7,0,2,3] [8] [] t30429 = true := by
  decide +kernel
def t15352 : CertTree := (.branch false t30442 [(1,t30443),(3,t30444),(5,t30445),(7,t30446),(8,t30447)])
theorem t15352_ok : checkTreeNode 12 85 8 [1,0,7,0,6,0,4,0,0,2,3] [] [] t15352 = true := by
  dsimp only [t15352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30442_ok,t30443_ok,t30444_ok,t30445_ok,t30446_ok,t30447_ok]
  decide +kernel
def t15351 : CertTree := (.advance 0 2 t30441)
theorem t15351_ok : checkTreeNode 12 85 8 [1,7,0,0,6,0,4,0,0,2,3] [] [] t15351 = true := by
  dsimp only [t15351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30441_ok]
  decide +kernel
def t15350 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t15350_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,4,0,0,2,3] [7] [] t15350 = true := by
  decide +kernel
def t15349 : CertTree := (.branch false t30435 [(1,t30436),(2,t30437),(4,t30438),(5,t30439),(7,t30440)])
theorem t15349_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,4,0,7,2,3] [] [] t15349 = true := by
  dsimp only [t15349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30435_ok,t30436_ok,t30437_ok,t30438_ok,t30439_ok,t30440_ok]
  decide +kernel
def t15348 : CertTree := (.branch false t30429 [(1,t30430),(2,t30431),(4,t30432),(5,t30433),(8,t30434)])
theorem t15348_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,4,7,0,2,3] [] [] t15348 = true := by
  dsimp only [t15348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30429_ok,t30430_ok,t30431_ok,t30432_ok,t30433_ok,t30434_ok]
  decide +kernel
end Pure12L85
