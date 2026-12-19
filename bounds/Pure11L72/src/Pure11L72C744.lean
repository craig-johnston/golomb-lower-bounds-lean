import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230015 : CertTree := (.conflictDup 0 3 7 10)
theorem t230015_ok : checkTreeNode 11 72 18 [1,3,17,9,6,7,5,11,8,2] [14] [] t230015 = true := by
  decide +kernel
def t230014 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230014_ok : checkTreeNode 11 72 18 [1,3,0,9,6,7,5,11,8,2] [17,14] [] t230014 = true := by
  decide +kernel
def t230013 : CertTree := (.conflictDup 0 3 7 10)
theorem t230013_ok : checkTreeNode 11 72 18 [1,3,17,7,6,9,5,11,8,2] [12] [] t230013 = true := by
  decide +kernel
def t230012 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230012_ok : checkTreeNode 11 72 18 [1,3,0,7,6,9,5,11,8,2] [17,12] [] t230012 = true := by
  decide +kernel
def t229042 : CertTree := (.branch false t230014 [(2,t230015)])
theorem t229042_ok : checkTreeNode 11 72 17 [1,3,0,9,6,7,5,11,8,2] [14] [] t229042 = true := by
  dsimp only [t229042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230014_ok,t230015_ok]
  decide +kernel
def t229041 : CertTree := (.branch false t230012 [(2,t230013)])
theorem t229041_ok : checkTreeNode 11 72 17 [1,3,0,7,6,9,5,11,8,2] [12] [] t229041 = true := by
  dsimp only [t229041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230012_ok,t230013_ok]
  decide +kernel
def t226826 : CertTree := (.advance 6 8 t229042)
theorem t226826_ok : checkTreeNode 11 72 16 [1,3,0,9,6,7,5,11,8,2] [14] [] t226826 = true := by
  dsimp only [t226826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229042_ok]
  decide +kernel
def t226825 : CertTree := (.advance 6 8 t229041)
theorem t226825_ok : checkTreeNode 11 72 16 [1,3,0,7,6,9,5,11,8,2] [12] [] t226825 = true := by
  dsimp only [t226825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229041_ok]
  decide +kernel
def t222563 : CertTree := (.conflictDup 2 4 7 10)
theorem t222563_ok : checkTreeNode 11 72 15 [1,3,8,14,6,10,5,13,7,2] [] [] t222563 = true := by
  decide +kernel
def t222562 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t222562_ok : checkTreeNode 11 72 15 [1,3,8,0,6,10,5,13,7,2] [14] [] t222562 = true := by
  decide +kernel
def t222561 : CertTree := (.conflictDup 1 4 6 10)
theorem t222561_ok : checkTreeNode 11 72 15 [1,3,14,9,6,7,5,11,8,2] [] [] t222561 = true := by
  decide +kernel
def t222560 : CertTree := (.advance 3 5 t226826)
theorem t222560_ok : checkTreeNode 11 72 15 [1,3,0,9,6,7,5,11,8,2] [14] [] t222560 = true := by
  dsimp only [t222560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226826_ok]
  decide +kernel
def t222559 : CertTree := (.conflictDup 3 6 7 9)
theorem t222559_ok : checkTreeNode 11 72 15 [1,3,0,9,6,7,5,14,8,2] [11] [] t222559 = true := by
  decide +kernel
def t222558 : CertTree := (.conflictDup 0 3 4 7)
theorem t222558_ok : checkTreeNode 11 72 15 [1,3,14,9,6,7,5,0,8,2] [11] [] t222558 = true := by
  decide +kernel
def t222557 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222557_ok : checkTreeNode 11 72 15 [1,3,0,9,6,7,5,0,8,2] [14,11] [] t222557 = true := by
  decide +kernel
def t222556 : CertTree := (.advance 4 6 t226825)
theorem t222556_ok : checkTreeNode 11 72 15 [1,3,0,7,6,9,5,11,8,2] [12] [] t222556 = true := by
  dsimp only [t222556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226825_ok]
  decide +kernel
def t222555 : CertTree := (.conflictDup 2 4 7 10)
theorem t222555_ok : checkTreeNode 11 72 15 [1,3,14,7,6,12,5,11,8,2] [9] [] t222555 = true := by
  decide +kernel
def t222554 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222554_ok : checkTreeNode 11 72 15 [1,3,0,7,6,12,5,11,8,2] [14,9] [] t222554 = true := by
  decide +kernel
def t212598 : CertTree := (.conflictDup 4 6 7 10)
theorem t212598_ok : checkTreeNode 11 72 14 [1,3,8,0,6,13,5,10,7,2] [] [] t212598 = true := by
  decide +kernel
def t212597 : CertTree := (.conflictDup 3 5 7 10)
theorem t212597_ok : checkTreeNode 11 72 14 [1,3,8,13,6,0,5,10,7,2] [] [] t212597 = true := by
  decide +kernel
def t212596 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t212596_ok : checkTreeNode 11 72 14 [1,3,8,0,6,0,5,10,7,2] [13] [] t212596 = true := by
  decide +kernel
def t212595 : CertTree := (.branch false t222562 [(3,t222563)])
theorem t212595_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,5,13,7,2] [] [] t212595 = true := by
  dsimp only [t212595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222562_ok,t222563_ok]
  decide +kernel
def t212594 : CertTree := (.conflictDup 2 4 4 7)
theorem t212594_ok : checkTreeNode 11 72 14 [1,3,8,13,6,10,5,0,7,2] [] [] t212594 = true := by
  decide +kernel
def t212593 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t212593_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,5,0,7,2] [13] [] t212593 = true := by
  decide +kernel
def t212592 : CertTree := (.conflictDup 0 4 7 10)
theorem t212592_ok : checkTreeNode 11 72 14 [1,3,8,10,6,0,5,13,7,2] [] [] t212592 = true := by
  decide +kernel
def t212591 : CertTree := (.conflictDup 2 4 5 7)
theorem t212591_ok : checkTreeNode 11 72 14 [1,3,8,10,6,13,5,0,7,2] [] [] t212591 = true := by
  decide +kernel
def t212590 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t212590_ok : checkTreeNode 11 72 14 [1,3,8,10,6,0,5,0,7,2] [13] [] t212590 = true := by
  decide +kernel
def t212589 : CertTree := (.conflictDup 2 5 6 10)
theorem t212589_ok : checkTreeNode 11 72 14 [1,3,11,10,6,12,5,13,7,2] [8] [] t212589 = true := by
  decide +kernel
def t212588 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212588_ok : checkTreeNode 11 72 14 [1,3,11,10,6,12,5,0,7,2] [13,8] [] t212588 = true := by
  decide +kernel
def t212587 : CertTree := (.conflictDup 5 7 7 10)
theorem t212587_ok : checkTreeNode 11 72 14 [1,3,0,8,6,13,5,7,9,2] [10] [] t212587 = true := by
  decide +kernel
def t212586 : CertTree := (.conflictDup 1 3 7 9)
theorem t212586_ok : checkTreeNode 11 72 14 [1,3,13,8,6,0,5,7,9,2] [10] [] t212586 = true := by
  decide +kernel
def t212585 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t212585_ok : checkTreeNode 11 72 14 [1,3,0,8,6,0,5,7,9,2] [13,10] [] t212585 = true := by
  decide +kernel
def t212584 : CertTree := (.branch false t222560 [(2,t222561)])
theorem t212584_ok : checkTreeNode 11 72 14 [1,3,0,9,6,7,5,11,8,2] [] [] t212584 = true := by
  dsimp only [t212584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222560_ok,t222561_ok]
  decide +kernel
def t212583 : CertTree := (.branch false t222557 [(2,t222558),(7,t222559)])
theorem t212583_ok : checkTreeNode 11 72 14 [1,3,0,9,6,7,5,0,8,2] [11] [] t212583 = true := by
  dsimp only [t212583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222557_ok,t222558_ok,t222559_ok]
  decide +kernel
def t212582 : CertTree := (.advance 5 7 t222556)
theorem t212582_ok : checkTreeNode 11 72 14 [1,3,0,7,6,9,5,11,8,2] [12] [] t212582 = true := by
  dsimp only [t212582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222556_ok]
  decide +kernel
def t212581 : CertTree := (.branch false t222554 [(2,t222555)])
theorem t212581_ok : checkTreeNode 11 72 14 [1,3,0,7,6,12,5,11,8,2] [9] [] t212581 = true := by
  dsimp only [t212581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222554_ok,t222555_ok]
  decide +kernel
def t212580 : CertTree := (.conflictDup 0 4 6 10)
theorem t212580_ok : checkTreeNode 11 72 14 [1,3,13,9,6,12,5,11,8,2] [7] [] t212580 = true := by
  decide +kernel
def t212579 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212579_ok : checkTreeNode 11 72 14 [1,3,0,9,6,12,5,11,8,2] [13,7] [] t212579 = true := by
  decide +kernel
def t192929 : CertTree := (.conflictDup 4 7 7 9)
theorem t192929_ok : checkTreeNode 11 72 13 [1,3,0,10,6,8,5,12,7,2] [11] [] t192929 = true := by
  decide +kernel
def t192928 : CertTree := (.conflictDup 0 3 3 5)
theorem t192928_ok : checkTreeNode 11 72 13 [1,3,12,10,6,8,5,0,7,2] [11] [] t192928 = true := by
  decide +kernel
def t192927 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192927_ok : checkTreeNode 11 72 13 [1,3,0,10,6,8,5,0,7,2] [12,11] [] t192927 = true := by
  decide +kernel
def t192926 : CertTree := (.conflictDup 4 7 7 9)
theorem t192926_ok : checkTreeNode 11 72 13 [1,3,0,11,6,8,5,12,7,2] [10] [] t192926 = true := by
  decide +kernel
def t192925 : CertTree := (.dual 4 [(2,p 0x22420e)] [])
theorem t192925_ok : checkTreeNode 11 72 13 [1,3,12,11,6,8,5,0,7,2] [10] [] t192925 = true := by
  decide +kernel
def t192924 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192924_ok : checkTreeNode 11 72 13 [1,3,0,11,6,8,5,0,7,2] [12,10] [] t192924 = true := by
  decide +kernel
def t192923 : CertTree := (.conflictDup 5 7 7 9)
theorem t192923_ok : checkTreeNode 11 72 13 [1,3,0,8,6,12,5,10,7,2] [11] [] t192923 = true := by
  decide +kernel
def t192922 : CertTree := (.conflictDup 0 4 6 10)
theorem t192922_ok : checkTreeNode 11 72 13 [1,3,12,8,6,0,5,10,7,2] [11] [] t192922 = true := by
  decide +kernel
def t192921 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192921_ok : checkTreeNode 11 72 13 [1,3,0,8,6,0,5,10,7,2] [12,11] [] t192921 = true := by
  decide +kernel
def t192920 : CertTree := (.conflictDup 4 7 7 10)
theorem t192920_ok : checkTreeNode 11 72 13 [1,3,0,8,6,10,5,12,7,2] [11] [] t192920 = true := by
  decide +kernel
def t192919 : CertTree := (.conflictDup 1 3 5 7)
theorem t192919_ok : checkTreeNode 11 72 13 [1,3,12,8,6,10,5,0,7,2] [11] [] t192919 = true := by
  decide +kernel
def t192918 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192918_ok : checkTreeNode 11 72 13 [1,3,0,8,6,10,5,0,7,2] [12,11] [] t192918 = true := by
  decide +kernel
def t192917 : CertTree := (.conflictDup 4 6 7 9)
theorem t192917_ok : checkTreeNode 11 72 13 [1,3,0,8,6,12,5,11,7,2] [10] [] t192917 = true := by
  decide +kernel
def t192916 : CertTree := (.conflictDup 2 4 7 10)
theorem t192916_ok : checkTreeNode 11 72 13 [1,3,12,8,6,0,5,11,7,2] [10] [] t192916 = true := by
  decide +kernel
def t192915 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192915_ok : checkTreeNode 11 72 13 [1,3,0,8,6,0,5,11,7,2] [12,10] [] t192915 = true := by
  decide +kernel
def t192914 : CertTree := (.conflictDup 4 6 6 8)
theorem t192914_ok : checkTreeNode 11 72 13 [1,3,0,8,6,11,5,12,7,2] [10] [] t192914 = true := by
  decide +kernel
def t192913 : CertTree := (.conflictDup 0 3 5 7)
theorem t192913_ok : checkTreeNode 11 72 13 [1,3,12,8,6,11,5,0,7,2] [10] [] t192913 = true := by
  decide +kernel
def t192912 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192912_ok : checkTreeNode 11 72 13 [1,3,0,8,6,11,5,0,7,2] [12,10] [] t192912 = true := by
  decide +kernel
def t192911 : CertTree := (.branch false t212596 [(3,t212597),(5,t212598)])
theorem t192911_ok : checkTreeNode 11 72 13 [1,3,8,0,6,0,5,10,7,2] [] [] t192911 = true := by
  dsimp only [t192911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212596_ok,t212597_ok,t212598_ok]
  decide +kernel
def t192910 : CertTree := (.branch false t212593 [(3,t212594),(7,t212595)])
theorem t192910_ok : checkTreeNode 11 72 13 [1,3,8,0,6,10,5,0,7,2] [] [] t192910 = true := by
  dsimp only [t192910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212593_ok,t212594_ok,t212595_ok]
  decide +kernel
def t192909 : CertTree := (.branch false t212590 [(5,t212591),(7,t212592)])
theorem t192909_ok : checkTreeNode 11 72 13 [1,3,8,10,6,0,5,0,7,2] [] [] t192909 = true := by
  dsimp only [t192909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212590_ok,t212591_ok,t212592_ok]
  decide +kernel
def t192908 : CertTree := (.conflictDup 4 7 7 10)
theorem t192908_ok : checkTreeNode 11 72 13 [1,3,0,11,6,10,5,12,7,2] [8] [] t192908 = true := by
  decide +kernel
def t192907 : CertTree := (.conflictDup 1 3 5 7)
theorem t192907_ok : checkTreeNode 11 72 13 [1,3,12,11,6,10,5,0,7,2] [8] [] t192907 = true := by
  decide +kernel
def t192906 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192906_ok : checkTreeNode 11 72 13 [1,3,0,11,6,10,5,0,7,2] [12,8] [] t192906 = true := by
  decide +kernel
def t192905 : CertTree := (.conflictDup 2 4 7 10)
theorem t192905_ok : checkTreeNode 11 72 13 [1,3,11,10,6,0,5,12,7,2] [8] [] t192905 = true := by
  decide +kernel
def t192904 : CertTree := (.branch false t212588 [(7,t212589)])
theorem t192904_ok : checkTreeNode 11 72 13 [1,3,11,10,6,12,5,0,7,2] [8] [] t192904 = true := by
  dsimp only [t192904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212588_ok,t212589_ok]
  decide +kernel
def t192903 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t192903_ok : checkTreeNode 11 72 13 [1,3,11,10,6,0,5,0,7,2] [12,8] [] t192903 = true := by
  decide +kernel
def t192902 : CertTree := (.branch false t212585 [(2,t212586),(5,t212587)])
theorem t192902_ok : checkTreeNode 11 72 13 [1,3,0,8,6,0,5,7,9,2] [10] [] t192902 = true := by
  dsimp only [t192902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212585_ok,t212586_ok,t212587_ok]
  decide +kernel
def t192901 : CertTree := (.advance 4 6 t212584)
theorem t192901_ok : checkTreeNode 11 72 13 [1,3,0,9,6,7,5,11,8,2] [] [] t192901 = true := by
  dsimp only [t192901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212584_ok]
  decide +kernel
def t192900 : CertTree := (.advance 4 6 t212583)
theorem t192900_ok : checkTreeNode 11 72 13 [1,3,0,9,6,7,5,0,8,2] [11] [] t192900 = true := by
  dsimp only [t192900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212583_ok]
  decide +kernel
def t192899 : CertTree := (.conflictDup 5 7 7 9)
theorem t192899_ok : checkTreeNode 11 72 13 [1,3,0,7,6,12,5,9,8,2] [11] [] t192899 = true := by
  decide +kernel
def t192898 : CertTree := (.conflictDup 2 4 7 10)
theorem t192898_ok : checkTreeNode 11 72 13 [1,3,12,7,6,0,5,9,8,2] [11] [] t192898 = true := by
  decide +kernel
def t192897 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192897_ok : checkTreeNode 11 72 13 [1,3,0,7,6,0,5,9,8,2] [12,11] [] t192897 = true := by
  decide +kernel
def t192896 : CertTree := (.conflictDup 2 4 7 9)
theorem t192896_ok : checkTreeNode 11 72 13 [1,3,12,7,6,9,5,11,8,2] [] [] t192896 = true := by
  decide +kernel
def t192895 : CertTree := (.advance 3 5 t212582)
theorem t192895_ok : checkTreeNode 11 72 13 [1,3,0,7,6,9,5,11,8,2] [12] [] t192895 = true := by
  dsimp only [t192895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212582_ok]
  decide +kernel
def t192894 : CertTree := (.conflictDup 3 6 7 10)
theorem t192894_ok : checkTreeNode 11 72 13 [1,3,0,7,6,9,5,12,8,2] [11] [] t192894 = true := by
  decide +kernel
def t192893 : CertTree := (.conflictDup 1 3 4 6)
theorem t192893_ok : checkTreeNode 11 72 13 [1,3,12,7,6,9,5,0,8,2] [11] [] t192893 = true := by
  decide +kernel
def t192892 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192892_ok : checkTreeNode 11 72 13 [1,3,0,7,6,9,5,0,8,2] [12,11] [] t192892 = true := by
  decide +kernel
def t192891 : CertTree := (.advance 3 5 t212581)
theorem t192891_ok : checkTreeNode 11 72 13 [1,3,0,7,6,12,5,11,8,2] [9] [] t192891 = true := by
  dsimp only [t192891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212581_ok]
  decide +kernel
def t192890 : CertTree := (.conflictDup 2 4 7 9)
theorem t192890_ok : checkTreeNode 11 72 13 [1,3,12,7,6,0,5,11,8,2] [9] [] t192890 = true := by
  decide +kernel
def t192889 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192889_ok : checkTreeNode 11 72 13 [1,3,0,7,6,0,5,11,8,2] [12,9] [] t192889 = true := by
  decide +kernel
def t192888 : CertTree := (.conflictDup 4 7 7 10)
theorem t192888_ok : checkTreeNode 11 72 13 [1,3,0,7,6,11,5,12,8,2] [9] [] t192888 = true := by
  decide +kernel
def t192887 : CertTree := (.conflictDup 0 3 5 7)
theorem t192887_ok : checkTreeNode 11 72 13 [1,3,12,7,6,11,5,0,8,2] [9] [] t192887 = true := by
  decide +kernel
def t192886 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192886_ok : checkTreeNode 11 72 13 [1,3,0,7,6,11,5,0,8,2] [12,9] [] t192886 = true := by
  decide +kernel
def t192885 : CertTree := (.conflictDup 5 7 8 10)
theorem t192885_ok : checkTreeNode 11 72 13 [1,3,7,0,6,9,5,8,12,2] [] [] t192885 = true := by
  decide +kernel
def t192884 : CertTree := (.conflictDup 1 4 5 8)
theorem t192884_ok : checkTreeNode 11 72 13 [1,3,7,12,6,9,5,8,0,2] [] [] t192884 = true := by
  decide +kernel
def t192883 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t192883_ok : checkTreeNode 11 72 13 [1,3,7,0,6,9,5,8,0,2] [12] [] t192883 = true := by
  decide +kernel
def t192882 : CertTree := (.conflictDup 2 5 7 10)
theorem t192882_ok : checkTreeNode 11 72 13 [1,3,7,9,6,0,5,8,12,2] [] [] t192882 = true := by
  decide +kernel
def t192881 : CertTree := (.conflictDup 1 5 5 8)
theorem t192881_ok : checkTreeNode 11 72 13 [1,3,7,9,6,12,5,8,0,2] [] [] t192881 = true := by
  decide +kernel
def t192880 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t192880_ok : checkTreeNode 11 72 13 [1,3,7,9,6,0,5,8,0,2] [12] [] t192880 = true := by
  decide +kernel
def t192879 : CertTree := (.branch false t212579 [(2,t212580)])
theorem t192879_ok : checkTreeNode 11 72 13 [1,3,0,9,6,12,5,11,8,2] [7] [] t192879 = true := by
  dsimp only [t192879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212579_ok,t212580_ok]
  decide +kernel
def t192878 : CertTree := (.conflictDup 2 4 7 10)
theorem t192878_ok : checkTreeNode 11 72 13 [1,3,12,9,6,0,5,11,8,2] [7] [] t192878 = true := by
  decide +kernel
def t192877 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192877_ok : checkTreeNode 11 72 13 [1,3,0,9,6,0,5,11,8,2] [12,7] [] t192877 = true := by
  decide +kernel
def t192876 : CertTree := (.conflictDup 4 7 7 10)
theorem t192876_ok : checkTreeNode 11 72 13 [1,3,0,9,6,11,5,12,8,2] [7] [] t192876 = true := by
  decide +kernel
def t192875 : CertTree := (.conflictDup 0 3 5 7)
theorem t192875_ok : checkTreeNode 11 72 13 [1,3,12,9,6,11,5,0,8,2] [7] [] t192875 = true := by
  decide +kernel
def t192874 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192874_ok : checkTreeNode 11 72 13 [1,3,0,9,6,11,5,0,8,2] [12,7] [] t192874 = true := by
  decide +kernel
def t163814 : CertTree := (.conflictDup 4 6 7 10)
theorem t163814_ok : checkTreeNode 11 72 12 [1,3,0,10,6,11,5,8,7,2] [] [] t163814 = true := by
  decide +kernel
def t163813 : CertTree := (.conflictDup 0 3 7 9)
theorem t163813_ok : checkTreeNode 11 72 12 [1,3,11,10,6,0,5,8,7,2] [] [] t163813 = true := by
  decide +kernel
def t163812 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t163812_ok : checkTreeNode 11 72 12 [1,3,0,10,6,0,5,8,7,2] [11] [] t163812 = true := by
  decide +kernel
def t163811 : CertTree := (.conflictDup 3 5 6 8)
theorem t163811_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,5,11,7,2] [] [] t163811 = true := by
  decide +kernel
def t163810 : CertTree := (.conflictDup 1 3 4 6)
theorem t163810_ok : checkTreeNode 11 72 12 [1,3,11,10,6,8,5,0,7,2] [] [] t163810 = true := by
  decide +kernel
def t163809 : CertTree := (.branch false t192927 [(2,t192928),(7,t192929)])
theorem t163809_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,5,0,7,2] [11] [] t163809 = true := by
  dsimp only [t163809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192927_ok,t192928_ok,t192929_ok]
  decide +kernel
def t163808 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t163808_ok : checkTreeNode 11 72 12 [1,3,0,0,6,8,5,11,7,2] [10] [] t163808 = true := by
  decide +kernel
def t163807 : CertTree := (.branch false t192924 [(2,t192925),(7,t192926)])
theorem t163807_ok : checkTreeNode 11 72 12 [1,3,0,11,6,8,5,0,7,2] [10] [] t163807 = true := by
  dsimp only [t163807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192924_ok,t192925_ok,t192926_ok]
  decide +kernel
def t163806 : CertTree := (.conflictDup 1 3 4 6)
theorem t163806_ok : checkTreeNode 11 72 12 [1,3,11,0,6,8,5,0,7,2] [10] [] t163806 = true := by
  decide +kernel
def t163805 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163805_ok : checkTreeNode 11 72 12 [1,3,0,0,6,8,5,0,7,2] [11,10] [] t163805 = true := by
  decide +kernel
def t163804 : CertTree := (.conflictDup 4 6 7 9)
theorem t163804_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,5,10,7,2] [] [] t163804 = true := by
  decide +kernel
def t163803 : CertTree := (.conflictDup 2 4 7 10)
theorem t163803_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,5,10,7,2] [] [] t163803 = true := by
  decide +kernel
def t163802 : CertTree := (.branch false t192921 [(2,t192922),(5,t192923)])
theorem t163802_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,5,10,7,2] [11] [] t163802 = true := by
  dsimp only [t163802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192921_ok,t192922_ok,t192923_ok]
  decide +kernel
def t163801 : CertTree := (.conflictDup 4 6 6 8)
theorem t163801_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,5,11,7,2] [] [] t163801 = true := by
  decide +kernel
def t163800 : CertTree := (.conflictDup 0 3 5 7)
theorem t163800_ok : checkTreeNode 11 72 12 [1,3,11,8,6,10,5,0,7,2] [] [] t163800 = true := by
  decide +kernel
def t163799 : CertTree := (.branch false t192918 [(2,t192919),(7,t192920)])
theorem t163799_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,5,0,7,2] [11] [] t163799 = true := by
  dsimp only [t163799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192918_ok,t192919_ok,t192920_ok]
  decide +kernel
def t163798 : CertTree := (.branch false t192915 [(2,t192916),(5,t192917)])
theorem t163798_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,5,11,7,2] [10] [] t163798 = true := by
  dsimp only [t163798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192915_ok,t192916_ok,t192917_ok]
  decide +kernel
def t163797 : CertTree := (.branch false t192912 [(2,t192913),(7,t192914)])
theorem t163797_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,5,0,7,2] [10] [] t163797 = true := by
  dsimp only [t163797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192912_ok,t192913_ok,t192914_ok]
  decide +kernel
def t163796 : CertTree := (.conflictDup 1 3 3 5)
theorem t163796_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,5,0,7,2] [10] [] t163796 = true := by
  decide +kernel
def t163795 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163795_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,5,0,7,2] [11,10] [] t163795 = true := by
  decide +kernel
def t163794 : CertTree := (.advance 0 3 t192911)
theorem t163794_ok : checkTreeNode 11 72 12 [1,3,8,0,6,0,5,10,7,2] [] [] t163794 = true := by
  dsimp only [t163794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192911_ok]
  decide +kernel
def t163793 : CertTree := (.advance 0 3 t192910)
theorem t163793_ok : checkTreeNode 11 72 12 [1,3,8,0,6,10,5,0,7,2] [] [] t163793 = true := by
  dsimp only [t163793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192910_ok]
  decide +kernel
def t163792 : CertTree := (.advance 0 3 t192909)
theorem t163792_ok : checkTreeNode 11 72 12 [1,3,8,10,6,0,5,0,7,2] [] [] t163792 = true := by
  dsimp only [t163792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192909_ok]
  decide +kernel
def t163791 : CertTree := (.conflictDup 4 6 6 8)
theorem t163791_ok : checkTreeNode 11 72 12 [1,3,0,0,6,10,5,11,7,2] [8] [] t163791 = true := by
  decide +kernel
def t163790 : CertTree := (.branch false t192906 [(2,t192907),(7,t192908)])
theorem t163790_ok : checkTreeNode 11 72 12 [1,3,0,11,6,10,5,0,7,2] [8] [] t163790 = true := by
  dsimp only [t163790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192906_ok,t192907_ok,t192908_ok]
  decide +kernel
def t163789 : CertTree := (.conflictDup 0 3 5 7)
theorem t163789_ok : checkTreeNode 11 72 12 [1,3,11,0,6,10,5,0,7,2] [8] [] t163789 = true := by
  decide +kernel
def t163788 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t163788_ok : checkTreeNode 11 72 12 [1,3,0,0,6,10,5,0,7,2] [11,8] [] t163788 = true := by
  decide +kernel
def t163787 : CertTree := (.conflictDup 3 5 6 8)
theorem t163787_ok : checkTreeNode 11 72 12 [1,3,0,10,6,0,5,11,7,2] [8] [] t163787 = true := by
  decide +kernel
def t163786 : CertTree := (.conflictDup 3 5 5 7)
theorem t163786_ok : checkTreeNode 11 72 12 [1,3,0,10,6,11,5,0,7,2] [8] [] t163786 = true := by
  decide +kernel
def t163785 : CertTree := (.branch false t192903 [(5,t192904),(7,t192905)])
theorem t163785_ok : checkTreeNode 11 72 12 [1,3,11,10,6,0,5,0,7,2] [8] [] t163785 = true := by
  dsimp only [t163785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192903_ok,t192904_ok,t192905_ok]
  decide +kernel
def t163784 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163784_ok : checkTreeNode 11 72 12 [1,3,0,10,6,0,5,0,7,2] [11,8] [] t163784 = true := by
  decide +kernel
def t163783 : CertTree := (.advance 6 8 t192902)
theorem t163783_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,5,7,9,2] [10] [] t163783 = true := by
  dsimp only [t163783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192902_ok]
  decide +kernel
def t163782 : CertTree := (.conflictDup 3 5 7 9)
theorem t163782_ok : checkTreeNode 11 72 12 [1,3,0,11,6,7,5,9,8,2] [] [] t163782 = true := by
  decide +kernel
def t163781 : CertTree := (.conflictDup 1 3 6 8)
theorem t163781_ok : checkTreeNode 11 72 12 [1,3,11,0,6,7,5,9,8,2] [] [] t163781 = true := by
  decide +kernel
def t163780 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t163780_ok : checkTreeNode 11 72 12 [1,3,0,0,6,7,5,9,8,2] [11] [] t163780 = true := by
  decide +kernel
def t163779 : CertTree := (.advance 5 7 t192901)
theorem t163779_ok : checkTreeNode 11 72 12 [1,3,0,9,6,7,5,11,8,2] [] [] t163779 = true := by
  dsimp only [t163779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192901_ok]
  decide +kernel
def t163778 : CertTree := (.conflictDup 0 3 3 5)
theorem t163778_ok : checkTreeNode 11 72 12 [1,3,11,9,6,7,5,0,8,2] [] [] t163778 = true := by
  decide +kernel
def t163777 : CertTree := (.advance 5 7 t192900)
theorem t163777_ok : checkTreeNode 11 72 12 [1,3,0,9,6,7,5,0,8,2] [11] [] t163777 = true := by
  dsimp only [t163777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192900_ok]
  decide +kernel
def t163776 : CertTree := (.conflictDup 4 6 7 9)
theorem t163776_ok : checkTreeNode 11 72 12 [1,3,0,7,6,11,5,9,8,2] [] [] t163776 = true := by
  decide +kernel
def t163775 : CertTree := (.conflictDup 2 5 6 10)
theorem t163775_ok : checkTreeNode 11 72 12 [1,3,11,7,6,0,5,9,8,2] [] [] t163775 = true := by
  decide +kernel
def t163774 : CertTree := (.branch false t192897 [(2,t192898),(5,t192899)])
theorem t163774_ok : checkTreeNode 11 72 12 [1,3,0,7,6,0,5,9,8,2] [11] [] t163774 = true := by
  dsimp only [t163774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192897_ok,t192898_ok,t192899_ok]
  decide +kernel
def t163773 : CertTree := (.branch false t192895 [(2,t192896)])
theorem t163773_ok : checkTreeNode 11 72 12 [1,3,0,7,6,9,5,11,8,2] [] [] t163773 = true := by
  dsimp only [t163773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192895_ok,t192896_ok]
  decide +kernel
def t163772 : CertTree := (.conflictDup 1 3 5 7)
theorem t163772_ok : checkTreeNode 11 72 12 [1,3,11,7,6,9,5,0,8,2] [] [] t163772 = true := by
  decide +kernel
def t163771 : CertTree := (.branch false t192892 [(2,t192893),(7,t192894)])
theorem t163771_ok : checkTreeNode 11 72 12 [1,3,0,7,6,9,5,0,8,2] [11] [] t163771 = true := by
  dsimp only [t163771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192892_ok,t192893_ok,t192894_ok]
  decide +kernel
def t163770 : CertTree := (.branch false t192889 [(2,t192890),(5,t192891)])
theorem t163770_ok : checkTreeNode 11 72 12 [1,3,0,7,6,0,5,11,8,2] [9] [] t163770 = true := by
  dsimp only [t163770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192889_ok,t192890_ok,t192891_ok]
  decide +kernel
def t163769 : CertTree := (.branch false t192886 [(2,t192887),(7,t192888)])
theorem t163769_ok : checkTreeNode 11 72 12 [1,3,0,7,6,11,5,0,8,2] [9] [] t163769 = true := by
  dsimp only [t163769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192886_ok,t192887_ok,t192888_ok]
  decide +kernel
def t163768 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t163768_ok : checkTreeNode 11 72 12 [1,3,11,7,6,0,5,0,8,2] [9] [] t163768 = true := by
  decide +kernel
def t163767 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163767_ok : checkTreeNode 11 72 12 [1,3,0,7,6,0,5,0,8,2] [11,9] [] t163767 = true := by
  decide +kernel
def t163766 : CertTree := (.branch false t192883 [(3,t192884),(8,t192885)])
theorem t163766_ok : checkTreeNode 11 72 12 [1,3,7,0,6,9,5,8,0,2] [] [] t163766 = true := by
  dsimp only [t163766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192883_ok,t192884_ok,t192885_ok]
  decide +kernel
def t163765 : CertTree := (.branch false t192880 [(5,t192881),(8,t192882)])
theorem t163765_ok : checkTreeNode 11 72 12 [1,3,7,9,6,0,5,8,0,2] [] [] t163765 = true := by
  dsimp only [t163765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192880_ok,t192881_ok,t192882_ok]
  decide +kernel
def t163764 : CertTree := (.branch false t192877 [(2,t192878),(5,t192879)])
theorem t163764_ok : checkTreeNode 11 72 12 [1,3,0,9,6,0,5,11,8,2] [7] [] t163764 = true := by
  dsimp only [t163764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192877_ok,t192878_ok,t192879_ok]
  decide +kernel
def t163763 : CertTree := (.branch false t192874 [(2,t192875),(7,t192876)])
theorem t163763_ok : checkTreeNode 11 72 12 [1,3,0,9,6,11,5,0,8,2] [7] [] t163763 = true := by
  dsimp only [t163763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192874_ok,t192875_ok,t192876_ok]
  decide +kernel
def t163762 : CertTree := (.conflictDup 0 3 3 5)
theorem t163762_ok : checkTreeNode 11 72 12 [1,3,11,9,6,0,5,0,8,2] [7] [] t163762 = true := by
  decide +kernel
def t163761 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t163761_ok : checkTreeNode 11 72 12 [1,3,0,9,6,0,5,0,8,2] [11,7] [] t163761 = true := by
  decide +kernel
def t127273 : CertTree := (.conflictDup 5 7 7 9)
theorem t127273_ok : checkTreeNode 11 72 11 [1,3,0,0,6,10,5,8,7,2] [] [] t127273 = true := by
  decide +kernel
def t127272 : CertTree := (.branch false t163812 [(2,t163813),(5,t163814)])
theorem t127272_ok : checkTreeNode 11 72 11 [1,3,0,10,6,0,5,8,7,2] [] [] t127272 = true := by
  dsimp only [t127272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163812_ok,t163813_ok,t163814_ok]
  decide +kernel
def t127271 : CertTree := (.conflictDup 1 3 6 8)
theorem t127271_ok : checkTreeNode 11 72 11 [1,3,10,0,6,0,5,8,7,2] [] [] t127271 = true := by
  decide +kernel
def t127270 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t127270_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,5,8,7,2] [10] [] t127270 = true := by
  decide +kernel
def t127269 : CertTree := (.conflictDup 4 7 7 10)
theorem t127269_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,5,10,7,2] [] [] t127269 = true := by
  decide +kernel
def t127268 : CertTree := (.branch false t163809 [(2,t163810),(7,t163811)])
theorem t127268_ok : checkTreeNode 11 72 11 [1,3,0,10,6,8,5,0,7,2] [] [] t127268 = true := by
  dsimp only [t127268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163809_ok,t163810_ok,t163811_ok]
  decide +kernel
def t127267 : CertTree := (.conflictDup 1 3 5 7)
theorem t127267_ok : checkTreeNode 11 72 11 [1,3,10,0,6,8,5,0,7,2] [] [] t127267 = true := by
  decide +kernel
def t127266 : CertTree := (.branch false t163805 [(2,t163806),(3,t163807),(7,t163808)])
theorem t127266_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,5,0,7,2] [10] [] t127266 = true := by
  dsimp only [t127266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163805_ok,t163806_ok,t163807_ok,t163808_ok]
  decide +kernel
def t127265 : CertTree := (.branch false t163802 [(2,t163803),(5,t163804)])
theorem t127265_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,5,10,7,2] [] [] t127265 = true := by
  dsimp only [t127265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163802_ok,t163803_ok,t163804_ok]
  decide +kernel
def t127264 : CertTree := (.branch false t163799 [(2,t163800),(7,t163801)])
theorem t127264_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,5,0,7,2] [] [] t127264 = true := by
  dsimp only [t127264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163799_ok,t163800_ok,t163801_ok]
  decide +kernel
def t127263 : CertTree := (.conflictDup 0 3 3 5)
theorem t127263_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,5,0,7,2] [] [] t127263 = true := by
  decide +kernel
def t127262 : CertTree := (.branch false t163795 [(2,t163796),(5,t163797),(7,t163798)])
theorem t127262_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,5,0,7,2] [10] [] t127262 = true := by
  dsimp only [t127262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163795_ok,t163796_ok,t163797_ok,t163798_ok]
  decide +kernel
def t127261 : CertTree := (.advance 1 3 t163794)
theorem t127261_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,5,10,7,2] [] [] t127261 = true := by
  dsimp only [t127261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163794_ok]
  decide +kernel
def t127260 : CertTree := (.advance 1 3 t163793)
theorem t127260_ok : checkTreeNode 11 72 11 [1,3,8,0,6,10,5,0,7,2] [] [] t127260 = true := by
  dsimp only [t127260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163793_ok]
  decide +kernel
def t127259 : CertTree := (.advance 1 3 t163792)
theorem t127259_ok : checkTreeNode 11 72 11 [1,3,8,10,6,0,5,0,7,2] [] [] t127259 = true := by
  dsimp only [t127259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163792_ok]
  decide +kernel
def t127258 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t127258_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,5,0,7,2] [10] [] t127258 = true := by
  decide +kernel
def t127257 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t127257_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,5,10,7,2] [8] [] t127257 = true := by
  decide +kernel
def t127256 : CertTree := (.branch false t163788 [(2,t163789),(3,t163790),(7,t163791)])
theorem t127256_ok : checkTreeNode 11 72 11 [1,3,0,0,6,10,5,0,7,2] [8] [] t127256 = true := by
  dsimp only [t127256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163788_ok,t163789_ok,t163790_ok,t163791_ok]
  decide +kernel
def t127255 : CertTree := (.branch false t163784 [(2,t163785),(5,t163786),(7,t163787)])
theorem t127255_ok : checkTreeNode 11 72 11 [1,3,0,10,6,0,5,0,7,2] [8] [] t127255 = true := by
  dsimp only [t127255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163784_ok,t163785_ok,t163786_ok,t163787_ok]
  decide +kernel
def t127254 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t127254_ok : checkTreeNode 11 72 11 [1,3,10,0,6,0,5,0,7,2] [8] [] t127254 = true := by
  decide +kernel
def t127253 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t127253_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,5,0,7,2] [10,8] [] t127253 = true := by
  decide +kernel
def t127252 : CertTree := (.conflictDup 3 5 7 9)
theorem t127252_ok : checkTreeNode 11 72 11 [1,3,0,10,6,8,5,7,9,2] [] [] t127252 = true := by
  decide +kernel
def t127251 : CertTree := (.conflictDup 1 3 5 7)
theorem t127251_ok : checkTreeNode 11 72 11 [1,3,10,0,6,8,5,7,9,2] [] [] t127251 = true := by
  decide +kernel
def t127250 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t127250_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,5,7,9,2] [10] [] t127250 = true := by
  decide +kernel
def t127249 : CertTree := (.conflictDup 6 8 8 10)
theorem t127249_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,5,7,10,2] [] [] t127249 = true := by
  decide +kernel
def t127248 : CertTree := (.conflictDup 1 3 5 7)
theorem t127248_ok : checkTreeNode 11 72 11 [1,3,10,9,6,8,5,7,0,2] [] [] t127248 = true := by
  decide +kernel
def t127247 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127247_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,5,7,0,2] [10] [] t127247 = true := by
  decide +kernel
def t127246 : CertTree := (.conflictDup 4 6 7 9)
theorem t127246_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,5,7,9,2] [] [] t127246 = true := by
  decide +kernel
def t127245 : CertTree := (.conflictDup 2 4 7 10)
theorem t127245_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,5,7,9,2] [] [] t127245 = true := by
  decide +kernel
def t127244 : CertTree := (.advance 8 10 t163783)
theorem t127244_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,5,7,9,2] [10] [] t127244 = true := by
  dsimp only [t127244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163783_ok]
  decide +kernel
def t127243 : CertTree := (.conflictDup 6 8 8 10)
theorem t127243_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,5,7,10,2] [9] [] t127243 = true := by
  decide +kernel
def t127242 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127242_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,5,7,0,2] [9] [] t127242 = true := by
  decide +kernel
def t127241 : CertTree := (.conflictDup 0 3 3 5)
theorem t127241_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,5,7,0,2] [9] [] t127241 = true := by
  decide +kernel
def t127240 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t127240_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,5,7,0,2] [10,9] [] t127240 = true := by
  decide +kernel
def t127239 : CertTree := (.branch false t163780 [(2,t163781),(3,t163782)])
theorem t127239_ok : checkTreeNode 11 72 11 [1,3,0,0,6,7,5,9,8,2] [] [] t127239 = true := by
  dsimp only [t127239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163780_ok,t163781_ok,t163782_ok]
  decide +kernel
def t127238 : CertTree := (.branch false t163777 [(2,t163778),(7,t163779)])
theorem t127238_ok : checkTreeNode 11 72 11 [1,3,0,9,6,7,5,0,8,2] [] [] t127238 = true := by
  dsimp only [t127238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163777_ok,t163778_ok,t163779_ok]
  decide +kernel
def t127237 : CertTree := (.conflictDup 3 6 7 10)
theorem t127237_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,5,10,9,2] [] [] t127237 = true := by
  decide +kernel
def t127236 : CertTree := (.conflictDup 2 4 4 7)
theorem t127236_ok : checkTreeNode 11 72 11 [1,3,10,8,6,7,5,0,9,2] [] [] t127236 = true := by
  decide +kernel
def t127235 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t127235_ok : checkTreeNode 11 72 11 [1,3,0,8,6,7,5,0,9,2] [10] [] t127235 = true := by
  decide +kernel
def t127234 : CertTree := (.branch false t163774 [(2,t163775),(5,t163776)])
theorem t127234_ok : checkTreeNode 11 72 11 [1,3,0,7,6,0,5,9,8,2] [] [] t127234 = true := by
  dsimp only [t127234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163774_ok,t163775_ok,t163776_ok]
  decide +kernel
def t127233 : CertTree := (.branch false t163771 [(2,t163772),(7,t163773)])
theorem t127233_ok : checkTreeNode 11 72 11 [1,3,0,7,6,9,5,0,8,2] [] [] t127233 = true := by
  dsimp only [t127233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163771_ok,t163772_ok,t163773_ok]
  decide +kernel
def t127232 : CertTree := (.branch false t163767 [(2,t163768),(5,t163769),(7,t163770)])
theorem t127232_ok : checkTreeNode 11 72 11 [1,3,0,7,6,0,5,0,8,2] [9] [] t127232 = true := by
  dsimp only [t127232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163767_ok,t163768_ok,t163769_ok,t163770_ok]
  decide +kernel
def t127231 : CertTree := (.conflictDup 0 3 8 10)
theorem t127231_ok : checkTreeNode 11 72 11 [1,3,8,7,6,0,5,9,10,2] [] [] t127231 = true := by
  decide +kernel
def t127230 : CertTree := (.conflictDup 1 5 5 8)
theorem t127230_ok : checkTreeNode 11 72 11 [1,3,8,7,6,10,5,9,0,2] [] [] t127230 = true := by
  decide +kernel
def t127229 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t127229_ok : checkTreeNode 11 72 11 [1,3,8,7,6,0,5,9,0,2] [10] [] t127229 = true := by
  decide +kernel
def t127228 : CertTree := (.advance 0 3 t163766)
theorem t127228_ok : checkTreeNode 11 72 11 [1,3,7,0,6,9,5,8,0,2] [] [] t127228 = true := by
  dsimp only [t127228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163766_ok]
  decide +kernel
def t127227 : CertTree := (.advance 0 3 t163765)
theorem t127227_ok : checkTreeNode 11 72 11 [1,3,7,9,6,0,5,8,0,2] [] [] t127227 = true := by
  dsimp only [t127227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163765_ok]
  decide +kernel
def t127226 : CertTree := (.branch false t163761 [(2,t163762),(5,t163763),(7,t163764)])
theorem t127226_ok : checkTreeNode 11 72 11 [1,3,0,9,6,0,5,0,8,2] [7] [] t127226 = true := by
  dsimp only [t127226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163761_ok,t163762_ok,t163763_ok,t163764_ok]
  decide +kernel
def t88026 : CertTree := (.branch false t127270 [(2,t127271),(3,t127272),(5,t127273)])
theorem t88026_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,5,8,7,2] [] [] t88026 = true := by
  dsimp only [t88026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127270_ok,t127271_ok,t127272_ok,t127273_ok]
  decide +kernel
def t88025 : CertTree := (.branch false t127266 [(2,t127267),(3,t127268),(7,t127269)])
theorem t88025_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,5,0,7,2] [] [] t88025 = true := by
  dsimp only [t88025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127266_ok,t127267_ok,t127268_ok,t127269_ok]
  decide +kernel
def t88024 : CertTree := (.branch false t127262 [(2,t127263),(5,t127264),(7,t127265)])
theorem t88024_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,5,0,7,2] [] [] t88024 = true := by
  dsimp only [t88024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127262_ok,t127263_ok,t127264_ok,t127265_ok]
  decide +kernel
def t88023 : CertTree := (.branch false t127258 [(3,t127259),(5,t127260),(7,t127261)])
theorem t88023_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,5,0,7,2] [] [] t88023 = true := by
  dsimp only [t88023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127258_ok,t127259_ok,t127260_ok,t127261_ok]
  decide +kernel
def t88022 : CertTree := (.branch false t127253 [(2,t127254),(3,t127255),(5,t127256),(7,t127257)])
theorem t88022_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,5,0,7,2] [8] [] t88022 = true := by
  dsimp only [t88022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127253_ok,t127254_ok,t127255_ok,t127256_ok,t127257_ok]
  decide +kernel
def t88021 : CertTree := (.conflictDup 4 6 7 9)
theorem t88021_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,5,7,8,2] [] [] t88021 = true := by
  decide +kernel
def t88020 : CertTree := (.conflictDup 3 5 7 9)
theorem t88020_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,5,7,8,2] [] [] t88020 = true := by
  decide +kernel
def t88019 : CertTree := (.conflictDup 1 3 6 8)
theorem t88019_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,5,7,8,2] [] [] t88019 = true := by
  decide +kernel
def t88018 : CertTree := (.dual 10000 [(1429,p 0x78c628b24318818c2),(1428,p 0x68c628b1c318818c2),(2857,p 0x63182108)] [])
theorem t88018_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,5,7,8,2] [9] [] t88018 = true := by
  decide +kernel
def t88017 : CertTree := (.branch false t127250 [(2,t127251),(3,t127252)])
theorem t88017_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,5,7,9,2] [] [] t88017 = true := by
  dsimp only [t88017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127250_ok,t127251_ok,t127252_ok]
  decide +kernel
def t88016 : CertTree := (.branch false t127247 [(2,t127248),(8,t127249)])
theorem t88016_ok : checkTreeNode 11 72 10 [1,3,0,9,6,8,5,7,0,2] [] [] t88016 = true := by
  dsimp only [t88016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127247_ok,t127248_ok,t127249_ok]
  decide +kernel
def t88015 : CertTree := (.conflictDup 1 3 6 8)
theorem t88015_ok : checkTreeNode 11 72 10 [1,3,9,0,6,8,5,7,0,2] [] [] t88015 = true := by
  decide +kernel
def t88014 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t88014_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,5,7,0,2] [9] [] t88014 = true := by
  decide +kernel
def t88013 : CertTree := (.branch false t127244 [(2,t127245),(5,t127246)])
theorem t88013_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,5,7,9,2] [] [] t88013 = true := by
  dsimp only [t88013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127244_ok,t127245_ok,t127246_ok]
  decide +kernel
def t88012 : CertTree := (.conflictDup 3 5 5 7)
theorem t88012_ok : checkTreeNode 11 72 10 [1,3,0,8,6,9,5,7,0,2] [] [] t88012 = true := by
  decide +kernel
def t88011 : CertTree := (.conflictDup 1 3 6 8)
theorem t88011_ok : checkTreeNode 11 72 10 [1,3,9,8,6,0,5,7,0,2] [] [] t88011 = true := by
  decide +kernel
def t88010 : CertTree := (.branch false t127240 [(2,t127241),(5,t127242),(8,t127243)])
theorem t88010_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,5,7,0,2] [9] [] t88010 = true := by
  dsimp only [t88010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127240_ok,t127241_ok,t127242_ok,t127243_ok]
  decide +kernel
def t88009 : CertTree := (.advance 8 10 t127239)
theorem t88009_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,5,9,8,2] [] [] t88009 = true := by
  dsimp only [t88009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127239_ok]
  decide +kernel
def t88008 : CertTree := (.advance 8 10 t127238)
theorem t88008_ok : checkTreeNode 11 72 10 [1,3,0,9,6,7,5,0,8,2] [] [] t88008 = true := by
  dsimp only [t88008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127238_ok]
  decide +kernel
def t88007 : CertTree := (.conflictDup 1 3 5 7)
theorem t88007_ok : checkTreeNode 11 72 10 [1,3,9,0,6,7,5,0,8,2] [] [] t88007 = true := by
  decide +kernel
def t88006 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t88006_ok : checkTreeNode 11 72 10 [1,3,0,0,6,7,5,0,8,2] [9] [] t88006 = true := by
  decide +kernel
def t88005 : CertTree := (.branch false t127235 [(2,t127236),(7,t127237)])
theorem t88005_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,5,0,9,2] [] [] t88005 = true := by
  dsimp only [t88005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127235_ok,t127236_ok,t127237_ok]
  decide +kernel
def t88004 : CertTree := (.conflictDup 3 5 6 8)
theorem t88004_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,5,9,0,2] [] [] t88004 = true := by
  decide +kernel
def t88003 : CertTree := (.conflictDup 1 3 5 7)
theorem t88003_ok : checkTreeNode 11 72 10 [1,3,9,8,6,7,5,0,0,2] [] [] t88003 = true := by
  decide +kernel
def t88002 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t88002_ok : checkTreeNode 11 72 10 [1,3,0,8,6,7,5,0,0,2] [9] [] t88002 = true := by
  decide +kernel
def t88001 : CertTree := (.advance 8 10 t127234)
theorem t88001_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,5,9,8,2] [] [] t88001 = true := by
  dsimp only [t88001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127234_ok]
  decide +kernel
def t88000 : CertTree := (.advance 8 10 t127233)
theorem t88000_ok : checkTreeNode 11 72 10 [1,3,0,7,6,9,5,0,8,2] [] [] t88000 = true := by
  dsimp only [t88000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127233_ok]
  decide +kernel
def t87999 : CertTree := (.conflictDup 0 3 3 5)
theorem t87999_ok : checkTreeNode 11 72 10 [1,3,9,7,6,0,5,0,8,2] [] [] t87999 = true := by
  decide +kernel
def t87998 : CertTree := (.advance 8 10 t127232)
theorem t87998_ok : checkTreeNode 11 72 10 [1,3,0,7,6,0,5,0,8,2] [9] [] t87998 = true := by
  dsimp only [t87998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127232_ok]
  decide +kernel
def t87997 : CertTree := (.conflictDup 1 3 8 10)
theorem t87997_ok : checkTreeNode 11 72 10 [1,3,8,7,6,0,5,0,9,2] [] [] t87997 = true := by
  decide +kernel
def t87996 : CertTree := (.branch false t127229 [(5,t127230),(8,t127231)])
theorem t87996_ok : checkTreeNode 11 72 10 [1,3,8,7,6,0,5,9,0,2] [] [] t87996 = true := by
  dsimp only [t87996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127229_ok,t127230_ok,t127231_ok]
  decide +kernel
def t87995 : CertTree := (.conflictDup 2 4 4 6)
theorem t87995_ok : checkTreeNode 11 72 10 [1,3,8,7,6,9,5,0,0,2] [] [] t87995 = true := by
  decide +kernel
def t87994 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t87994_ok : checkTreeNode 11 72 10 [1,3,8,7,6,0,5,0,0,2] [9] [] t87994 = true := by
  decide +kernel
def t87993 : CertTree := (.conflictDup 0 3 8 10)
theorem t87993_ok : checkTreeNode 11 72 10 [1,3,7,0,6,0,5,8,9,2] [] [] t87993 = true := by
  decide +kernel
def t87992 : CertTree := (.advance 1 3 t127228)
theorem t87992_ok : checkTreeNode 11 72 10 [1,3,7,0,6,9,5,8,0,2] [] [] t87992 = true := by
  dsimp only [t87992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127228_ok]
  decide +kernel
def t87991 : CertTree := (.advance 1 3 t127227)
theorem t87991_ok : checkTreeNode 11 72 10 [1,3,7,9,6,0,5,8,0,2] [] [] t87991 = true := by
  dsimp only [t87991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127227_ok]
  decide +kernel
def t87990 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44731468a41842082102),(1,p 0x52523463142108)] [])
theorem t87990_ok : checkTreeNode 11 72 10 [1,3,7,0,6,0,5,8,0,2] [9] [] t87990 = true := by
  decide +kernel
def t87989 : CertTree := (.conflictDup 0 3 8 10)
theorem t87989_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,5,0,9,2] [] [] t87989 = true := by
  decide +kernel
def t87988 : CertTree := (.conflictDup 4 6 6 8)
theorem t87988_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,5,9,0,2] [] [] t87988 = true := by
  decide +kernel
def t87987 : CertTree := (.conflictDup 1 4 4 7)
theorem t87987_ok : checkTreeNode 11 72 10 [1,3,7,9,6,8,5,0,0,2] [] [] t87987 = true := by
  decide +kernel
def t87986 : CertTree := (.dual 9997 [(370,p 0x555290714830a41488e41872083902),(2593,p 0x1544841c2108),(1111,p 0x94a42108)] [])
theorem t87986_ok : checkTreeNode 11 72 10 [1,3,7,0,6,8,5,0,0,2] [9] [] t87986 = true := by
  decide +kernel
def t87985 : CertTree := (.conflictDup 0 3 8 10)
theorem t87985_ok : checkTreeNode 11 72 10 [1,3,7,8,6,0,5,0,9,2] [] [] t87985 = true := by
  decide +kernel
def t87984 : CertTree := (.conflictDup 3 5 6 8)
theorem t87984_ok : checkTreeNode 11 72 10 [1,3,7,8,6,0,5,9,0,2] [] [] t87984 = true := by
  decide +kernel
def t87983 : CertTree := (.conflictDup 3 5 5 7)
theorem t87983_ok : checkTreeNode 11 72 10 [1,3,7,8,6,9,5,0,0,2] [] [] t87983 = true := by
  decide +kernel
def t87982 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t87982_ok : checkTreeNode 11 72 10 [1,3,7,8,6,0,5,0,0,2] [9] [] t87982 = true := by
  decide +kernel
def t87981 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t87981_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,5,9,8,2] [7] [] t87981 = true := by
  decide +kernel
def t87980 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t87980_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,5,0,8,2] [7] [] t87980 = true := by
  decide +kernel
def t87979 : CertTree := (.advance 8 10 t127226)
theorem t87979_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,5,0,8,2] [7] [] t87979 = true := by
  dsimp only [t87979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127226_ok]
  decide +kernel
def t87978 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t87978_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,5,0,8,2] [7] [] t87978 = true := by
  decide +kernel
def t87977 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t87977_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,5,0,8,2] [9,7] [] t87977 = true := by
  decide +kernel
def t52810 : CertTree := (.advance 8 10 t88026)
theorem t52810_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,8,7,2] [] [] t52810 = true := by
  dsimp only [t52810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88026_ok]
  decide +kernel
def t52809 : CertTree := (.advance 8 10 t88025)
theorem t52809_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,5,0,7,2] [] [] t52809 = true := by
  dsimp only [t52809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88025_ok]
  decide +kernel
def t52808 : CertTree := (.advance 8 10 t88024)
theorem t52808_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,5,0,7,2] [] [] t52808 = true := by
  dsimp only [t52808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88024_ok]
  decide +kernel
def t52807 : CertTree := (.advance 8 10 t88023)
theorem t52807_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,5,0,7,2] [] [] t52807 = true := by
  dsimp only [t52807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88023_ok]
  decide +kernel
def t52806 : CertTree := (.advance 8 10 t88022)
theorem t52806_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,0,7,2] [8] [] t52806 = true := by
  dsimp only [t52806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88022_ok]
  decide +kernel
def t52805 : CertTree := (.branch false t88018 [(2,t88019),(3,t88020),(5,t88021)])
theorem t52805_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,7,8,2] [] [] t52805 = true := by
  dsimp only [t52805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88018_ok,t88019_ok,t88020_ok,t88021_ok]
  decide +kernel
def t52804 : CertTree := (.branch false t88014 [(2,t88015),(3,t88016),(8,t88017)])
theorem t52804_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,5,7,0,2] [] [] t52804 = true := by
  dsimp only [t52804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88014_ok,t88015_ok,t88016_ok,t88017_ok]
  decide +kernel
def t52803 : CertTree := (.branch false t88010 [(2,t88011),(5,t88012),(8,t88013)])
theorem t52803_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,5,7,0,2] [] [] t52803 = true := by
  dsimp only [t52803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88010_ok,t88011_ok,t88012_ok,t88013_ok]
  decide +kernel
def t52802 : CertTree := (.conflictDup 0 3 6 8)
theorem t52802_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,5,7,0,2] [] [] t52802 = true := by
  decide +kernel
def t52801 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c88e628d2c418820c2),(556,p 0xa94940a49c88e628d24318818c2)] [])
theorem t52801_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,7,0,2] [8] [] t52801 = true := by
  decide +kernel
def t52800 : CertTree := (.branch false t88006 [(2,t88007),(3,t88008),(7,t88009)])
theorem t52800_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,5,0,8,2] [] [] t52800 = true := by
  dsimp only [t52800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88006_ok,t88007_ok,t88008_ok,t88009_ok]
  decide +kernel
def t52799 : CertTree := (.conflictDup 4 6 6 8)
theorem t52799_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,5,8,0,2] [] [] t52799 = true := by
  decide +kernel
def t52798 : CertTree := (.branch false t88002 [(2,t88003),(7,t88004),(8,t88005)])
theorem t52798_ok : checkTreeNode 11 72 9 [1,3,0,8,6,7,5,0,0,2] [] [] t52798 = true := by
  dsimp only [t52798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88002_ok,t88003_ok,t88004_ok,t88005_ok]
  decide +kernel
def t52797 : CertTree := (.conflictDup 0 3 5 7)
theorem t52797_ok : checkTreeNode 11 72 9 [1,3,8,0,6,7,5,0,0,2] [] [] t52797 = true := by
  decide +kernel
def t52796 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t52796_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,5,0,0,2] [8] [] t52796 = true := by
  decide +kernel
def t52795 : CertTree := (.branch false t87998 [(2,t87999),(5,t88000),(7,t88001)])
theorem t52795_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,5,0,8,2] [] [] t52795 = true := by
  dsimp only [t52795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87998_ok,t87999_ok,t88000_ok,t88001_ok]
  decide +kernel
def t52794 : CertTree := (.conflictDup 3 5 6 8)
theorem t52794_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,5,8,0,2] [] [] t52794 = true := by
  decide +kernel
def t52793 : CertTree := (.conflictDup 3 5 5 7)
theorem t52793_ok : checkTreeNode 11 72 9 [1,3,0,7,6,8,5,0,0,2] [] [] t52793 = true := by
  decide +kernel
def t52792 : CertTree := (.branch false t87994 [(5,t87995),(7,t87996),(8,t87997)])
theorem t52792_ok : checkTreeNode 11 72 9 [1,3,8,7,6,0,5,0,0,2] [] [] t52792 = true := by
  dsimp only [t52792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87994_ok,t87995_ok,t87996_ok,t87997_ok]
  decide +kernel
def t52791 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t52791_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,5,0,0,2] [8] [] t52791 = true := by
  decide +kernel
def t52790 : CertTree := (.conflictDup 1 3 8 10)
theorem t52790_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,5,0,8,2] [] [] t52790 = true := by
  decide +kernel
def t52789 : CertTree := (.branch false t87990 [(3,t87991),(5,t87992),(8,t87993)])
theorem t52789_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,5,8,0,2] [] [] t52789 = true := by
  dsimp only [t52789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87990_ok,t87991_ok,t87992_ok,t87993_ok]
  decide +kernel
def t52788 : CertTree := (.branch false t87986 [(3,t87987),(7,t87988),(8,t87989)])
theorem t52788_ok : checkTreeNode 11 72 9 [1,3,7,0,6,8,5,0,0,2] [] [] t52788 = true := by
  dsimp only [t52788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87986_ok,t87987_ok,t87988_ok,t87989_ok]
  decide +kernel
def t52787 : CertTree := (.branch false t87982 [(5,t87983),(7,t87984),(8,t87985)])
theorem t52787_ok : checkTreeNode 11 72 9 [1,3,7,8,6,0,5,0,0,2] [] [] t52787 = true := by
  dsimp only [t52787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87982_ok,t87983_ok,t87984_ok,t87985_ok]
  decide +kernel
def t52786 : CertTree := (.dual 8 [(1,p 0xaaa520e44731468a41842082102),(1,p 0x2a42103463142108)] [])
theorem t52786_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,5,0,0,2] [8] [] t52786 = true := by
  decide +kernel
def t52785 : CertTree := (.branch false t87977 [(2,t87978),(3,t87979),(5,t87980),(7,t87981)])
theorem t52785_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,0,8,2] [7] [] t52785 = true := by
  dsimp only [t52785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87977_ok,t87978_ok,t87979_ok,t87980_ok,t87981_ok]
  decide +kernel
def t52784 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c88e628d2c418820c2),(556,p 0xa94940a49c88e628d24318818c2)] [])
theorem t52784_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,8,0,2] [7] [] t52784 = true := by
  decide +kernel
def t52783 : CertTree := (.dual 16 [(1,p 0xaaa520e210610828f2c418820c2),(3,p 0x2a890838b1c318818c2),(2,p 0x5484202108)] [])
theorem t52783_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,5,0,0,2] [7] [] t52783 = true := by
  decide +kernel
def t52782 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t52782_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,5,0,0,2] [7] [] t52782 = true := by
  decide +kernel
def t52781 : CertTree := (.dual 8 [(1,p 0xaaa520e44731468a41842082102),(1,p 0x2a42103463142108)] [])
theorem t52781_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,5,0,0,2] [7] [] t52781 = true := by
  decide +kernel
def t52780 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t52780_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,5,0,0,2] [8,7] [] t52780 = true := by
  decide +kernel
def t27006 : CertTree := (.branch false t52806 [(2,t52807),(3,t52808),(5,t52809),(7,t52810)])
theorem t27006_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,5,0,7,2] [] [] t27006 = true := by
  dsimp only [t27006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52806_ok,t52807_ok,t52808_ok,t52809_ok,t52810_ok]
  decide +kernel
def t27005 : CertTree := (.branch false t52801 [(2,t52802),(3,t52803),(5,t52804),(8,t52805)])
theorem t27005_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,5,7,0,2] [] [] t27005 = true := by
  dsimp only [t27005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52801_ok,t52802_ok,t52803_ok,t52804_ok,t52805_ok]
  decide +kernel
def t27004 : CertTree := (.branch false t52796 [(2,t52797),(3,t52798),(7,t52799),(8,t52800)])
theorem t27004_ok : checkTreeNode 11 72 8 [1,3,0,0,6,7,5,0,0,2] [] [] t27004 = true := by
  dsimp only [t27004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52796_ok,t52797_ok,t52798_ok,t52799_ok,t52800_ok]
  decide +kernel
def t27003 : CertTree := (.branch false t52791 [(2,t52792),(5,t52793),(7,t52794),(8,t52795)])
theorem t27003_ok : checkTreeNode 11 72 8 [1,3,0,7,6,0,5,0,0,2] [] [] t27003 = true := by
  dsimp only [t27003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52791_ok,t52792_ok,t52793_ok,t52794_ok,t52795_ok]
  decide +kernel
def t27002 : CertTree := (.branch false t52786 [(3,t52787),(5,t52788),(7,t52789),(8,t52790)])
theorem t27002_ok : checkTreeNode 11 72 8 [1,3,7,0,6,0,5,0,0,2] [] [] t27002 = true := by
  dsimp only [t27002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52786_ok,t52787_ok,t52788_ok,t52789_ok,t52790_ok]
  decide +kernel
def t27001 : CertTree := (.branch false t52780 [(2,t52781),(3,t52782),(5,t52783),(7,t52784),(8,t52785)])
theorem t27001_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,5,0,0,2] [7] [] t27001 = true := by
  dsimp only [t27001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52780_ok,t52781_ok,t52782_ok,t52783_ok,t52784_ok,t52785_ok]
  decide +kernel
def t11090 : CertTree := (.branch false t27001 [(2,t27002),(3,t27003),(5,t27004),(7,t27005),(8,t27006)])
theorem t11090_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,5,0,0,2] [] [] t11090 = true := by
  dsimp only [t11090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27001_ok,t27002_ok,t27003_ok,t27004_ok,t27005_ok,t27006_ok]
  decide +kernel
end Pure11L72
