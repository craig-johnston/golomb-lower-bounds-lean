import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210675 : CertTree := (.conflictDup 3 6 8 11)
theorem t210675_ok : checkTreeNode 12 85 17 [1,8,0,7,5,10,3,11,16,4,2] [] [] t210675 = true := by
  decide +kernel
def t210674 : CertTree := (.conflictDup 1 3 5 8)
theorem t210674_ok : checkTreeNode 12 85 17 [1,8,16,7,5,10,3,11,0,4,2] [] [] t210674 = true := by
  decide +kernel
def t210673 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210673_ok : checkTreeNode 12 85 17 [1,8,0,7,5,10,3,11,0,4,2] [16] [] t210673 = true := by
  decide +kernel
def t209577 : CertTree := (.conflictDup 4 7 8 10)
theorem t209577_ok : checkTreeNode 12 85 16 [1,8,0,7,5,11,3,10,15,4,2] [] [] t209577 = true := by
  decide +kernel
def t209576 : CertTree := (.conflictDup 0 3 5 8)
theorem t209576_ok : checkTreeNode 12 85 16 [1,8,15,7,5,11,3,10,0,4,2] [] [] t209576 = true := by
  decide +kernel
def t209575 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209575_ok : checkTreeNode 12 85 16 [1,8,0,7,5,11,3,10,0,4,2] [15] [] t209575 = true := by
  decide +kernel
def t209574 : CertTree := (.branch false t210673 [(2,t210674),(8,t210675)])
theorem t209574_ok : checkTreeNode 12 85 16 [1,8,0,7,5,10,3,11,0,4,2] [] [] t209574 = true := by
  dsimp only [t209574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210673_ok,t210674_ok,t210675_ok]
  decide +kernel
def t205916 : CertTree := (.conflictDup 5 7 8 11)
theorem t205916_ok : checkTreeNode 12 85 15 [1,4,7,0,6,9,14,3,13,8,2] [] [] t205916 = true := by
  decide +kernel
def t205915 : CertTree := (.conflictDup 2 4 8 10)
theorem t205915_ok : checkTreeNode 12 85 15 [1,4,7,14,6,9,0,3,13,8,2] [] [] t205915 = true := by
  decide +kernel
def t205914 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t205914_ok : checkTreeNode 12 85 15 [1,4,7,0,6,9,0,3,13,8,2] [14] [] t205914 = true := by
  decide +kernel
def t205913 : CertTree := (.conflictDup 5 7 8 10)
theorem t205913_ok : checkTreeNode 12 85 15 [1,4,7,0,6,9,13,3,14,8,2] [] [] t205913 = true := by
  decide +kernel
def t205912 : CertTree := (.conflictDup 1 4 5 8)
theorem t205912_ok : checkTreeNode 12 85 15 [1,4,7,14,6,9,13,3,0,8,2] [] [] t205912 = true := by
  decide +kernel
def t205911 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205911_ok : checkTreeNode 12 85 15 [1,4,7,0,6,9,13,3,0,8,2] [14] [] t205911 = true := by
  decide +kernel
def t205910 : CertTree := (.conflictDup 1 4 8 11)
theorem t205910_ok : checkTreeNode 12 85 15 [1,4,7,13,6,9,0,3,14,8,2] [] [] t205910 = true := by
  decide +kernel
def t205909 : CertTree := (.conflictDup 2 5 5 8)
theorem t205909_ok : checkTreeNode 12 85 15 [1,4,7,13,6,9,14,3,0,8,2] [] [] t205909 = true := by
  decide +kernel
def t205908 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205908_ok : checkTreeNode 12 85 15 [1,4,7,13,6,9,0,3,0,8,2] [14] [] t205908 = true := by
  decide +kernel
def t205856 : CertTree := (.conflictDup 2 5 7 11)
theorem t205856_ok : checkTreeNode 12 85 15 [1,8,12,10,5,0,3,14,7,4,2] [] [] t205856 = true := by
  decide +kernel
def t205855 : CertTree := (.conflictDup 2 4 4 7)
theorem t205855_ok : checkTreeNode 12 85 15 [1,8,12,10,5,14,3,0,7,4,2] [] [] t205855 = true := by
  decide +kernel
def t205854 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205854_ok : checkTreeNode 12 85 15 [1,8,12,10,5,0,3,0,7,4,2] [14] [] t205854 = true := by
  decide +kernel
def t205853 : CertTree := (.conflictDup 2 5 7 11)
theorem t205853_ok : checkTreeNode 12 85 15 [1,8,10,12,5,0,3,14,7,4,2] [] [] t205853 = true := by
  decide +kernel
def t205852 : CertTree := (.conflictDup 3 5 5 7)
theorem t205852_ok : checkTreeNode 12 85 15 [1,8,10,12,5,14,3,0,7,4,2] [] [] t205852 = true := by
  decide +kernel
def t205851 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205851_ok : checkTreeNode 12 85 15 [1,8,10,12,5,0,3,0,7,4,2] [14] [] t205851 = true := by
  decide +kernel
def t205850 : CertTree := (.conflictDup 5 7 8 11)
theorem t205850_ok : checkTreeNode 12 85 15 [1,8,0,7,5,14,3,10,11,4,2] [] [] t205850 = true := by
  decide +kernel
def t205849 : CertTree := (.conflictDup 2 4 7 9)
theorem t205849_ok : checkTreeNode 12 85 15 [1,8,14,7,5,0,3,10,11,4,2] [] [] t205849 = true := by
  decide +kernel
def t205848 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205848_ok : checkTreeNode 12 85 15 [1,8,0,7,5,0,3,10,11,4,2] [14] [] t205848 = true := by
  decide +kernel
def t205847 : CertTree := (.branch false t209575 [(2,t209576),(8,t209577)])
theorem t205847_ok : checkTreeNode 12 85 15 [1,8,0,7,5,11,3,10,0,4,2] [] [] t205847 = true := by
  dsimp only [t205847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209575_ok,t209576_ok,t209577_ok]
  decide +kernel
def t205846 : CertTree := (.conflictDup 0 3 8 11)
theorem t205846_ok : checkTreeNode 12 85 15 [1,8,11,7,5,0,3,10,14,4,2] [] [] t205846 = true := by
  decide +kernel
def t205845 : CertTree := (.conflictDup 0 4 5 8)
theorem t205845_ok : checkTreeNode 12 85 15 [1,8,11,7,5,14,3,10,0,4,2] [] [] t205845 = true := by
  decide +kernel
def t205844 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205844_ok : checkTreeNode 12 85 15 [1,8,11,7,5,0,3,10,0,4,2] [14] [] t205844 = true := by
  decide +kernel
def t205843 : CertTree := (.advance 4 6 t209574)
theorem t205843_ok : checkTreeNode 12 85 15 [1,8,0,7,5,10,3,11,0,4,2] [] [] t205843 = true := by
  dsimp only [t205843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209574_ok]
  decide +kernel
def t196098 : CertTree := (.branch false t205914 [(3,t205915),(6,t205916)])
theorem t196098_ok : checkTreeNode 12 85 14 [1,4,7,0,6,9,0,3,13,8,2] [] [] t196098 = true := by
  dsimp only [t196098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205914_ok,t205915_ok,t205916_ok]
  decide +kernel
def t196097 : CertTree := (.branch false t205911 [(3,t205912),(8,t205913)])
theorem t196097_ok : checkTreeNode 12 85 14 [1,4,7,0,6,9,13,3,0,8,2] [] [] t196097 = true := by
  dsimp only [t196097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205911_ok,t205912_ok,t205913_ok]
  decide +kernel
def t196096 : CertTree := (.branch false t205908 [(6,t205909),(8,t205910)])
theorem t196096_ok : checkTreeNode 12 85 14 [1,4,7,13,6,9,0,3,0,8,2] [] [] t196096 = true := by
  dsimp only [t196096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205908_ok,t205909_ok,t205910_ok]
  decide +kernel
def t196095 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t196095_ok : checkTreeNode 12 85 14 [1,4,7,0,6,9,0,3,0,8,2] [13] [] t196095 = true := by
  decide +kernel
def t196004 : CertTree := (.branch false t205854 [(5,t205855),(7,t205856)])
theorem t196004_ok : checkTreeNode 12 85 14 [1,8,12,10,5,0,3,0,7,4,2] [] [] t196004 = true := by
  dsimp only [t196004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205854_ok,t205855_ok,t205856_ok]
  decide +kernel
def t196003 : CertTree := (.branch false t205851 [(5,t205852),(7,t205853)])
theorem t196003_ok : checkTreeNode 12 85 14 [1,8,10,12,5,0,3,0,7,4,2] [] [] t196003 = true := by
  dsimp only [t196003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205851_ok,t205852_ok,t205853_ok]
  decide +kernel
def t196002 : CertTree := (.conflictDup 4 7 8 11)
theorem t196002_ok : checkTreeNode 12 85 14 [1,8,0,12,5,11,3,7,13,4,2] [] [] t196002 = true := by
  decide +kernel
def t196001 : CertTree := (.conflictDup 1 3 5 8)
theorem t196001_ok : checkTreeNode 12 85 14 [1,8,13,12,5,11,3,7,0,4,2] [] [] t196001 = true := by
  decide +kernel
def t196000 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196000_ok : checkTreeNode 12 85 14 [1,8,0,12,5,11,3,7,0,4,2] [13] [] t196000 = true := by
  decide +kernel
def t195999 : CertTree := (.conflictDup 4 6 8 10)
theorem t195999_ok : checkTreeNode 12 85 14 [1,8,0,11,5,12,3,7,13,4,2] [] [] t195999 = true := by
  decide +kernel
def t195998 : CertTree := (.conflictDup 0 3 5 8)
theorem t195998_ok : checkTreeNode 12 85 14 [1,8,13,11,5,12,3,7,0,4,2] [] [] t195998 = true := by
  decide +kernel
def t195997 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195997_ok : checkTreeNode 12 85 14 [1,8,0,11,5,12,3,7,0,4,2] [13] [] t195997 = true := by
  decide +kernel
def t195996 : CertTree := (.conflictDup 1 3 7 9)
theorem t195996_ok : checkTreeNode 12 85 14 [1,8,12,11,5,0,3,7,13,4,2] [] [] t195996 = true := by
  decide +kernel
def t195995 : CertTree := (.conflictDup 2 4 5 8)
theorem t195995_ok : checkTreeNode 12 85 14 [1,8,12,11,5,13,3,7,0,4,2] [] [] t195995 = true := by
  decide +kernel
def t195994 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195994_ok : checkTreeNode 12 85 14 [1,8,12,11,5,0,3,7,0,4,2] [13] [] t195994 = true := by
  decide +kernel
def t195993 : CertTree := (.conflictDup 1 3 8 11)
theorem t195993_ok : checkTreeNode 12 85 14 [1,8,11,12,5,0,3,7,13,4,2] [] [] t195993 = true := by
  decide +kernel
def t195992 : CertTree := (.conflictDup 2 4 5 8)
theorem t195992_ok : checkTreeNode 12 85 14 [1,8,11,12,5,13,3,7,0,4,2] [] [] t195992 = true := by
  decide +kernel
def t195991 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195991_ok : checkTreeNode 12 85 14 [1,8,11,12,5,0,3,7,0,4,2] [13] [] t195991 = true := by
  decide +kernel
def t195990 : CertTree := (.conflictDup 6 8 8 11)
theorem t195990_ok : checkTreeNode 12 85 14 [1,8,11,7,5,0,3,13,10,4,2] [] [] t195990 = true := by
  decide +kernel
def t195989 : CertTree := (.conflictDup 5 7 8 11)
theorem t195989_ok : checkTreeNode 12 85 14 [1,8,11,7,5,13,3,0,10,4,2] [] [] t195989 = true := by
  decide +kernel
def t195988 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t195988_ok : checkTreeNode 12 85 14 [1,8,11,7,5,0,3,0,10,4,2] [13] [] t195988 = true := by
  decide +kernel
def t195987 : CertTree := (.branch false t205848 [(2,t205849),(5,t205850)])
theorem t195987_ok : checkTreeNode 12 85 14 [1,8,0,7,5,0,3,10,11,4,2] [] [] t195987 = true := by
  dsimp only [t195987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205848_ok,t205849_ok,t205850_ok]
  decide +kernel
def t195986 : CertTree := (.advance 5 7 t205847)
theorem t195986_ok : checkTreeNode 12 85 14 [1,8,0,7,5,11,3,10,0,4,2] [] [] t195986 = true := by
  dsimp only [t195986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205847_ok]
  decide +kernel
def t195985 : CertTree := (.branch false t205844 [(5,t205845),(8,t205846)])
theorem t195985_ok : checkTreeNode 12 85 14 [1,8,11,7,5,0,3,10,0,4,2] [] [] t195985 = true := by
  dsimp only [t195985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205844_ok,t205845_ok,t205846_ok]
  decide +kernel
def t195984 : CertTree := (.advance 6 8 t205843)
theorem t195984_ok : checkTreeNode 12 85 14 [1,8,0,7,5,10,3,11,0,4,2] [] [] t195984 = true := by
  dsimp only [t195984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205843_ok]
  decide +kernel
def t195983 : CertTree := (.conflictDup 0 3 8 11)
theorem t195983_ok : checkTreeNode 12 85 14 [1,8,10,7,5,0,3,11,13,4,2] [] [] t195983 = true := by
  decide +kernel
def t195982 : CertTree := (.conflictDup 1 3 4 6)
theorem t195982_ok : checkTreeNode 12 85 14 [1,8,10,7,5,13,3,11,0,4,2] [] [] t195982 = true := by
  decide +kernel
def t195981 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195981_ok : checkTreeNode 12 85 14 [1,8,10,7,5,0,3,11,0,4,2] [13] [] t195981 = true := by
  decide +kernel
def t175776 : CertTree := (.branch false t196095 [(3,t196096),(6,t196097),(8,t196098)])
theorem t175776_ok : checkTreeNode 12 85 13 [1,4,7,0,6,9,0,3,0,8,2] [] [] t175776 = true := by
  dsimp only [t175776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196095_ok,t196096_ok,t196097_ok,t196098_ok]
  decide +kernel
def t175610 : CertTree := (.dual 10000 [(1333,p 0x44731458a41842082102),(667,p 0x111cc5162106)] [])
theorem t175610_ok : checkTreeNode 12 85 13 [1,9,8,0,5,0,3,12,7,4,2] [] [] t175610 = true := by
  decide +kernel
def t175609 : CertTree := (.conflictDup 1 3 4 6)
theorem t175609_ok : checkTreeNode 12 85 13 [1,9,8,0,5,12,3,0,7,4,2] [] [] t175609 = true := by
  decide +kernel
def t175608 : CertTree := (.conflictDup 1 3 3 5)
theorem t175608_ok : checkTreeNode 12 85 13 [1,9,8,12,5,0,3,0,7,4,2] [] [] t175608 = true := by
  decide +kernel
def t175607 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t175607_ok : checkTreeNode 12 85 13 [1,9,8,0,5,0,3,0,7,4,2] [12] [] t175607 = true := by
  decide +kernel
def t175606 : CertTree := (.conflictDup 3 5 6 8)
theorem t175606_ok : checkTreeNode 12 85 13 [1,8,0,10,5,0,3,12,7,4,2] [] [] t175606 = true := by
  decide +kernel
def t175605 : CertTree := (.conflictDup 3 5 5 7)
theorem t175605_ok : checkTreeNode 12 85 13 [1,8,0,10,5,12,3,0,7,4,2] [] [] t175605 = true := by
  decide +kernel
def t175604 : CertTree := (.advance 8 11 t196004)
theorem t175604_ok : checkTreeNode 12 85 13 [1,8,12,10,5,0,3,0,7,4,2] [] [] t175604 = true := by
  dsimp only [t175604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196004_ok]
  decide +kernel
def t175603 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175603_ok : checkTreeNode 12 85 13 [1,8,0,10,5,0,3,0,7,4,2] [12] [] t175603 = true := by
  decide +kernel
def t175602 : CertTree := (.conflictDup 0 3 7 9)
theorem t175602_ok : checkTreeNode 12 85 13 [1,8,10,0,5,0,3,12,7,4,2] [] [] t175602 = true := by
  decide +kernel
def t175601 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t175601_ok : checkTreeNode 12 85 13 [1,8,10,0,5,12,3,0,7,4,2] [] [] t175601 = true := by
  decide +kernel
def t175600 : CertTree := (.advance 8 11 t196003)
theorem t175600_ok : checkTreeNode 12 85 13 [1,8,10,12,5,0,3,0,7,4,2] [] [] t175600 = true := by
  dsimp only [t175600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196003_ok]
  decide +kernel
def t175599 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t175599_ok : checkTreeNode 12 85 13 [1,8,10,0,5,0,3,0,7,4,2] [12] [] t175599 = true := by
  decide +kernel
def t175598 : CertTree := (.conflictDup 4 6 8 10)
theorem t175598_ok : checkTreeNode 12 85 13 [1,8,0,0,5,11,3,7,12,4,2] [] [] t175598 = true := by
  decide +kernel
def t175597 : CertTree := (.branch false t196000 [(2,t196001),(8,t196002)])
theorem t175597_ok : checkTreeNode 12 85 13 [1,8,0,12,5,11,3,7,0,4,2] [] [] t175597 = true := by
  dsimp only [t175597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196000_ok,t196001_ok,t196002_ok]
  decide +kernel
def t175596 : CertTree := (.conflictDup 0 3 5 8)
theorem t175596_ok : checkTreeNode 12 85 13 [1,8,12,0,5,11,3,7,0,4,2] [] [] t175596 = true := by
  decide +kernel
def t175595 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175595_ok : checkTreeNode 12 85 13 [1,8,0,0,5,11,3,7,0,4,2] [12] [] t175595 = true := by
  decide +kernel
def t175594 : CertTree := (.conflictDup 3 5 8 10)
theorem t175594_ok : checkTreeNode 12 85 13 [1,8,0,11,5,0,3,7,12,4,2] [] [] t175594 = true := by
  decide +kernel
def t175593 : CertTree := (.branch false t195997 [(2,t195998),(8,t195999)])
theorem t175593_ok : checkTreeNode 12 85 13 [1,8,0,11,5,12,3,7,0,4,2] [] [] t175593 = true := by
  dsimp only [t175593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195997_ok,t195998_ok,t195999_ok]
  decide +kernel
def t175592 : CertTree := (.branch false t195994 [(5,t195995),(8,t195996)])
theorem t175592_ok : checkTreeNode 12 85 13 [1,8,12,11,5,0,3,7,0,4,2] [] [] t175592 = true := by
  dsimp only [t175592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195994_ok,t195995_ok,t195996_ok]
  decide +kernel
def t175591 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175591_ok : checkTreeNode 12 85 13 [1,8,0,11,5,0,3,7,0,4,2] [12] [] t175591 = true := by
  decide +kernel
def t175590 : CertTree := (.conflictDup 1 3 7 9)
theorem t175590_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,3,7,12,4,2] [] [] t175590 = true := by
  decide +kernel
def t175589 : CertTree := (.conflictDup 0 3 4 7)
theorem t175589_ok : checkTreeNode 12 85 13 [1,8,11,0,5,12,3,7,0,4,2] [] [] t175589 = true := by
  decide +kernel
def t175588 : CertTree := (.branch false t195991 [(5,t195992),(8,t195993)])
theorem t175588_ok : checkTreeNode 12 85 13 [1,8,11,12,5,0,3,7,0,4,2] [] [] t175588 = true := by
  dsimp only [t175588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195991_ok,t195992_ok,t195993_ok]
  decide +kernel
def t175587 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175587_ok : checkTreeNode 12 85 13 [1,8,11,0,5,0,3,7,0,4,2] [12] [] t175587 = true := by
  decide +kernel
def t175586 : CertTree := (.branch false t195988 [(5,t195989),(7,t195990)])
theorem t175586_ok : checkTreeNode 12 85 13 [1,8,11,7,5,0,3,0,10,4,2] [] [] t175586 = true := by
  dsimp only [t175586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195988_ok,t195989_ok,t195990_ok]
  decide +kernel
def t175585 : CertTree := (.advance 6 8 t195987)
theorem t175585_ok : checkTreeNode 12 85 13 [1,8,0,7,5,0,3,10,11,4,2] [] [] t175585 = true := by
  dsimp only [t175585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195987_ok]
  decide +kernel
def t175584 : CertTree := (.advance 6 8 t195986)
theorem t175584_ok : checkTreeNode 12 85 13 [1,8,0,7,5,11,3,10,0,4,2] [] [] t175584 = true := by
  dsimp only [t175584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195986_ok]
  decide +kernel
def t175583 : CertTree := (.advance 6 8 t195985)
theorem t175583_ok : checkTreeNode 12 85 13 [1,8,11,7,5,0,3,10,0,4,2] [] [] t175583 = true := by
  dsimp only [t175583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195985_ok]
  decide +kernel
def t175582 : CertTree := (.advance 5 7 t195984)
theorem t175582_ok : checkTreeNode 12 85 13 [1,8,0,7,5,10,3,11,0,4,2] [] [] t175582 = true := by
  dsimp only [t175582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195984_ok]
  decide +kernel
def t175581 : CertTree := (.branch false t195981 [(5,t195982),(8,t195983)])
theorem t175581_ok : checkTreeNode 12 85 13 [1,8,10,7,5,0,3,11,0,4,2] [] [] t175581 = true := by
  dsimp only [t175581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195981_ok,t195982_ok,t195983_ok]
  decide +kernel
def t175580 : CertTree := (.conflictDup 1 3 8 10)
theorem t175580_ok : checkTreeNode 12 85 13 [1,9,7,0,5,0,3,8,12,4,2] [] [] t175580 = true := by
  decide +kernel
def t175579 : CertTree := (.conflictDup 0 3 4 6)
theorem t175579_ok : checkTreeNode 12 85 13 [1,9,7,0,5,12,3,8,0,4,2] [] [] t175579 = true := by
  decide +kernel
def t175578 : CertTree := (.conflictDup 0 3 3 5)
theorem t175578_ok : checkTreeNode 12 85 13 [1,9,7,12,5,0,3,8,0,4,2] [] [] t175578 = true := by
  decide +kernel
def t175577 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175577_ok : checkTreeNode 12 85 13 [1,9,7,0,5,0,3,8,0,4,2] [12] [] t175577 = true := by
  decide +kernel
def t142104 : CertTree := (.advance 0 3 t175776)
theorem t142104_ok : checkTreeNode 12 85 12 [1,4,7,0,6,9,0,3,0,8,2] [] [] t142104 = true := by
  dsimp only [t142104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175776_ok]
  decide +kernel
def t141955 : CertTree := (.branch false t175607 [(3,t175608),(5,t175609),(7,t175610)])
theorem t141955_ok : checkTreeNode 12 85 12 [1,9,8,0,5,0,3,0,7,4,2] [] [] t141955 = true := by
  dsimp only [t141955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175607_ok,t175608_ok,t175609_ok,t175610_ok]
  decide +kernel
def t141954 : CertTree := (.branch false t175603 [(2,t175604),(5,t175605),(7,t175606)])
theorem t141954_ok : checkTreeNode 12 85 12 [1,8,0,10,5,0,3,0,7,4,2] [] [] t141954 = true := by
  dsimp only [t141954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175603_ok,t175604_ok,t175605_ok,t175606_ok]
  decide +kernel
def t141953 : CertTree := (.branch false t175599 [(3,t175600),(5,t175601),(7,t175602)])
theorem t141953_ok : checkTreeNode 12 85 12 [1,8,10,0,5,0,3,0,7,4,2] [] [] t141953 = true := by
  dsimp only [t141953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175599_ok,t175600_ok,t175601_ok,t175602_ok]
  decide +kernel
def t141952 : CertTree := (.dual 25 [(1,p 0x890628d2c418820c2),(2,p 0x88e628d2c418820c2),(1,p 0x88e628d24318818c2)] [])
theorem t141952_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,3,7,11,4,2] [] [] t141952 = true := by
  decide +kernel
def t141951 : CertTree := (.branch false t175595 [(2,t175596),(3,t175597),(8,t175598)])
theorem t141951_ok : checkTreeNode 12 85 12 [1,8,0,0,5,11,3,7,0,4,2] [] [] t141951 = true := by
  dsimp only [t141951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175595_ok,t175596_ok,t175597_ok,t175598_ok]
  decide +kernel
def t141950 : CertTree := (.branch false t175591 [(2,t175592),(5,t175593),(8,t175594)])
theorem t141950_ok : checkTreeNode 12 85 12 [1,8,0,11,5,0,3,7,0,4,2] [] [] t141950 = true := by
  dsimp only [t141950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175591_ok,t175592_ok,t175593_ok,t175594_ok]
  decide +kernel
def t141949 : CertTree := (.branch false t175587 [(3,t175588),(5,t175589),(8,t175590)])
theorem t141949_ok : checkTreeNode 12 85 12 [1,8,11,0,5,0,3,7,0,4,2] [] [] t141949 = true := by
  dsimp only [t141949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175587_ok,t175588_ok,t175589_ok,t175590_ok]
  decide +kernel
def t141948 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141948_ok : checkTreeNode 12 85 12 [1,8,0,0,5,0,3,7,0,4,2] [11] [] t141948 = true := by
  decide +kernel
def t141947 : CertTree := (.conflictDup 1 3 8 11)
theorem t141947_ok : checkTreeNode 12 85 12 [1,9,8,7,5,0,3,0,11,4,2] [] [] t141947 = true := by
  decide +kernel
def t141946 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t141946_ok : checkTreeNode 12 85 12 [1,9,8,7,5,0,3,11,0,4,2] [] [] t141946 = true := by
  decide +kernel
def t141945 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t141945_ok : checkTreeNode 12 85 12 [1,9,8,7,5,11,3,0,0,4,2] [] [] t141945 = true := by
  decide +kernel
def t141944 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141944_ok : checkTreeNode 12 85 12 [1,9,8,7,5,0,3,0,0,4,2] [11] [] t141944 = true := by
  decide +kernel
def t141943 : CertTree := (.conflictDup 6 8 8 10)
theorem t141943_ok : checkTreeNode 12 85 12 [1,8,0,7,5,0,3,11,10,4,2] [] [] t141943 = true := by
  decide +kernel
def t141942 : CertTree := (.conflictDup 4 6 8 11)
theorem t141942_ok : checkTreeNode 12 85 12 [1,8,0,7,5,11,3,0,10,4,2] [] [] t141942 = true := by
  decide +kernel
def t141941 : CertTree := (.advance 3 5 t175586)
theorem t141941_ok : checkTreeNode 12 85 12 [1,8,11,7,5,0,3,0,10,4,2] [] [] t141941 = true := by
  dsimp only [t141941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175586_ok]
  decide +kernel
def t141940 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141940_ok : checkTreeNode 12 85 12 [1,8,0,7,5,0,3,0,10,4,2] [11] [] t141940 = true := by
  decide +kernel
def t141939 : CertTree := (.advance 3 5 t175585)
theorem t141939_ok : checkTreeNode 12 85 12 [1,8,0,7,5,0,3,10,11,4,2] [] [] t141939 = true := by
  dsimp only [t141939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175585_ok]
  decide +kernel
def t141938 : CertTree := (.advance 3 5 t175584)
theorem t141938_ok : checkTreeNode 12 85 12 [1,8,0,7,5,11,3,10,0,4,2] [] [] t141938 = true := by
  dsimp only [t141938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175584_ok]
  decide +kernel
def t141937 : CertTree := (.advance 3 5 t175583)
theorem t141937_ok : checkTreeNode 12 85 12 [1,8,11,7,5,0,3,10,0,4,2] [] [] t141937 = true := by
  dsimp only [t141937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175583_ok]
  decide +kernel
def t141936 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141936_ok : checkTreeNode 12 85 12 [1,8,0,7,5,0,3,10,0,4,2] [11] [] t141936 = true := by
  decide +kernel
def t141935 : CertTree := (.conflictDup 4 6 8 10)
theorem t141935_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,3,0,11,4,2] [] [] t141935 = true := by
  decide +kernel
def t141934 : CertTree := (.advance 3 5 t175582)
theorem t141934_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,3,11,0,4,2] [] [] t141934 = true := by
  dsimp only [t141934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175582_ok]
  decide +kernel
def t141933 : CertTree := (.conflictDup 2 4 4 7)
theorem t141933_ok : checkTreeNode 12 85 12 [1,8,11,7,5,10,3,0,0,4,2] [] [] t141933 = true := by
  decide +kernel
def t141932 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141932_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,3,0,0,4,2] [11] [] t141932 = true := by
  decide +kernel
def t141931 : CertTree := (.conflictDup 2 4 8 11)
theorem t141931_ok : checkTreeNode 12 85 12 [1,8,10,7,5,0,3,0,11,4,2] [] [] t141931 = true := by
  decide +kernel
def t141930 : CertTree := (.advance 3 5 t175581)
theorem t141930_ok : checkTreeNode 12 85 12 [1,8,10,7,5,0,3,11,0,4,2] [] [] t141930 = true := by
  dsimp only [t141930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175581_ok]
  decide +kernel
def t141929 : CertTree := (.conflictDup 0 3 4 7)
theorem t141929_ok : checkTreeNode 12 85 12 [1,8,10,7,5,11,3,0,0,4,2] [] [] t141929 = true := by
  decide +kernel
def t141928 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141928_ok : checkTreeNode 12 85 12 [1,8,10,7,5,0,3,0,0,4,2] [11] [] t141928 = true := by
  decide +kernel
def t141927 : CertTree := (.conflictDup 6 8 8 11)
theorem t141927_ok : checkTreeNode 12 85 12 [1,9,7,0,5,0,3,11,8,4,2] [] [] t141927 = true := by
  decide +kernel
def t141926 : CertTree := (.conflictDup 5 7 8 11)
theorem t141926_ok : checkTreeNode 12 85 12 [1,9,7,0,5,11,3,0,8,4,2] [] [] t141926 = true := by
  decide +kernel
def t141925 : CertTree := (.conflictDup 1 3 3 5)
theorem t141925_ok : checkTreeNode 12 85 12 [1,9,7,11,5,0,3,0,8,4,2] [] [] t141925 = true := by
  decide +kernel
def t141924 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t141924_ok : checkTreeNode 12 85 12 [1,9,7,0,5,0,3,0,8,4,2] [11] [] t141924 = true := by
  decide +kernel
def t141923 : CertTree := (.branch false t175577 [(3,t175578),(5,t175579),(8,t175580)])
theorem t141923_ok : checkTreeNode 12 85 12 [1,9,7,0,5,0,3,8,0,4,2] [] [] t141923 = true := by
  dsimp only [t141923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175577_ok,t175578_ok,t175579_ok,t175580_ok]
  decide +kernel
def t141922 : CertTree := (.conflictDup 0 3 8 11)
theorem t141922_ok : checkTreeNode 12 85 12 [1,9,7,8,5,0,3,0,11,4,2] [] [] t141922 = true := by
  decide +kernel
def t141921 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t141921_ok : checkTreeNode 12 85 12 [1,9,7,8,5,0,3,11,0,4,2] [] [] t141921 = true := by
  decide +kernel
def t141920 : CertTree := (.conflictDup 1 3 4 6)
theorem t141920_ok : checkTreeNode 12 85 12 [1,9,7,8,5,11,3,0,0,4,2] [] [] t141920 = true := by
  decide +kernel
def t141919 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141919_ok : checkTreeNode 12 85 12 [1,9,7,8,5,0,3,0,0,4,2] [11] [] t141919 = true := by
  decide +kernel
def t141918 : CertTree := (.conflictDup 1 3 8 10)
theorem t141918_ok : checkTreeNode 12 85 12 [1,8,7,0,5,0,3,10,11,4,2] [] [] t141918 = true := by
  decide +kernel
def t141917 : CertTree := (.conflictDup 0 3 4 6)
theorem t141917_ok : checkTreeNode 12 85 12 [1,8,7,0,5,11,3,10,0,4,2] [] [] t141917 = true := by
  decide +kernel
def t141916 : CertTree := (.conflictDup 0 3 3 5)
theorem t141916_ok : checkTreeNode 12 85 12 [1,8,7,11,5,0,3,10,0,4,2] [] [] t141916 = true := by
  decide +kernel
def t141915 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t141915_ok : checkTreeNode 12 85 12 [1,8,7,0,5,0,3,10,0,4,2] [11] [] t141915 = true := by
  decide +kernel
def t103149 : CertTree := (.advance 1 3 t142104)
theorem t103149_ok : checkTreeNode 12 85 11 [1,4,7,0,6,9,0,3,0,8,2] [] [] t103149 = true := by
  dsimp only [t103149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142104_ok]
  decide +kernel
def t103003 : CertTree := (.conflictDup 6 8 8 11)
theorem t103003_ok : checkTreeNode 12 85 11 [1,0,8,0,5,9,3,10,7,4,2] [] [] t103003 = true := by
  decide +kernel
def t103002 : CertTree := (.dual 10 [(1,p 0x2e5a0e2506122082),(2,p 0xa1082)] [])
theorem t103002_ok : checkTreeNode 12 85 11 [1,0,8,10,5,9,3,0,7,4,2] [] [] t103002 = true := by
  decide +kernel
def t103001 : CertTree := (.conflictDup 0 2 8 10)
theorem t103001_ok : checkTreeNode 12 85 11 [1,10,8,0,5,9,3,0,7,4,2] [] [] t103001 = true := by
  decide +kernel
def t103000 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t103000_ok : checkTreeNode 12 85 11 [1,0,8,0,5,9,3,0,7,4,2] [10] [] t103000 = true := by
  decide +kernel
def t102999 : CertTree := (.conflictDup 6 8 8 11)
theorem t102999_ok : checkTreeNode 12 85 11 [1,0,8,9,5,0,3,10,7,4,2] [] [] t102999 = true := by
  decide +kernel
def t102998 : CertTree := (.conflictDup 5 7 8 11)
theorem t102998_ok : checkTreeNode 12 85 11 [1,0,8,9,5,10,3,0,7,4,2] [] [] t102998 = true := by
  decide +kernel
def t102997 : CertTree := (.conflictDup 0 2 8 10)
theorem t102997_ok : checkTreeNode 12 85 11 [1,10,8,9,5,0,3,0,7,4,2] [] [] t102997 = true := by
  decide +kernel
def t102996 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t102996_ok : checkTreeNode 12 85 11 [1,0,8,9,5,0,3,0,7,4,2] [10] [] t102996 = true := by
  decide +kernel
def t102995 : CertTree := (.advance 8 10 t141955)
theorem t102995_ok : checkTreeNode 12 85 11 [1,9,8,0,5,0,3,0,7,4,2] [] [] t102995 = true := by
  dsimp only [t102995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141955_ok]
  decide +kernel
def t102994 : CertTree := (.conflictDup 6 8 8 11)
theorem t102994_ok : checkTreeNode 12 85 11 [1,8,0,0,5,0,3,10,7,4,2] [] [] t102994 = true := by
  decide +kernel
def t102993 : CertTree := (.conflictDup 5 7 8 11)
theorem t102993_ok : checkTreeNode 12 85 11 [1,8,0,0,5,10,3,0,7,4,2] [] [] t102993 = true := by
  decide +kernel
def t102992 : CertTree := (.advance 8 10 t141954)
theorem t102992_ok : checkTreeNode 12 85 11 [1,8,0,10,5,0,3,0,7,4,2] [] [] t102992 = true := by
  dsimp only [t102992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141954_ok]
  decide +kernel
def t102991 : CertTree := (.advance 8 10 t141953)
theorem t102991_ok : checkTreeNode 12 85 11 [1,8,10,0,5,0,3,0,7,4,2] [] [] t102991 = true := by
  dsimp only [t102991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141953_ok]
  decide +kernel
def t102990 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t102990_ok : checkTreeNode 12 85 11 [1,8,0,0,5,0,3,0,7,4,2] [10] [] t102990 = true := by
  decide +kernel
def t102989 : CertTree := (.branch false t141948 [(2,t141949),(3,t141950),(5,t141951),(8,t141952)])
theorem t102989_ok : checkTreeNode 12 85 11 [1,8,0,0,5,0,3,7,0,4,2] [] [] t102989 = true := by
  dsimp only [t102989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141948_ok,t141949_ok,t141950_ok,t141951_ok,t141952_ok]
  decide +kernel
def t102988 : CertTree := (.branch false t141944 [(5,t141945),(7,t141946),(8,t141947)])
theorem t102988_ok : checkTreeNode 12 85 11 [1,9,8,7,5,0,3,0,0,4,2] [] [] t102988 = true := by
  dsimp only [t102988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141944_ok,t141945_ok,t141946_ok,t141947_ok]
  decide +kernel
def t102987 : CertTree := (.branch false t141940 [(2,t141941),(5,t141942),(7,t141943)])
theorem t102987_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,3,0,10,4,2] [] [] t102987 = true := by
  dsimp only [t102987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141940_ok,t141941_ok,t141942_ok,t141943_ok]
  decide +kernel
def t102986 : CertTree := (.branch false t141936 [(2,t141937),(5,t141938),(8,t141939)])
theorem t102986_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,3,10,0,4,2] [] [] t102986 = true := by
  dsimp only [t102986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141936_ok,t141937_ok,t141938_ok,t141939_ok]
  decide +kernel
def t102985 : CertTree := (.branch false t141932 [(2,t141933),(7,t141934),(8,t141935)])
theorem t102985_ok : checkTreeNode 12 85 11 [1,8,0,7,5,10,3,0,0,4,2] [] [] t102985 = true := by
  dsimp only [t102985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141932_ok,t141933_ok,t141934_ok,t141935_ok]
  decide +kernel
def t102984 : CertTree := (.branch false t141928 [(5,t141929),(7,t141930),(8,t141931)])
theorem t102984_ok : checkTreeNode 12 85 11 [1,8,10,7,5,0,3,0,0,4,2] [] [] t102984 = true := by
  dsimp only [t102984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141928_ok,t141929_ok,t141930_ok,t141931_ok]
  decide +kernel
def t102983 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102983_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,3,0,0,4,2] [10] [] t102983 = true := by
  decide +kernel
def t102982 : CertTree := (.branch false t141924 [(3,t141925),(5,t141926),(7,t141927)])
theorem t102982_ok : checkTreeNode 12 85 11 [1,9,7,0,5,0,3,0,8,4,2] [] [] t102982 = true := by
  dsimp only [t102982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141924_ok,t141925_ok,t141926_ok,t141927_ok]
  decide +kernel
def t102981 : CertTree := (.conflictDup 4 6 8 10)
theorem t102981_ok : checkTreeNode 12 85 11 [1,0,7,0,5,9,3,8,10,4,2] [] [] t102981 = true := by
  decide +kernel
def t102980 : CertTree := (.conflictDup 2 4 4 7)
theorem t102980_ok : checkTreeNode 12 85 11 [1,0,7,10,5,9,3,8,0,4,2] [] [] t102980 = true := by
  decide +kernel
def t102979 : CertTree := (.conflictDup 0 2 6 8)
theorem t102979_ok : checkTreeNode 12 85 11 [1,10,7,0,5,9,3,8,0,4,2] [] [] t102979 = true := by
  decide +kernel
def t102978 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t102978_ok : checkTreeNode 12 85 11 [1,0,7,0,5,9,3,8,0,4,2] [10] [] t102978 = true := by
  decide +kernel
def t102977 : CertTree := (.advance 6 8 t141923)
theorem t102977_ok : checkTreeNode 12 85 11 [1,9,7,0,5,0,3,8,0,4,2] [] [] t102977 = true := by
  dsimp only [t102977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141923_ok]
  decide +kernel
def t102976 : CertTree := (.branch false t141919 [(5,t141920),(7,t141921),(8,t141922)])
theorem t102976_ok : checkTreeNode 12 85 11 [1,9,7,8,5,0,3,0,0,4,2] [] [] t102976 = true := by
  dsimp only [t102976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141919_ok,t141920_ok,t141921_ok,t141922_ok]
  decide +kernel
def t102975 : CertTree := (.conflictDup 0 3 8 11)
theorem t102975_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,3,0,10,4,2] [] [] t102975 = true := by
  decide +kernel
def t102974 : CertTree := (.branch false t141915 [(3,t141916),(5,t141917),(8,t141918)])
theorem t102974_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,3,10,0,4,2] [] [] t102974 = true := by
  dsimp only [t102974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141915_ok,t141916_ok,t141917_ok,t141918_ok]
  decide +kernel
def t102973 : CertTree := (.conflictDup 1 3 4 6)
theorem t102973_ok : checkTreeNode 12 85 11 [1,8,7,0,5,10,3,0,0,4,2] [] [] t102973 = true := by
  decide +kernel
def t102972 : CertTree := (.conflictDup 1 3 3 5)
theorem t102972_ok : checkTreeNode 12 85 11 [1,8,7,10,5,0,3,0,0,4,2] [] [] t102972 = true := by
  decide +kernel
def t102971 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102971_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,3,0,0,4,2] [10] [] t102971 = true := by
  decide +kernel
def t65205 : CertTree := (.conflictDup 0 3 7 9)
theorem t65205_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,0,3,9,8,2] [] [] t65205 = true := by
  decide +kernel
def t65204 : CertTree := (.conflictDup 0 3 6 8)
theorem t65204_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,9,3,0,8,2] [] [] t65204 = true := by
  decide +kernel
def t65203 : CertTree := (.advance 9 11 t103149)
theorem t65203_ok : checkTreeNode 12 85 10 [1,4,7,0,6,9,0,3,0,8,2] [] [] t65203 = true := by
  dsimp only [t65203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103149_ok]
  decide +kernel
def t65202 : CertTree := (.dual 10001 [(278,p 0x172d282e99062873103186),(555,p 0x172d282688e62863103186),(556,p 0xb9694114473143188)] [])
theorem t65202_ok : checkTreeNode 12 85 10 [1,4,7,9,6,0,0,3,0,8,2] [] [] t65202 = true := by
  decide +kernel
def t65201 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t65201_ok : checkTreeNode 12 85 10 [1,4,7,0,6,0,0,3,0,8,2] [9] [] t65201 = true := by
  decide +kernel
def t65200 : CertTree := (.conflictDup 1 3 9 11)
theorem t65200_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,3,0,9,2] [] [] t65200 = true := by
  decide +kernel
def t65199 : CertTree := (.conflictDup 0 3 7 9)
theorem t65199_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,3,9,0,2] [] [] t65199 = true := by
  decide +kernel
def t65198 : CertTree := (.conflictDup 0 3 6 8)
theorem t65198_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,9,3,0,0,2] [] [] t65198 = true := by
  decide +kernel
def t65197 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t65197_ok : checkTreeNode 12 85 10 [1,4,7,9,6,8,0,3,0,0,2] [] [] t65197 = true := by
  decide +kernel
def t65196 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t65196_ok : checkTreeNode 12 85 10 [1,4,7,0,6,8,0,3,0,0,2] [9] [] t65196 = true := by
  decide +kernel
def t65090 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65090_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,3,9,7,4,2] [] [] t65090 = true := by
  decide +kernel
def t65089 : CertTree := (.branch false t103000 [(1,t103001),(3,t103002),(7,t103003)])
theorem t65089_ok : checkTreeNode 12 85 10 [1,0,8,0,5,9,3,0,7,4,2] [] [] t65089 = true := by
  dsimp only [t65089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103000_ok,t103001_ok,t103002_ok,t103003_ok]
  decide +kernel
def t65088 : CertTree := (.branch false t102996 [(1,t102997),(5,t102998),(7,t102999)])
theorem t65088_ok : checkTreeNode 12 85 10 [1,0,8,9,5,0,3,0,7,4,2] [] [] t65088 = true := by
  dsimp only [t65088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102996_ok,t102997_ok,t102998_ok,t102999_ok]
  decide +kernel
def t65087 : CertTree := (.advance 0 2 t102995)
theorem t65087_ok : checkTreeNode 12 85 10 [1,9,8,0,5,0,3,0,7,4,2] [] [] t65087 = true := by
  dsimp only [t65087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102995_ok]
  decide +kernel
def t65086 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t65086_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,3,0,7,4,2] [9] [] t65086 = true := by
  decide +kernel
def t65085 : CertTree := (.branch false t102990 [(2,t102991),(3,t102992),(5,t102993),(7,t102994)])
theorem t65085_ok : checkTreeNode 12 85 10 [1,8,0,0,5,0,3,0,7,4,2] [] [] t65085 = true := by
  dsimp only [t65085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102990_ok,t102991_ok,t102992_ok,t102993_ok,t102994_ok]
  decide +kernel
def t65084 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65084_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,3,7,9,4,2] [] [] t65084 = true := by
  decide +kernel
def t65083 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t65083_ok : checkTreeNode 12 85 10 [1,0,8,0,5,9,3,7,0,4,2] [] [] t65083 = true := by
  decide +kernel
def t65082 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65082_ok : checkTreeNode 12 85 10 [1,0,8,9,5,0,3,7,0,4,2] [] [] t65082 = true := by
  decide +kernel
def t65081 : CertTree := (.conflictDup 0 2 6 8)
theorem t65081_ok : checkTreeNode 12 85 10 [1,9,8,0,5,0,3,7,0,4,2] [] [] t65081 = true := by
  decide +kernel
def t65080 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65080_ok : checkTreeNode 12 85 10 [1,0,8,0,5,0,3,7,0,4,2] [9] [] t65080 = true := by
  decide +kernel
def t65079 : CertTree := (.advance 6 8 t102989)
theorem t65079_ok : checkTreeNode 12 85 10 [1,8,0,0,5,0,3,7,0,4,2] [] [] t65079 = true := by
  dsimp only [t65079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102989_ok]
  decide +kernel
def t65078 : CertTree := (.conflictDup 4 7 8 11)
theorem t65078_ok : checkTreeNode 12 85 10 [1,0,8,0,5,7,3,0,9,4,2] [] [] t65078 = true := by
  decide +kernel
def t65077 : CertTree := (.conflictDup 4 6 6 8)
theorem t65077_ok : checkTreeNode 12 85 10 [1,0,8,0,5,7,3,9,0,4,2] [] [] t65077 = true := by
  decide +kernel
def t65076 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t65076_ok : checkTreeNode 12 85 10 [1,0,8,9,5,7,3,0,0,4,2] [] [] t65076 = true := by
  decide +kernel
def t65075 : CertTree := (.conflictDup 0 2 5 7)
theorem t65075_ok : checkTreeNode 12 85 10 [1,9,8,0,5,7,3,0,0,4,2] [] [] t65075 = true := by
  decide +kernel
def t65074 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t65074_ok : checkTreeNode 12 85 10 [1,0,8,0,5,7,3,0,0,4,2] [9] [] t65074 = true := by
  decide +kernel
def t65073 : CertTree := (.conflictDup 2 4 8 11)
theorem t65073_ok : checkTreeNode 12 85 10 [1,0,8,7,5,0,3,0,9,4,2] [] [] t65073 = true := by
  decide +kernel
def t65072 : CertTree := (.conflictDup 3 5 6 8)
theorem t65072_ok : checkTreeNode 12 85 10 [1,0,8,7,5,0,3,9,0,4,2] [] [] t65072 = true := by
  decide +kernel
def t65071 : CertTree := (.conflictDup 3 5 5 7)
theorem t65071_ok : checkTreeNode 12 85 10 [1,0,8,7,5,9,3,0,0,4,2] [] [] t65071 = true := by
  decide +kernel
def t65070 : CertTree := (.advance 0 2 t102988)
theorem t65070_ok : checkTreeNode 12 85 10 [1,9,8,7,5,0,3,0,0,4,2] [] [] t65070 = true := by
  dsimp only [t65070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102988_ok]
  decide +kernel
def t65069 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t65069_ok : checkTreeNode 12 85 10 [1,0,8,7,5,0,3,0,0,4,2] [9] [] t65069 = true := by
  decide +kernel
def t65068 : CertTree := (.branch false t102983 [(2,t102984),(5,t102985),(7,t102986),(8,t102987)])
theorem t65068_ok : checkTreeNode 12 85 10 [1,8,0,7,5,0,3,0,0,4,2] [] [] t65068 = true := by
  dsimp only [t65068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102983_ok,t102984_ok,t102985_ok,t102986_ok,t102987_ok]
  decide +kernel
def t65067 : CertTree := (.conflictDup 6 8 8 10)
theorem t65067_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,9,8,4,2] [] [] t65067 = true := by
  decide +kernel
def t65066 : CertTree := (.conflictDup 4 6 8 11)
theorem t65066_ok : checkTreeNode 12 85 10 [1,0,7,0,5,9,3,0,8,4,2] [] [] t65066 = true := by
  decide +kernel
def t65065 : CertTree := (.conflictDup 3 5 8 11)
theorem t65065_ok : checkTreeNode 12 85 10 [1,0,7,9,5,0,3,0,8,4,2] [] [] t65065 = true := by
  decide +kernel
def t65064 : CertTree := (.advance 0 2 t102982)
theorem t65064_ok : checkTreeNode 12 85 10 [1,9,7,0,5,0,3,0,8,4,2] [] [] t65064 = true := by
  dsimp only [t65064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102982_ok]
  decide +kernel
def t65063 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t65063_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,0,8,4,2] [9] [] t65063 = true := by
  decide +kernel
def t65062 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65062_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,8,9,4,2] [] [] t65062 = true := by
  decide +kernel
def t65061 : CertTree := (.branch false t102978 [(1,t102979),(3,t102980),(8,t102981)])
theorem t65061_ok : checkTreeNode 12 85 10 [1,0,7,0,5,9,3,8,0,4,2] [] [] t65061 = true := by
  dsimp only [t65061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102978_ok,t102979_ok,t102980_ok,t102981_ok]
  decide +kernel
def t65060 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65060_ok : checkTreeNode 12 85 10 [1,0,7,9,5,0,3,8,0,4,2] [] [] t65060 = true := by
  decide +kernel
def t65059 : CertTree := (.advance 0 2 t102977)
theorem t65059_ok : checkTreeNode 12 85 10 [1,9,7,0,5,0,3,8,0,4,2] [] [] t65059 = true := by
  dsimp only [t65059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102977_ok]
  decide +kernel
def t65058 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65058_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,3,8,0,4,2] [9] [] t65058 = true := by
  decide +kernel
def t65057 : CertTree := (.conflictDup 4 6 8 10)
theorem t65057_ok : checkTreeNode 12 85 10 [1,0,7,0,5,8,3,0,9,4,2] [] [] t65057 = true := by
  decide +kernel
def t65056 : CertTree := (.dual 9998 [(769,p 0x5cb4a05a4e2d261292911c83162882),(1923,p 0xa1082)] [])
theorem t65056_ok : checkTreeNode 12 85 10 [1,0,7,0,5,8,3,9,0,4,2] [] [] t65056 = true := by
  decide +kernel
def t65055 : CertTree := (.conflictDup 2 4 4 7)
theorem t65055_ok : checkTreeNode 12 85 10 [1,0,7,9,5,8,3,0,0,4,2] [] [] t65055 = true := by
  decide +kernel
def t65054 : CertTree := (.conflictDup 1 3 4 7)
theorem t65054_ok : checkTreeNode 12 85 10 [1,9,7,0,5,8,3,0,0,4,2] [] [] t65054 = true := by
  decide +kernel
def t65053 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t65053_ok : checkTreeNode 12 85 10 [1,0,7,0,5,8,3,0,0,4,2] [9] [] t65053 = true := by
  decide +kernel
def t65052 : CertTree := (.conflictDup 2 4 8 11)
theorem t65052_ok : checkTreeNode 12 85 10 [1,0,7,8,5,0,3,0,9,4,2] [] [] t65052 = true := by
  decide +kernel
def t65051 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65051_ok : checkTreeNode 12 85 10 [1,0,7,8,5,0,3,9,0,4,2] [] [] t65051 = true := by
  decide +kernel
def t65050 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t65050_ok : checkTreeNode 12 85 10 [1,0,7,8,5,9,3,0,0,4,2] [] [] t65050 = true := by
  decide +kernel
def t65049 : CertTree := (.advance 0 2 t102976)
theorem t65049_ok : checkTreeNode 12 85 10 [1,9,7,8,5,0,3,0,0,4,2] [] [] t65049 = true := by
  dsimp only [t65049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102976_ok]
  decide +kernel
def t65048 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t65048_ok : checkTreeNode 12 85 10 [1,0,7,8,5,0,3,0,0,4,2] [9] [] t65048 = true := by
  decide +kernel
def t65047 : CertTree := (.branch false t102971 [(3,t102972),(5,t102973),(7,t102974),(8,t102975)])
theorem t65047_ok : checkTreeNode 12 85 10 [1,8,7,0,5,0,3,0,0,4,2] [] [] t65047 = true := by
  dsimp only [t65047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102971_ok,t102972_ok,t102973_ok,t102974_ok,t102975_ok]
  decide +kernel
def t34937 : CertTree := (.branch false t65201 [(3,t65202),(5,t65203),(6,t65204),(8,t65205)])
theorem t34937_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,3,0,8,2] [] [] t34937 = true := by
  dsimp only [t34937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65201_ok,t65202_ok,t65203_ok,t65204_ok,t65205_ok]
  decide +kernel
def t34936 : CertTree := (.conflictDup 1 3 7 9)
theorem t34936_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,3,8,0,2] [] [] t34936 = true := by
  decide +kernel
def t34935 : CertTree := (.conflictDup 1 3 6 8)
theorem t34935_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,8,3,0,0,2] [] [] t34935 = true := by
  decide +kernel
def t34934 : CertTree := (.branch false t65196 [(3,t65197),(6,t65198),(8,t65199),(9,t65200)])
theorem t34934_ok : checkTreeNode 12 85 9 [1,4,7,0,6,8,0,3,0,0,2] [] [] t34934 = true := by
  dsimp only [t34934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65196_ok,t65197_ok,t65198_ok,t65199_ok,t65200_ok]
  decide +kernel
def t34933 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t34933_ok : checkTreeNode 12 85 9 [1,4,7,8,6,0,0,3,0,0,2] [] [] t34933 = true := by
  decide +kernel
def t34932 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t34932_ok : checkTreeNode 12 85 9 [1,4,7,0,6,0,0,3,0,0,2] [8] [] t34932 = true := by
  decide +kernel
def t34865 : CertTree := (.conflictDup 6 8 8 10)
theorem t34865_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,3,8,7,4,2] [] [] t34865 = true := by
  decide +kernel
def t34864 : CertTree := (.conflictDup 4 6 8 11)
theorem t34864_ok : checkTreeNode 12 85 9 [1,0,0,0,5,8,3,0,7,4,2] [] [] t34864 = true := by
  decide +kernel
def t34863 : CertTree := (.conflictDup 3 5 8 11)
theorem t34863_ok : checkTreeNode 12 85 9 [1,0,0,8,5,0,3,0,7,4,2] [] [] t34863 = true := by
  decide +kernel
def t34862 : CertTree := (.branch false t65086 [(1,t65087),(3,t65088),(5,t65089),(7,t65090)])
theorem t34862_ok : checkTreeNode 12 85 9 [1,0,8,0,5,0,3,0,7,4,2] [] [] t34862 = true := by
  dsimp only [t34862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65086_ok,t65087_ok,t65088_ok,t65089_ok,t65090_ok]
  decide +kernel
def t34861 : CertTree := (.advance 0 2 t65085)
theorem t34861_ok : checkTreeNode 12 85 9 [1,8,0,0,5,0,3,0,7,4,2] [] [] t34861 = true := by
  dsimp only [t34861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65085_ok]
  decide +kernel
def t34860 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34860_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,3,0,7,4,2] [8] [] t34860 = true := by
  decide +kernel
def t34859 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t34859_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,3,7,8,4,2] [] [] t34859 = true := by
  decide +kernel
def t34858 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t34858_ok : checkTreeNode 12 85 9 [1,0,0,0,5,8,3,7,0,4,2] [] [] t34858 = true := by
  decide +kernel
def t34857 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t34857_ok : checkTreeNode 12 85 9 [1,0,0,8,5,0,3,7,0,4,2] [] [] t34857 = true := by
  decide +kernel
def t34856 : CertTree := (.branch false t65080 [(1,t65081),(3,t65082),(5,t65083),(8,t65084)])
theorem t34856_ok : checkTreeNode 12 85 9 [1,0,8,0,5,0,3,7,0,4,2] [] [] t34856 = true := by
  dsimp only [t34856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65080_ok,t65081_ok,t65082_ok,t65083_ok,t65084_ok]
  decide +kernel
def t34855 : CertTree := (.advance 0 2 t65079)
theorem t34855_ok : checkTreeNode 12 85 9 [1,8,0,0,5,0,3,7,0,4,2] [] [] t34855 = true := by
  dsimp only [t34855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65079_ok]
  decide +kernel
def t34854 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t34854_ok : checkTreeNode 12 85 9 [1,0,0,0,5,0,3,7,0,4,2] [8] [] t34854 = true := by
  decide +kernel
def t34853 : CertTree := (.conflictDup 4 6 8 10)
theorem t34853_ok : checkTreeNode 12 85 9 [1,0,0,0,5,7,3,0,8,4,2] [] [] t34853 = true := by
  decide +kernel
def t34852 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t34852_ok : checkTreeNode 12 85 9 [1,0,0,0,5,7,3,8,0,4,2] [] [] t34852 = true := by
  decide +kernel
def t34851 : CertTree := (.dual 9998 [(333,p 0xbae5a0e2d0610828841079a3082),(1223,p 0x2e890838841848e1882),(777,p 0x1744841c38a1082),(111,p 0x21080a1082)] [])
theorem t34851_ok : checkTreeNode 12 85 9 [1,0,0,8,5,7,3,0,0,4,2] [] [] t34851 = true := by
  decide +kernel
def t34850 : CertTree := (.branch false t65074 [(1,t65075),(3,t65076),(7,t65077),(8,t65078)])
theorem t34850_ok : checkTreeNode 12 85 9 [1,0,8,0,5,7,3,0,0,4,2] [] [] t34850 = true := by
  dsimp only [t34850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65074_ok,t65075_ok,t65076_ok,t65077_ok,t65078_ok]
  decide +kernel
def t34849 : CertTree := (.dual 4 [(1,p 0x2e890838b1c318818c2),(1,p 0x4d121071618c6)] [])
theorem t34849_ok : checkTreeNode 12 85 9 [1,8,0,0,5,7,3,0,0,4,2] [] [] t34849 = true := by
  decide +kernel
def t34848 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t34848_ok : checkTreeNode 12 85 9 [1,0,0,0,5,7,3,0,0,4,2] [8] [] t34848 = true := by
  decide +kernel
def t34847 : CertTree := (.conflictDup 3 5 8 10)
theorem t34847_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,3,0,8,4,2] [] [] t34847 = true := by
  decide +kernel
def t34846 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t34846_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,3,8,0,4,2] [] [] t34846 = true := by
  decide +kernel
def t34845 : CertTree := (.dual 9998 [(333,p 0xbae5a0e2d0610828841079a3082),(1223,p 0x2e890838841848e1882),(777,p 0x1744841c38a1082),(111,p 0x21080a1082)] [])
theorem t34845_ok : checkTreeNode 12 85 9 [1,0,0,7,5,8,3,0,0,4,2] [] [] t34845 = true := by
  decide +kernel
def t34844 : CertTree := (.branch false t65069 [(1,t65070),(5,t65071),(7,t65072),(8,t65073)])
theorem t34844_ok : checkTreeNode 12 85 9 [1,0,8,7,5,0,3,0,0,4,2] [] [] t34844 = true := by
  dsimp only [t34844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65069_ok,t65070_ok,t65071_ok,t65072_ok,t65073_ok]
  decide +kernel
def t34843 : CertTree := (.advance 0 2 t65068)
theorem t34843_ok : checkTreeNode 12 85 9 [1,8,0,7,5,0,3,0,0,4,2] [] [] t34843 = true := by
  dsimp only [t34843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65068_ok]
  decide +kernel
def t34842 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t34842_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,3,0,0,4,2] [8] [] t34842 = true := by
  decide +kernel
def t34841 : CertTree := (.branch false t65063 [(1,t65064),(3,t65065),(5,t65066),(7,t65067)])
theorem t34841_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,3,0,8,4,2] [] [] t34841 = true := by
  dsimp only [t34841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65063_ok,t65064_ok,t65065_ok,t65066_ok,t65067_ok]
  decide +kernel
def t34840 : CertTree := (.branch false t65058 [(1,t65059),(3,t65060),(5,t65061),(8,t65062)])
theorem t34840_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,3,8,0,4,2] [] [] t34840 = true := by
  dsimp only [t34840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65058_ok,t65059_ok,t65060_ok,t65061_ok,t65062_ok]
  decide +kernel
def t34839 : CertTree := (.branch false t65053 [(1,t65054),(3,t65055),(7,t65056),(8,t65057)])
theorem t34839_ok : checkTreeNode 12 85 9 [1,0,7,0,5,8,3,0,0,4,2] [] [] t34839 = true := by
  dsimp only [t34839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65053_ok,t65054_ok,t65055_ok,t65056_ok,t65057_ok]
  decide +kernel
def t34838 : CertTree := (.branch false t65048 [(1,t65049),(5,t65050),(7,t65051),(8,t65052)])
theorem t34838_ok : checkTreeNode 12 85 9 [1,0,7,8,5,0,3,0,0,4,2] [] [] t34838 = true := by
  dsimp only [t34838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65048_ok,t65049_ok,t65050_ok,t65051_ok,t65052_ok]
  decide +kernel
def t34837 : CertTree := (.advance 0 2 t65047)
theorem t34837_ok : checkTreeNode 12 85 9 [1,8,7,0,5,0,3,0,0,4,2] [] [] t34837 = true := by
  dsimp only [t34837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65047_ok]
  decide +kernel
def t34836 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34836_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,3,0,0,4,2] [8] [] t34836 = true := by
  decide +kernel
def t17671 : CertTree := (.branch false t34932 [(3,t34933),(5,t34934),(6,t34935),(8,t34936),(9,t34937)])
theorem t17671_ok : checkTreeNode 12 85 8 [1,4,7,0,6,0,0,3,0,0,2] [] [] t17671 = true := by
  dsimp only [t17671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34932_ok,t34933_ok,t34934_ok,t34935_ok,t34936_ok,t34937_ok]
  decide +kernel
def t17670 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t17670_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,0,3,0,0,2] [7] [] t17670 = true := by
  decide +kernel
def t17634 : CertTree := (.branch false t34860 [(1,t34861),(2,t34862),(3,t34863),(5,t34864),(7,t34865)])
theorem t17634_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,0,7,4,2] [] [] t17634 = true := by
  dsimp only [t17634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34860_ok,t34861_ok,t34862_ok,t34863_ok,t34864_ok,t34865_ok]
  decide +kernel
def t17633 : CertTree := (.branch false t34854 [(1,t34855),(2,t34856),(3,t34857),(5,t34858),(8,t34859)])
theorem t17633_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,7,0,4,2] [] [] t17633 = true := by
  dsimp only [t17633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34854_ok,t34855_ok,t34856_ok,t34857_ok,t34858_ok,t34859_ok]
  decide +kernel
def t17632 : CertTree := (.branch false t34848 [(1,t34849),(2,t34850),(3,t34851),(7,t34852),(8,t34853)])
theorem t17632_ok : checkTreeNode 12 85 8 [1,0,0,0,5,7,3,0,0,4,2] [] [] t17632 = true := by
  dsimp only [t17632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34848_ok,t34849_ok,t34850_ok,t34851_ok,t34852_ok,t34853_ok]
  decide +kernel
def t17631 : CertTree := (.branch false t34842 [(1,t34843),(2,t34844),(5,t34845),(7,t34846),(8,t34847)])
theorem t17631_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,3,0,0,4,2] [] [] t17631 = true := by
  dsimp only [t17631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34842_ok,t34843_ok,t34844_ok,t34845_ok,t34846_ok,t34847_ok]
  decide +kernel
def t17630 : CertTree := (.branch false t34836 [(1,t34837),(3,t34838),(5,t34839),(7,t34840),(8,t34841)])
theorem t17630_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,3,0,0,4,2] [] [] t17630 = true := by
  dsimp only [t17630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34836_ok,t34837_ok,t34838_ok,t34839_ok,t34840_ok,t34841_ok]
  decide +kernel
end Pure12L85
