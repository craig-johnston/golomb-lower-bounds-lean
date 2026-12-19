import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208197 : CertTree := (.conflictDup 3 5 7 9)
theorem t208197_ok : checkTreeNode 12 85 16 [1,2,8,15,6,12,5,14,7,9,4] [] [] t208197 = true := by
  decide +kernel
def t208196 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208196_ok : checkTreeNode 12 85 16 [1,2,8,0,6,12,5,14,7,9,4] [15] [] t208196 = true := by
  decide +kernel
def t201801 : CertTree := (.conflictDup 4 6 8 11)
theorem t201801_ok : checkTreeNode 12 85 15 [1,2,8,0,6,14,5,12,7,9,4] [] [] t201801 = true := by
  decide +kernel
def t201800 : CertTree := (.conflictDup 3 5 8 11)
theorem t201800_ok : checkTreeNode 12 85 15 [1,2,8,14,6,0,5,12,7,9,4] [] [] t201800 = true := by
  decide +kernel
def t201799 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201799_ok : checkTreeNode 12 85 15 [1,2,8,0,6,0,5,12,7,9,4] [14] [] t201799 = true := by
  decide +kernel
def t201798 : CertTree := (.branch false t208196 [(3,t208197)])
theorem t201798_ok : checkTreeNode 12 85 15 [1,2,8,0,6,12,5,14,7,9,4] [] [] t201798 = true := by
  dsimp only [t201798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208196_ok,t208197_ok]
  decide +kernel
def t201797 : CertTree := (.conflictDup 3 5 8 11)
theorem t201797_ok : checkTreeNode 12 85 15 [1,2,8,14,6,12,5,0,7,9,4] [] [] t201797 = true := by
  decide +kernel
def t201796 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t201796_ok : checkTreeNode 12 85 15 [1,2,8,0,6,12,5,0,7,9,4] [14] [] t201796 = true := by
  decide +kernel
def t187067 : CertTree := (.branch false t201799 [(3,t201800),(5,t201801)])
theorem t187067_ok : checkTreeNode 12 85 14 [1,2,8,0,6,0,5,12,7,9,4] [] [] t187067 = true := by
  dsimp only [t187067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201799_ok,t201800_ok,t201801_ok]
  decide +kernel
def t187066 : CertTree := (.branch false t201796 [(3,t201797),(7,t201798)])
theorem t187066_ok : checkTreeNode 12 85 14 [1,2,8,0,6,12,5,0,7,9,4] [] [] t187066 = true := by
  dsimp only [t187066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201796_ok,t201797_ok,t201798_ok]
  decide +kernel
def t187065 : CertTree := (.conflictDup 4 7 7 9)
theorem t187065_ok : checkTreeNode 12 85 14 [1,2,8,0,6,9,5,13,7,12,4] [] [] t187065 = true := by
  decide +kernel
def t187064 : CertTree := (.conflictDup 1 4 8 11)
theorem t187064_ok : checkTreeNode 12 85 14 [1,2,8,13,6,9,5,0,7,12,4] [] [] t187064 = true := by
  decide +kernel
def t187063 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t187063_ok : checkTreeNode 12 85 14 [1,2,8,0,6,9,5,0,7,12,4] [13] [] t187063 = true := by
  decide +kernel
def t187062 : CertTree := (.conflictDup 6 8 9 11)
theorem t187062_ok : checkTreeNode 12 85 14 [1,2,8,0,6,9,5,12,7,13,4] [] [] t187062 = true := by
  decide +kernel
def t187061 : CertTree := (.conflictDup 3 5 7 9)
theorem t187061_ok : checkTreeNode 12 85 14 [1,2,8,13,6,9,5,12,7,0,4] [] [] t187061 = true := by
  decide +kernel
def t187060 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t187060_ok : checkTreeNode 12 85 14 [1,2,8,0,6,9,5,12,7,0,4] [13] [] t187060 = true := by
  decide +kernel
def t187059 : CertTree := (.conflictDup 4 6 8 10)
theorem t187059_ok : checkTreeNode 12 85 14 [1,2,7,0,6,13,5,12,8,11,4] [] [] t187059 = true := by
  decide +kernel
def t187058 : CertTree := (.conflictDup 0 4 8 11)
theorem t187058_ok : checkTreeNode 12 85 14 [1,2,7,13,6,0,5,12,8,11,4] [] [] t187058 = true := by
  decide +kernel
def t187057 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t187057_ok : checkTreeNode 12 85 14 [1,2,7,0,6,0,5,12,8,11,4] [13] [] t187057 = true := by
  decide +kernel
def t159045 : CertTree := (.conflictDup 4 7 7 9)
theorem t159045_ok : checkTreeNode 12 85 13 [1,2,0,10,6,9,5,8,12,7,4] [] [] t159045 = true := by
  decide +kernel
def t159044 : CertTree := (.conflictDup 2 4 5 8)
theorem t159044_ok : checkTreeNode 12 85 13 [1,2,12,10,6,9,5,8,0,7,4] [] [] t159044 = true := by
  decide +kernel
def t159043 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159043_ok : checkTreeNode 12 85 13 [1,2,0,10,6,9,5,8,0,7,4] [12] [] t159043 = true := by
  decide +kernel
def t159042 : CertTree := (.conflictDup 6 8 8 10)
theorem t159042_ok : checkTreeNode 12 85 13 [1,2,0,9,6,8,5,12,10,7,4] [] [] t159042 = true := by
  decide +kernel
def t159041 : CertTree := (.conflictDup 2 4 8 11)
theorem t159041_ok : checkTreeNode 12 85 13 [1,2,12,9,6,8,5,0,10,7,4] [] [] t159041 = true := by
  decide +kernel
def t159040 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159040_ok : checkTreeNode 12 85 13 [1,2,0,9,6,8,5,0,10,7,4] [12] [] t159040 = true := by
  decide +kernel
def t159039 : CertTree := (.conflictDup 3 6 7 10)
theorem t159039_ok : checkTreeNode 12 85 13 [1,2,0,8,6,12,5,10,9,7,4] [] [] t159039 = true := by
  decide +kernel
def t159038 : CertTree := (.conflictDup 2 4 8 11)
theorem t159038_ok : checkTreeNode 12 85 13 [1,2,12,8,6,0,5,10,9,7,4] [] [] t159038 = true := by
  decide +kernel
def t159037 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159037_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,5,10,9,7,4] [12] [] t159037 = true := by
  decide +kernel
def t159036 : CertTree := (.advance 9 11 t187067)
theorem t159036_ok : checkTreeNode 12 85 13 [1,2,8,0,6,0,5,12,7,9,4] [] [] t159036 = true := by
  dsimp only [t159036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187067_ok]
  decide +kernel
def t159035 : CertTree := (.advance 9 11 t187066)
theorem t159035_ok : checkTreeNode 12 85 13 [1,2,8,0,6,12,5,0,7,9,4] [] [] t159035 = true := by
  dsimp only [t159035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187066_ok]
  decide +kernel
def t159034 : CertTree := (.conflictDup 2 4 8 11)
theorem t159034_ok : checkTreeNode 12 85 13 [1,2,8,12,6,0,5,0,7,9,4] [] [] t159034 = true := by
  decide +kernel
def t159033 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t159033_ok : checkTreeNode 12 85 13 [1,2,8,0,6,0,5,0,7,9,4] [12] [] t159033 = true := by
  decide +kernel
def t159032 : CertTree := (.branch false t187063 [(3,t187064),(7,t187065)])
theorem t159032_ok : checkTreeNode 12 85 13 [1,2,8,0,6,9,5,0,7,12,4] [] [] t159032 = true := by
  dsimp only [t159032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187063_ok,t187064_ok,t187065_ok]
  decide +kernel
def t159031 : CertTree := (.branch false t187060 [(3,t187061),(9,t187062)])
theorem t159031_ok : checkTreeNode 12 85 13 [1,2,8,0,6,9,5,12,7,0,4] [] [] t159031 = true := by
  dsimp only [t159031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187060_ok,t187061_ok,t187062_ok]
  decide +kernel
def t159030 : CertTree := (.conflictDup 2 4 4 7)
theorem t159030_ok : checkTreeNode 12 85 13 [1,2,8,12,6,9,5,0,7,0,4] [] [] t159030 = true := by
  decide +kernel
def t159029 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159029_ok : checkTreeNode 12 85 13 [1,2,8,0,6,9,5,0,7,0,4] [12] [] t159029 = true := by
  decide +kernel
def t159028 : CertTree := (.branch false t187057 [(3,t187058),(5,t187059)])
theorem t159028_ok : checkTreeNode 12 85 13 [1,2,7,0,6,0,5,12,8,11,4] [] [] t159028 = true := by
  dsimp only [t159028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187057_ok,t187058_ok,t187059_ok]
  decide +kernel
def t159027 : CertTree := (.conflictDup 4 7 8 11)
theorem t159027_ok : checkTreeNode 12 85 13 [1,2,7,0,6,12,5,0,8,11,4] [] [] t159027 = true := by
  decide +kernel
def t159026 : CertTree := (.conflictDup 2 4 8 10)
theorem t159026_ok : checkTreeNode 12 85 13 [1,2,7,12,6,0,5,0,8,11,4] [] [] t159026 = true := by
  decide +kernel
def t159025 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t159025_ok : checkTreeNode 12 85 13 [1,2,7,0,6,0,5,0,8,11,4] [12] [] t159025 = true := by
  decide +kernel
def t159024 : CertTree := (.conflictDup 5 7 9 11)
theorem t159024_ok : checkTreeNode 12 85 13 [1,2,7,0,6,11,5,0,8,12,4] [] [] t159024 = true := by
  decide +kernel
def t159023 : CertTree := (.conflictDup 4 6 6 8)
theorem t159023_ok : checkTreeNode 12 85 13 [1,2,7,0,6,11,5,12,8,0,4] [] [] t159023 = true := by
  decide +kernel
def t159022 : CertTree := (.conflictDup 0 4 4 7)
theorem t159022_ok : checkTreeNode 12 85 13 [1,2,7,12,6,11,5,0,8,0,4] [] [] t159022 = true := by
  decide +kernel
def t159021 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t159021_ok : checkTreeNode 12 85 13 [1,2,7,0,6,11,5,0,8,0,4] [12] [] t159021 = true := by
  decide +kernel
def t119987 : CertTree := (.branch false t159043 [(2,t159044),(8,t159045)])
theorem t119987_ok : checkTreeNode 12 85 12 [1,2,0,10,6,9,5,8,0,7,4] [] [] t119987 = true := by
  dsimp only [t119987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159043_ok,t159044_ok,t159045_ok]
  decide +kernel
def t119986 : CertTree := (.branch false t159040 [(2,t159041),(7,t159042)])
theorem t119986_ok : checkTreeNode 12 85 12 [1,2,0,9,6,8,5,0,10,7,4] [] [] t119986 = true := by
  dsimp only [t119986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159040_ok,t159041_ok,t159042_ok]
  decide +kernel
def t119985 : CertTree := (.branch false t159037 [(2,t159038),(5,t159039)])
theorem t119985_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,5,10,9,7,4] [] [] t119985 = true := by
  dsimp only [t119985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159037_ok,t159038_ok,t159039_ok]
  decide +kernel
def t119984 : CertTree := (.branch false t159033 [(3,t159034),(5,t159035),(7,t159036)])
theorem t119984_ok : checkTreeNode 12 85 12 [1,2,8,0,6,0,5,0,7,9,4] [] [] t119984 = true := by
  dsimp only [t119984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159033_ok,t159034_ok,t159035_ok,t159036_ok]
  decide +kernel
def t119983 : CertTree := (.branch false t159029 [(3,t159030),(7,t159031),(9,t159032)])
theorem t119983_ok : checkTreeNode 12 85 12 [1,2,8,0,6,9,5,0,7,0,4] [] [] t119983 = true := by
  dsimp only [t119983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159029_ok,t159030_ok,t159031_ok,t159032_ok]
  decide +kernel
def t119982 : CertTree := (.branch false t159025 [(3,t159026),(5,t159027),(7,t159028)])
theorem t119982_ok : checkTreeNode 12 85 12 [1,2,7,0,6,0,5,0,8,11,4] [] [] t119982 = true := by
  dsimp only [t119982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159025_ok,t159026_ok,t159027_ok,t159028_ok]
  decide +kernel
def t119981 : CertTree := (.dual 8 [(1,p 0x5cb524529044731458a41852082902),(3,p 0xa528318c)] [])
theorem t119981_ok : checkTreeNode 12 85 12 [1,2,7,0,6,0,5,11,8,0,4] [] [] t119981 = true := by
  decide +kernel
def t119980 : CertTree := (.branch false t159021 [(3,t159022),(7,t159023),(9,t159024)])
theorem t119980_ok : checkTreeNode 12 85 12 [1,2,7,0,6,11,5,0,8,0,4] [] [] t119980 = true := by
  dsimp only [t119980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159021_ok,t159022_ok,t159023_ok,t159024_ok]
  decide +kernel
def t119979 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t119979_ok : checkTreeNode 12 85 12 [1,2,7,11,6,0,5,0,8,0,4] [] [] t119979 = true := by
  decide +kernel
def t119978 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t119978_ok : checkTreeNode 12 85 12 [1,2,7,0,6,0,5,0,8,0,4] [11] [] t119978 = true := by
  decide +kernel
def t82522 : CertTree := (.conflictDup 5 7 8 10)
theorem t82522_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,5,9,8,7,4] [] [] t82522 = true := by
  decide +kernel
def t82521 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82521_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,5,9,8,7,4] [] [] t82521 = true := by
  decide +kernel
def t82520 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t82520_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,5,9,8,7,4] [] [] t82520 = true := by
  decide +kernel
def t82519 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t82519_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,5,9,8,7,4] [10] [] t82519 = true := by
  decide +kernel
def t82518 : CertTree := (.conflictDup 4 6 8 10)
theorem t82518_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,5,8,9,7,4] [] [] t82518 = true := by
  decide +kernel
def t82517 : CertTree := (.conflictDup 3 5 8 10)
theorem t82517_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,5,8,9,7,4] [] [] t82517 = true := by
  decide +kernel
def t82516 : CertTree := (.conflictDup 0 3 6 8)
theorem t82516_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,5,8,9,7,4] [] [] t82516 = true := by
  decide +kernel
def t82515 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t82515_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,5,8,9,7,4] [10] [] t82515 = true := by
  decide +kernel
def t82514 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t82514_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,5,8,10,7,4] [] [] t82514 = true := by
  decide +kernel
def t82513 : CertTree := (.advance 9 11 t119987)
theorem t82513_ok : checkTreeNode 12 85 11 [1,2,0,10,6,9,5,8,0,7,4] [] [] t82513 = true := by
  dsimp only [t82513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119987_ok]
  decide +kernel
def t82512 : CertTree := (.conflictDup 0 3 6 8)
theorem t82512_ok : checkTreeNode 12 85 11 [1,2,10,0,6,9,5,8,0,7,4] [] [] t82512 = true := by
  decide +kernel
def t82511 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82511_ok : checkTreeNode 12 85 11 [1,2,0,0,6,9,5,8,0,7,4] [10] [] t82511 = true := by
  decide +kernel
def t82510 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82510_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,5,8,10,7,4] [] [] t82510 = true := by
  decide +kernel
def t82509 : CertTree := (.conflictDup 3 5 5 7)
theorem t82509_ok : checkTreeNode 12 85 11 [1,2,0,9,6,10,5,8,0,7,4] [] [] t82509 = true := by
  decide +kernel
def t82508 : CertTree := (.conflictDup 0 3 6 8)
theorem t82508_ok : checkTreeNode 12 85 11 [1,2,10,9,6,0,5,8,0,7,4] [] [] t82508 = true := by
  decide +kernel
def t82507 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t82507_ok : checkTreeNode 12 85 11 [1,2,0,9,6,0,5,8,0,7,4] [10] [] t82507 = true := by
  decide +kernel
def t82506 : CertTree := (.conflictDup 4 7 7 9)
theorem t82506_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,5,10,9,7,4] [] [] t82506 = true := by
  decide +kernel
def t82505 : CertTree := (.conflictDup 3 5 8 10)
theorem t82505_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,5,0,9,7,4] [] [] t82505 = true := by
  decide +kernel
def t82504 : CertTree := (.conflictDup 0 3 5 7)
theorem t82504_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,5,0,9,7,4] [] [] t82504 = true := by
  decide +kernel
def t82503 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t82503_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,5,0,9,7,4] [10] [] t82503 = true := by
  decide +kernel
def t82502 : CertTree := (.advance 9 11 t119986)
theorem t82502_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,5,0,10,7,4] [] [] t82502 = true := by
  dsimp only [t82502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119986_ok]
  decide +kernel
def t82501 : CertTree := (.conflictDup 3 5 6 8)
theorem t82501_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,5,10,0,7,4] [] [] t82501 = true := by
  decide +kernel
def t82500 : CertTree := (.conflictDup 0 3 5 7)
theorem t82500_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,5,0,0,7,4] [] [] t82500 = true := by
  decide +kernel
def t82499 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t82499_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,5,0,0,7,4] [10] [] t82499 = true := by
  decide +kernel
def t82498 : CertTree := (.advance 9 11 t119985)
theorem t82498_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,5,10,9,7,4] [] [] t82498 = true := by
  dsimp only [t82498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119985_ok]
  decide +kernel
def t82497 : CertTree := (.conflictDup 4 6 8 10)
theorem t82497_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,5,0,9,7,4] [] [] t82497 = true := by
  decide +kernel
def t82496 : CertTree := (.conflictDup 1 4 8 11)
theorem t82496_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,5,0,9,7,4] [] [] t82496 = true := by
  decide +kernel
def t82495 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t82495_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,5,0,9,7,4] [10] [] t82495 = true := by
  decide +kernel
def t82494 : CertTree := (.conflictDup 5 7 8 10)
theorem t82494_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,5,9,7,8,4] [] [] t82494 = true := by
  decide +kernel
def t82493 : CertTree := (.conflictDup 3 5 7 9)
theorem t82493_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,5,9,7,8,4] [] [] t82493 = true := by
  decide +kernel
def t82492 : CertTree := (.conflictDup 1 3 9 11)
theorem t82492_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,5,9,7,8,4] [] [] t82492 = true := by
  decide +kernel
def t82491 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t82491_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,5,9,7,8,4] [10] [] t82491 = true := by
  decide +kernel
def t82490 : CertTree := (.conflictDup 4 6 9 11)
theorem t82490_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,5,0,7,10,4] [] [] t82490 = true := by
  decide +kernel
def t82489 : CertTree := (.conflictDup 3 5 6 8)
theorem t82489_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,5,10,7,0,4] [] [] t82489 = true := by
  decide +kernel
def t82488 : CertTree := (.conflictDup 0 3 5 7)
theorem t82488_ok : checkTreeNode 12 85 11 [1,2,10,9,6,8,5,0,7,0,4] [] [] t82488 = true := by
  decide +kernel
def t82487 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82487_ok : checkTreeNode 12 85 11 [1,2,0,9,6,8,5,0,7,0,4] [10] [] t82487 = true := by
  decide +kernel
def t82486 : CertTree := (.conflictDup 4 6 9 11)
theorem t82486_ok : checkTreeNode 12 85 11 [1,2,9,0,6,8,5,0,7,10,4] [] [] t82486 = true := by
  decide +kernel
def t82485 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t82485_ok : checkTreeNode 12 85 11 [1,2,9,0,6,8,5,10,7,0,4] [] [] t82485 = true := by
  decide +kernel
def t82484 : CertTree := (.conflictDup 2 4 4 7)
theorem t82484_ok : checkTreeNode 12 85 11 [1,2,9,10,6,8,5,0,7,0,4] [] [] t82484 = true := by
  decide +kernel
def t82483 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t82483_ok : checkTreeNode 12 85 11 [1,2,9,0,6,8,5,0,7,0,4] [10] [] t82483 = true := by
  decide +kernel
def t82482 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82482_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,5,10,7,9,4] [] [] t82482 = true := by
  decide +kernel
def t82481 : CertTree := (.conflictDup 4 6 8 10)
theorem t82481_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,5,0,7,9,4] [] [] t82481 = true := by
  decide +kernel
def t82480 : CertTree := (.conflictDup 0 3 9 11)
theorem t82480_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,5,0,7,9,4] [] [] t82480 = true := by
  decide +kernel
def t82479 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t82479_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,5,0,7,9,4] [10] [] t82479 = true := by
  decide +kernel
def t82478 : CertTree := (.advance 0 3 t119984)
theorem t82478_ok : checkTreeNode 12 85 11 [1,2,8,0,6,0,5,0,7,9,4] [] [] t82478 = true := by
  dsimp only [t82478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119984_ok]
  decide +kernel
def t82477 : CertTree := (.advance 0 3 t119983)
theorem t82477_ok : checkTreeNode 12 85 11 [1,2,8,0,6,9,5,0,7,0,4] [] [] t82477 = true := by
  dsimp only [t82477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119983_ok]
  decide +kernel
def t82476 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82476_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,5,10,9,8,4] [] [] t82476 = true := by
  decide +kernel
def t82475 : CertTree := (.conflictDup 4 7 8 11)
theorem t82475_ok : checkTreeNode 12 85 11 [1,2,0,7,6,10,5,0,9,8,4] [] [] t82475 = true := by
  decide +kernel
def t82474 : CertTree := (.conflictDup 1 3 9 11)
theorem t82474_ok : checkTreeNode 12 85 11 [1,2,10,7,6,0,5,0,9,8,4] [] [] t82474 = true := by
  decide +kernel
def t82473 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t82473_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,5,0,9,8,4] [10] [] t82473 = true := by
  decide +kernel
def t82472 : CertTree := (.conflictDup 3 6 8 11)
theorem t82472_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,5,0,10,8,4] [] [] t82472 = true := by
  decide +kernel
def t82471 : CertTree := (.conflictDup 4 6 6 8)
theorem t82471_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,5,10,0,8,4] [] [] t82471 = true := by
  decide +kernel
def t82470 : CertTree := (.conflictDup 1 3 9 11)
theorem t82470_ok : checkTreeNode 12 85 11 [1,2,10,7,6,9,5,0,0,8,4] [] [] t82470 = true := by
  decide +kernel
def t82469 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t82469_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,5,0,0,8,4] [10] [] t82469 = true := by
  decide +kernel
def t82468 : CertTree := (.conflictDup 5 7 9 11)
theorem t82468_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,5,0,8,10,4] [] [] t82468 = true := by
  decide +kernel
def t82467 : CertTree := (.conflictDup 4 6 6 8)
theorem t82467_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,5,10,8,0,4] [] [] t82467 = true := by
  decide +kernel
def t82466 : CertTree := (.conflictDup 0 4 4 7)
theorem t82466_ok : checkTreeNode 12 85 11 [1,2,10,7,6,9,5,0,8,0,4] [] [] t82466 = true := by
  decide +kernel
def t82465 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82465_ok : checkTreeNode 12 85 11 [1,2,0,7,6,9,5,0,8,0,4] [10] [] t82465 = true := by
  decide +kernel
def t82464 : CertTree := (.branch false t119978 [(3,t119979),(5,t119980),(7,t119981),(9,t119982)])
theorem t82464_ok : checkTreeNode 12 85 11 [1,2,7,0,6,0,5,0,8,0,4] [] [] t82464 = true := by
  dsimp only [t82464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119978_ok,t119979_ok,t119980_ok,t119981_ok,t119982_ok]
  decide +kernel
def t46766 : CertTree := (.branch false t82519 [(2,t82520),(3,t82521),(5,t82522)])
theorem t46766_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,5,9,8,7,4] [] [] t46766 = true := by
  dsimp only [t46766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82519_ok,t82520_ok,t82521_ok,t82522_ok]
  decide +kernel
def t46765 : CertTree := (.conflictDup 4 6 8 10)
theorem t46765_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,5,0,8,7,4] [] [] t46765 = true := by
  decide +kernel
def t46764 : CertTree := (.conflictDup 3 5 8 10)
theorem t46764_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,5,0,8,7,4] [] [] t46764 = true := by
  decide +kernel
def t46763 : CertTree := (.conflictDup 1 3 9 11)
theorem t46763_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,5,0,8,7,4] [] [] t46763 = true := by
  decide +kernel
def t46762 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46762_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,5,0,8,7,4] [9] [] t46762 = true := by
  decide +kernel
def t46761 : CertTree := (.branch false t82515 [(2,t82516),(3,t82517),(5,t82518)])
theorem t46761_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,5,8,9,7,4] [] [] t46761 = true := by
  dsimp only [t46761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82515_ok,t82516_ok,t82517_ok,t82518_ok]
  decide +kernel
def t46760 : CertTree := (.branch false t82511 [(2,t82512),(3,t82513),(8,t82514)])
theorem t46760_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,5,8,0,7,4] [] [] t46760 = true := by
  dsimp only [t46760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82511_ok,t82512_ok,t82513_ok,t82514_ok]
  decide +kernel
def t46759 : CertTree := (.branch false t82507 [(2,t82508),(5,t82509),(8,t82510)])
theorem t46759_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,5,8,0,7,4] [] [] t46759 = true := by
  dsimp only [t46759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82507_ok,t82508_ok,t82509_ok,t82510_ok]
  decide +kernel
def t46758 : CertTree := (.conflictDup 1 3 9 11)
theorem t46758_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,5,8,0,7,4] [] [] t46758 = true := by
  decide +kernel
def t46757 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t46757_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,5,8,0,7,4] [9] [] t46757 = true := by
  decide +kernel
def t46756 : CertTree := (.branch false t82503 [(2,t82504),(3,t82505),(7,t82506)])
theorem t46756_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,0,9,7,4] [] [] t46756 = true := by
  dsimp only [t46756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82503_ok,t82504_ok,t82505_ok,t82506_ok]
  decide +kernel
def t46755 : CertTree := (.conflictDup 4 6 6 8)
theorem t46755_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,9,0,7,4] [] [] t46755 = true := by
  decide +kernel
def t46754 : CertTree := (.branch false t82499 [(2,t82500),(7,t82501),(8,t82502)])
theorem t46754_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,5,0,0,7,4] [] [] t46754 = true := by
  dsimp only [t46754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82499_ok,t82500_ok,t82501_ok,t82502_ok]
  decide +kernel
def t46753 : CertTree := (.conflictDup 1 3 9 11)
theorem t46753_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,5,0,0,7,4] [] [] t46753 = true := by
  decide +kernel
def t46752 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t46752_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,0,0,7,4] [9] [] t46752 = true := by
  decide +kernel
def t46751 : CertTree := (.branch false t82495 [(2,t82496),(5,t82497),(7,t82498)])
theorem t46751_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,5,0,9,7,4] [] [] t46751 = true := by
  dsimp only [t46751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82495_ok,t82496_ok,t82497_ok,t82498_ok]
  decide +kernel
def t46750 : CertTree := (.conflictDup 3 5 6 8)
theorem t46750_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,5,9,0,7,4] [] [] t46750 = true := by
  decide +kernel
def t46749 : CertTree := (.conflictDup 3 5 5 7)
theorem t46749_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,5,0,0,7,4] [] [] t46749 = true := by
  decide +kernel
def t46748 : CertTree := (.conflictDup 1 3 9 11)
theorem t46748_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,5,0,0,7,4] [] [] t46748 = true := by
  decide +kernel
def t46747 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t46747_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,5,0,0,7,4] [9] [] t46747 = true := by
  decide +kernel
def t46746 : CertTree := (.branch false t82491 [(2,t82492),(3,t82493),(5,t82494)])
theorem t46746_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,5,9,7,8,4] [] [] t46746 = true := by
  dsimp only [t46746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82491_ok,t82492_ok,t82493_ok,t82494_ok]
  decide +kernel
def t46745 : CertTree := (.conflictDup 4 6 8 10)
theorem t46745_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,5,0,7,8,4] [] [] t46745 = true := by
  decide +kernel
def t46744 : CertTree := (.conflictDup 3 5 8 10)
theorem t46744_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,5,0,7,8,4] [] [] t46744 = true := by
  decide +kernel
def t46743 : CertTree := (.conflictDup 0 3 9 11)
theorem t46743_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,5,0,7,8,4] [] [] t46743 = true := by
  decide +kernel
def t46742 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46742_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,5,0,7,8,4] [9] [] t46742 = true := by
  decide +kernel
def t46741 : CertTree := (.conflictDup 5 7 9 11)
theorem t46741_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,0,7,9,4] [] [] t46741 = true := by
  decide +kernel
def t46740 : CertTree := (.conflictDup 4 6 6 8)
theorem t46740_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,9,7,0,4] [] [] t46740 = true := by
  decide +kernel
def t46739 : CertTree := (.branch false t82487 [(2,t82488),(7,t82489),(9,t82490)])
theorem t46739_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,5,0,7,0,4] [] [] t46739 = true := by
  dsimp only [t46739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82487_ok,t82488_ok,t82489_ok,t82490_ok]
  decide +kernel
def t46738 : CertTree := (.branch false t82483 [(3,t82484),(7,t82485),(9,t82486)])
theorem t46738_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,5,0,7,0,4] [] [] t46738 = true := by
  dsimp only [t46738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82483_ok,t82484_ok,t82485_ok,t82486_ok]
  decide +kernel
def t46737 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46737_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,0,7,0,4] [9] [] t46737 = true := by
  decide +kernel
def t46736 : CertTree := (.branch false t82479 [(2,t82480),(5,t82481),(7,t82482)])
theorem t46736_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,5,0,7,9,4] [] [] t46736 = true := by
  dsimp only [t46736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82479_ok,t82480_ok,t82481_ok,t82482_ok]
  decide +kernel
def t46735 : CertTree := (.conflictDup 3 5 6 8)
theorem t46735_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,5,9,7,0,4] [] [] t46735 = true := by
  decide +kernel
def t46734 : CertTree := (.conflictDup 3 5 5 7)
theorem t46734_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,5,0,7,0,4] [] [] t46734 = true := by
  decide +kernel
def t46733 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46733_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,5,0,7,0,4] [] [] t46733 = true := by
  decide +kernel
def t46732 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t46732_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,5,0,7,0,4] [9] [] t46732 = true := by
  decide +kernel
def t46731 : CertTree := (.advance 1 3 t82478)
theorem t46731_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,5,0,7,9,4] [] [] t46731 = true := by
  dsimp only [t46731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82478_ok]
  decide +kernel
def t46730 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t46730_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,5,9,7,0,4] [] [] t46730 = true := by
  decide +kernel
def t46729 : CertTree := (.advance 1 3 t82477)
theorem t46729_ok : checkTreeNode 12 85 10 [1,2,8,0,6,9,5,0,7,0,4] [] [] t46729 = true := by
  dsimp only [t46729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82477_ok]
  decide +kernel
def t46728 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46728_ok : checkTreeNode 12 85 10 [1,2,8,9,6,0,5,0,7,0,4] [] [] t46728 = true := by
  decide +kernel
def t46727 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t46727_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,5,0,7,0,4] [9] [] t46727 = true := by
  decide +kernel
def t46726 : CertTree := (.conflictDup 5 7 9 11)
theorem t46726_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,7,0,9,4] [] [] t46726 = true := by
  decide +kernel
def t46725 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46725_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,7,9,0,4] [] [] t46725 = true := by
  decide +kernel
def t46724 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t46724_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,5,7,0,0,4] [] [] t46724 = true := by
  decide +kernel
def t46723 : CertTree := (.conflictDup 0 3 6 8)
theorem t46723_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,5,7,0,0,4] [] [] t46723 = true := by
  decide +kernel
def t46722 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t46722_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,5,7,0,0,4] [9] [] t46722 = true := by
  decide +kernel
def t46721 : CertTree := (.conflictDup 4 6 9 11)
theorem t46721_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,5,0,8,9,4] [] [] t46721 = true := by
  decide +kernel
def t46720 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46720_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,5,9,8,0,4] [] [] t46720 = true := by
  decide +kernel
def t46719 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t46719_ok : checkTreeNode 12 85 10 [1,2,0,9,6,7,5,0,8,0,4] [] [] t46719 = true := by
  decide +kernel
def t46718 : CertTree := (.conflictDup 0 3 5 7)
theorem t46718_ok : checkTreeNode 12 85 10 [1,2,9,0,6,7,5,0,8,0,4] [] [] t46718 = true := by
  decide +kernel
def t46717 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46717_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,5,0,8,0,4] [9] [] t46717 = true := by
  decide +kernel
def t46716 : CertTree := (.branch false t82473 [(2,t82474),(5,t82475),(7,t82476)])
theorem t46716_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,5,0,9,8,4] [] [] t46716 = true := by
  dsimp only [t46716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82473_ok,t82474_ok,t82475_ok,t82476_ok]
  decide +kernel
def t46715 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t46715_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,5,9,0,8,4] [] [] t46715 = true := by
  decide +kernel
def t46714 : CertTree := (.branch false t82469 [(2,t82470),(7,t82471),(8,t82472)])
theorem t46714_ok : checkTreeNode 12 85 10 [1,2,0,7,6,9,5,0,0,8,4] [] [] t46714 = true := by
  dsimp only [t46714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82469_ok,t82470_ok,t82471_ok,t82472_ok]
  decide +kernel
def t46713 : CertTree := (.conflictDup 0 3 9 11)
theorem t46713_ok : checkTreeNode 12 85 10 [1,2,9,7,6,0,5,0,0,8,4] [] [] t46713 = true := by
  decide +kernel
def t46712 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t46712_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,5,0,0,8,4] [9] [] t46712 = true := by
  decide +kernel
def t46711 : CertTree := (.conflictDup 3 5 9 11)
theorem t46711_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,5,0,8,9,4] [] [] t46711 = true := by
  decide +kernel
def t46710 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t46710_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,5,9,8,0,4] [] [] t46710 = true := by
  decide +kernel
def t46709 : CertTree := (.branch false t82465 [(2,t82466),(7,t82467),(9,t82468)])
theorem t46709_ok : checkTreeNode 12 85 10 [1,2,0,7,6,9,5,0,8,0,4] [] [] t46709 = true := by
  dsimp only [t46709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82465_ok,t82466_ok,t82467_ok,t82468_ok]
  decide +kernel
def t46708 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46708_ok : checkTreeNode 12 85 10 [1,2,9,7,6,0,5,0,8,0,4] [] [] t46708 = true := by
  decide +kernel
def t46707 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t46707_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,5,0,8,0,4] [9] [] t46707 = true := by
  decide +kernel
def t46706 : CertTree := (.advance 0 3 t82464)
theorem t46706_ok : checkTreeNode 12 85 10 [1,2,7,0,6,0,5,0,8,0,4] [] [] t46706 = true := by
  dsimp only [t46706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82464_ok]
  decide +kernel
def t23756 : CertTree := (.branch false t46762 [(2,t46763),(3,t46764),(5,t46765),(7,t46766)])
theorem t23756_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,0,8,7,4] [] [] t23756 = true := by
  dsimp only [t23756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46762_ok,t46763_ok,t46764_ok,t46765_ok,t46766_ok]
  decide +kernel
def t23755 : CertTree := (.branch false t46757 [(2,t46758),(3,t46759),(5,t46760),(8,t46761)])
theorem t23755_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,8,0,7,4] [] [] t23755 = true := by
  dsimp only [t23755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46757_ok,t46758_ok,t46759_ok,t46760_ok,t46761_ok]
  decide +kernel
def t23754 : CertTree := (.branch false t46752 [(2,t46753),(3,t46754),(7,t46755),(8,t46756)])
theorem t23754_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,5,0,0,7,4] [] [] t23754 = true := by
  dsimp only [t23754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46752_ok,t46753_ok,t46754_ok,t46755_ok,t46756_ok]
  decide +kernel
def t23753 : CertTree := (.branch false t46747 [(2,t46748),(5,t46749),(7,t46750),(8,t46751)])
theorem t23753_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,5,0,0,7,4] [] [] t23753 = true := by
  dsimp only [t23753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46747_ok,t46748_ok,t46749_ok,t46750_ok,t46751_ok]
  decide +kernel
def t23752 : CertTree := (.conflictDup 0 3 9 11)
theorem t23752_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,5,0,0,7,4] [] [] t23752 = true := by
  decide +kernel
def t23751 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t23751_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,0,0,7,4] [8] [] t23751 = true := by
  decide +kernel
def t23750 : CertTree := (.branch false t46742 [(2,t46743),(3,t46744),(5,t46745),(7,t46746)])
theorem t23750_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,0,7,8,4] [] [] t23750 = true := by
  dsimp only [t23750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46742_ok,t46743_ok,t46744_ok,t46745_ok,t46746_ok]
  decide +kernel
def t23749 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23749_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,8,7,0,4] [] [] t23749 = true := by
  decide +kernel
def t23748 : CertTree := (.branch false t46737 [(2,t46738),(3,t46739),(7,t46740),(9,t46741)])
theorem t23748_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,5,0,7,0,4] [] [] t23748 = true := by
  dsimp only [t23748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46737_ok,t46738_ok,t46739_ok,t46740_ok,t46741_ok]
  decide +kernel
def t23747 : CertTree := (.branch false t46732 [(2,t46733),(5,t46734),(7,t46735),(9,t46736)])
theorem t23747_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,5,0,7,0,4] [] [] t23747 = true := by
  dsimp only [t23747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46732_ok,t46733_ok,t46734_ok,t46735_ok,t46736_ok]
  decide +kernel
def t23746 : CertTree := (.branch false t46727 [(3,t46728),(5,t46729),(7,t46730),(9,t46731)])
theorem t23746_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,5,0,7,0,4] [] [] t23746 = true := by
  dsimp only [t23746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46727_ok,t46728_ok,t46729_ok,t46730_ok,t46731_ok]
  decide +kernel
def t23745 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t23745_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,0,7,0,4] [8] [] t23745 = true := by
  decide +kernel
def t23744 : CertTree := (.conflictDup 6 8 9 11)
theorem t23744_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,7,0,8,4] [] [] t23744 = true := by
  decide +kernel
def t23743 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23743_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,7,8,0,4] [] [] t23743 = true := by
  decide +kernel
def t23742 : CertTree := (.branch false t46722 [(2,t46723),(3,t46724),(8,t46725),(9,t46726)])
theorem t23742_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,5,7,0,0,4] [] [] t23742 = true := by
  dsimp only [t23742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46722_ok,t46723_ok,t46724_ok,t46725_ok,t46726_ok]
  decide +kernel
def t23741 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23741_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,5,7,0,0,4] [] [] t23741 = true := by
  decide +kernel
def t23740 : CertTree := (.dual 11 [(1,p 0x175cb4a0524e44831468a41852082902),(1,p 0xba64a503c63142108),(1,p 0xb9294863182108)] [])
theorem t23740_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,5,7,0,0,4] [] [] t23740 = true := by
  decide +kernel
def t23739 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t23739_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,5,7,0,0,4] [8] [] t23739 = true := by
  decide +kernel
def t23738 : CertTree := (.conflictDup 5 7 9 11)
theorem t23738_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,5,0,0,8,4] [] [] t23738 = true := by
  decide +kernel
def t23737 : CertTree := (.branch false t46717 [(2,t46718),(3,t46719),(7,t46720),(9,t46721)])
theorem t23737_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,5,0,8,0,4] [] [] t23737 = true := by
  dsimp only [t23737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46717_ok,t46718_ok,t46719_ok,t46720_ok,t46721_ok]
  decide +kernel
def t23736 : CertTree := (.conflictDup 4 6 6 8)
theorem t23736_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,5,8,0,0,4] [] [] t23736 = true := by
  decide +kernel
def t23735 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t23735_ok : checkTreeNode 12 85 9 [1,2,0,8,6,7,5,0,0,0,4] [] [] t23735 = true := by
  decide +kernel
def t23734 : CertTree := (.dual 3335 [(139,p 0x175d72d0712830941478e41872083902),(1111,p 0x174c84202108)] [])
theorem t23734_ok : checkTreeNode 12 85 9 [1,2,8,0,6,7,5,0,0,0,4] [] [] t23734 = true := by
  decide +kernel
def t23733 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t23733_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,5,0,0,0,4] [8] [] t23733 = true := by
  decide +kernel
def t23732 : CertTree := (.branch false t46712 [(2,t46713),(5,t46714),(7,t46715),(8,t46716)])
theorem t23732_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,5,0,0,8,4] [] [] t23732 = true := by
  dsimp only [t23732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46712_ok,t46713_ok,t46714_ok,t46715_ok,t46716_ok]
  decide +kernel
def t23731 : CertTree := (.branch false t46707 [(2,t46708),(5,t46709),(7,t46710),(9,t46711)])
theorem t23731_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,5,0,8,0,4] [] [] t23731 = true := by
  dsimp only [t23731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46707_ok,t46708_ok,t46709_ok,t46710_ok,t46711_ok]
  decide +kernel
def t23730 : CertTree := (.conflictDup 3 5 6 8)
theorem t23730_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,5,8,0,0,4] [] [] t23730 = true := by
  decide +kernel
def t23729 : CertTree := (.conflictDup 3 5 5 7)
theorem t23729_ok : checkTreeNode 12 85 9 [1,2,0,7,6,8,5,0,0,0,4] [] [] t23729 = true := by
  decide +kernel
def t23728 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t23728_ok : checkTreeNode 12 85 9 [1,2,8,7,6,0,5,0,0,0,4] [] [] t23728 = true := by
  decide +kernel
def t23727 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t23727_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,5,0,0,0,4] [8] [] t23727 = true := by
  decide +kernel
def t23726 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t23726_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,5,0,0,8,4] [] [] t23726 = true := by
  decide +kernel
def t23725 : CertTree := (.advance 1 3 t46706)
theorem t23725_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,5,0,8,0,4] [] [] t23725 = true := by
  dsimp only [t23725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46706_ok]
  decide +kernel
def t23724 : CertTree := (.dual 11 [(1,p 0x175cb4a0524e44831468a41852082902),(1,p 0xba64a503c63142108),(1,p 0xb9294863182108)] [])
theorem t23724_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,5,8,0,0,4] [] [] t23724 = true := by
  decide +kernel
def t23723 : CertTree := (.dual 3335 [(139,p 0x175d72d0712830941478e41872083902),(1111,p 0x174c84202108)] [])
theorem t23723_ok : checkTreeNode 12 85 9 [1,2,7,0,6,8,5,0,0,0,4] [] [] t23723 = true := by
  decide +kernel
def t23722 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t23722_ok : checkTreeNode 12 85 9 [1,2,7,8,6,0,5,0,0,0,4] [] [] t23722 = true := by
  decide +kernel
def t23721 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t23721_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,5,0,0,0,4] [8] [] t23721 = true := by
  decide +kernel
def t11350 : CertTree := (.branch false t23751 [(2,t23752),(3,t23753),(5,t23754),(7,t23755),(8,t23756)])
theorem t11350_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,5,0,0,7,4] [] [] t11350 = true := by
  dsimp only [t11350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23751_ok,t23752_ok,t23753_ok,t23754_ok,t23755_ok,t23756_ok]
  decide +kernel
def t11349 : CertTree := (.branch false t23745 [(2,t23746),(3,t23747),(5,t23748),(7,t23749),(9,t23750)])
theorem t11349_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,5,0,7,0,4] [] [] t11349 = true := by
  dsimp only [t11349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23745_ok,t23746_ok,t23747_ok,t23748_ok,t23749_ok,t23750_ok]
  decide +kernel
def t11348 : CertTree := (.branch false t23739 [(2,t23740),(3,t23741),(5,t23742),(8,t23743),(9,t23744)])
theorem t11348_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,5,7,0,0,4] [] [] t11348 = true := by
  dsimp only [t11348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23739_ok,t23740_ok,t23741_ok,t23742_ok,t23743_ok,t23744_ok]
  decide +kernel
def t11347 : CertTree := (.branch false t23733 [(2,t23734),(3,t23735),(7,t23736),(8,t23737),(9,t23738)])
theorem t11347_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,5,0,0,0,4] [] [] t11347 = true := by
  dsimp only [t11347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23733_ok,t23734_ok,t23735_ok,t23736_ok,t23737_ok,t23738_ok]
  decide +kernel
def t11346 : CertTree := (.branch false t23727 [(2,t23728),(5,t23729),(7,t23730),(8,t23731),(9,t23732)])
theorem t11346_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,5,0,0,0,4] [] [] t11346 = true := by
  dsimp only [t11346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23727_ok,t23728_ok,t23729_ok,t23730_ok,t23731_ok,t23732_ok]
  decide +kernel
def t11345 : CertTree := (.branch false t23721 [(3,t23722),(5,t23723),(7,t23724),(8,t23725),(9,t23726)])
theorem t11345_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,5,0,0,0,4] [] [] t11345 = true := by
  dsimp only [t11345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23721_ok,t23722_ok,t23723_ok,t23724_ok,t23725_ok,t23726_ok]
  decide +kernel
def t11344 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t11344_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,5,0,0,0,4] [7] [] t11344 = true := by
  decide +kernel
def t4575 : CertTree := (.branch false t11344 [(2,t11345),(3,t11346),(5,t11347),(7,t11348),(8,t11349),(9,t11350)])
theorem t4575_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,5,0,0,0,4] [] [] t4575 = true := by
  dsimp only [t4575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11344_ok,t11345_ok,t11346_ok,t11347_ok,t11348_ok,t11349_ok,t11350_ok]
  decide +kernel
end Pure12L85
