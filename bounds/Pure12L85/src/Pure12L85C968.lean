import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207469 : CertTree := (.conflictDup 1 3 8 11)
theorem t207469_ok : checkTreeNode 12 85 15 [3,1,14,12,9,11,6,10,8,5,2] [] [] t207469 = true := by
  decide +kernel
def t207468 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207468_ok : checkTreeNode 12 85 15 [3,1,0,12,9,11,6,10,8,5,2] [14] [] t207468 = true := by
  decide +kernel
def t207467 : CertTree := (.conflictDup 1 3 8 11)
theorem t207467_ok : checkTreeNode 12 85 15 [3,1,14,9,12,10,6,11,8,5,2] [] [] t207467 = true := by
  decide +kernel
def t207466 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207466_ok : checkTreeNode 12 85 15 [3,1,0,9,12,10,6,11,8,5,2] [14] [] t207466 = true := by
  decide +kernel
def t200390 : CertTree := (.conflictDup 5 7 7 9)
theorem t200390_ok : checkTreeNode 12 85 14 [3,1,11,0,8,9,10,6,13,5,2] [] [] t200390 = true := by
  decide +kernel
def t200389 : CertTree := (.conflictDup 1 4 5 8)
theorem t200389_ok : checkTreeNode 12 85 14 [3,1,11,13,8,9,10,6,0,5,2] [] [] t200389 = true := by
  decide +kernel
def t200388 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200388_ok : checkTreeNode 12 85 14 [3,1,11,0,8,9,10,6,0,5,2] [13] [] t200388 = true := by
  decide +kernel
def t200387 : CertTree := (.conflictDup 3 5 8 10)
theorem t200387_ok : checkTreeNode 12 85 14 [3,1,11,10,8,9,0,6,13,5,2] [] [] t200387 = true := by
  decide +kernel
def t200386 : CertTree := (.conflictDup 1 4 5 7)
theorem t200386_ok : checkTreeNode 12 85 14 [3,1,11,10,8,9,13,6,0,5,2] [] [] t200386 = true := by
  decide +kernel
def t200385 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200385_ok : checkTreeNode 12 85 14 [3,1,11,10,8,9,0,6,0,5,2] [13] [] t200385 = true := by
  decide +kernel
def t200384 : CertTree := (.conflictDup 6 8 8 10)
theorem t200384_ok : checkTreeNode 12 85 14 [3,1,10,0,8,9,12,6,13,5,2] [] [] t200384 = true := by
  decide +kernel
def t200383 : CertTree := (.conflictDup 0 4 5 8)
theorem t200383_ok : checkTreeNode 12 85 14 [3,1,10,13,8,9,12,6,0,5,2] [] [] t200383 = true := by
  decide +kernel
def t200382 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200382_ok : checkTreeNode 12 85 14 [3,1,10,0,8,9,12,6,0,5,2] [13] [] t200382 = true := by
  decide +kernel
def t200381 : CertTree := (.conflictDup 3 5 8 11)
theorem t200381_ok : checkTreeNode 12 85 14 [3,1,10,12,8,9,0,6,13,5,2] [] [] t200381 = true := by
  decide +kernel
def t200380 : CertTree := (.conflictDup 2 4 5 7)
theorem t200380_ok : checkTreeNode 12 85 14 [3,1,10,12,8,9,13,6,0,5,2] [] [] t200380 = true := by
  decide +kernel
def t200379 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200379_ok : checkTreeNode 12 85 14 [3,1,10,12,8,9,0,6,0,5,2] [13] [] t200379 = true := by
  decide +kernel
def t200378 : CertTree := (.conflictDup 2 4 8 11)
theorem t200378_ok : checkTreeNode 12 85 14 [3,1,11,9,8,0,10,6,13,5,2] [] [] t200378 = true := by
  decide +kernel
def t200377 : CertTree := (.conflictDup 1 5 5 8)
theorem t200377_ok : checkTreeNode 12 85 14 [3,1,11,9,8,13,10,6,0,5,2] [] [] t200377 = true := by
  decide +kernel
def t200376 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200376_ok : checkTreeNode 12 85 14 [3,1,11,9,8,0,10,6,0,5,2] [13] [] t200376 = true := by
  decide +kernel
def t200375 : CertTree := (.conflictDup 2 4 8 11)
theorem t200375_ok : checkTreeNode 12 85 14 [3,1,11,9,8,10,0,6,13,5,2] [] [] t200375 = true := by
  decide +kernel
def t200374 : CertTree := (.conflictDup 1 5 5 8)
theorem t200374_ok : checkTreeNode 12 85 14 [3,1,11,9,8,10,13,6,0,5,2] [] [] t200374 = true := by
  decide +kernel
def t200373 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200373_ok : checkTreeNode 12 85 14 [3,1,11,9,8,10,0,6,0,5,2] [13] [] t200373 = true := by
  decide +kernel
def t200372 : CertTree := (.conflictDup 1 4 8 11)
theorem t200372_ok : checkTreeNode 12 85 14 [3,1,11,8,9,0,10,6,13,5,2] [] [] t200372 = true := by
  decide +kernel
def t200371 : CertTree := (.conflictDup 1 5 5 8)
theorem t200371_ok : checkTreeNode 12 85 14 [3,1,11,8,9,13,10,6,0,5,2] [] [] t200371 = true := by
  decide +kernel
def t200370 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200370_ok : checkTreeNode 12 85 14 [3,1,11,8,9,0,10,6,0,5,2] [13] [] t200370 = true := by
  decide +kernel
def t200369 : CertTree := (.branch false t207468 [(2,t207469)])
theorem t200369_ok : checkTreeNode 12 85 14 [3,1,0,12,9,11,6,10,8,5,2] [] [] t200369 = true := by
  dsimp only [t200369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207468_ok,t207469_ok]
  decide +kernel
def t200368 : CertTree := (.branch false t207466 [(2,t207467)])
theorem t200368_ok : checkTreeNode 12 85 14 [3,1,0,9,12,10,6,11,8,5,2] [] [] t200368 = true := by
  dsimp only [t200368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207466_ok,t207467_ok]
  decide +kernel
def t183887 : CertTree := (.conflictDup 4 6 8 11)
theorem t183887_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,9,6,12,5,2] [] [] t183887 = true := by
  decide +kernel
def t183886 : CertTree := (.conflictDup 0 4 5 8)
theorem t183886_ok : checkTreeNode 12 85 13 [3,1,12,10,8,11,9,6,0,5,2] [] [] t183886 = true := by
  decide +kernel
def t183885 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183885_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,9,6,0,5,2] [12] [] t183885 = true := by
  decide +kernel
def t183884 : CertTree := (.branch false t200388 [(3,t200389),(8,t200390)])
theorem t183884_ok : checkTreeNode 12 85 13 [3,1,11,0,8,9,10,6,0,5,2] [] [] t183884 = true := by
  dsimp only [t183884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200388_ok,t200389_ok,t200390_ok]
  decide +kernel
def t183883 : CertTree := (.branch false t200385 [(6,t200386),(8,t200387)])
theorem t183883_ok : checkTreeNode 12 85 13 [3,1,11,10,8,9,0,6,0,5,2] [] [] t183883 = true := by
  dsimp only [t183883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200385_ok,t200386_ok,t200387_ok]
  decide +kernel
def t183882 : CertTree := (.conflictDup 4 6 8 10)
theorem t183882_ok : checkTreeNode 12 85 13 [3,1,10,0,8,9,0,6,12,5,2] [] [] t183882 = true := by
  decide +kernel
def t183881 : CertTree := (.branch false t200382 [(3,t200383),(8,t200384)])
theorem t183881_ok : checkTreeNode 12 85 13 [3,1,10,0,8,9,12,6,0,5,2] [] [] t183881 = true := by
  dsimp only [t183881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200382_ok,t200383_ok,t200384_ok]
  decide +kernel
def t183880 : CertTree := (.branch false t200379 [(6,t200380),(8,t200381)])
theorem t183880_ok : checkTreeNode 12 85 13 [3,1,10,12,8,9,0,6,0,5,2] [] [] t183880 = true := by
  dsimp only [t183880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200379_ok,t200380_ok,t200381_ok]
  decide +kernel
def t183879 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t183879_ok : checkTreeNode 12 85 13 [3,1,10,0,8,9,0,6,0,5,2] [12] [] t183879 = true := by
  decide +kernel
def t183878 : CertTree := (.conflictDup 4 6 8 11)
theorem t183878_ok : checkTreeNode 12 85 13 [3,1,0,9,8,11,10,6,12,5,2] [] [] t183878 = true := by
  decide +kernel
def t183877 : CertTree := (.conflictDup 0 3 6 8)
theorem t183877_ok : checkTreeNode 12 85 13 [3,1,12,9,8,11,10,6,0,5,2] [] [] t183877 = true := by
  decide +kernel
def t183876 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183876_ok : checkTreeNode 12 85 13 [3,1,0,9,8,11,10,6,0,5,2] [12] [] t183876 = true := by
  decide +kernel
def t183875 : CertTree := (.branch false t200376 [(5,t200377),(8,t200378)])
theorem t183875_ok : checkTreeNode 12 85 13 [3,1,11,9,8,0,10,6,0,5,2] [] [] t183875 = true := by
  dsimp only [t183875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200376_ok,t200377_ok,t200378_ok]
  decide +kernel
def t183874 : CertTree := (.branch false t200373 [(6,t200374),(8,t200375)])
theorem t183874_ok : checkTreeNode 12 85 13 [3,1,11,9,8,10,0,6,0,5,2] [] [] t183874 = true := by
  dsimp only [t183874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200373_ok,t200374_ok,t200375_ok]
  decide +kernel
def t183873 : CertTree := (.conflictDup 5 7 7 11)
theorem t183873_ok : checkTreeNode 12 85 13 [3,1,0,8,11,10,12,6,9,5,2] [] [] t183873 = true := by
  decide +kernel
def t183872 : CertTree := (.conflictDup 0 3 8 11)
theorem t183872_ok : checkTreeNode 12 85 13 [3,1,12,8,11,10,0,6,9,5,2] [] [] t183872 = true := by
  decide +kernel
def t183871 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183871_ok : checkTreeNode 12 85 13 [3,1,0,8,11,10,0,6,9,5,2] [12] [] t183871 = true := by
  decide +kernel
def t183870 : CertTree := (.conflictDup 4 6 7 11)
theorem t183870_ok : checkTreeNode 12 85 13 [3,1,0,8,10,12,11,6,9,5,2] [] [] t183870 = true := by
  decide +kernel
def t183869 : CertTree := (.conflictDup 0 3 8 11)
theorem t183869_ok : checkTreeNode 12 85 13 [3,1,12,8,10,0,11,6,9,5,2] [] [] t183869 = true := by
  decide +kernel
def t183868 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183868_ok : checkTreeNode 12 85 13 [3,1,0,8,10,0,11,6,9,5,2] [12] [] t183868 = true := by
  decide +kernel
def t183867 : CertTree := (.conflictDup 3 5 6 8)
theorem t183867_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,12,6,9,5,2] [] [] t183867 = true := by
  decide +kernel
def t183866 : CertTree := (.conflictDup 0 3 8 11)
theorem t183866_ok : checkTreeNode 12 85 13 [3,1,12,8,10,11,0,6,9,5,2] [] [] t183866 = true := by
  decide +kernel
def t183865 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183865_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,0,6,9,5,2] [12] [] t183865 = true := by
  decide +kernel
def t183864 : CertTree := (.conflictDup 4 6 7 10)
theorem t183864_ok : checkTreeNode 12 85 13 [3,1,0,8,12,10,9,6,11,5,2] [] [] t183864 = true := by
  decide +kernel
def t183863 : CertTree := (.conflictDup 0 3 8 10)
theorem t183863_ok : checkTreeNode 12 85 13 [3,1,12,8,0,10,9,6,11,5,2] [] [] t183863 = true := by
  decide +kernel
def t183862 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183862_ok : checkTreeNode 12 85 13 [3,1,0,8,0,10,9,6,11,5,2] [12] [] t183862 = true := by
  decide +kernel
def t183861 : CertTree := (.conflictDup 3 5 7 9)
theorem t183861_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,9,6,12,5,2] [] [] t183861 = true := by
  decide +kernel
def t183860 : CertTree := (.conflictDup 2 4 5 7)
theorem t183860_ok : checkTreeNode 12 85 13 [3,1,12,8,10,11,9,6,0,5,2] [] [] t183860 = true := by
  decide +kernel
def t183859 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183859_ok : checkTreeNode 12 85 13 [3,1,0,8,10,11,9,6,0,5,2] [12] [] t183859 = true := by
  decide +kernel
def t183858 : CertTree := (.conflictDup 5 7 7 10)
theorem t183858_ok : checkTreeNode 12 85 13 [3,1,0,8,11,9,12,6,10,5,2] [] [] t183858 = true := by
  decide +kernel
def t183857 : CertTree := (.conflictDup 1 4 7 10)
theorem t183857_ok : checkTreeNode 12 85 13 [3,1,12,8,11,9,0,6,10,5,2] [] [] t183857 = true := by
  decide +kernel
def t183856 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183856_ok : checkTreeNode 12 85 13 [3,1,0,8,11,9,0,6,10,5,2] [12] [] t183856 = true := by
  decide +kernel
def t183855 : CertTree := (.conflictDup 4 6 8 11)
theorem t183855_ok : checkTreeNode 12 85 13 [3,1,0,8,10,9,11,6,12,5,2] [] [] t183855 = true := by
  decide +kernel
def t183854 : CertTree := (.conflictDup 2 4 5 7)
theorem t183854_ok : checkTreeNode 12 85 13 [3,1,12,8,10,9,11,6,0,5,2] [] [] t183854 = true := by
  decide +kernel
def t183853 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183853_ok : checkTreeNode 12 85 13 [3,1,0,8,10,9,11,6,0,5,2] [12] [] t183853 = true := by
  decide +kernel
def t183852 : CertTree := (.conflictDup 3 5 8 10)
theorem t183852_ok : checkTreeNode 12 85 13 [3,1,0,8,9,11,10,6,12,5,2] [] [] t183852 = true := by
  decide +kernel
def t183851 : CertTree := (.conflictDup 0 3 6 8)
theorem t183851_ok : checkTreeNode 12 85 13 [3,1,12,8,9,11,10,6,0,5,2] [] [] t183851 = true := by
  decide +kernel
def t183850 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183850_ok : checkTreeNode 12 85 13 [3,1,0,8,9,11,10,6,0,5,2] [12] [] t183850 = true := by
  decide +kernel
def t183849 : CertTree := (.branch false t200370 [(5,t200371),(8,t200372)])
theorem t183849_ok : checkTreeNode 12 85 13 [3,1,11,8,9,0,10,6,0,5,2] [] [] t183849 = true := by
  dsimp only [t183849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200370_ok,t200371_ok,t200372_ok]
  decide +kernel
def t183848 : CertTree := (.advance 8 10 t200369)
theorem t183848_ok : checkTreeNode 12 85 13 [3,1,0,12,9,11,6,10,8,5,2] [] [] t183848 = true := by
  dsimp only [t183848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200369_ok]
  decide +kernel
def t183847 : CertTree := (.conflictDup 1 3 8 10)
theorem t183847_ok : checkTreeNode 12 85 13 [3,1,12,0,9,11,6,10,8,5,2] [] [] t183847 = true := by
  decide +kernel
def t183846 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t183846_ok : checkTreeNode 12 85 13 [3,1,0,0,9,11,6,10,8,5,2] [12] [] t183846 = true := by
  decide +kernel
def t183845 : CertTree := (.conflictDup 5 7 7 9)
theorem t183845_ok : checkTreeNode 12 85 13 [3,1,0,11,9,12,6,10,8,5,2] [] [] t183845 = true := by
  decide +kernel
def t183844 : CertTree := (.conflictDup 1 3 8 10)
theorem t183844_ok : checkTreeNode 12 85 13 [3,1,12,11,9,0,6,10,8,5,2] [] [] t183844 = true := by
  decide +kernel
def t183843 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183843_ok : checkTreeNode 12 85 13 [3,1,0,11,9,0,6,10,8,5,2] [12] [] t183843 = true := by
  decide +kernel
def t183842 : CertTree := (.conflictDup 4 7 7 10)
theorem t183842_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,6,12,8,5,2] [] [] t183842 = true := by
  decide +kernel
def t183841 : CertTree := (.conflictDup 1 3 8 10)
theorem t183841_ok : checkTreeNode 12 85 13 [3,1,12,11,9,10,6,0,8,5,2] [] [] t183841 = true := by
  decide +kernel
def t183840 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183840_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,6,0,8,5,2] [12] [] t183840 = true := by
  decide +kernel
def t183839 : CertTree := (.conflictDup 4 6 7 9)
theorem t183839_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,6,12,8,5,2] [] [] t183839 = true := by
  decide +kernel
def t183838 : CertTree := (.conflictDup 1 3 8 10)
theorem t183838_ok : checkTreeNode 12 85 13 [3,1,12,10,9,11,6,0,8,5,2] [] [] t183838 = true := by
  decide +kernel
def t183837 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183837_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,6,0,8,5,2] [12] [] t183837 = true := by
  decide +kernel
def t183836 : CertTree := (.conflictDup 4 6 7 10)
theorem t183836_ok : checkTreeNode 12 85 13 [3,1,0,9,11,12,6,10,8,5,2] [] [] t183836 = true := by
  decide +kernel
def t183835 : CertTree := (.conflictDup 1 3 8 10)
theorem t183835_ok : checkTreeNode 12 85 13 [3,1,12,9,11,0,6,10,8,5,2] [] [] t183835 = true := by
  decide +kernel
def t183834 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183834_ok : checkTreeNode 12 85 13 [3,1,0,9,11,0,6,10,8,5,2] [12] [] t183834 = true := by
  decide +kernel
def t183833 : CertTree := (.advance 8 10 t200368)
theorem t183833_ok : checkTreeNode 12 85 13 [3,1,0,9,12,10,6,11,8,5,2] [] [] t183833 = true := by
  dsimp only [t183833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200368_ok]
  decide +kernel
def t183832 : CertTree := (.conflictDup 1 3 8 10)
theorem t183832_ok : checkTreeNode 12 85 13 [3,1,12,9,0,10,6,11,8,5,2] [] [] t183832 = true := by
  decide +kernel
def t183831 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183831_ok : checkTreeNode 12 85 13 [3,1,0,9,0,10,6,11,8,5,2] [12] [] t183831 = true := by
  decide +kernel
def t183830 : CertTree := (.conflictDup 4 7 7 11)
theorem t183830_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,6,12,8,5,2] [] [] t183830 = true := by
  decide +kernel
def t183829 : CertTree := (.conflictDup 1 3 8 10)
theorem t183829_ok : checkTreeNode 12 85 13 [3,1,12,9,11,10,6,0,8,5,2] [] [] t183829 = true := by
  decide +kernel
def t183828 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183828_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,6,0,8,5,2] [12] [] t183828 = true := by
  decide +kernel
def t183827 : CertTree := (.conflictDup 4 7 7 11)
theorem t183827_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,6,12,8,5,2] [] [] t183827 = true := by
  decide +kernel
def t183826 : CertTree := (.conflictDup 1 3 8 10)
theorem t183826_ok : checkTreeNode 12 85 13 [3,1,12,9,10,11,6,0,8,5,2] [] [] t183826 = true := by
  decide +kernel
def t183825 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183825_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,6,0,8,5,2] [12] [] t183825 = true := by
  decide +kernel
def t154111 : CertTree := (.conflictDup 4 6 8 11)
theorem t154111_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,9,6,11,5,2] [] [] t154111 = true := by
  decide +kernel
def t154110 : CertTree := (.conflictDup 3 5 5 7)
theorem t154110_ok : checkTreeNode 12 85 12 [3,1,0,11,8,10,9,6,0,5,2] [] [] t154110 = true := by
  decide +kernel
def t154109 : CertTree := (.conflictDup 0 3 6 8)
theorem t154109_ok : checkTreeNode 12 85 12 [3,1,11,0,8,10,9,6,0,5,2] [] [] t154109 = true := by
  decide +kernel
def t154108 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154108_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,9,6,0,5,2] [11] [] t154108 = true := by
  decide +kernel
def t154107 : CertTree := (.conflictDup 3 5 8 11)
theorem t154107_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,9,6,11,5,2] [] [] t154107 = true := by
  decide +kernel
def t154106 : CertTree := (.branch false t183885 [(2,t183886),(8,t183887)])
theorem t154106_ok : checkTreeNode 12 85 12 [3,1,0,10,8,11,9,6,0,5,2] [] [] t154106 = true := by
  dsimp only [t154106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183885_ok,t183886_ok,t183887_ok]
  decide +kernel
def t154105 : CertTree := (.conflictDup 0 3 6 8)
theorem t154105_ok : checkTreeNode 12 85 12 [3,1,11,10,8,0,9,6,0,5,2] [] [] t154105 = true := by
  decide +kernel
def t154104 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154104_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,9,6,0,5,2] [11] [] t154104 = true := by
  decide +kernel
def t154103 : CertTree := (.conflictDup 6 8 8 10)
theorem t154103_ok : checkTreeNode 12 85 12 [3,1,0,0,8,9,10,6,11,5,2] [] [] t154103 = true := by
  decide +kernel
def t154102 : CertTree := (.conflictDup 3 5 5 7)
theorem t154102_ok : checkTreeNode 12 85 12 [3,1,0,11,8,9,10,6,0,5,2] [] [] t154102 = true := by
  decide +kernel
def t154101 : CertTree := (.advance 1 3 t183884)
theorem t154101_ok : checkTreeNode 12 85 12 [3,1,11,0,8,9,10,6,0,5,2] [] [] t154101 = true := by
  dsimp only [t154101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183884_ok]
  decide +kernel
def t154100 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154100_ok : checkTreeNode 12 85 12 [3,1,0,0,8,9,10,6,0,5,2] [11] [] t154100 = true := by
  decide +kernel
def t154099 : CertTree := (.conflictDup 3 5 8 11)
theorem t154099_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,0,6,11,5,2] [] [] t154099 = true := by
  decide +kernel
def t154098 : CertTree := (.conflictDup 4 6 6 8)
theorem t154098_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,11,6,0,5,2] [] [] t154098 = true := by
  decide +kernel
def t154097 : CertTree := (.advance 1 3 t183883)
theorem t154097_ok : checkTreeNode 12 85 12 [3,1,11,10,8,9,0,6,0,5,2] [] [] t154097 = true := by
  dsimp only [t154097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183883_ok]
  decide +kernel
def t154096 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154096_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,0,6,0,5,2] [11] [] t154096 = true := by
  decide +kernel
def t154095 : CertTree := (.branch false t183879 [(3,t183880),(6,t183881),(8,t183882)])
theorem t154095_ok : checkTreeNode 12 85 12 [3,1,10,0,8,9,0,6,0,5,2] [] [] t154095 = true := by
  dsimp only [t154095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183879_ok,t183880_ok,t183881_ok,t183882_ok]
  decide +kernel
def t154094 : CertTree := (.conflictDup 6 8 8 10)
theorem t154094_ok : checkTreeNode 12 85 12 [3,1,0,9,8,0,10,6,11,5,2] [] [] t154094 = true := by
  decide +kernel
def t154093 : CertTree := (.branch false t183876 [(2,t183877),(8,t183878)])
theorem t154093_ok : checkTreeNode 12 85 12 [3,1,0,9,8,11,10,6,0,5,2] [] [] t154093 = true := by
  dsimp only [t154093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183876_ok,t183877_ok,t183878_ok]
  decide +kernel
def t154092 : CertTree := (.advance 1 3 t183875)
theorem t154092_ok : checkTreeNode 12 85 12 [3,1,11,9,8,0,10,6,0,5,2] [] [] t154092 = true := by
  dsimp only [t154092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183875_ok]
  decide +kernel
def t154091 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154091_ok : checkTreeNode 12 85 12 [3,1,0,9,8,0,10,6,0,5,2] [11] [] t154091 = true := by
  decide +kernel
def t154090 : CertTree := (.conflictDup 4 6 8 11)
theorem t154090_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,0,6,11,5,2] [] [] t154090 = true := by
  decide +kernel
def t154089 : CertTree := (.conflictDup 3 5 6 8)
theorem t154089_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,11,6,0,5,2] [] [] t154089 = true := by
  decide +kernel
def t154088 : CertTree := (.advance 1 3 t183874)
theorem t154088_ok : checkTreeNode 12 85 12 [3,1,11,9,8,10,0,6,0,5,2] [] [] t154088 = true := by
  dsimp only [t154088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183874_ok]
  decide +kernel
def t154087 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154087_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,0,6,0,5,2] [11] [] t154087 = true := by
  decide +kernel
def t154086 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2)] [])
theorem t154086_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,11,6,9,5,2] [] [] t154086 = true := by
  decide +kernel
def t154085 : CertTree := (.branch false t183871 [(2,t183872),(6,t183873)])
theorem t154085_ok : checkTreeNode 12 85 12 [3,1,0,8,11,10,0,6,9,5,2] [] [] t154085 = true := by
  dsimp only [t154085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183871_ok,t183872_ok,t183873_ok]
  decide +kernel
def t154084 : CertTree := (.conflictDup 1 4 7 10)
theorem t154084_ok : checkTreeNode 12 85 12 [3,1,11,8,0,10,0,6,9,5,2] [] [] t154084 = true := by
  decide +kernel
def t154083 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154083_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,0,6,9,5,2] [11] [] t154083 = true := by
  decide +kernel
def t154082 : CertTree := (.branch false t183868 [(2,t183869),(5,t183870)])
theorem t154082_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,11,6,9,5,2] [] [] t154082 = true := by
  dsimp only [t154082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183868_ok,t183869_ok,t183870_ok]
  decide +kernel
def t154081 : CertTree := (.branch false t183865 [(2,t183866),(6,t183867)])
theorem t154081_ok : checkTreeNode 12 85 12 [3,1,0,8,10,11,0,6,9,5,2] [] [] t154081 = true := by
  dsimp only [t154081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183865_ok,t183866_ok,t183867_ok]
  decide +kernel
def t154080 : CertTree := (.conflictDup 1 4 7 10)
theorem t154080_ok : checkTreeNode 12 85 12 [3,1,11,8,10,0,0,6,9,5,2] [] [] t154080 = true := by
  decide +kernel
def t154079 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t154079_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,0,6,9,5,2] [11] [] t154079 = true := by
  decide +kernel
def t154078 : CertTree := (.branch false t183862 [(2,t183863),(4,t183864)])
theorem t154078_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,9,6,11,5,2] [] [] t154078 = true := by
  dsimp only [t154078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183862_ok,t183863_ok,t183864_ok]
  decide +kernel
def t154077 : CertTree := (.conflictDup 3 5 5 7)
theorem t154077_ok : checkTreeNode 12 85 12 [3,1,0,8,11,10,9,6,0,5,2] [] [] t154077 = true := by
  decide +kernel
def t154076 : CertTree := (.conflictDup 0 3 6 8)
theorem t154076_ok : checkTreeNode 12 85 12 [3,1,11,8,0,10,9,6,0,5,2] [] [] t154076 = true := by
  decide +kernel
def t154075 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154075_ok : checkTreeNode 12 85 12 [3,1,0,8,0,10,9,6,0,5,2] [11] [] t154075 = true := by
  decide +kernel
def t154074 : CertTree := (.conflictDup 3 5 8 11)
theorem t154074_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,9,6,11,5,2] [] [] t154074 = true := by
  decide +kernel
def t154073 : CertTree := (.branch false t183859 [(2,t183860),(8,t183861)])
theorem t154073_ok : checkTreeNode 12 85 12 [3,1,0,8,10,11,9,6,0,5,2] [] [] t154073 = true := by
  dsimp only [t154073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183859_ok,t183860_ok,t183861_ok]
  decide +kernel
def t154072 : CertTree := (.conflictDup 0 3 6 8)
theorem t154072_ok : checkTreeNode 12 85 12 [3,1,11,8,10,0,9,6,0,5,2] [] [] t154072 = true := by
  decide +kernel
def t154071 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154071_ok : checkTreeNode 12 85 12 [3,1,0,8,10,0,9,6,0,5,2] [11] [] t154071 = true := by
  decide +kernel
def t154070 : CertTree := (.conflictDup 6 8 8 11)
theorem t154070_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,11,6,10,5,2] [] [] t154070 = true := by
  decide +kernel
def t154069 : CertTree := (.branch false t183856 [(2,t183857),(6,t183858)])
theorem t154069_ok : checkTreeNode 12 85 12 [3,1,0,8,11,9,0,6,10,5,2] [] [] t154069 = true := by
  dsimp only [t154069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183856_ok,t183857_ok,t183858_ok]
  decide +kernel
def t154068 : CertTree := (.conflictDup 0 3 8 10)
theorem t154068_ok : checkTreeNode 12 85 12 [3,1,11,8,0,9,0,6,10,5,2] [] [] t154068 = true := by
  decide +kernel
def t154067 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154067_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,0,6,10,5,2] [11] [] t154067 = true := by
  decide +kernel
def t154066 : CertTree := (.conflictDup 6 8 8 10)
theorem t154066_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,10,6,11,5,2] [] [] t154066 = true := by
  decide +kernel
def t154065 : CertTree := (.conflictDup 3 5 5 7)
theorem t154065_ok : checkTreeNode 12 85 12 [3,1,0,8,11,9,10,6,0,5,2] [] [] t154065 = true := by
  decide +kernel
def t154064 : CertTree := (.conflictDup 2 4 5 7)
theorem t154064_ok : checkTreeNode 12 85 12 [3,1,11,8,0,9,10,6,0,5,2] [] [] t154064 = true := by
  decide +kernel
def t154063 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154063_ok : checkTreeNode 12 85 12 [3,1,0,8,0,9,10,6,0,5,2] [11] [] t154063 = true := by
  decide +kernel
def t154062 : CertTree := (.conflictDup 3 5 8 11)
theorem t154062_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,0,6,11,5,2] [] [] t154062 = true := by
  decide +kernel
def t154061 : CertTree := (.branch false t183853 [(2,t183854),(8,t183855)])
theorem t154061_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,11,6,0,5,2] [] [] t154061 = true := by
  dsimp only [t154061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183853_ok,t183854_ok,t183855_ok]
  decide +kernel
def t154060 : CertTree := (.conflictDup 2 4 4 6)
theorem t154060_ok : checkTreeNode 12 85 12 [3,1,11,8,10,9,0,6,0,5,2] [] [] t154060 = true := by
  decide +kernel
def t154059 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154059_ok : checkTreeNode 12 85 12 [3,1,0,8,10,9,0,6,0,5,2] [11] [] t154059 = true := by
  decide +kernel
def t154058 : CertTree := (.conflictDup 6 8 8 10)
theorem t154058_ok : checkTreeNode 12 85 12 [3,1,0,8,9,0,10,6,11,5,2] [] [] t154058 = true := by
  decide +kernel
def t154057 : CertTree := (.branch false t183850 [(2,t183851),(8,t183852)])
theorem t154057_ok : checkTreeNode 12 85 12 [3,1,0,8,9,11,10,6,0,5,2] [] [] t154057 = true := by
  dsimp only [t154057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183850_ok,t183851_ok,t183852_ok]
  decide +kernel
def t154056 : CertTree := (.advance 1 3 t183849)
theorem t154056_ok : checkTreeNode 12 85 12 [3,1,11,8,9,0,10,6,0,5,2] [] [] t154056 = true := by
  dsimp only [t154056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183849_ok]
  decide +kernel
def t154055 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154055_ok : checkTreeNode 12 85 12 [3,1,0,8,9,0,10,6,0,5,2] [11] [] t154055 = true := by
  decide +kernel
def t154054 : CertTree := (.conflictDup 3 5 7 9)
theorem t154054_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,0,6,11,5,2] [] [] t154054 = true := by
  decide +kernel
def t154053 : CertTree := (.conflictDup 3 5 6 8)
theorem t154053_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,11,6,0,5,2] [] [] t154053 = true := by
  decide +kernel
def t154052 : CertTree := (.conflictDup 2 4 4 6)
theorem t154052_ok : checkTreeNode 12 85 12 [3,1,11,8,9,10,0,6,0,5,2] [] [] t154052 = true := by
  decide +kernel
def t154051 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154051_ok : checkTreeNode 12 85 12 [3,1,0,8,9,10,0,6,0,5,2] [11] [] t154051 = true := by
  decide +kernel
def t154050 : CertTree := (.branch false t183846 [(2,t183847),(3,t183848)])
theorem t154050_ok : checkTreeNode 12 85 12 [3,1,0,0,9,11,6,10,8,5,2] [] [] t154050 = true := by
  dsimp only [t154050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183846_ok,t183847_ok,t183848_ok]
  decide +kernel
def t154049 : CertTree := (.branch false t183843 [(2,t183844),(5,t183845)])
theorem t154049_ok : checkTreeNode 12 85 12 [3,1,0,11,9,0,6,10,8,5,2] [] [] t154049 = true := by
  dsimp only [t154049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183843_ok,t183844_ok,t183845_ok]
  decide +kernel
def t154048 : CertTree := (.conflictDup 0 3 8 11)
theorem t154048_ok : checkTreeNode 12 85 12 [3,1,11,0,9,0,6,10,8,5,2] [] [] t154048 = true := by
  decide +kernel
def t154047 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t154047_ok : checkTreeNode 12 85 12 [3,1,0,0,9,0,6,10,8,5,2] [11] [] t154047 = true := by
  decide +kernel
def t154046 : CertTree := (.conflictDup 4 6 7 9)
theorem t154046_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,6,11,8,5,2] [] [] t154046 = true := by
  decide +kernel
def t154045 : CertTree := (.branch false t183840 [(2,t183841),(7,t183842)])
theorem t154045_ok : checkTreeNode 12 85 12 [3,1,0,11,9,10,6,0,8,5,2] [] [] t154045 = true := by
  dsimp only [t154045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183840_ok,t183841_ok,t183842_ok]
  decide +kernel
def t154044 : CertTree := (.conflictDup 0 3 8 11)
theorem t154044_ok : checkTreeNode 12 85 12 [3,1,11,0,9,10,6,0,8,5,2] [] [] t154044 = true := by
  decide +kernel
def t154043 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t154043_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,6,0,8,5,2] [11] [] t154043 = true := by
  decide +kernel
def t154042 : CertTree := (.conflictDup 3 5 7 9)
theorem t154042_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,6,11,8,5,2] [] [] t154042 = true := by
  decide +kernel
def t154041 : CertTree := (.branch false t183837 [(2,t183838),(7,t183839)])
theorem t154041_ok : checkTreeNode 12 85 12 [3,1,0,10,9,11,6,0,8,5,2] [] [] t154041 = true := by
  dsimp only [t154041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183837_ok,t183838_ok,t183839_ok]
  decide +kernel
def t154040 : CertTree := (.conflictDup 0 3 8 11)
theorem t154040_ok : checkTreeNode 12 85 12 [3,1,11,10,9,0,6,0,8,5,2] [] [] t154040 = true := by
  decide +kernel
def t154039 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154039_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,6,0,8,5,2] [11] [] t154039 = true := by
  decide +kernel
def t154038 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t154038_ok : checkTreeNode 12 85 12 [3,1,0,9,0,11,6,10,8,5,2] [] [] t154038 = true := by
  decide +kernel
def t154037 : CertTree := (.branch false t183834 [(2,t183835),(5,t183836)])
theorem t154037_ok : checkTreeNode 12 85 12 [3,1,0,9,11,0,6,10,8,5,2] [] [] t154037 = true := by
  dsimp only [t154037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183834_ok,t183835_ok,t183836_ok]
  decide +kernel
def t154036 : CertTree := (.conflictDup 0 3 8 11)
theorem t154036_ok : checkTreeNode 12 85 12 [3,1,11,9,0,0,6,10,8,5,2] [] [] t154036 = true := by
  decide +kernel
def t154035 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t154035_ok : checkTreeNode 12 85 12 [3,1,0,9,0,0,6,10,8,5,2] [11] [] t154035 = true := by
  decide +kernel
def t154034 : CertTree := (.branch false t183831 [(2,t183832),(4,t183833)])
theorem t154034_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,6,11,8,5,2] [] [] t154034 = true := by
  dsimp only [t154034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183831_ok,t183832_ok,t183833_ok]
  decide +kernel
def t154033 : CertTree := (.branch false t183828 [(2,t183829),(7,t183830)])
theorem t154033_ok : checkTreeNode 12 85 12 [3,1,0,9,11,10,6,0,8,5,2] [] [] t154033 = true := by
  dsimp only [t154033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183828_ok,t183829_ok,t183830_ok]
  decide +kernel
def t154032 : CertTree := (.conflictDup 0 3 8 11)
theorem t154032_ok : checkTreeNode 12 85 12 [3,1,11,9,0,10,6,0,8,5,2] [] [] t154032 = true := by
  decide +kernel
def t154031 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154031_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,6,0,8,5,2] [11] [] t154031 = true := by
  decide +kernel
def t154030 : CertTree := (.conflictDup 3 5 7 9)
theorem t154030_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,6,11,8,5,2] [] [] t154030 = true := by
  decide +kernel
def t154029 : CertTree := (.branch false t183825 [(2,t183826),(7,t183827)])
theorem t154029_ok : checkTreeNode 12 85 12 [3,1,0,9,10,11,6,0,8,5,2] [] [] t154029 = true := by
  dsimp only [t154029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183825_ok,t183826_ok,t183827_ok]
  decide +kernel
def t154028 : CertTree := (.conflictDup 0 3 8 11)
theorem t154028_ok : checkTreeNode 12 85 12 [3,1,11,9,10,0,6,0,8,5,2] [] [] t154028 = true := by
  decide +kernel
def t154027 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154027_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,6,0,8,5,2] [11] [] t154027 = true := by
  decide +kernel
def t114294 : CertTree := (.conflictDup 6 8 8 10)
theorem t114294_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,9,6,10,5,2] [] [] t114294 = true := by
  decide +kernel
def t114293 : CertTree := (.branch false t154108 [(2,t154109),(3,t154110),(8,t154111)])
theorem t114293_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,9,6,0,5,2] [] [] t114293 = true := by
  dsimp only [t114293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154108_ok,t154109_ok,t154110_ok,t154111_ok]
  decide +kernel
def t114292 : CertTree := (.branch false t154104 [(2,t154105),(5,t154106),(8,t154107)])
theorem t114292_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,9,6,0,5,2] [] [] t114292 = true := by
  dsimp only [t114292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154104_ok,t154105_ok,t154106_ok,t154107_ok]
  decide +kernel
def t114291 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t114291_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,9,6,0,5,2] [] [] t114291 = true := by
  decide +kernel
def t114290 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114290_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,9,6,0,5,2] [10] [] t114290 = true := by
  decide +kernel
def t114289 : CertTree := (.conflictDup 4 6 8 11)
theorem t114289_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,0,6,10,5,2] [] [] t114289 = true := by
  decide +kernel
def t114288 : CertTree := (.branch false t154100 [(2,t154101),(3,t154102),(8,t154103)])
theorem t114288_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,10,6,0,5,2] [] [] t114288 = true := by
  dsimp only [t114288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154100_ok,t154101_ok,t154102_ok,t154103_ok]
  decide +kernel
def t114287 : CertTree := (.branch false t154096 [(2,t154097),(6,t154098),(8,t154099)])
theorem t114287_ok : checkTreeNode 12 85 11 [3,1,0,10,8,9,0,6,0,5,2] [] [] t114287 = true := by
  dsimp only [t114287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154096_ok,t154097_ok,t154098_ok,t154099_ok]
  decide +kernel
def t114286 : CertTree := (.advance 1 3 t154095)
theorem t114286_ok : checkTreeNode 12 85 11 [3,1,10,0,8,9,0,6,0,5,2] [] [] t114286 = true := by
  dsimp only [t114286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154095_ok]
  decide +kernel
def t114285 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114285_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,0,6,0,5,2] [10] [] t114285 = true := by
  decide +kernel
def t114284 : CertTree := (.conflictDup 3 5 8 11)
theorem t114284_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,0,6,10,5,2] [] [] t114284 = true := by
  decide +kernel
def t114283 : CertTree := (.branch false t154091 [(2,t154092),(5,t154093),(8,t154094)])
theorem t114283_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,10,6,0,5,2] [] [] t114283 = true := by
  dsimp only [t114283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154091_ok,t154092_ok,t154093_ok,t154094_ok]
  decide +kernel
def t114282 : CertTree := (.branch false t154087 [(2,t154088),(6,t154089),(8,t154090)])
theorem t114282_ok : checkTreeNode 12 85 11 [3,1,0,9,8,10,0,6,0,5,2] [] [] t114282 = true := by
  dsimp only [t114282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154087_ok,t154088_ok,t154089_ok,t154090_ok]
  decide +kernel
def t114281 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t114281_ok : checkTreeNode 12 85 11 [3,1,10,9,8,0,0,6,0,5,2] [] [] t114281 = true := by
  decide +kernel
def t114280 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t114280_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,0,6,0,5,2] [10] [] t114280 = true := by
  decide +kernel
def t114279 : CertTree := (.conflictDup 6 8 8 11)
theorem t114279_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,10,6,9,5,2] [] [] t114279 = true := by
  decide +kernel
def t114278 : CertTree := (.branch false t154083 [(2,t154084),(4,t154085),(6,t154086)])
theorem t114278_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,0,6,9,5,2] [] [] t114278 = true := by
  dsimp only [t114278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154083_ok,t154084_ok,t154085_ok,t154086_ok]
  decide +kernel
def t114277 : CertTree := (.branch false t154079 [(2,t154080),(5,t154081),(6,t154082)])
theorem t114277_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,0,6,9,5,2] [] [] t114277 = true := by
  dsimp only [t114277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154079_ok,t154080_ok,t154081_ok,t154082_ok]
  decide +kernel
def t114276 : CertTree := (.conflictDup 0 3 8 10)
theorem t114276_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,0,6,9,5,2] [] [] t114276 = true := by
  decide +kernel
def t114275 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t114275_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,0,6,9,5,2] [10] [] t114275 = true := by
  decide +kernel
def t114274 : CertTree := (.conflictDup 6 8 8 10)
theorem t114274_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,9,6,10,5,2] [] [] t114274 = true := by
  decide +kernel
def t114273 : CertTree := (.branch false t154075 [(2,t154076),(4,t154077),(8,t154078)])
theorem t114273_ok : checkTreeNode 12 85 11 [3,1,0,8,0,10,9,6,0,5,2] [] [] t114273 = true := by
  dsimp only [t114273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154075_ok,t154076_ok,t154077_ok,t154078_ok]
  decide +kernel
def t114272 : CertTree := (.branch false t154071 [(2,t154072),(5,t154073),(8,t154074)])
theorem t114272_ok : checkTreeNode 12 85 11 [3,1,0,8,10,0,9,6,0,5,2] [] [] t114272 = true := by
  dsimp only [t114272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154071_ok,t154072_ok,t154073_ok,t154074_ok]
  decide +kernel
def t114271 : CertTree := (.dual 4 [(1,p 0x5c94a07962948),(2,p 0x1a294a)] [])
theorem t114271_ok : checkTreeNode 12 85 11 [3,1,10,8,0,0,9,6,0,5,2] [] [] t114271 = true := by
  decide +kernel
def t114270 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114270_ok : checkTreeNode 12 85 11 [3,1,0,8,0,0,9,6,0,5,2] [10] [] t114270 = true := by
  decide +kernel
def t114269 : CertTree := (.branch false t154067 [(2,t154068),(4,t154069),(6,t154070)])
theorem t114269_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,0,6,10,5,2] [] [] t114269 = true := by
  dsimp only [t114269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154067_ok,t154068_ok,t154069_ok,t154070_ok]
  decide +kernel
def t114268 : CertTree := (.branch false t154063 [(2,t154064),(4,t154065),(8,t154066)])
theorem t114268_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,10,6,0,5,2] [] [] t114268 = true := by
  dsimp only [t114268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154063_ok,t154064_ok,t154065_ok,t154066_ok]
  decide +kernel
def t114267 : CertTree := (.branch false t154059 [(2,t154060),(6,t154061),(8,t154062)])
theorem t114267_ok : checkTreeNode 12 85 11 [3,1,0,8,10,9,0,6,0,5,2] [] [] t114267 = true := by
  dsimp only [t114267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154059_ok,t154060_ok,t154061_ok,t154062_ok]
  decide +kernel
def t114266 : CertTree := (.dual 4 [(1,p 0xb9294111ce61a2948),(1,p 0x739c294a)] [])
theorem t114266_ok : checkTreeNode 12 85 11 [3,1,10,8,0,9,0,6,0,5,2] [] [] t114266 = true := by
  decide +kernel
def t114265 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114265_ok : checkTreeNode 12 85 11 [3,1,0,8,0,9,0,6,0,5,2] [10] [] t114265 = true := by
  decide +kernel
def t114264 : CertTree := (.conflictDup 3 5 8 11)
theorem t114264_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,0,6,10,5,2] [] [] t114264 = true := by
  decide +kernel
def t114263 : CertTree := (.branch false t154055 [(2,t154056),(5,t154057),(8,t154058)])
theorem t114263_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,10,6,0,5,2] [] [] t114263 = true := by
  dsimp only [t114263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154055_ok,t154056_ok,t154057_ok,t154058_ok]
  decide +kernel
def t114262 : CertTree := (.branch false t154051 [(2,t154052),(6,t154053),(8,t154054)])
theorem t114262_ok : checkTreeNode 12 85 11 [3,1,0,8,9,10,0,6,0,5,2] [] [] t114262 = true := by
  dsimp only [t114262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154051_ok,t154052_ok,t154053_ok,t154054_ok]
  decide +kernel
def t114261 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t114261_ok : checkTreeNode 12 85 11 [3,1,10,8,9,0,0,6,0,5,2] [] [] t114261 = true := by
  decide +kernel
def t114260 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t114260_ok : checkTreeNode 12 85 11 [3,1,0,8,9,0,0,6,0,5,2] [10] [] t114260 = true := by
  decide +kernel
def t114259 : CertTree := (.branch false t154047 [(2,t154048),(3,t154049),(5,t154050)])
theorem t114259_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,6,10,8,5,2] [] [] t114259 = true := by
  dsimp only [t114259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154047_ok,t154048_ok,t154049_ok,t154050_ok]
  decide +kernel
def t114258 : CertTree := (.branch false t154043 [(2,t154044),(3,t154045),(7,t154046)])
theorem t114258_ok : checkTreeNode 12 85 11 [3,1,0,0,9,10,6,0,8,5,2] [] [] t114258 = true := by
  dsimp only [t114258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154043_ok,t154044_ok,t154045_ok,t154046_ok]
  decide +kernel
def t114257 : CertTree := (.branch false t154039 [(2,t154040),(5,t154041),(7,t154042)])
theorem t114257_ok : checkTreeNode 12 85 11 [3,1,0,10,9,0,6,0,8,5,2] [] [] t114257 = true := by
  dsimp only [t114257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154039_ok,t154040_ok,t154041_ok,t154042_ok]
  decide +kernel
def t114256 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t114256_ok : checkTreeNode 12 85 11 [3,1,10,0,9,0,6,0,8,5,2] [] [] t114256 = true := by
  decide +kernel
def t114255 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114255_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,6,0,8,5,2] [10] [] t114255 = true := by
  decide +kernel
def t114254 : CertTree := (.branch false t154035 [(2,t154036),(4,t154037),(5,t154038)])
theorem t114254_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,6,10,8,5,2] [] [] t114254 = true := by
  dsimp only [t114254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154035_ok,t154036_ok,t154037_ok,t154038_ok]
  decide +kernel
def t114253 : CertTree := (.branch false t154031 [(2,t154032),(4,t154033),(7,t154034)])
theorem t114253_ok : checkTreeNode 12 85 11 [3,1,0,9,0,10,6,0,8,5,2] [] [] t114253 = true := by
  dsimp only [t114253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154031_ok,t154032_ok,t154033_ok,t154034_ok]
  decide +kernel
def t114252 : CertTree := (.branch false t154027 [(2,t154028),(5,t154029),(7,t154030)])
theorem t114252_ok : checkTreeNode 12 85 11 [3,1,0,9,10,0,6,0,8,5,2] [] [] t114252 = true := by
  dsimp only [t114252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154027_ok,t154028_ok,t154029_ok,t154030_ok]
  decide +kernel
def t114251 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t114251_ok : checkTreeNode 12 85 11 [3,1,10,9,0,0,6,0,8,5,2] [] [] t114251 = true := by
  decide +kernel
def t114250 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t114250_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,6,0,8,5,2] [10] [] t114250 = true := by
  decide +kernel
def t75175 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t75175_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,0,6,9,5,2] [] [] t75175 = true := by
  decide +kernel
def t75174 : CertTree := (.branch false t114290 [(2,t114291),(3,t114292),(5,t114293),(8,t114294)])
theorem t75174_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,9,6,0,5,2] [] [] t75174 = true := by
  dsimp only [t75174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114290_ok,t114291_ok,t114292_ok,t114293_ok,t114294_ok]
  decide +kernel
def t75173 : CertTree := (.branch false t114285 [(2,t114286),(3,t114287),(6,t114288),(8,t114289)])
theorem t75173_ok : checkTreeNode 12 85 10 [3,1,0,0,8,9,0,6,0,5,2] [] [] t75173 = true := by
  dsimp only [t75173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114285_ok,t114286_ok,t114287_ok,t114288_ok,t114289_ok]
  decide +kernel
def t75172 : CertTree := (.branch false t114280 [(2,t114281),(5,t114282),(6,t114283),(8,t114284)])
theorem t75172_ok : checkTreeNode 12 85 10 [3,1,0,9,8,0,0,6,0,5,2] [] [] t75172 = true := by
  dsimp only [t75172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114280_ok,t114281_ok,t114282_ok,t114283_ok,t114284_ok]
  decide +kernel
def t75171 : CertTree := (.dual 1 [(1,p 0x4a523c63182108)] [])
theorem t75171_ok : checkTreeNode 12 85 10 [3,1,9,0,8,0,0,6,0,5,2] [] [] t75171 = true := by
  decide +kernel
def t75170 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t75170_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,0,6,0,5,2] [9] [] t75170 = true := by
  decide +kernel
def t75169 : CertTree := (.branch false t114275 [(2,t114276),(4,t114277),(5,t114278),(6,t114279)])
theorem t75169_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,0,6,9,5,2] [] [] t75169 = true := by
  dsimp only [t75169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114275_ok,t114276_ok,t114277_ok,t114278_ok,t114279_ok]
  decide +kernel
def t75168 : CertTree := (.branch false t114270 [(2,t114271),(4,t114272),(5,t114273),(8,t114274)])
theorem t75168_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,9,6,0,5,2] [] [] t75168 = true := by
  dsimp only [t75168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114270_ok,t114271_ok,t114272_ok,t114273_ok,t114274_ok]
  decide +kernel
def t75167 : CertTree := (.branch false t114265 [(2,t114266),(4,t114267),(6,t114268),(8,t114269)])
theorem t75167_ok : checkTreeNode 12 85 10 [3,1,0,8,0,9,0,6,0,5,2] [] [] t75167 = true := by
  dsimp only [t75167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114265_ok,t114266_ok,t114267_ok,t114268_ok,t114269_ok]
  decide +kernel
def t75166 : CertTree := (.branch false t114260 [(2,t114261),(5,t114262),(6,t114263),(8,t114264)])
theorem t75166_ok : checkTreeNode 12 85 10 [3,1,0,8,9,0,0,6,0,5,2] [] [] t75166 = true := by
  dsimp only [t75166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114260_ok,t114261_ok,t114262_ok,t114263_ok,t114264_ok]
  decide +kernel
def t75165 : CertTree := (.dual 4 [(1,p 0x172528226962948),(2,p 0x79a294a)] [])
theorem t75165_ok : checkTreeNode 12 85 10 [3,1,9,8,0,0,0,6,0,5,2] [] [] t75165 = true := by
  decide +kernel
def t75164 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t75164_ok : checkTreeNode 12 85 10 [3,1,0,8,0,0,0,6,0,5,2] [9] [] t75164 = true := by
  decide +kernel
def t75163 : CertTree := (.conflictDup 6 8 8 11)
theorem t75163_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,6,9,8,5,2] [] [] t75163 = true := by
  decide +kernel
def t75162 : CertTree := (.conflictDup 5 7 8 11)
theorem t75162_ok : checkTreeNode 12 85 10 [3,1,0,0,0,9,6,0,8,5,2] [] [] t75162 = true := by
  decide +kernel
def t75161 : CertTree := (.branch false t114255 [(2,t114256),(3,t114257),(5,t114258),(7,t114259)])
theorem t75161_ok : checkTreeNode 12 85 10 [3,1,0,0,9,0,6,0,8,5,2] [] [] t75161 = true := by
  dsimp only [t75161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114255_ok,t114256_ok,t114257_ok,t114258_ok,t114259_ok]
  decide +kernel
def t75160 : CertTree := (.branch false t114250 [(2,t114251),(4,t114252),(5,t114253),(7,t114254)])
theorem t75160_ok : checkTreeNode 12 85 10 [3,1,0,9,0,0,6,0,8,5,2] [] [] t75160 = true := by
  dsimp only [t75160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114250_ok,t114251_ok,t114252_ok,t114253_ok,t114254_ok]
  decide +kernel
def t75159 : CertTree := (.conflictDup 0 3 8 10)
theorem t75159_ok : checkTreeNode 12 85 10 [3,1,9,0,0,0,6,0,8,5,2] [] [] t75159 = true := by
  decide +kernel
def t75158 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t75158_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,6,0,8,5,2] [9] [] t75158 = true := by
  decide +kernel
def t40408 : CertTree := (.branch false t75170 [(2,t75171),(3,t75172),(5,t75173),(6,t75174),(8,t75175)])
theorem t40408_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,0,6,0,5,2] [] [] t40408 = true := by
  dsimp only [t40408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75170_ok,t75171_ok,t75172_ok,t75173_ok,t75174_ok,t75175_ok]
  decide +kernel
def t40407 : CertTree := (.branch false t75164 [(2,t75165),(4,t75166),(5,t75167),(6,t75168),(8,t75169)])
theorem t40407_ok : checkTreeNode 12 85 9 [3,1,0,8,0,0,0,6,0,5,2] [] [] t40407 = true := by
  dsimp only [t40407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75164_ok,t75165_ok,t75166_ok,t75167_ok,t75168_ok,t75169_ok]
  decide +kernel
def t40406 : CertTree := (.dual 5 [(1,p 0x172528226962108),(1,p 0x25291e6962108),(2,p 0x1e6962108),(1,p 0x6962108)] [])
theorem t40406_ok : checkTreeNode 12 85 9 [3,1,8,0,0,0,0,6,0,5,2] [] [] t40406 = true := by
  decide +kernel
def t40405 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t40405_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,0,6,0,5,2] [8] [] t40405 = true := by
  decide +kernel
def t40404 : CertTree := (.branch false t75158 [(2,t75159),(3,t75160),(4,t75161),(5,t75162),(7,t75163)])
theorem t40404_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,0,8,5,2] [] [] t40404 = true := by
  dsimp only [t40404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75158_ok,t75159_ok,t75160_ok,t75161_ok,t75162_ok,t75163_ok]
  decide +kernel
end Pure12L85
