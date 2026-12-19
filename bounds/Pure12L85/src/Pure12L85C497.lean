import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208409 : CertTree := (.conflictDup 3 6 6 9)
theorem t208409_ok : checkTreeNode 12 85 16 [1,4,0,9,2,15,12,8,6,7,3] [] [] t208409 = true := by
  decide +kernel
def t208408 : CertTree := (.conflictDup 2 4 7 11)
theorem t208408_ok : checkTreeNode 12 85 16 [1,4,15,9,2,0,12,8,6,7,3] [] [] t208408 = true := by
  decide +kernel
def t208407 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208407_ok : checkTreeNode 12 85 16 [1,4,0,9,2,0,12,8,6,7,3] [15] [] t208407 = true := by
  decide +kernel
def t208406 : CertTree := (.conflictDup 3 7 7 11)
theorem t208406_ok : checkTreeNode 12 85 16 [1,4,0,9,2,12,8,15,6,7,3] [] [] t208406 = true := by
  decide +kernel
def t208405 : CertTree := (.conflictDup 0 3 5 7)
theorem t208405_ok : checkTreeNode 12 85 16 [1,4,15,9,2,12,8,0,6,7,3] [] [] t208405 = true := by
  decide +kernel
def t208404 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208404_ok : checkTreeNode 12 85 16 [1,4,0,9,2,12,8,0,6,7,3] [15] [] t208404 = true := by
  decide +kernel
def t202162 : CertTree := (.branch false t208407 [(2,t208408),(5,t208409)])
theorem t202162_ok : checkTreeNode 12 85 15 [1,4,0,9,2,0,12,8,6,7,3] [] [] t202162 = true := by
  dsimp only [t202162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208407_ok,t208408_ok,t208409_ok]
  decide +kernel
def t202161 : CertTree := (.conflictDup 4 6 8 11)
theorem t202161_ok : checkTreeNode 12 85 15 [1,4,0,9,2,14,8,12,6,7,3] [] [] t202161 = true := by
  decide +kernel
def t202160 : CertTree := (.conflictDup 0 4 7 11)
theorem t202160_ok : checkTreeNode 12 85 15 [1,4,14,9,2,0,8,12,6,7,3] [] [] t202160 = true := by
  decide +kernel
def t202159 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202159_ok : checkTreeNode 12 85 15 [1,4,0,9,2,0,8,12,6,7,3] [14] [] t202159 = true := by
  decide +kernel
def t202158 : CertTree := (.branch false t208404 [(2,t208405),(7,t208406)])
theorem t202158_ok : checkTreeNode 12 85 15 [1,4,0,9,2,12,8,0,6,7,3] [] [] t202158 = true := by
  dsimp only [t202158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208404_ok,t208405_ok,t208406_ok]
  decide +kernel
def t188091 : CertTree := (.advance 7 9 t202162)
theorem t188091_ok : checkTreeNode 12 85 14 [1,4,0,9,2,0,12,8,6,7,3] [] [] t188091 = true := by
  dsimp only [t188091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202162_ok]
  decide +kernel
def t188090 : CertTree := (.branch false t202159 [(2,t202160),(5,t202161)])
theorem t188090_ok : checkTreeNode 12 85 14 [1,4,0,9,2,0,8,12,6,7,3] [] [] t188090 = true := by
  dsimp only [t188090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202159_ok,t202160_ok,t202161_ok]
  decide +kernel
def t188089 : CertTree := (.advance 4 6 t202158)
theorem t188089_ok : checkTreeNode 12 85 14 [1,4,0,9,2,12,8,0,6,7,3] [] [] t188089 = true := by
  dsimp only [t188089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202158_ok]
  decide +kernel
def t188088 : CertTree := (.conflictDup 4 7 7 11)
theorem t188088_ok : checkTreeNode 12 85 14 [1,4,0,7,2,13,12,10,6,8,3] [] [] t188088 = true := by
  decide +kernel
def t188087 : CertTree := (.conflictDup 1 3 8 11)
theorem t188087_ok : checkTreeNode 12 85 14 [1,4,13,7,2,0,12,10,6,8,3] [] [] t188087 = true := by
  decide +kernel
def t188086 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188086_ok : checkTreeNode 12 85 14 [1,4,0,7,2,0,12,10,6,8,3] [13] [] t188086 = true := by
  decide +kernel
def t188085 : CertTree := (.conflictDup 3 6 6 8)
theorem t188085_ok : checkTreeNode 12 85 14 [1,4,0,7,2,13,10,12,6,8,3] [] [] t188085 = true := by
  decide +kernel
def t188084 : CertTree := (.conflictDup 1 3 8 11)
theorem t188084_ok : checkTreeNode 12 85 14 [1,4,13,7,2,0,10,12,6,8,3] [] [] t188084 = true := by
  decide +kernel
def t188083 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188083_ok : checkTreeNode 12 85 14 [1,4,0,7,2,0,10,12,6,8,3] [13] [] t188083 = true := by
  decide +kernel
def t160914 : CertTree := (.advance 8 10 t188091)
theorem t160914_ok : checkTreeNode 12 85 13 [1,4,0,9,2,0,12,8,6,7,3] [] [] t160914 = true := by
  dsimp only [t160914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188091_ok]
  decide +kernel
def t160913 : CertTree := (.conflictDup 4 6 7 9)
theorem t160913_ok : checkTreeNode 12 85 13 [1,4,0,9,2,12,0,8,6,7,3] [] [] t160913 = true := by
  decide +kernel
def t160912 : CertTree := (.conflictDup 1 3 8 11)
theorem t160912_ok : checkTreeNode 12 85 13 [1,4,12,9,2,0,0,8,6,7,3] [] [] t160912 = true := by
  decide +kernel
def t160911 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160911_ok : checkTreeNode 12 85 13 [1,4,0,9,2,0,0,8,6,7,3] [12] [] t160911 = true := by
  decide +kernel
def t160910 : CertTree := (.advance 8 10 t188090)
theorem t160910_ok : checkTreeNode 12 85 13 [1,4,0,9,2,0,8,12,6,7,3] [] [] t160910 = true := by
  dsimp only [t160910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188090_ok]
  decide +kernel
def t160909 : CertTree := (.advance 8 10 t188089)
theorem t160909_ok : checkTreeNode 12 85 13 [1,4,0,9,2,12,8,0,6,7,3] [] [] t160909 = true := by
  dsimp only [t160909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188089_ok]
  decide +kernel
def t160908 : CertTree := (.conflictDup 1 3 8 11)
theorem t160908_ok : checkTreeNode 12 85 13 [1,4,12,9,2,0,8,0,6,7,3] [] [] t160908 = true := by
  decide +kernel
def t160907 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160907_ok : checkTreeNode 12 85 13 [1,4,0,9,2,0,8,0,6,7,3] [12] [] t160907 = true := by
  decide +kernel
def t160906 : CertTree := (.dual 9999 [(3333,p 0xd1c318818c2)] [])
theorem t160906_ok : checkTreeNode 12 85 13 [1,4,0,0,2,7,12,10,6,8,3] [] [] t160906 = true := by
  decide +kernel
def t160905 : CertTree := (.conflictDup 3 5 8 10)
theorem t160905_ok : checkTreeNode 12 85 13 [1,4,0,12,2,7,0,10,6,8,3] [] [] t160905 = true := by
  decide +kernel
def t160904 : CertTree := (.conflictDup 0 3 8 11)
theorem t160904_ok : checkTreeNode 12 85 13 [1,4,12,0,2,7,0,10,6,8,3] [] [] t160904 = true := by
  decide +kernel
def t160903 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160903_ok : checkTreeNode 12 85 13 [1,4,0,0,2,7,0,10,6,8,3] [12] [] t160903 = true := by
  decide +kernel
def t160902 : CertTree := (.branch false t188086 [(2,t188087),(5,t188088)])
theorem t160902_ok : checkTreeNode 12 85 13 [1,4,0,7,2,0,12,10,6,8,3] [] [] t160902 = true := by
  dsimp only [t160902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188086_ok,t188087_ok,t188088_ok]
  decide +kernel
def t160901 : CertTree := (.conflictDup 4 6 8 10)
theorem t160901_ok : checkTreeNode 12 85 13 [1,4,0,7,2,12,0,10,6,8,3] [] [] t160901 = true := by
  decide +kernel
def t160900 : CertTree := (.conflictDup 0 3 8 11)
theorem t160900_ok : checkTreeNode 12 85 13 [1,4,12,7,2,0,0,10,6,8,3] [] [] t160900 = true := by
  decide +kernel
def t160899 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160899_ok : checkTreeNode 12 85 13 [1,4,0,7,2,0,0,10,6,8,3] [12] [] t160899 = true := by
  decide +kernel
def t160898 : CertTree := (.branch false t188083 [(2,t188084),(5,t188085)])
theorem t160898_ok : checkTreeNode 12 85 13 [1,4,0,7,2,0,10,12,6,8,3] [] [] t160898 = true := by
  dsimp only [t160898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188083_ok,t188084_ok,t188085_ok]
  decide +kernel
def t160897 : CertTree := (.conflictDup 4 6 8 10)
theorem t160897_ok : checkTreeNode 12 85 13 [1,4,0,7,2,12,10,0,6,8,3] [] [] t160897 = true := by
  decide +kernel
def t160896 : CertTree := (.conflictDup 0 3 8 11)
theorem t160896_ok : checkTreeNode 12 85 13 [1,4,12,7,2,0,10,0,6,8,3] [] [] t160896 = true := by
  decide +kernel
def t160895 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160895_ok : checkTreeNode 12 85 13 [1,4,0,7,2,0,10,0,6,8,3] [12] [] t160895 = true := by
  decide +kernel
def t122633 : CertTree := (.conflictDup 4 6 8 10)
theorem t122633_ok : checkTreeNode 12 85 12 [1,4,0,0,2,11,9,8,6,7,3] [] [] t122633 = true := by
  decide +kernel
def t122632 : CertTree := (.conflictDup 3 5 8 10)
theorem t122632_ok : checkTreeNode 12 85 12 [1,4,0,11,2,0,9,8,6,7,3] [] [] t122632 = true := by
  decide +kernel
def t122631 : CertTree := (.conflictDup 0 3 8 11)
theorem t122631_ok : checkTreeNode 12 85 12 [1,4,11,0,2,0,9,8,6,7,3] [] [] t122631 = true := by
  decide +kernel
def t122630 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122630_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,9,8,6,7,3] [11] [] t122630 = true := by
  decide +kernel
def t122629 : CertTree := (.branch false t160911 [(2,t160912),(5,t160913),(6,t160914)])
theorem t122629_ok : checkTreeNode 12 85 12 [1,4,0,9,2,0,0,8,6,7,3] [] [] t122629 = true := by
  dsimp only [t122629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160911_ok,t160912_ok,t160913_ok,t160914_ok]
  decide +kernel
def t122628 : CertTree := (.conflictDup 4 6 8 10)
theorem t122628_ok : checkTreeNode 12 85 12 [1,4,0,0,2,11,8,9,6,7,3] [] [] t122628 = true := by
  decide +kernel
def t122627 : CertTree := (.conflictDup 3 5 8 10)
theorem t122627_ok : checkTreeNode 12 85 12 [1,4,0,11,2,0,8,9,6,7,3] [] [] t122627 = true := by
  decide +kernel
def t122626 : CertTree := (.conflictDup 0 3 8 11)
theorem t122626_ok : checkTreeNode 12 85 12 [1,4,11,0,2,0,8,9,6,7,3] [] [] t122626 = true := by
  decide +kernel
def t122625 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t122625_ok : checkTreeNode 12 85 12 [1,4,0,0,2,0,8,9,6,7,3] [11] [] t122625 = true := by
  decide +kernel
def t122624 : CertTree := (.branch false t160907 [(2,t160908),(5,t160909),(7,t160910)])
theorem t122624_ok : checkTreeNode 12 85 12 [1,4,0,9,2,0,8,0,6,7,3] [] [] t122624 = true := by
  dsimp only [t122624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160907_ok,t160908_ok,t160909_ok,t160910_ok]
  decide +kernel
def t122623 : CertTree := (.conflictDup 6 8 8 11)
theorem t122623_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,11,7,6,9,3] [] [] t122623 = true := by
  decide +kernel
def t122622 : CertTree := (.conflictDup 3 5 7 9)
theorem t122622_ok : checkTreeNode 12 85 12 [1,4,0,11,2,8,0,7,6,9,3] [] [] t122622 = true := by
  decide +kernel
def t122621 : CertTree := (.conflictDup 1 3 8 10)
theorem t122621_ok : checkTreeNode 12 85 12 [1,4,11,0,2,8,0,7,6,9,3] [] [] t122621 = true := by
  decide +kernel
def t122620 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122620_ok : checkTreeNode 12 85 12 [1,4,0,0,2,8,0,7,6,9,3] [11] [] t122620 = true := by
  decide +kernel
def t122619 : CertTree := (.conflictDup 6 8 8 11)
theorem t122619_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,11,7,6,9,3] [] [] t122619 = true := by
  decide +kernel
def t122618 : CertTree := (.conflictDup 4 6 7 9)
theorem t122618_ok : checkTreeNode 12 85 12 [1,4,0,8,2,11,0,7,6,9,3] [] [] t122618 = true := by
  decide +kernel
def t122617 : CertTree := (.conflictDup 1 3 8 10)
theorem t122617_ok : checkTreeNode 12 85 12 [1,4,11,8,2,0,0,7,6,9,3] [] [] t122617 = true := by
  decide +kernel
def t122616 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122616_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,0,7,6,9,3] [11] [] t122616 = true := by
  decide +kernel
def t122615 : CertTree := (.conflictDup 6 8 8 11)
theorem t122615_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,7,11,6,9,3] [] [] t122615 = true := by
  decide +kernel
def t122614 : CertTree := (.conflictDup 5 7 8 11)
theorem t122614_ok : checkTreeNode 12 85 12 [1,4,0,8,2,11,7,0,6,9,3] [] [] t122614 = true := by
  decide +kernel
def t122613 : CertTree := (.conflictDup 1 3 8 10)
theorem t122613_ok : checkTreeNode 12 85 12 [1,4,11,8,2,0,7,0,6,9,3] [] [] t122613 = true := by
  decide +kernel
def t122612 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122612_ok : checkTreeNode 12 85 12 [1,4,0,8,2,0,7,0,6,9,3] [11] [] t122612 = true := by
  decide +kernel
def t122611 : CertTree := (.branch false t160903 [(2,t160904),(3,t160905),(6,t160906)])
theorem t122611_ok : checkTreeNode 12 85 12 [1,4,0,0,2,7,0,10,6,8,3] [] [] t122611 = true := by
  dsimp only [t122611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160903_ok,t160904_ok,t160905_ok,t160906_ok]
  decide +kernel
def t122610 : CertTree := (.conflictDup 6 8 8 11)
theorem t122610_ok : checkTreeNode 12 85 12 [1,4,0,0,2,7,11,8,6,10,3] [] [] t122610 = true := by
  decide +kernel
def t122609 : CertTree := (.conflictDup 3 5 9 11)
theorem t122609_ok : checkTreeNode 12 85 12 [1,4,0,11,2,7,0,8,6,10,3] [] [] t122609 = true := by
  decide +kernel
def t122608 : CertTree := (.conflictDup 0 3 8 10)
theorem t122608_ok : checkTreeNode 12 85 12 [1,4,11,0,2,7,0,8,6,10,3] [] [] t122608 = true := by
  decide +kernel
def t122607 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122607_ok : checkTreeNode 12 85 12 [1,4,0,0,2,7,0,8,6,10,3] [11] [] t122607 = true := by
  decide +kernel
def t122606 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t122606_ok : checkTreeNode 12 85 12 [1,4,8,0,2,7,0,10,6,11,3] [] [] t122606 = true := by
  decide +kernel
def t122605 : CertTree := (.dual 2501 [(139,p 0x172d4916a40b51c78c41862083102),(347,p 0x5cb5242908)] [])
theorem t122605_ok : checkTreeNode 12 85 12 [1,4,8,0,2,7,11,10,6,0,3] [] [] t122605 = true := by
  decide +kernel
def t122604 : CertTree := (.conflictDup 0 3 3 5)
theorem t122604_ok : checkTreeNode 12 85 12 [1,4,8,11,2,7,0,10,6,0,3] [] [] t122604 = true := by
  decide +kernel
def t122603 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t122603_ok : checkTreeNode 12 85 12 [1,4,8,0,2,7,0,10,6,0,3] [11] [] t122603 = true := by
  decide +kernel
def t122602 : CertTree := (.branch false t160899 [(2,t160900),(5,t160901),(6,t160902)])
theorem t122602_ok : checkTreeNode 12 85 12 [1,4,0,7,2,0,0,10,6,8,3] [] [] t122602 = true := by
  dsimp only [t122602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160899_ok,t160900_ok,t160901_ok,t160902_ok]
  decide +kernel
def t122601 : CertTree := (.branch false t160895 [(2,t160896),(5,t160897),(7,t160898)])
theorem t122601_ok : checkTreeNode 12 85 12 [1,4,0,7,2,0,10,0,6,8,3] [] [] t122601 = true := by
  dsimp only [t122601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160895_ok,t160896_ok,t160897_ok,t160898_ok]
  decide +kernel
def t122600 : CertTree := (.conflictDup 6 8 8 11)
theorem t122600_ok : checkTreeNode 12 85 12 [1,4,0,7,2,0,11,8,6,10,3] [] [] t122600 = true := by
  decide +kernel
def t122599 : CertTree := (.conflictDup 4 6 9 11)
theorem t122599_ok : checkTreeNode 12 85 12 [1,4,0,7,2,11,0,8,6,10,3] [] [] t122599 = true := by
  decide +kernel
def t122598 : CertTree := (.conflictDup 0 3 8 10)
theorem t122598_ok : checkTreeNode 12 85 12 [1,4,11,7,2,0,0,8,6,10,3] [] [] t122598 = true := by
  decide +kernel
def t122597 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122597_ok : checkTreeNode 12 85 12 [1,4,0,7,2,0,0,8,6,10,3] [11] [] t122597 = true := by
  decide +kernel
def t122596 : CertTree := (.conflictDup 6 8 8 11)
theorem t122596_ok : checkTreeNode 12 85 12 [1,4,0,7,2,0,8,11,6,10,3] [] [] t122596 = true := by
  decide +kernel
def t122595 : CertTree := (.conflictDup 4 6 9 11)
theorem t122595_ok : checkTreeNode 12 85 12 [1,4,0,7,2,11,8,0,6,10,3] [] [] t122595 = true := by
  decide +kernel
def t122594 : CertTree := (.conflictDup 0 3 8 10)
theorem t122594_ok : checkTreeNode 12 85 12 [1,4,11,7,2,0,8,0,6,10,3] [] [] t122594 = true := by
  decide +kernel
def t122593 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122593_ok : checkTreeNode 12 85 12 [1,4,0,7,2,0,8,0,6,10,3] [11] [] t122593 = true := by
  decide +kernel
def t85644 : CertTree := (.branch false t122630 [(2,t122631),(3,t122632),(5,t122633)])
theorem t85644_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,9,8,6,7,3] [] [] t85644 = true := by
  dsimp only [t85644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122630_ok,t122631_ok,t122632_ok,t122633_ok]
  decide +kernel
def t85643 : CertTree := (.advance 3 5 t122629)
theorem t85643_ok : checkTreeNode 12 85 11 [1,4,0,9,2,0,0,8,6,7,3] [] [] t85643 = true := by
  dsimp only [t85643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122629_ok]
  decide +kernel
def t85642 : CertTree := (.branch false t122625 [(2,t122626),(3,t122627),(5,t122628)])
theorem t85642_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,8,9,6,7,3] [] [] t85642 = true := by
  dsimp only [t85642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122625_ok,t122626_ok,t122627_ok,t122628_ok]
  decide +kernel
def t85641 : CertTree := (.advance 3 5 t122624)
theorem t85641_ok : checkTreeNode 12 85 11 [1,4,0,9,2,0,8,0,6,7,3] [] [] t85641 = true := by
  dsimp only [t85641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122624_ok]
  decide +kernel
def t85640 : CertTree := (.conflictDup 4 7 7 10)
theorem t85640_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,9,7,6,8,3] [] [] t85640 = true := by
  decide +kernel
def t85639 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t85639_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,9,7,6,8,3] [] [] t85639 = true := by
  decide +kernel
def t85638 : CertTree := (.conflictDup 1 3 8 10)
theorem t85638_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,9,7,6,8,3] [] [] t85638 = true := by
  decide +kernel
def t85637 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85637_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,9,7,6,8,3] [10] [] t85637 = true := by
  decide +kernel
def t85636 : CertTree := (.branch false t122620 [(2,t122621),(3,t122622),(6,t122623)])
theorem t85636_ok : checkTreeNode 12 85 11 [1,4,0,0,2,8,0,7,6,9,3] [] [] t85636 = true := by
  dsimp only [t85636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122620_ok,t122621_ok,t122622_ok,t122623_ok]
  decide +kernel
def t85635 : CertTree := (.branch false t122616 [(2,t122617),(5,t122618),(6,t122619)])
theorem t85635_ok : checkTreeNode 12 85 11 [1,4,0,8,2,0,0,7,6,9,3] [] [] t85635 = true := by
  dsimp only [t85635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122616_ok,t122617_ok,t122618_ok,t122619_ok]
  decide +kernel
def t85634 : CertTree := (.conflictDup 5 7 8 11)
theorem t85634_ok : checkTreeNode 12 85 11 [1,4,0,0,2,10,7,9,6,8,3] [] [] t85634 = true := by
  decide +kernel
def t85633 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t85633_ok : checkTreeNode 12 85 11 [1,4,0,10,2,0,7,9,6,8,3] [] [] t85633 = true := by
  decide +kernel
def t85632 : CertTree := (.conflictDup 1 3 8 10)
theorem t85632_ok : checkTreeNode 12 85 11 [1,4,10,0,2,0,7,9,6,8,3] [] [] t85632 = true := by
  decide +kernel
def t85631 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85631_ok : checkTreeNode 12 85 11 [1,4,0,0,2,0,7,9,6,8,3] [10] [] t85631 = true := by
  decide +kernel
def t85630 : CertTree := (.branch false t122612 [(2,t122613),(5,t122614),(7,t122615)])
theorem t85630_ok : checkTreeNode 12 85 11 [1,4,0,8,2,0,7,0,6,9,3] [] [] t85630 = true := by
  dsimp only [t85630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122612_ok,t122613_ok,t122614_ok,t122615_ok]
  decide +kernel
def t85629 : CertTree := (.conflictDup 0 3 9 11)
theorem t85629_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,7,9,6,10,3] [] [] t85629 = true := by
  decide +kernel
def t85628 : CertTree := (.conflictDup 1 3 4 6)
theorem t85628_ok : checkTreeNode 12 85 11 [1,4,8,0,2,10,7,9,6,0,3] [] [] t85628 = true := by
  decide +kernel
def t85627 : CertTree := (.conflictDup 1 4 6 9)
theorem t85627_ok : checkTreeNode 12 85 11 [1,4,8,10,2,0,7,9,6,0,3] [] [] t85627 = true := by
  decide +kernel
def t85626 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t85626_ok : checkTreeNode 12 85 11 [1,4,8,0,2,0,7,9,6,0,3] [10] [] t85626 = true := by
  decide +kernel
def t85625 : CertTree := (.conflictDup 0 3 9 11)
theorem t85625_ok : checkTreeNode 12 85 11 [1,4,8,0,2,9,7,0,6,10,3] [] [] t85625 = true := by
  decide +kernel
def t85624 : CertTree := (.conflictDup 5 7 7 9)
theorem t85624_ok : checkTreeNode 12 85 11 [1,4,8,0,2,9,7,10,6,0,3] [] [] t85624 = true := by
  decide +kernel
def t85623 : CertTree := (.conflictDup 2 4 4 7)
theorem t85623_ok : checkTreeNode 12 85 11 [1,4,8,10,2,9,7,0,6,0,3] [] [] t85623 = true := by
  decide +kernel
def t85622 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t85622_ok : checkTreeNode 12 85 11 [1,4,8,0,2,9,7,0,6,0,3] [10] [] t85622 = true := by
  decide +kernel
def t85621 : CertTree := (.advance 9 11 t122611)
theorem t85621_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,0,10,6,8,3] [] [] t85621 = true := by
  dsimp only [t85621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122611_ok]
  decide +kernel
def t85620 : CertTree := (.conflictDup 5 7 8 11)
theorem t85620_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,10,0,6,8,3] [] [] t85620 = true := by
  decide +kernel
def t85619 : CertTree := (.dual 10001 [(1667,p 0x133c739839ca1c318818c2),(1666,p 0x2639ce1c318818c2),(3334,p 0x2239ce)] [])
theorem t85619_ok : checkTreeNode 12 85 11 [1,4,0,10,2,7,0,0,6,8,3] [] [] t85619 = true := by
  decide +kernel
def t85618 : CertTree := (.conflictDup 1 3 8 10)
theorem t85618_ok : checkTreeNode 12 85 11 [1,4,10,0,2,7,0,0,6,8,3] [] [] t85618 = true := by
  decide +kernel
def t85617 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t85617_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,0,0,6,8,3] [10] [] t85617 = true := by
  decide +kernel
def t85616 : CertTree := (.branch false t122607 [(2,t122608),(3,t122609),(6,t122610)])
theorem t85616_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,0,8,6,10,3] [] [] t85616 = true := by
  dsimp only [t85616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122607_ok,t122608_ok,t122609_ok,t122610_ok]
  decide +kernel
def t85615 : CertTree := (.dual 10002 [(654,p 0x2e5a922d4816a38f34518828c2),(94,p 0x2e5a922d4816a38f2c518828c2),(841,p 0xb96a48b1c318818c2),(93,p 0x172d491618c6),(94,p 0x2e5292)] [])
theorem t85615_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,10,8,6,0,3] [] [] t85615 = true := by
  decide +kernel
def t85614 : CertTree := (.dual 9997 [(625,p 0xb96a48b520b92730939441c834618830c2),(208,p 0xb96a48b520992730839439c834618830c2)] [])
theorem t85614_ok : checkTreeNode 12 85 11 [1,4,0,10,2,7,0,8,6,0,3] [] [] t85614 = true := by
  decide +kernel
def t85613 : CertTree := (.conflictDup 1 3 7 9)
theorem t85613_ok : checkTreeNode 12 85 11 [1,4,10,0,2,7,0,8,6,0,3] [] [] t85613 = true := by
  decide +kernel
def t85612 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t85612_ok : checkTreeNode 12 85 11 [1,4,0,0,2,7,0,8,6,0,3] [10] [] t85612 = true := by
  decide +kernel
def t85611 : CertTree := (.conflictDup 0 3 9 11)
theorem t85611_ok : checkTreeNode 12 85 11 [1,4,8,0,2,7,0,0,6,10,3] [] [] t85611 = true := by
  decide +kernel
def t85610 : CertTree := (.branch false t122603 [(3,t122604),(6,t122605),(9,t122606)])
theorem t85610_ok : checkTreeNode 12 85 11 [1,4,8,0,2,7,0,10,6,0,3] [] [] t85610 = true := by
  dsimp only [t85610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122603_ok,t122604_ok,t122605_ok,t122606_ok]
  decide +kernel
def t85609 : CertTree := (.dual 9998 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(526,p 0xb96a4894202908)] [])
theorem t85609_ok : checkTreeNode 12 85 11 [1,4,8,0,2,7,10,0,6,0,3] [] [] t85609 = true := by
  decide +kernel
def t85608 : CertTree := (.conflictDup 1 3 3 5)
theorem t85608_ok : checkTreeNode 12 85 11 [1,4,8,10,2,7,0,0,6,0,3] [] [] t85608 = true := by
  decide +kernel
def t85607 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t85607_ok : checkTreeNode 12 85 11 [1,4,8,0,2,7,0,0,6,0,3] [10] [] t85607 = true := by
  decide +kernel
def t85606 : CertTree := (.advance 9 11 t122602)
theorem t85606_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,0,10,6,8,3] [] [] t85606 = true := by
  dsimp only [t85606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122602_ok]
  decide +kernel
def t85605 : CertTree := (.advance 9 11 t122601)
theorem t85605_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,10,0,6,8,3] [] [] t85605 = true := by
  dsimp only [t85605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122601_ok]
  decide +kernel
def t85604 : CertTree := (.dual 9998 [(833,p 0x2e98e730739439c834618830c2),(5000,p 0x2239ce)] [])
theorem t85604_ok : checkTreeNode 12 85 11 [1,4,0,7,2,10,0,0,6,8,3] [] [] t85604 = true := by
  decide +kernel
def t85603 : CertTree := (.conflictDup 2 4 8 11)
theorem t85603_ok : checkTreeNode 12 85 11 [1,4,10,7,2,0,0,0,6,8,3] [] [] t85603 = true := by
  decide +kernel
def t85602 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t85602_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,0,0,6,8,3] [10] [] t85602 = true := by
  decide +kernel
def t85601 : CertTree := (.branch false t122597 [(2,t122598),(5,t122599),(6,t122600)])
theorem t85601_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,0,8,6,10,3] [] [] t85601 = true := by
  dsimp only [t85601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122597_ok,t122598_ok,t122599_ok,t122600_ok]
  decide +kernel
def t85600 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t85600_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,10,8,6,0,3] [] [] t85600 = true := by
  decide +kernel
def t85599 : CertTree := (.dual 33 [(2,p 0xb96a48b520b92730939441c834618830c2),(1,p 0xb96a48b520990730739439c82c518828c2)] [])
theorem t85599_ok : checkTreeNode 12 85 11 [1,4,0,7,2,10,0,8,6,0,3] [] [] t85599 = true := by
  decide +kernel
def t85598 : CertTree := (.conflictDup 1 3 7 9)
theorem t85598_ok : checkTreeNode 12 85 11 [1,4,10,7,2,0,0,8,6,0,3] [] [] t85598 = true := by
  decide +kernel
def t85597 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t85597_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,0,8,6,0,3] [10] [] t85597 = true := by
  decide +kernel
def t85596 : CertTree := (.branch false t122593 [(2,t122594),(5,t122595),(7,t122596)])
theorem t85596_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,8,0,6,10,3] [] [] t85596 = true := by
  dsimp only [t85596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122593_ok,t122594_ok,t122595_ok,t122596_ok]
  decide +kernel
def t85595 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t85595_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,8,10,6,0,3] [] [] t85595 = true := by
  decide +kernel
def t85594 : CertTree := (.dual 34 [(2,p 0xb96a4972d07128309414420834618830c2),(1,p 0x2e5a925c941c4a0c34518828c2)] [])
theorem t85594_ok : checkTreeNode 12 85 11 [1,4,0,7,2,10,8,0,6,0,3] [] [] t85594 = true := by
  decide +kernel
def t85593 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t85593_ok : checkTreeNode 12 85 11 [1,4,10,7,2,0,8,0,6,0,3] [] [] t85593 = true := by
  decide +kernel
def t85592 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t85592_ok : checkTreeNode 12 85 11 [1,4,0,7,2,0,8,0,6,0,3] [10] [] t85592 = true := by
  decide +kernel
def t85591 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t85591_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,9,8,6,10,3] [] [] t85591 = true := by
  decide +kernel
def t85590 : CertTree := (.conflictDup 0 3 4 6)
theorem t85590_ok : checkTreeNode 12 85 11 [1,4,7,0,2,10,9,8,6,0,3] [] [] t85590 = true := by
  decide +kernel
def t85589 : CertTree := (.conflictDup 1 5 6 9)
theorem t85589_ok : checkTreeNode 12 85 11 [1,4,7,10,2,0,9,8,6,0,3] [] [] t85589 = true := by
  decide +kernel
def t85588 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t85588_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,9,8,6,0,3] [10] [] t85588 = true := by
  decide +kernel
def t85587 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t85587_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,8,9,6,10,3] [] [] t85587 = true := by
  decide +kernel
def t85586 : CertTree := (.conflictDup 0 3 4 6)
theorem t85586_ok : checkTreeNode 12 85 11 [1,4,7,0,2,10,8,9,6,0,3] [] [] t85586 = true := by
  decide +kernel
def t85585 : CertTree := (.conflictDup 1 5 6 9)
theorem t85585_ok : checkTreeNode 12 85 11 [1,4,7,10,2,0,8,9,6,0,3] [] [] t85585 = true := by
  decide +kernel
def t85584 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t85584_ok : checkTreeNode 12 85 11 [1,4,7,0,2,0,8,9,6,0,3] [10] [] t85584 = true := by
  decide +kernel
def t49741 : CertTree := (.advance 9 11 t85644)
theorem t49741_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,9,8,6,7,3] [] [] t49741 = true := by
  dsimp only [t49741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85644_ok]
  decide +kernel
def t49740 : CertTree := (.dual 10 [(2,p 0x111ce60e728d1c318818c2),(1,p 0xe738b1c318818c2),(1,p 0x1ce71618c6)] [])
theorem t49740_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,0,8,6,7,3] [] [] t49740 = true := by
  decide +kernel
def t49739 : CertTree := (.advance 9 11 t85643)
theorem t49739_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,0,8,6,7,3] [] [] t49739 = true := by
  dsimp only [t49739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85643_ok]
  decide +kernel
def t49738 : CertTree := (.conflictDup 1 3 8 10)
theorem t49738_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,0,8,6,7,3] [] [] t49738 = true := by
  decide +kernel
def t49737 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49737_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,0,8,6,7,3] [9] [] t49737 = true := by
  decide +kernel
def t49736 : CertTree := (.advance 9 11 t85642)
theorem t49736_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,8,9,6,7,3] [] [] t49736 = true := by
  dsimp only [t49736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85642_ok]
  decide +kernel
def t49735 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t49735_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,8,0,6,7,3] [] [] t49735 = true := by
  decide +kernel
def t49734 : CertTree := (.advance 9 11 t85641)
theorem t49734_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,8,0,6,7,3] [] [] t49734 = true := by
  dsimp only [t49734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85641_ok]
  decide +kernel
def t49733 : CertTree := (.conflictDup 1 3 8 10)
theorem t49733_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,8,0,6,7,3] [] [] t49733 = true := by
  decide +kernel
def t49732 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49732_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,8,0,6,7,3] [9] [] t49732 = true := by
  decide +kernel
def t49731 : CertTree := (.branch false t85637 [(2,t85638),(3,t85639),(5,t85640)])
theorem t49731_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,9,7,6,8,3] [] [] t49731 = true := by
  dsimp only [t49731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85637_ok,t85638_ok,t85639_ok,t85640_ok]
  decide +kernel
def t49730 : CertTree := (.conflictDup 4 6 9 11)
theorem t49730_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,0,7,6,8,3] [] [] t49730 = true := by
  decide +kernel
def t49729 : CertTree := (.conflictDup 3 5 9 11)
theorem t49729_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,0,7,6,8,3] [] [] t49729 = true := by
  decide +kernel
def t49728 : CertTree := (.conflictDup 0 3 8 10)
theorem t49728_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,0,7,6,8,3] [] [] t49728 = true := by
  decide +kernel
def t49727 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49727_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,0,7,6,8,3] [9] [] t49727 = true := by
  decide +kernel
def t49726 : CertTree := (.advance 4 6 t85636)
theorem t49726_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,0,7,6,9,3] [] [] t49726 = true := by
  dsimp only [t49726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85636_ok]
  decide +kernel
def t49725 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t49725_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,9,7,6,0,3] [] [] t49725 = true := by
  decide +kernel
def t49724 : CertTree := (.dual 9999 [(667,p 0xb96a48b520b92730939441c834618830c2),(166,p 0xb96a48b520990730839439c834618830c2),(1500,p 0x5294)] [])
theorem t49724_ok : checkTreeNode 12 85 10 [1,4,0,9,2,8,0,7,6,0,3] [] [] t49724 = true := by
  decide +kernel
def t49723 : CertTree := (.conflictDup 1 3 7 9)
theorem t49723_ok : checkTreeNode 12 85 10 [1,4,9,0,2,8,0,7,6,0,3] [] [] t49723 = true := by
  decide +kernel
def t49722 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t49722_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,0,7,6,0,3] [9] [] t49722 = true := by
  decide +kernel
def t49721 : CertTree := (.advance 3 5 t85635)
theorem t49721_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,0,7,6,9,3] [] [] t49721 = true := by
  dsimp only [t49721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85635_ok]
  decide +kernel
def t49720 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t49720_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,9,7,6,0,3] [] [] t49720 = true := by
  decide +kernel
def t49719 : CertTree := (.dual 9999 [(667,p 0xb96a48b520b92730939441c834618830c2),(166,p 0xb96a48b520990730839439c834618830c2),(1500,p 0x5294)] [])
theorem t49719_ok : checkTreeNode 12 85 10 [1,4,0,8,2,9,0,7,6,0,3] [] [] t49719 = true := by
  decide +kernel
def t49718 : CertTree := (.conflictDup 1 3 7 9)
theorem t49718_ok : checkTreeNode 12 85 10 [1,4,9,8,2,0,0,7,6,0,3] [] [] t49718 = true := by
  decide +kernel
def t49717 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t49717_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,0,7,6,0,3] [9] [] t49717 = true := by
  decide +kernel
def t49716 : CertTree := (.branch false t85631 [(2,t85632),(3,t85633),(5,t85634)])
theorem t49716_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,7,9,6,8,3] [] [] t49716 = true := by
  dsimp only [t49716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85631_ok,t85632_ok,t85633_ok,t85634_ok]
  decide +kernel
def t49715 : CertTree := (.conflictDup 4 6 9 11)
theorem t49715_ok : checkTreeNode 12 85 10 [1,4,0,0,2,9,7,0,6,8,3] [] [] t49715 = true := by
  decide +kernel
def t49714 : CertTree := (.conflictDup 3 5 9 11)
theorem t49714_ok : checkTreeNode 12 85 10 [1,4,0,9,2,0,7,0,6,8,3] [] [] t49714 = true := by
  decide +kernel
def t49713 : CertTree := (.conflictDup 0 3 8 10)
theorem t49713_ok : checkTreeNode 12 85 10 [1,4,9,0,2,0,7,0,6,8,3] [] [] t49713 = true := by
  decide +kernel
def t49712 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49712_ok : checkTreeNode 12 85 10 [1,4,0,0,2,0,7,0,6,8,3] [9] [] t49712 = true := by
  decide +kernel
def t49711 : CertTree := (.conflictDup 5 7 8 10)
theorem t49711_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,7,0,6,9,3] [] [] t49711 = true := by
  decide +kernel
def t49710 : CertTree := (.conflictDup 5 7 7 9)
theorem t49710_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,7,9,6,0,3] [] [] t49710 = true := by
  decide +kernel
def t49709 : CertTree := (.dual 4999 [(238,p 0xb96a4972d07128309414420834618830c2),(238,p 0x2e5a925c941c4a0c2c518828c2),(1667,p 0x5294)] [])
theorem t49709_ok : checkTreeNode 12 85 10 [1,4,0,9,2,8,7,0,6,0,3] [] [] t49709 = true := by
  decide +kernel
def t49708 : CertTree := (.dual 10002 [(484,p 0xb96a4972d0712830941478e41862083102),(1290,p 0x2e5a924c841c2908),(323,p 0xb94a4884202908)] [])
theorem t49708_ok : checkTreeNode 12 85 10 [1,4,9,0,2,8,7,0,6,0,3] [] [] t49708 = true := by
  decide +kernel
def t49707 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t49707_ok : checkTreeNode 12 85 10 [1,4,0,0,2,8,7,0,6,0,3] [9] [] t49707 = true := by
  decide +kernel
def t49706 : CertTree := (.advance 3 5 t85630)
theorem t49706_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,7,0,6,9,3] [] [] t49706 = true := by
  dsimp only [t49706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85630_ok]
  decide +kernel
def t49705 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t49705_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,7,9,6,0,3] [] [] t49705 = true := by
  decide +kernel
def t49704 : CertTree := (.dual 33 [(1,p 0xb96a4972d071483094144a083c618830c2),(2,p 0x2e5a925ca41c4a0c34518828c2),(10,p 0x5294)] [])
theorem t49704_ok : checkTreeNode 12 85 10 [1,4,0,8,2,9,7,0,6,0,3] [] [] t49704 = true := by
  decide +kernel
def t49703 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49703_ok : checkTreeNode 12 85 10 [1,4,9,8,2,0,7,0,6,0,3] [] [] t49703 = true := by
  decide +kernel
def t49702 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t49702_ok : checkTreeNode 12 85 10 [1,4,0,8,2,0,7,0,6,0,3] [9] [] t49702 = true := by
  decide +kernel
def t49701 : CertTree := (.conflictDup 1 3 9 11)
theorem t49701_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,7,0,6,9,3] [] [] t49701 = true := by
  decide +kernel
def t49700 : CertTree := (.branch false t85626 [(3,t85627),(5,t85628),(9,t85629)])
theorem t49700_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,7,9,6,0,3] [] [] t49700 = true := by
  dsimp only [t49700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85626_ok,t85627_ok,t85628_ok,t85629_ok]
  decide +kernel
def t49699 : CertTree := (.branch false t85622 [(3,t85623),(7,t85624),(9,t85625)])
theorem t49699_ok : checkTreeNode 12 85 10 [1,4,8,0,2,9,7,0,6,0,3] [] [] t49699 = true := by
  dsimp only [t49699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85622_ok,t85623_ok,t85624_ok,t85625_ok]
  decide +kernel
def t49698 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49698_ok : checkTreeNode 12 85 10 [1,4,8,9,2,0,7,0,6,0,3] [] [] t49698 = true := by
  decide +kernel
def t49697 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49697_ok : checkTreeNode 12 85 10 [1,4,8,0,2,0,7,0,6,0,3] [9] [] t49697 = true := by
  decide +kernel
def t49696 : CertTree := (.branch false t85617 [(2,t85618),(3,t85619),(6,t85620),(7,t85621)])
theorem t49696_ok : checkTreeNode 12 85 10 [1,4,0,0,2,7,0,0,6,8,3] [] [] t49696 = true := by
  dsimp only [t49696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85617_ok,t85618_ok,t85619_ok,t85620_ok,t85621_ok]
  decide +kernel
def t49695 : CertTree := (.branch false t85612 [(2,t85613),(3,t85614),(6,t85615),(9,t85616)])
theorem t49695_ok : checkTreeNode 12 85 10 [1,4,0,0,2,7,0,8,6,0,3] [] [] t49695 = true := by
  dsimp only [t49695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85612_ok,t85613_ok,t85614_ok,t85615_ok,t85616_ok]
  decide +kernel
def t49694 : CertTree := (.branch false t85607 [(3,t85608),(6,t85609),(7,t85610),(9,t85611)])
theorem t49694_ok : checkTreeNode 12 85 10 [1,4,8,0,2,7,0,0,6,0,3] [] [] t49694 = true := by
  dsimp only [t49694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85607_ok,t85608_ok,t85609_ok,t85610_ok,t85611_ok]
  decide +kernel
def t49693 : CertTree := (.branch false t85602 [(2,t85603),(5,t85604),(6,t85605),(7,t85606)])
theorem t49693_ok : checkTreeNode 12 85 10 [1,4,0,7,2,0,0,0,6,8,3] [] [] t49693 = true := by
  dsimp only [t49693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85602_ok,t85603_ok,t85604_ok,t85605_ok,t85606_ok]
  decide +kernel
def t49692 : CertTree := (.branch false t85597 [(2,t85598),(5,t85599),(6,t85600),(9,t85601)])
theorem t49692_ok : checkTreeNode 12 85 10 [1,4,0,7,2,0,0,8,6,0,3] [] [] t49692 = true := by
  dsimp only [t49692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85597_ok,t85598_ok,t85599_ok,t85600_ok,t85601_ok]
  decide +kernel
def t49691 : CertTree := (.branch false t85592 [(2,t85593),(5,t85594),(7,t85595),(9,t85596)])
theorem t49691_ok : checkTreeNode 12 85 10 [1,4,0,7,2,0,8,0,6,0,3] [] [] t49691 = true := by
  dsimp only [t49691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85592_ok,t85593_ok,t85594_ok,t85595_ok,t85596_ok]
  decide +kernel
def t49690 : CertTree := (.conflictDup 0 3 9 11)
theorem t49690_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,0,8,6,9,3] [] [] t49690 = true := by
  decide +kernel
def t49689 : CertTree := (.branch false t85588 [(3,t85589),(5,t85590),(9,t85591)])
theorem t49689_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,9,8,6,0,3] [] [] t49689 = true := by
  dsimp only [t49689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85588_ok,t85589_ok,t85590_ok,t85591_ok]
  decide +kernel
def t49688 : CertTree := (.conflictDup 1 3 4 6)
theorem t49688_ok : checkTreeNode 12 85 10 [1,4,7,0,2,9,0,8,6,0,3] [] [] t49688 = true := by
  decide +kernel
def t49687 : CertTree := (.conflictDup 1 3 3 5)
theorem t49687_ok : checkTreeNode 12 85 10 [1,4,7,9,2,0,0,8,6,0,3] [] [] t49687 = true := by
  decide +kernel
def t49686 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t49686_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,0,8,6,0,3] [9] [] t49686 = true := by
  decide +kernel
def t49685 : CertTree := (.conflictDup 0 3 9 11)
theorem t49685_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,8,0,6,9,3] [] [] t49685 = true := by
  decide +kernel
def t49684 : CertTree := (.branch false t85584 [(3,t85585),(5,t85586),(9,t85587)])
theorem t49684_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,8,9,6,0,3] [] [] t49684 = true := by
  dsimp only [t49684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85584_ok,t85585_ok,t85586_ok,t85587_ok]
  decide +kernel
def t49683 : CertTree := (.conflictDup 1 3 4 6)
theorem t49683_ok : checkTreeNode 12 85 10 [1,4,7,0,2,9,8,0,6,0,3] [] [] t49683 = true := by
  decide +kernel
def t49682 : CertTree := (.conflictDup 1 3 3 5)
theorem t49682_ok : checkTreeNode 12 85 10 [1,4,7,9,2,0,8,0,6,0,3] [] [] t49682 = true := by
  decide +kernel
def t49681 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49681_ok : checkTreeNode 12 85 10 [1,4,7,0,2,0,8,0,6,0,3] [9] [] t49681 = true := by
  decide +kernel
def t49680 : CertTree := (.conflictDup 0 3 9 11)
theorem t49680_ok : checkTreeNode 12 85 10 [1,4,7,0,2,8,0,0,6,9,3] [] [] t49680 = true := by
  decide +kernel
def t49679 : CertTree := (.dual 9999 [(769,p 0xb96a48b520992730939468c41852082902),(2308,p 0x16a50739c2108),(769,p 0xa52839ce)] [])
theorem t49679_ok : checkTreeNode 12 85 10 [1,4,7,0,2,8,0,9,6,0,3] [] [] t49679 = true := by
  decide +kernel
def t49678 : CertTree := (.dual 9998 [(714,p 0xb96a497290712830941478e41862083102),(2143,p 0xa5284210),(2857,p 0x5294)] [])
theorem t49678_ok : checkTreeNode 12 85 10 [1,4,7,0,2,8,9,0,6,0,3] [] [] t49678 = true := by
  decide +kernel
def t49677 : CertTree := (.conflictDup 1 3 3 5)
theorem t49677_ok : checkTreeNode 12 85 10 [1,4,7,9,2,8,0,0,6,0,3] [] [] t49677 = true := by
  decide +kernel
def t49676 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t49676_ok : checkTreeNode 12 85 10 [1,4,7,0,2,8,0,0,6,0,3] [9] [] t49676 = true := by
  decide +kernel
def t25721 : CertTree := (.branch false t49737 [(2,t49738),(3,t49739),(5,t49740),(6,t49741)])
theorem t25721_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,8,6,7,3] [] [] t25721 = true := by
  dsimp only [t25721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49737_ok,t49738_ok,t49739_ok,t49740_ok,t49741_ok]
  decide +kernel
def t25720 : CertTree := (.branch false t49732 [(2,t49733),(3,t49734),(5,t49735),(7,t49736)])
theorem t25720_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,8,0,6,7,3] [] [] t25720 = true := by
  dsimp only [t25720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49732_ok,t49733_ok,t49734_ok,t49735_ok,t49736_ok]
  decide +kernel
def t25719 : CertTree := (.conflictDup 4 6 9 11)
theorem t25719_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,0,0,6,7,3] [] [] t25719 = true := by
  decide +kernel
def t25718 : CertTree := (.conflictDup 3 5 9 11)
theorem t25718_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,0,0,6,7,3] [] [] t25718 = true := by
  decide +kernel
def t25717 : CertTree := (.conflictDup 0 3 8 10)
theorem t25717_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,0,0,6,7,3] [] [] t25717 = true := by
  decide +kernel
def t25716 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25716_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,0,6,7,3] [8] [] t25716 = true := by
  decide +kernel
def t25715 : CertTree := (.branch false t49727 [(2,t49728),(3,t49729),(5,t49730),(6,t49731)])
theorem t25715_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,7,6,8,3] [] [] t25715 = true := by
  dsimp only [t25715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49727_ok,t49728_ok,t49729_ok,t49730_ok,t49731_ok]
  decide +kernel
def t25714 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25714_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,8,7,6,0,3] [] [] t25714 = true := by
  decide +kernel
def t25713 : CertTree := (.branch false t49722 [(2,t49723),(3,t49724),(6,t49725),(9,t49726)])
theorem t25713_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,0,7,6,0,3] [] [] t25713 = true := by
  dsimp only [t25713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49722_ok,t49723_ok,t49724_ok,t49725_ok,t49726_ok]
  decide +kernel
def t25712 : CertTree := (.branch false t49717 [(2,t49718),(5,t49719),(6,t49720),(9,t49721)])
theorem t25712_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,0,7,6,0,3] [] [] t25712 = true := by
  dsimp only [t25712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49717_ok,t49718_ok,t49719_ok,t49720_ok,t49721_ok]
  decide +kernel
def t25711 : CertTree := (.conflictDup 0 3 7 9)
theorem t25711_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,0,7,6,0,3] [] [] t25711 = true := by
  decide +kernel
def t25710 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t25710_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,0,7,6,0,3] [8] [] t25710 = true := by
  decide +kernel
def t25709 : CertTree := (.branch false t49712 [(2,t49713),(3,t49714),(5,t49715),(7,t49716)])
theorem t25709_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,0,6,8,3] [] [] t25709 = true := by
  dsimp only [t25709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49712_ok,t49713_ok,t49714_ok,t49715_ok,t49716_ok]
  decide +kernel
def t25708 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25708_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,8,6,0,3] [] [] t25708 = true := by
  decide +kernel
def t25707 : CertTree := (.branch false t49707 [(2,t49708),(3,t49709),(7,t49710),(9,t49711)])
theorem t25707_ok : checkTreeNode 12 85 9 [1,4,0,0,2,8,7,0,6,0,3] [] [] t25707 = true := by
  dsimp only [t25707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49707_ok,t49708_ok,t49709_ok,t49710_ok,t49711_ok]
  decide +kernel
def t25706 : CertTree := (.branch false t49702 [(2,t49703),(5,t49704),(7,t49705),(9,t49706)])
theorem t25706_ok : checkTreeNode 12 85 9 [1,4,0,8,2,0,7,0,6,0,3] [] [] t25706 = true := by
  dsimp only [t25706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49702_ok,t49703_ok,t49704_ok,t49705_ok,t49706_ok]
  decide +kernel
def t25705 : CertTree := (.branch false t49697 [(3,t49698),(5,t49699),(7,t49700),(9,t49701)])
theorem t25705_ok : checkTreeNode 12 85 9 [1,4,8,0,2,0,7,0,6,0,3] [] [] t25705 = true := by
  dsimp only [t25705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49697_ok,t49698_ok,t49699_ok,t49700_ok,t49701_ok]
  decide +kernel
def t25704 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25704_ok : checkTreeNode 12 85 9 [1,4,0,0,2,0,7,0,6,0,3] [8] [] t25704 = true := by
  decide +kernel
def t25703 : CertTree := (.advance 4 6 t49696)
theorem t25703_ok : checkTreeNode 12 85 9 [1,4,0,0,2,7,0,0,6,8,3] [] [] t25703 = true := by
  dsimp only [t25703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49696_ok]
  decide +kernel
def t25702 : CertTree := (.advance 4 6 t49695)
theorem t25702_ok : checkTreeNode 12 85 9 [1,4,0,0,2,7,0,8,6,0,3] [] [] t25702 = true := by
  dsimp only [t25702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49695_ok]
  decide +kernel
def t25701 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t25701_ok : checkTreeNode 12 85 9 [1,4,0,0,2,7,8,0,6,0,3] [] [] t25701 = true := by
  decide +kernel
def t25700 : CertTree := (.dual 9998 [(833,p 0x172d492e992730839439c834618830c2),(2500,p 0x2d4a2239ce)] [])
theorem t25700_ok : checkTreeNode 12 85 9 [1,4,0,8,2,7,0,0,6,0,3] [] [] t25700 = true := by
  decide +kernel
def t25699 : CertTree := (.advance 4 6 t49694)
theorem t25699_ok : checkTreeNode 12 85 9 [1,4,8,0,2,7,0,0,6,0,3] [] [] t25699 = true := by
  dsimp only [t25699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49694_ok]
  decide +kernel
def t25698 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t25698_ok : checkTreeNode 12 85 9 [1,4,0,0,2,7,0,0,6,0,3] [8] [] t25698 = true := by
  decide +kernel
def t25697 : CertTree := (.advance 3 5 t49693)
theorem t25697_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,0,0,6,8,3] [] [] t25697 = true := by
  dsimp only [t25697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49693_ok]
  decide +kernel
def t25696 : CertTree := (.advance 3 5 t49692)
theorem t25696_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,0,8,6,0,3] [] [] t25696 = true := by
  dsimp only [t25696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49692_ok]
  decide +kernel
def t25695 : CertTree := (.advance 3 5 t49691)
theorem t25695_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,8,0,6,0,3] [] [] t25695 = true := by
  dsimp only [t25695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49691_ok]
  decide +kernel
def t25694 : CertTree := (.dual 9998 [(833,p 0x172d492e992730839439c834618830c2),(2500,p 0x2d4a2239ce)] [])
theorem t25694_ok : checkTreeNode 12 85 9 [1,4,0,7,2,8,0,0,6,0,3] [] [] t25694 = true := by
  decide +kernel
def t25693 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t25693_ok : checkTreeNode 12 85 9 [1,4,8,7,2,0,0,0,6,0,3] [] [] t25693 = true := by
  decide +kernel
def t25692 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t25692_ok : checkTreeNode 12 85 9 [1,4,0,7,2,0,0,0,6,0,3] [8] [] t25692 = true := by
  decide +kernel
def t25691 : CertTree := (.conflictDup 1 3 9 11)
theorem t25691_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,0,0,6,8,3] [] [] t25691 = true := by
  decide +kernel
def t25690 : CertTree := (.branch false t49686 [(3,t49687),(5,t49688),(6,t49689),(9,t49690)])
theorem t25690_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,0,8,6,0,3] [] [] t25690 = true := by
  dsimp only [t25690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49686_ok,t49687_ok,t49688_ok,t49689_ok,t49690_ok]
  decide +kernel
def t25689 : CertTree := (.branch false t49681 [(3,t49682),(5,t49683),(7,t49684),(9,t49685)])
theorem t25689_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,8,0,6,0,3] [] [] t25689 = true := by
  dsimp only [t25689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49681_ok,t49682_ok,t49683_ok,t49684_ok,t49685_ok]
  decide +kernel
def t25688 : CertTree := (.branch false t49676 [(3,t49677),(6,t49678),(7,t49679),(9,t49680)])
theorem t25688_ok : checkTreeNode 12 85 9 [1,4,7,0,2,8,0,0,6,0,3] [] [] t25688 = true := by
  dsimp only [t25688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49676_ok,t49677_ok,t49678_ok,t49679_ok,t49680_ok]
  decide +kernel
def t25687 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t25687_ok : checkTreeNode 12 85 9 [1,4,7,8,2,0,0,0,6,0,3] [] [] t25687 = true := by
  decide +kernel
def t25686 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t25686_ok : checkTreeNode 12 85 9 [1,4,7,0,2,0,0,0,6,0,3] [8] [] t25686 = true := by
  decide +kernel
def t12622 : CertTree := (.branch false t25716 [(2,t25717),(3,t25718),(5,t25719),(6,t25720),(7,t25721)])
theorem t12622_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,0,6,7,3] [] [] t12622 = true := by
  dsimp only [t12622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25716_ok,t25717_ok,t25718_ok,t25719_ok,t25720_ok,t25721_ok]
  decide +kernel
def t12621 : CertTree := (.branch false t25710 [(2,t25711),(3,t25712),(5,t25713),(6,t25714),(9,t25715)])
theorem t12621_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,7,6,0,3] [] [] t12621 = true := by
  dsimp only [t12621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25710_ok,t25711_ok,t25712_ok,t25713_ok,t25714_ok,t25715_ok]
  decide +kernel
def t12620 : CertTree := (.branch false t25704 [(2,t25705),(3,t25706),(5,t25707),(7,t25708),(9,t25709)])
theorem t12620_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,7,0,6,0,3] [] [] t12620 = true := by
  dsimp only [t12620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25704_ok,t25705_ok,t25706_ok,t25707_ok,t25708_ok,t25709_ok]
  decide +kernel
def t12619 : CertTree := (.branch false t25698 [(2,t25699),(3,t25700),(6,t25701),(7,t25702),(9,t25703)])
theorem t12619_ok : checkTreeNode 12 85 8 [1,4,0,0,2,7,0,0,6,0,3] [] [] t12619 = true := by
  dsimp only [t12619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25698_ok,t25699_ok,t25700_ok,t25701_ok,t25702_ok,t25703_ok]
  decide +kernel
def t12618 : CertTree := (.branch false t25692 [(2,t25693),(5,t25694),(6,t25695),(7,t25696),(9,t25697)])
theorem t12618_ok : checkTreeNode 12 85 8 [1,4,0,7,2,0,0,0,6,0,3] [] [] t12618 = true := by
  dsimp only [t12618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25692_ok,t25693_ok,t25694_ok,t25695_ok,t25696_ok,t25697_ok]
  decide +kernel
def t12617 : CertTree := (.branch false t25686 [(3,t25687),(5,t25688),(6,t25689),(7,t25690),(9,t25691)])
theorem t12617_ok : checkTreeNode 12 85 8 [1,4,7,0,2,0,0,0,6,0,3] [] [] t12617 = true := by
  dsimp only [t12617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25686_ok,t25687_ok,t25688_ok,t25689_ok,t25690_ok,t25691_ok]
  decide +kernel
def t12616 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t12616_ok : checkTreeNode 12 85 8 [1,4,0,0,2,0,0,0,6,0,3] [7] [] t12616 = true := by
  decide +kernel
def t5598 : CertTree := (.dual 9999 [(357,p 0x5d75d324e62268c41862083102),(714,p 0x5d74d120e61a48841842082102),(715,p 0x175533c73986922106),(714,p 0x5d34cf1ce61a2108),(714,p 0x5d344f1ce61a2108),(357,p 0x4210)] [])
theorem t5598_ok : checkTreeNode 12 85 7 [1,3,6,0,0,2,0,0,0,0,5] [] [] t5598 = true := by
  decide +kernel
def t5597 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t5597_ok : checkTreeNode 12 85 7 [1,3,0,0,0,2,0,0,0,0,5] [6] [] t5597 = true := by
  decide +kernel
def t5430 : CertTree := (.branch false t12616 [(2,t12617),(3,t12618),(5,t12619),(6,t12620),(7,t12621),(9,t12622)])
theorem t5430_ok : checkTreeNode 12 85 7 [1,4,0,0,2,0,0,0,6,0,3] [] [] t5430 = true := by
  dsimp only [t5430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12616_ok,t12617_ok,t12618_ok,t12619_ok,t12620_ok,t12621_ok,t12622_ok]
  decide +kernel
end Pure12L85
