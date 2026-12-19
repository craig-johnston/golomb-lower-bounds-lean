import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207560 : CertTree := (.conflictDup 4 6 7 9)
theorem t207560_ok : checkTreeNode 12 85 15 [4,1,0,10,12,8,3,14,6,7,2] [] [] t207560 = true := by
  decide +kernel
def t207559 : CertTree := (.conflictDup 1 3 8 11)
theorem t207559_ok : checkTreeNode 12 85 15 [4,1,14,10,12,8,3,0,6,7,2] [] [] t207559 = true := by
  decide +kernel
def t207558 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207558_ok : checkTreeNode 12 85 15 [4,1,0,10,12,8,3,0,6,7,2] [14] [] t207558 = true := by
  decide +kernel
def t200631 : CertTree := (.branch false t207558 [(2,t207559),(7,t207560)])
theorem t200631_ok : checkTreeNode 12 85 14 [4,1,0,10,12,8,3,0,6,7,2] [] [] t200631 = true := by
  dsimp only [t200631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207558_ok,t207559_ok,t207560_ok]
  decide +kernel
def t200630 : CertTree := (.conflictDup 3 7 7 11)
theorem t200630_ok : checkTreeNode 12 85 14 [4,1,0,8,12,7,3,13,6,9,2] [] [] t200630 = true := by
  decide +kernel
def t200629 : CertTree := (.conflictDup 1 4 4 7)
theorem t200629_ok : checkTreeNode 12 85 14 [4,1,13,8,12,7,3,0,6,9,2] [] [] t200629 = true := by
  decide +kernel
def t200628 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200628_ok : checkTreeNode 12 85 14 [4,1,0,8,12,7,3,0,6,9,2] [13] [] t200628 = true := by
  decide +kernel
def t200627 : CertTree := (.conflictDup 6 8 8 11)
theorem t200627_ok : checkTreeNode 12 85 14 [4,1,0,7,11,9,3,13,6,8,2] [] [] t200627 = true := by
  decide +kernel
def t200626 : CertTree := (.conflictDup 1 3 8 10)
theorem t200626_ok : checkTreeNode 12 85 14 [4,1,13,7,11,9,3,0,6,8,2] [] [] t200626 = true := by
  decide +kernel
def t200625 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200625_ok : checkTreeNode 12 85 14 [4,1,0,7,11,9,3,0,6,8,2] [13] [] t200625 = true := by
  decide +kernel
def t184486 : CertTree := (.conflictDup 6 8 8 11)
theorem t184486_ok : checkTreeNode 12 85 13 [4,1,0,10,0,8,3,12,6,7,2] [] [] t184486 = true := by
  decide +kernel
def t184485 : CertTree := (.advance 8 10 t200631)
theorem t184485_ok : checkTreeNode 12 85 13 [4,1,0,10,12,8,3,0,6,7,2] [] [] t184485 = true := by
  dsimp only [t184485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200631_ok]
  decide +kernel
def t184484 : CertTree := (.conflictDup 1 3 8 10)
theorem t184484_ok : checkTreeNode 12 85 13 [4,1,12,10,0,8,3,0,6,7,2] [] [] t184484 = true := by
  decide +kernel
def t184483 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184483_ok : checkTreeNode 12 85 13 [4,1,0,10,0,8,3,0,6,7,2] [12] [] t184483 = true := by
  decide +kernel
def t184482 : CertTree := (.conflictDup 6 8 8 11)
theorem t184482_ok : checkTreeNode 12 85 13 [4,1,0,10,8,11,3,12,6,7,2] [] [] t184482 = true := by
  decide +kernel
def t184481 : CertTree := (.conflictDup 1 3 8 10)
theorem t184481_ok : checkTreeNode 12 85 13 [4,1,12,10,8,11,3,0,6,7,2] [] [] t184481 = true := by
  decide +kernel
def t184480 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184480_ok : checkTreeNode 12 85 13 [4,1,0,10,8,11,3,0,6,7,2] [12] [] t184480 = true := by
  decide +kernel
def t184479 : CertTree := (.conflictDup 6 8 8 11)
theorem t184479_ok : checkTreeNode 12 85 13 [4,1,0,8,10,11,3,12,6,7,2] [] [] t184479 = true := by
  decide +kernel
def t184478 : CertTree := (.conflictDup 1 3 8 10)
theorem t184478_ok : checkTreeNode 12 85 13 [4,1,12,8,10,11,3,0,6,7,2] [] [] t184478 = true := by
  decide +kernel
def t184477 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184477_ok : checkTreeNode 12 85 13 [4,1,0,8,10,11,3,0,6,7,2] [12] [] t184477 = true := by
  decide +kernel
def t184476 : CertTree := (.conflictDup 6 8 8 10)
theorem t184476_ok : checkTreeNode 12 85 13 [4,1,0,8,0,7,3,12,6,9,2] [] [] t184476 = true := by
  decide +kernel
def t184475 : CertTree := (.branch false t200628 [(2,t200629),(7,t200630)])
theorem t184475_ok : checkTreeNode 12 85 13 [4,1,0,8,12,7,3,0,6,9,2] [] [] t184475 = true := by
  dsimp only [t184475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200628_ok,t200629_ok,t200630_ok]
  decide +kernel
def t184474 : CertTree := (.conflictDup 0 3 8 11)
theorem t184474_ok : checkTreeNode 12 85 13 [4,1,12,8,0,7,3,0,6,9,2] [] [] t184474 = true := by
  decide +kernel
def t184473 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184473_ok : checkTreeNode 12 85 13 [4,1,0,8,0,7,3,0,6,9,2] [12] [] t184473 = true := by
  decide +kernel
def t184472 : CertTree := (.branch false t200625 [(2,t200626),(7,t200627)])
theorem t184472_ok : checkTreeNode 12 85 13 [4,1,0,7,11,9,3,0,6,8,2] [] [] t184472 = true := by
  dsimp only [t184472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200625_ok,t200626_ok,t200627_ok]
  decide +kernel
def t155008 : CertTree := (.branch false t184483 [(2,t184484),(4,t184485),(7,t184486)])
theorem t155008_ok : checkTreeNode 12 85 12 [4,1,0,10,0,8,3,0,6,7,2] [] [] t155008 = true := by
  dsimp only [t155008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184483_ok,t184484_ok,t184485_ok,t184486_ok]
  decide +kernel
def t155007 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t155007_ok : checkTreeNode 12 85 12 [4,1,0,10,8,0,3,11,6,7,2] [] [] t155007 = true := by
  decide +kernel
def t155006 : CertTree := (.branch false t184480 [(2,t184481),(7,t184482)])
theorem t155006_ok : checkTreeNode 12 85 12 [4,1,0,10,8,11,3,0,6,7,2] [] [] t155006 = true := by
  dsimp only [t155006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184480_ok,t184481_ok,t184482_ok]
  decide +kernel
def t155005 : CertTree := (.dual 10 [(1,p 0x1325071e398a),(2,p 0x1321071e318a)] [])
theorem t155005_ok : checkTreeNode 12 85 12 [4,1,11,10,8,0,3,0,6,7,2] [] [] t155005 = true := by
  decide +kernel
def t155004 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155004_ok : checkTreeNode 12 85 12 [4,1,0,10,8,0,3,0,6,7,2] [11] [] t155004 = true := by
  decide +kernel
def t155003 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t155003_ok : checkTreeNode 12 85 12 [4,1,0,8,10,0,3,11,6,7,2] [] [] t155003 = true := by
  decide +kernel
def t155002 : CertTree := (.branch false t184477 [(2,t184478),(7,t184479)])
theorem t155002_ok : checkTreeNode 12 85 12 [4,1,0,8,10,11,3,0,6,7,2] [] [] t155002 = true := by
  dsimp only [t155002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184477_ok,t184478_ok,t184479_ok]
  decide +kernel
def t155001 : CertTree := (.dual 10000 [(3333,p 0x4c841c398c),(3334,p 0x318c)] [])
theorem t155001_ok : checkTreeNode 12 85 12 [4,1,11,8,10,0,3,0,6,7,2] [] [] t155001 = true := by
  decide +kernel
def t155000 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155000_ok : checkTreeNode 12 85 12 [4,1,0,8,10,0,3,0,6,7,2] [11] [] t155000 = true := by
  decide +kernel
def t154999 : CertTree := (.branch false t184473 [(2,t184474),(4,t184475),(7,t184476)])
theorem t154999_ok : checkTreeNode 12 85 12 [4,1,0,8,0,7,3,0,6,9,2] [] [] t154999 = true := by
  dsimp only [t154999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184473_ok,t184474_ok,t184475_ok,t184476_ok]
  decide +kernel
def t154998 : CertTree := (.conflictDup 6 8 8 10)
theorem t154998_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,3,11,6,8,2] [] [] t154998 = true := by
  decide +kernel
def t154997 : CertTree := (.advance 5 7 t184472)
theorem t154997_ok : checkTreeNode 12 85 12 [4,1,0,7,11,9,3,0,6,8,2] [] [] t154997 = true := by
  dsimp only [t154997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184472_ok]
  decide +kernel
def t154996 : CertTree := (.conflictDup 0 3 8 11)
theorem t154996_ok : checkTreeNode 12 85 12 [4,1,11,7,0,9,3,0,6,8,2] [] [] t154996 = true := by
  decide +kernel
def t154995 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154995_ok : checkTreeNode 12 85 12 [4,1,0,7,0,9,3,0,6,8,2] [11] [] t154995 = true := by
  decide +kernel
def t115000 : CertTree := (.conflictDup 6 8 8 10)
theorem t115000_ok : checkTreeNode 12 85 11 [4,1,0,0,0,8,3,10,6,7,2] [] [] t115000 = true := by
  decide +kernel
def t114999 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t114999_ok : checkTreeNode 12 85 11 [4,1,0,0,10,8,3,0,6,7,2] [] [] t114999 = true := by
  decide +kernel
def t114998 : CertTree := (.advance 5 7 t155008)
theorem t114998_ok : checkTreeNode 12 85 11 [4,1,0,10,0,8,3,0,6,7,2] [] [] t114998 = true := by
  dsimp only [t114998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155008_ok]
  decide +kernel
def t114997 : CertTree := (.conflictDup 0 3 8 11)
theorem t114997_ok : checkTreeNode 12 85 11 [4,1,10,0,0,8,3,0,6,7,2] [] [] t114997 = true := by
  decide +kernel
def t114996 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t114996_ok : checkTreeNode 12 85 11 [4,1,0,0,0,8,3,0,6,7,2] [10] [] t114996 = true := by
  decide +kernel
def t114995 : CertTree := (.conflictDup 6 8 8 10)
theorem t114995_ok : checkTreeNode 12 85 11 [4,1,0,0,8,0,3,10,6,7,2] [] [] t114995 = true := by
  decide +kernel
def t114994 : CertTree := (.conflictDup 5 7 8 10)
theorem t114994_ok : checkTreeNode 12 85 11 [4,1,0,0,8,10,3,0,6,7,2] [] [] t114994 = true := by
  decide +kernel
def t114993 : CertTree := (.branch false t155004 [(2,t155005),(5,t155006),(7,t155007)])
theorem t114993_ok : checkTreeNode 12 85 11 [4,1,0,10,8,0,3,0,6,7,2] [] [] t114993 = true := by
  dsimp only [t114993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155004_ok,t155005_ok,t155006_ok,t155007_ok]
  decide +kernel
def t114992 : CertTree := (.conflictDup 0 3 8 11)
theorem t114992_ok : checkTreeNode 12 85 11 [4,1,10,0,8,0,3,0,6,7,2] [] [] t114992 = true := by
  decide +kernel
def t114991 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114991_ok : checkTreeNode 12 85 11 [4,1,0,0,8,0,3,0,6,7,2] [10] [] t114991 = true := by
  decide +kernel
def t114990 : CertTree := (.conflictDup 6 8 8 10)
theorem t114990_ok : checkTreeNode 12 85 11 [4,1,0,8,0,0,3,10,6,7,2] [] [] t114990 = true := by
  decide +kernel
def t114989 : CertTree := (.conflictDup 5 7 8 10)
theorem t114989_ok : checkTreeNode 12 85 11 [4,1,0,8,0,10,3,0,6,7,2] [] [] t114989 = true := by
  decide +kernel
def t114988 : CertTree := (.branch false t155000 [(2,t155001),(5,t155002),(7,t155003)])
theorem t114988_ok : checkTreeNode 12 85 11 [4,1,0,8,10,0,3,0,6,7,2] [] [] t114988 = true := by
  dsimp only [t114988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155000_ok,t155001_ok,t155002_ok,t155003_ok]
  decide +kernel
def t114987 : CertTree := (.conflictDup 0 3 8 11)
theorem t114987_ok : checkTreeNode 12 85 11 [4,1,10,8,0,0,3,0,6,7,2] [] [] t114987 = true := by
  decide +kernel
def t114986 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t114986_ok : checkTreeNode 12 85 11 [4,1,0,8,0,0,3,0,6,7,2] [10] [] t114986 = true := by
  decide +kernel
def t114985 : CertTree := (.advance 9 11 t154999)
theorem t114985_ok : checkTreeNode 12 85 11 [4,1,0,8,0,7,3,0,6,9,2] [] [] t114985 = true := by
  dsimp only [t114985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154999_ok]
  decide +kernel
def t114984 : CertTree := (.conflictDup 4 7 8 11)
theorem t114984_ok : checkTreeNode 12 85 11 [4,1,0,9,7,8,3,0,6,10,2] [] [] t114984 = true := by
  decide +kernel
def t114983 : CertTree := (.conflictDup 3 5 7 9)
theorem t114983_ok : checkTreeNode 12 85 11 [4,1,0,9,7,8,3,10,6,0,2] [] [] t114983 = true := by
  decide +kernel
def t114982 : CertTree := (.conflictDup 1 3 5 7)
theorem t114982_ok : checkTreeNode 12 85 11 [4,1,10,9,7,8,3,0,6,0,2] [] [] t114982 = true := by
  decide +kernel
def t114981 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t114981_ok : checkTreeNode 12 85 11 [4,1,0,9,7,8,3,0,6,0,2] [10] [] t114981 = true := by
  decide +kernel
def t114980 : CertTree := (.conflictDup 5 7 9 11)
theorem t114980_ok : checkTreeNode 12 85 11 [4,1,0,8,7,9,3,0,6,10,2] [] [] t114980 = true := by
  decide +kernel
def t114979 : CertTree := (.conflictDup 4 6 7 9)
theorem t114979_ok : checkTreeNode 12 85 11 [4,1,0,8,7,9,3,10,6,0,2] [] [] t114979 = true := by
  decide +kernel
def t114978 : CertTree := (.conflictDup 1 4 4 7)
theorem t114978_ok : checkTreeNode 12 85 11 [4,1,10,8,7,9,3,0,6,0,2] [] [] t114978 = true := by
  decide +kernel
def t114977 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t114977_ok : checkTreeNode 12 85 11 [4,1,0,8,7,9,3,0,6,0,2] [10] [] t114977 = true := by
  decide +kernel
def t114976 : CertTree := (.branch false t154995 [(2,t154996),(4,t154997),(7,t154998)])
theorem t114976_ok : checkTreeNode 12 85 11 [4,1,0,7,0,9,3,0,6,8,2] [] [] t114976 = true := by
  dsimp only [t114976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154995_ok,t154996_ok,t154997_ok,t154998_ok]
  decide +kernel
def t114975 : CertTree := (.conflictDup 3 5 8 10)
theorem t114975_ok : checkTreeNode 12 85 11 [4,1,0,7,9,8,3,0,6,10,2] [] [] t114975 = true := by
  decide +kernel
def t114974 : CertTree := (.conflictDup 3 5 7 9)
theorem t114974_ok : checkTreeNode 12 85 11 [4,1,0,7,9,8,3,10,6,0,2] [] [] t114974 = true := by
  decide +kernel
def t114973 : CertTree := (.conflictDup 1 3 5 7)
theorem t114973_ok : checkTreeNode 12 85 11 [4,1,10,7,9,8,3,0,6,0,2] [] [] t114973 = true := by
  decide +kernel
def t114972 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t114972_ok : checkTreeNode 12 85 11 [4,1,0,7,9,8,3,0,6,0,2] [10] [] t114972 = true := by
  decide +kernel
def t114971 : CertTree := (.conflictDup 5 7 9 11)
theorem t114971_ok : checkTreeNode 12 85 11 [4,1,0,7,8,9,3,0,6,10,2] [] [] t114971 = true := by
  decide +kernel
def t114970 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t114970_ok : checkTreeNode 12 85 11 [4,1,0,7,8,9,3,10,6,0,2] [] [] t114970 = true := by
  decide +kernel
def t114969 : CertTree := (.conflictDup 2 4 4 6)
theorem t114969_ok : checkTreeNode 12 85 11 [4,1,10,7,8,9,3,0,6,0,2] [] [] t114969 = true := by
  decide +kernel
def t114968 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t114968_ok : checkTreeNode 12 85 11 [4,1,0,7,8,9,3,0,6,0,2] [10] [] t114968 = true := by
  decide +kernel
def t75806 : CertTree := (.branch false t114996 [(2,t114997),(3,t114998),(4,t114999),(7,t115000)])
theorem t75806_ok : checkTreeNode 12 85 10 [4,1,0,0,0,8,3,0,6,7,2] [] [] t75806 = true := by
  dsimp only [t75806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114996_ok,t114997_ok,t114998_ok,t114999_ok,t115000_ok]
  decide +kernel
def t75805 : CertTree := (.branch false t114991 [(2,t114992),(3,t114993),(5,t114994),(7,t114995)])
theorem t75805_ok : checkTreeNode 12 85 10 [4,1,0,0,8,0,3,0,6,7,2] [] [] t75805 = true := by
  dsimp only [t75805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114991_ok,t114992_ok,t114993_ok,t114994_ok,t114995_ok]
  decide +kernel
def t75804 : CertTree := (.branch false t114986 [(2,t114987),(4,t114988),(5,t114989),(7,t114990)])
theorem t75804_ok : checkTreeNode 12 85 10 [4,1,0,8,0,0,3,0,6,7,2] [] [] t75804 = true := by
  dsimp only [t75804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114986_ok,t114987_ok,t114988_ok,t114989_ok,t114990_ok]
  decide +kernel
def t75803 : CertTree := (.conflictDup 4 6 8 10)
theorem t75803_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,3,0,6,9,2] [] [] t75803 = true := by
  decide +kernel
def t75802 : CertTree := (.conflictDup 4 6 7 9)
theorem t75802_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,3,9,6,0,2] [] [] t75802 = true := by
  decide +kernel
def t75801 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75801_ok : checkTreeNode 12 85 10 [4,1,0,9,8,7,3,0,6,0,2] [] [] t75801 = true := by
  decide +kernel
def t75800 : CertTree := (.conflictDup 1 3 5 7)
theorem t75800_ok : checkTreeNode 12 85 10 [4,1,9,0,8,7,3,0,6,0,2] [] [] t75800 = true := by
  decide +kernel
def t75799 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t75799_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,3,0,6,0,2] [9] [] t75799 = true := by
  decide +kernel
def t75798 : CertTree := (.advance 5 7 t114985)
theorem t75798_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,3,0,6,9,2] [] [] t75798 = true := by
  dsimp only [t75798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114985_ok]
  decide +kernel
def t75797 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75797_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,3,9,6,0,2] [] [] t75797 = true := by
  decide +kernel
def t75796 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75796_ok : checkTreeNode 12 85 10 [4,1,0,8,9,7,3,0,6,0,2] [] [] t75796 = true := by
  decide +kernel
def t75795 : CertTree := (.conflictDup 1 3 5 7)
theorem t75795_ok : checkTreeNode 12 85 10 [4,1,9,8,0,7,3,0,6,0,2] [] [] t75795 = true := by
  decide +kernel
def t75794 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75794_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,3,0,6,0,2] [9] [] t75794 = true := by
  decide +kernel
def t75793 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75793_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,3,9,6,8,2] [] [] t75793 = true := by
  decide +kernel
def t75792 : CertTree := (.conflictDup 4 6 8 11)
theorem t75792_ok : checkTreeNode 12 85 10 [4,1,0,0,7,9,3,0,6,8,2] [] [] t75792 = true := by
  decide +kernel
def t75791 : CertTree := (.conflictDup 3 5 8 11)
theorem t75791_ok : checkTreeNode 12 85 10 [4,1,0,9,7,0,3,0,6,8,2] [] [] t75791 = true := by
  decide +kernel
def t75790 : CertTree := (.conflictDup 1 3 9 11)
theorem t75790_ok : checkTreeNode 12 85 10 [4,1,9,0,7,0,3,0,6,8,2] [] [] t75790 = true := by
  decide +kernel
def t75789 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75789_ok : checkTreeNode 12 85 10 [4,1,0,0,7,0,3,0,6,8,2] [9] [] t75789 = true := by
  decide +kernel
def t75788 : CertTree := (.conflictDup 5 7 9 11)
theorem t75788_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,3,0,6,9,2] [] [] t75788 = true := by
  decide +kernel
def t75787 : CertTree := (.conflictDup 4 6 7 9)
theorem t75787_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,3,9,6,0,2] [] [] t75787 = true := by
  decide +kernel
def t75786 : CertTree := (.branch false t114981 [(2,t114982),(7,t114983),(9,t114984)])
theorem t75786_ok : checkTreeNode 12 85 10 [4,1,0,9,7,8,3,0,6,0,2] [] [] t75786 = true := by
  dsimp only [t75786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114981_ok,t114982_ok,t114983_ok,t114984_ok]
  decide +kernel
def t75785 : CertTree := (.dual 11 [(2,p 0x5cb524992838841858841842082102),(1,p 0xb94a4884202108)] [])
theorem t75785_ok : checkTreeNode 12 85 10 [4,1,9,0,7,8,3,0,6,0,2] [] [] t75785 = true := by
  decide +kernel
def t75784 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t75784_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,3,0,6,0,2] [9] [] t75784 = true := by
  decide +kernel
def t75783 : CertTree := (.conflictDup 3 5 8 10)
theorem t75783_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,3,0,6,9,2] [] [] t75783 = true := by
  decide +kernel
def t75782 : CertTree := (.conflictDup 3 5 7 9)
theorem t75782_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,3,9,6,0,2] [] [] t75782 = true := by
  decide +kernel
def t75781 : CertTree := (.branch false t114977 [(2,t114978),(7,t114979),(9,t114980)])
theorem t75781_ok : checkTreeNode 12 85 10 [4,1,0,8,7,9,3,0,6,0,2] [] [] t75781 = true := by
  dsimp only [t75781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114977_ok,t114978_ok,t114979_ok,t114980_ok]
  decide +kernel
def t75780 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t75780_ok : checkTreeNode 12 85 10 [4,1,9,8,7,0,3,0,6,0,2] [] [] t75780 = true := by
  decide +kernel
def t75779 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75779_ok : checkTreeNode 12 85 10 [4,1,0,8,7,0,3,0,6,0,2] [9] [] t75779 = true := by
  decide +kernel
def t75778 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t75778_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,3,9,6,8,2] [] [] t75778 = true := by
  decide +kernel
def t75777 : CertTree := (.advance 9 11 t114976)
theorem t75777_ok : checkTreeNode 12 85 10 [4,1,0,7,0,9,3,0,6,8,2] [] [] t75777 = true := by
  dsimp only [t75777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114976_ok]
  decide +kernel
def t75776 : CertTree := (.conflictDup 3 5 8 11)
theorem t75776_ok : checkTreeNode 12 85 10 [4,1,0,7,9,0,3,0,6,8,2] [] [] t75776 = true := by
  decide +kernel
def t75775 : CertTree := (.conflictDup 1 3 9 11)
theorem t75775_ok : checkTreeNode 12 85 10 [4,1,9,7,0,0,3,0,6,8,2] [] [] t75775 = true := by
  decide +kernel
def t75774 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t75774_ok : checkTreeNode 12 85 10 [4,1,0,7,0,0,3,0,6,8,2] [9] [] t75774 = true := by
  decide +kernel
def t75773 : CertTree := (.conflictDup 5 7 9 11)
theorem t75773_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,3,0,6,9,2] [] [] t75773 = true := by
  decide +kernel
def t75772 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75772_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,3,9,6,0,2] [] [] t75772 = true := by
  decide +kernel
def t75771 : CertTree := (.branch false t114972 [(2,t114973),(7,t114974),(9,t114975)])
theorem t75771_ok : checkTreeNode 12 85 10 [4,1,0,7,9,8,3,0,6,0,2] [] [] t75771 = true := by
  dsimp only [t75771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114972_ok,t114973_ok,t114974_ok,t114975_ok]
  decide +kernel
def t75770 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t75770_ok : checkTreeNode 12 85 10 [4,1,9,7,0,8,3,0,6,0,2] [] [] t75770 = true := by
  decide +kernel
def t75769 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75769_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,3,0,6,0,2] [9] [] t75769 = true := by
  decide +kernel
def t75768 : CertTree := (.conflictDup 3 5 8 10)
theorem t75768_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,3,0,6,9,2] [] [] t75768 = true := by
  decide +kernel
def t75767 : CertTree := (.conflictDup 3 5 7 9)
theorem t75767_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,3,9,6,0,2] [] [] t75767 = true := by
  decide +kernel
def t75766 : CertTree := (.branch false t114968 [(2,t114969),(7,t114970),(9,t114971)])
theorem t75766_ok : checkTreeNode 12 85 10 [4,1,0,7,8,9,3,0,6,0,2] [] [] t75766 = true := by
  dsimp only [t75766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114968_ok,t114969_ok,t114970_ok,t114971_ok]
  decide +kernel
def t75765 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t75765_ok : checkTreeNode 12 85 10 [4,1,9,7,8,0,3,0,6,0,2] [] [] t75765 = true := by
  decide +kernel
def t75764 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75764_ok : checkTreeNode 12 85 10 [4,1,0,7,8,0,3,0,6,0,2] [9] [] t75764 = true := by
  decide +kernel
def t40866 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t40866_ok : checkTreeNode 12 85 9 [4,1,0,0,0,0,3,8,6,7,2] [] [] t40866 = true := by
  decide +kernel
def t40865 : CertTree := (.advance 9 11 t75806)
theorem t40865_ok : checkTreeNode 12 85 9 [4,1,0,0,0,8,3,0,6,7,2] [] [] t40865 = true := by
  dsimp only [t40865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75806_ok]
  decide +kernel
def t40864 : CertTree := (.advance 9 11 t75805)
theorem t40864_ok : checkTreeNode 12 85 9 [4,1,0,0,8,0,3,0,6,7,2] [] [] t40864 = true := by
  dsimp only [t40864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75805_ok]
  decide +kernel
def t40863 : CertTree := (.advance 9 11 t75804)
theorem t40863_ok : checkTreeNode 12 85 9 [4,1,0,8,0,0,3,0,6,7,2] [] [] t40863 = true := by
  dsimp only [t40863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75804_ok]
  decide +kernel
def t40862 : CertTree := (.conflictDup 1 3 9 11)
theorem t40862_ok : checkTreeNode 12 85 9 [4,1,8,0,0,0,3,0,6,7,2] [] [] t40862 = true := by
  decide +kernel
def t40861 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t40861_ok : checkTreeNode 12 85 9 [4,1,0,0,0,0,3,0,6,7,2] [8] [] t40861 = true := by
  decide +kernel
def t40860 : CertTree := (.conflictDup 5 7 9 11)
theorem t40860_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,3,0,6,8,2] [] [] t40860 = true := by
  decide +kernel
def t40859 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40859_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,3,8,6,0,2] [] [] t40859 = true := by
  decide +kernel
def t40858 : CertTree := (.branch false t75799 [(2,t75800),(3,t75801),(7,t75802),(9,t75803)])
theorem t40858_ok : checkTreeNode 12 85 9 [4,1,0,0,8,7,3,0,6,0,2] [] [] t40858 = true := by
  dsimp only [t40858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75799_ok,t75800_ok,t75801_ok,t75802_ok,t75803_ok]
  decide +kernel
def t40857 : CertTree := (.branch false t75794 [(2,t75795),(4,t75796),(7,t75797),(9,t75798)])
theorem t40857_ok : checkTreeNode 12 85 9 [4,1,0,8,0,7,3,0,6,0,2] [] [] t40857 = true := by
  dsimp only [t40857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75794_ok,t75795_ok,t75796_ok,t75797_ok,t75798_ok]
  decide +kernel
def t40856 : CertTree := (.dual 10000 [(385,p 0x172d49264a0e25061e68841842082102),(769,p 0x172d49264a0e21061e68841842082102),(384,p 0xb96a493250710830f24420c2104),(1154,p 0x5a9421081a2108),(770,p 0x5a942108162108)] [])
theorem t40856_ok : checkTreeNode 12 85 9 [4,1,8,0,0,7,3,0,6,0,2] [] [] t40856 = true := by
  decide +kernel
def t40855 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40855_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,3,0,6,0,2] [8] [] t40855 = true := by
  decide +kernel
def t40854 : CertTree := (.branch false t75789 [(2,t75790),(3,t75791),(5,t75792),(7,t75793)])
theorem t40854_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,3,0,6,8,2] [] [] t40854 = true := by
  dsimp only [t40854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75789_ok,t75790_ok,t75791_ok,t75792_ok,t75793_ok]
  decide +kernel
def t40853 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40853_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,3,8,6,0,2] [] [] t40853 = true := by
  decide +kernel
def t40852 : CertTree := (.branch false t75784 [(2,t75785),(3,t75786),(7,t75787),(9,t75788)])
theorem t40852_ok : checkTreeNode 12 85 9 [4,1,0,0,7,8,3,0,6,0,2] [] [] t40852 = true := by
  dsimp only [t40852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75784_ok,t75785_ok,t75786_ok,t75787_ok,t75788_ok]
  decide +kernel
def t40851 : CertTree := (.branch false t75779 [(2,t75780),(5,t75781),(7,t75782),(9,t75783)])
theorem t40851_ok : checkTreeNode 12 85 9 [4,1,0,8,7,0,3,0,6,0,2] [] [] t40851 = true := by
  dsimp only [t40851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75779_ok,t75780_ok,t75781_ok,t75782_ok,t75783_ok]
  decide +kernel
def t40850 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t40850_ok : checkTreeNode 12 85 9 [4,1,8,0,7,0,3,0,6,0,2] [] [] t40850 = true := by
  decide +kernel
def t40849 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40849_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,3,0,6,0,2] [8] [] t40849 = true := by
  decide +kernel
def t40848 : CertTree := (.branch false t75774 [(2,t75775),(4,t75776),(5,t75777),(7,t75778)])
theorem t40848_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,3,0,6,8,2] [] [] t40848 = true := by
  dsimp only [t40848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75774_ok,t75775_ok,t75776_ok,t75777_ok,t75778_ok]
  decide +kernel
def t40847 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40847_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,3,8,6,0,2] [] [] t40847 = true := by
  decide +kernel
def t40846 : CertTree := (.branch false t75769 [(2,t75770),(4,t75771),(7,t75772),(9,t75773)])
theorem t40846_ok : checkTreeNode 12 85 9 [4,1,0,7,0,8,3,0,6,0,2] [] [] t40846 = true := by
  dsimp only [t40846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75769_ok,t75770_ok,t75771_ok,t75772_ok,t75773_ok]
  decide +kernel
def t40845 : CertTree := (.branch false t75764 [(2,t75765),(5,t75766),(7,t75767),(9,t75768)])
theorem t40845_ok : checkTreeNode 12 85 9 [4,1,0,7,8,0,3,0,6,0,2] [] [] t40845 = true := by
  dsimp only [t40845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75764_ok,t75765_ok,t75766_ok,t75767_ok,t75768_ok]
  decide +kernel
def t40844 : CertTree := (.dual 10003 [(105,p 0x172d492e5a0e5d31ca40e51872883942),(93,p 0x172d492e5a0e54f1ca40a51852882942),(513,p 0x172d492e5a0e4cf1ca40a51852882942),(93,p 0x2e5a925cb41c99e3948),(24,p 0x2e5a924c941c99e3948),(652,p 0x2e5a9244841c79a2948),(105,p 0x172d491e294a),(35,p 0x5cb524398c)] [])
theorem t40844_ok : checkTreeNode 12 85 9 [4,1,8,7,0,0,3,0,6,0,2] [] [] t40844 = true := by
  decide +kernel
def t40843 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t40843_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,3,0,6,0,2] [8] [] t40843 = true := by
  decide +kernel
def t20068 : CertTree := (.branch false t40861 [(2,t40862),(3,t40863),(4,t40864),(5,t40865),(7,t40866)])
theorem t20068_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,3,0,6,7,2] [] [] t20068 = true := by
  dsimp only [t20068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40861_ok,t40862_ok,t40863_ok,t40864_ok,t40865_ok,t40866_ok]
  decide +kernel
def t20067 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t20067_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,3,7,6,0,2] [] [] t20067 = true := by
  decide +kernel
def t20066 : CertTree := (.branch false t40855 [(2,t40856),(3,t40857),(4,t40858),(7,t40859),(9,t40860)])
theorem t20066_ok : checkTreeNode 12 85 8 [4,1,0,0,0,7,3,0,6,0,2] [] [] t20066 = true := by
  dsimp only [t20066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40855_ok,t40856_ok,t40857_ok,t40858_ok,t40859_ok,t40860_ok]
  decide +kernel
def t20065 : CertTree := (.branch false t40849 [(2,t40850),(3,t40851),(5,t40852),(7,t40853),(9,t40854)])
theorem t20065_ok : checkTreeNode 12 85 8 [4,1,0,0,7,0,3,0,6,0,2] [] [] t20065 = true := by
  dsimp only [t20065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40849_ok,t40850_ok,t40851_ok,t40852_ok,t40853_ok,t40854_ok]
  decide +kernel
def t20064 : CertTree := (.branch false t40843 [(2,t40844),(4,t40845),(5,t40846),(7,t40847),(9,t40848)])
theorem t20064_ok : checkTreeNode 12 85 8 [4,1,0,7,0,0,3,0,6,0,2] [] [] t20064 = true := by
  dsimp only [t20064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40843_ok,t40844_ok,t40845_ok,t40846_ok,t40847_ok,t40848_ok]
  decide +kernel
def t20063 : CertTree := (.dual 16 [(1,p 0x2e5a924c941c89e58841842082102),(2,p 0x2e5a924c941c79e58841842082102),(1,p 0x2e5a924c841c79a2108),(2,p 0x294a)] [])
theorem t20063_ok : checkTreeNode 12 85 8 [4,1,7,0,0,0,3,0,6,0,2] [] [] t20063 = true := by
  decide +kernel
def t20062 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t20062_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,3,0,6,0,2] [7] [] t20062 = true := by
  decide +kernel
def t9150 : CertTree := (.dual 9999 [(526,p 0x5d72d282689e68a41852082902),(263,p 0x5d725282689a58841842082102),(527,p 0x2e99294113cd24420c2104),(1579,p 0x5d325282269a2108),(789,p 0x1725291e6962108),(263,p 0x318c)] [])
theorem t9150_ok : checkTreeNode 12 85 7 [4,1,6,0,0,0,0,3,0,0,2] [] [] t9150 = true := by
  decide +kernel
def t9149 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t9149_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,3,0,0,2] [6] [] t9149 = true := by
  decide +kernel
def t9144 : CertTree := (.branch false t20062 [(2,t20063),(3,t20064),(4,t20065),(5,t20066),(7,t20067),(9,t20068)])
theorem t9144_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,3,0,6,0,2] [] [] t9144 = true := by
  dsimp only [t9144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20062_ok,t20063_ok,t20064_ok,t20065_ok,t20066_ok,t20067_ok,t20068_ok]
  decide +kernel
end Pure12L85
