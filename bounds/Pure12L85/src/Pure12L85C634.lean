import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198606 : CertTree := (.conflictDup 3 6 6 9)
theorem t198606_ok : checkTreeNode 12 85 14 [2,1,0,10,9,6,8,13,4,7,5] [] [] t198606 = true := by
  decide +kernel
def t198605 : CertTree := (.conflictDup 0 3 8 11)
theorem t198605_ok : checkTreeNode 12 85 14 [2,1,13,10,9,6,8,0,4,7,5] [] [] t198605 = true := by
  decide +kernel
def t198604 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198604_ok : checkTreeNode 12 85 14 [2,1,0,10,9,6,8,0,4,7,5] [13] [] t198604 = true := by
  decide +kernel
def t198603 : CertTree := (.conflictDup 3 6 7 10)
theorem t198603_ok : checkTreeNode 12 85 14 [2,1,0,10,8,6,9,13,4,7,5] [] [] t198603 = true := by
  decide +kernel
def t198602 : CertTree := (.conflictDup 0 3 8 11)
theorem t198602_ok : checkTreeNode 12 85 14 [2,1,13,10,8,6,9,0,4,7,5] [] [] t198602 = true := by
  decide +kernel
def t198601 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198601_ok : checkTreeNode 12 85 14 [2,1,0,10,8,6,9,0,4,7,5] [13] [] t198601 = true := by
  decide +kernel
def t179644 : CertTree := (.branch false t198604 [(2,t198605),(7,t198606)])
theorem t179644_ok : checkTreeNode 12 85 13 [2,1,0,10,9,6,8,0,4,7,5] [] [] t179644 = true := by
  dsimp only [t179644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198604_ok,t198605_ok,t198606_ok]
  decide +kernel
def t179643 : CertTree := (.branch false t198601 [(2,t198602),(7,t198603)])
theorem t179643_ok : checkTreeNode 12 85 13 [2,1,0,10,8,6,9,0,4,7,5] [] [] t179643 = true := by
  dsimp only [t179643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198601_ok,t198602_ok,t198603_ok]
  decide +kernel
def t147279 : CertTree := (.advance 9 11 t179644)
theorem t147279_ok : checkTreeNode 12 85 12 [2,1,0,10,9,6,8,0,4,7,5] [] [] t147279 = true := by
  dsimp only [t147279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179644_ok]
  decide +kernel
def t147278 : CertTree := (.advance 9 11 t179643)
theorem t147278_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,9,0,4,7,5] [] [] t147278 = true := by
  dsimp only [t147278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179643_ok]
  decide +kernel
def t108022 : CertTree := (.conflictDup 5 7 7 9)
theorem t108022_ok : checkTreeNode 12 85 11 [2,1,0,0,9,6,8,10,4,7,5] [] [] t108022 = true := by
  decide +kernel
def t108021 : CertTree := (.advance 8 10 t147279)
theorem t108021_ok : checkTreeNode 12 85 11 [2,1,0,10,9,6,8,0,4,7,5] [] [] t108021 = true := by
  dsimp only [t108021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147279_ok]
  decide +kernel
def t108020 : CertTree := (.conflictDup 1 3 8 10)
theorem t108020_ok : checkTreeNode 12 85 11 [2,1,10,0,9,6,8,0,4,7,5] [] [] t108020 = true := by
  decide +kernel
def t108019 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108019_ok : checkTreeNode 12 85 11 [2,1,0,0,9,6,8,0,4,7,5] [10] [] t108019 = true := by
  decide +kernel
def t108018 : CertTree := (.conflictDup 5 7 7 9)
theorem t108018_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,8,10,4,7,5] [] [] t108018 = true := by
  decide +kernel
def t108017 : CertTree := (.conflictDup 4 6 8 11)
theorem t108017_ok : checkTreeNode 12 85 11 [2,1,0,9,10,6,8,0,4,7,5] [] [] t108017 = true := by
  decide +kernel
def t108016 : CertTree := (.conflictDup 1 3 8 10)
theorem t108016_ok : checkTreeNode 12 85 11 [2,1,10,9,0,6,8,0,4,7,5] [] [] t108016 = true := by
  decide +kernel
def t108015 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108015_ok : checkTreeNode 12 85 11 [2,1,0,9,0,6,8,0,4,7,5] [10] [] t108015 = true := by
  decide +kernel
def t108014 : CertTree := (.conflictDup 4 6 7 9)
theorem t108014_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,9,10,4,7,5] [] [] t108014 = true := by
  decide +kernel
def t108013 : CertTree := (.advance 8 10 t147278)
theorem t108013_ok : checkTreeNode 12 85 11 [2,1,0,10,8,6,9,0,4,7,5] [] [] t108013 = true := by
  dsimp only [t108013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147278_ok]
  decide +kernel
def t108012 : CertTree := (.conflictDup 1 3 8 10)
theorem t108012_ok : checkTreeNode 12 85 11 [2,1,10,0,8,6,9,0,4,7,5] [] [] t108012 = true := by
  decide +kernel
def t108011 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108011_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,9,0,4,7,5] [10] [] t108011 = true := by
  decide +kernel
def t108010 : CertTree := (.conflictDup 4 6 7 9)
theorem t108010_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,10,4,7,5] [] [] t108010 = true := by
  decide +kernel
def t108009 : CertTree := (.conflictDup 5 7 8 11)
theorem t108009_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,10,0,4,7,5] [] [] t108009 = true := by
  decide +kernel
def t108008 : CertTree := (.conflictDup 1 3 8 10)
theorem t108008_ok : checkTreeNode 12 85 11 [2,1,10,9,8,6,0,0,4,7,5] [] [] t108008 = true := by
  decide +kernel
def t108007 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108007_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,0,4,7,5] [10] [] t108007 = true := by
  decide +kernel
def t108006 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t108006_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,9,10,4,7,5] [] [] t108006 = true := by
  decide +kernel
def t108005 : CertTree := (.conflictDup 4 6 8 11)
theorem t108005_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,9,0,4,7,5] [] [] t108005 = true := by
  decide +kernel
def t108004 : CertTree := (.conflictDup 1 3 8 10)
theorem t108004_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,9,0,4,7,5] [] [] t108004 = true := by
  decide +kernel
def t108003 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108003_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,9,0,4,7,5] [10] [] t108003 = true := by
  decide +kernel
def t108002 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t108002_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,0,10,4,7,5] [] [] t108002 = true := by
  decide +kernel
def t108001 : CertTree := (.conflictDup 5 7 8 11)
theorem t108001_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,10,0,4,7,5] [] [] t108001 = true := by
  decide +kernel
def t108000 : CertTree := (.conflictDup 1 3 8 10)
theorem t108000_ok : checkTreeNode 12 85 11 [2,1,10,8,9,6,0,0,4,7,5] [] [] t108000 = true := by
  decide +kernel
def t107999 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107999_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,0,0,4,7,5] [10] [] t107999 = true := by
  decide +kernel
def t107998 : CertTree := (.conflictDup 4 6 8 10)
theorem t107998_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,7,0,4,10,5] [] [] t107998 = true := by
  decide +kernel
def t107997 : CertTree := (.conflictDup 4 6 7 9)
theorem t107997_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,7,10,4,0,5] [] [] t107997 = true := by
  decide +kernel
def t107996 : CertTree := (.conflictDup 0 3 5 7)
theorem t107996_ok : checkTreeNode 12 85 11 [2,1,10,9,8,6,7,0,4,0,5] [] [] t107996 = true := by
  decide +kernel
def t107995 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t107995_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,7,0,4,0,5] [10] [] t107995 = true := by
  decide +kernel
def t107994 : CertTree := (.conflictDup 4 6 9 11)
theorem t107994_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,7,0,4,10,5] [] [] t107994 = true := by
  decide +kernel
def t107993 : CertTree := (.conflictDup 3 5 6 8)
theorem t107993_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,7,10,4,0,5] [] [] t107993 = true := by
  decide +kernel
def t107992 : CertTree := (.conflictDup 0 3 5 7)
theorem t107992_ok : checkTreeNode 12 85 11 [2,1,10,8,9,6,7,0,4,0,5] [] [] t107992 = true := by
  decide +kernel
def t107991 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t107991_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,7,0,4,0,5] [10] [] t107991 = true := by
  decide +kernel
def t107990 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107990_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,9,10,4,8,5] [] [] t107990 = true := by
  decide +kernel
def t107989 : CertTree := (.conflictDup 3 5 8 11)
theorem t107989_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,9,0,4,8,5] [] [] t107989 = true := by
  decide +kernel
def t107988 : CertTree := (.conflictDup 0 3 9 11)
theorem t107988_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,9,0,4,8,5] [] [] t107988 = true := by
  decide +kernel
def t107987 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107987_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,9,0,4,8,5] [10] [] t107987 = true := by
  decide +kernel
def t107986 : CertTree := (.conflictDup 3 6 7 10)
theorem t107986_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,10,4,8,5] [] [] t107986 = true := by
  decide +kernel
def t107985 : CertTree := (.conflictDup 3 5 5 7)
theorem t107985_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,10,0,4,8,5] [] [] t107985 = true := by
  decide +kernel
def t107984 : CertTree := (.conflictDup 0 3 9 11)
theorem t107984_ok : checkTreeNode 12 85 11 [2,1,10,7,9,6,0,0,4,8,5] [] [] t107984 = true := by
  decide +kernel
def t107983 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107983_ok : checkTreeNode 12 85 11 [2,1,0,7,9,6,0,0,4,8,5] [10] [] t107983 = true := by
  decide +kernel
def t70045 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t70045_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,9,4,7,5] [] [] t70045 = true := by
  decide +kernel
def t70044 : CertTree := (.branch false t108019 [(2,t108020),(3,t108021),(7,t108022)])
theorem t70044_ok : checkTreeNode 12 85 10 [2,1,0,0,9,6,8,0,4,7,5] [] [] t70044 = true := by
  dsimp only [t70044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108019_ok,t108020_ok,t108021_ok,t108022_ok]
  decide +kernel
def t70043 : CertTree := (.branch false t108015 [(2,t108016),(4,t108017),(7,t108018)])
theorem t70043_ok : checkTreeNode 12 85 10 [2,1,0,9,0,6,8,0,4,7,5] [] [] t70043 = true := by
  dsimp only [t70043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108015_ok,t108016_ok,t108017_ok,t108018_ok]
  decide +kernel
def t70042 : CertTree := (.conflictDup 0 3 9 11)
theorem t70042_ok : checkTreeNode 12 85 10 [2,1,9,0,0,6,8,0,4,7,5] [] [] t70042 = true := by
  decide +kernel
def t70041 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t70041_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,0,4,7,5] [9] [] t70041 = true := by
  decide +kernel
def t70040 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t70040_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,9,4,7,5] [] [] t70040 = true := by
  decide +kernel
def t70039 : CertTree := (.branch false t108011 [(2,t108012),(3,t108013),(7,t108014)])
theorem t70039_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,9,0,4,7,5] [] [] t70039 = true := by
  dsimp only [t70039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108011_ok,t108012_ok,t108013_ok,t108014_ok]
  decide +kernel
def t70038 : CertTree := (.branch false t108007 [(2,t108008),(6,t108009),(7,t108010)])
theorem t70038_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,0,0,4,7,5] [] [] t70038 = true := by
  dsimp only [t70038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108007_ok,t108008_ok,t108009_ok,t108010_ok]
  decide +kernel
def t70037 : CertTree := (.conflictDup 0 3 9 11)
theorem t70037_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,0,0,4,7,5] [] [] t70037 = true := by
  decide +kernel
def t70036 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t70036_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,0,4,7,5] [9] [] t70036 = true := by
  decide +kernel
def t70035 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t70035_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,9,4,7,5] [] [] t70035 = true := by
  decide +kernel
def t70034 : CertTree := (.branch false t108003 [(2,t108004),(4,t108005),(7,t108006)])
theorem t70034_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,9,0,4,7,5] [] [] t70034 = true := by
  dsimp only [t70034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108003_ok,t108004_ok,t108005_ok,t108006_ok]
  decide +kernel
def t70033 : CertTree := (.branch false t107999 [(2,t108000),(6,t108001),(7,t108002)])
theorem t70033_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,0,0,4,7,5] [] [] t70033 = true := by
  dsimp only [t70033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107999_ok,t108000_ok,t108001_ok,t108002_ok]
  decide +kernel
def t70032 : CertTree := (.conflictDup 0 3 9 11)
theorem t70032_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,0,0,4,7,5] [] [] t70032 = true := by
  decide +kernel
def t70031 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70031_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,0,4,7,5] [9] [] t70031 = true := by
  decide +kernel
def t70030 : CertTree := (.conflictDup 4 6 9 11)
theorem t70030_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,7,0,4,9,5] [] [] t70030 = true := by
  decide +kernel
def t70029 : CertTree := (.conflictDup 5 7 7 9)
theorem t70029_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,7,9,4,0,5] [] [] t70029 = true := by
  decide +kernel
def t70028 : CertTree := (.branch false t107995 [(2,t107996),(7,t107997),(9,t107998)])
theorem t70028_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,7,0,4,0,5] [] [] t70028 = true := by
  dsimp only [t70028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107995_ok,t107996_ok,t107997_ok,t107998_ok]
  decide +kernel
def t70027 : CertTree := (.dual 16 [(1,p 0xb96a4972d0712830941478e41862083102),(2,p 0xb96a4894202108)] [])
theorem t70027_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,7,0,4,0,5] [] [] t70027 = true := by
  decide +kernel
def t70026 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t70026_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,7,0,4,0,5] [9] [] t70026 = true := by
  decide +kernel
def t70025 : CertTree := (.conflictDup 5 7 8 10)
theorem t70025_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,0,4,9,5] [] [] t70025 = true := by
  decide +kernel
def t70024 : CertTree := (.conflictDup 5 7 7 9)
theorem t70024_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,9,4,0,5] [] [] t70024 = true := by
  decide +kernel
def t70023 : CertTree := (.branch false t107991 [(2,t107992),(7,t107993),(9,t107994)])
theorem t70023_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,7,0,4,0,5] [] [] t70023 = true := by
  dsimp only [t70023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107991_ok,t107992_ok,t107993_ok,t107994_ok]
  decide +kernel
def t70022 : CertTree := (.dual 9998 [(333,p 0x2e5a925c941c4a0c3c72903146),(667,p 0x172d49264a0e21061a3148),(667,p 0xb96a49321071a3148),(666,p 0xb96a49321071a2948)] [])
theorem t70022_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,7,0,4,0,5] [] [] t70022 = true := by
  decide +kernel
def t70021 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70021_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,0,4,0,5] [9] [] t70021 = true := by
  decide +kernel
def t70020 : CertTree := (.conflictDup 5 7 9 11)
theorem t70020_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,8,0,4,9,5] [] [] t70020 = true := by
  decide +kernel
def t70019 : CertTree := (.conflictDup 4 6 7 9)
theorem t70019_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,8,9,4,0,5] [] [] t70019 = true := by
  decide +kernel
def t70018 : CertTree := (.dual 21 [(1,p 0x5cb524b96838a4184a0a34618830c2),(1,p 0x2e5a925c941c4a0c2c518828c2)] [])
theorem t70018_ok : checkTreeNode 12 85 10 [2,1,0,9,7,6,8,0,4,0,5] [] [] t70018 = true := by
  decide +kernel
def t70017 : CertTree := (.dual 16 [(1,p 0xb96a4972d0712830941478e41862083102),(2,p 0xb96a4894202108)] [])
theorem t70017_ok : checkTreeNode 12 85 10 [2,1,9,0,7,6,8,0,4,0,5] [] [] t70017 = true := by
  decide +kernel
def t70016 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t70016_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,8,0,4,0,5] [9] [] t70016 = true := by
  decide +kernel
def t70015 : CertTree := (.conflictDup 4 6 8 10)
theorem t70015_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,0,0,4,9,5] [] [] t70015 = true := by
  decide +kernel
def t70014 : CertTree := (.conflictDup 4 6 7 9)
theorem t70014_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,0,9,4,0,5] [] [] t70014 = true := by
  decide +kernel
def t70013 : CertTree := (.conflictDup 3 5 5 7)
theorem t70013_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,9,0,4,0,5] [] [] t70013 = true := by
  decide +kernel
def t70012 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t70012_ok : checkTreeNode 12 85 10 [2,1,9,8,7,6,0,0,4,0,5] [] [] t70012 = true := by
  decide +kernel
def t70011 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t70011_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,0,0,4,0,5] [9] [] t70011 = true := by
  decide +kernel
def t70010 : CertTree := (.conflictDup 7 9 9 11)
theorem t70010_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,9,4,8,5] [] [] t70010 = true := by
  decide +kernel
def t70009 : CertTree := (.branch false t107987 [(2,t107988),(4,t107989),(7,t107990)])
theorem t70009_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,9,0,4,8,5] [] [] t70009 = true := by
  dsimp only [t70009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107987_ok,t107988_ok,t107989_ok,t107990_ok]
  decide +kernel
def t70008 : CertTree := (.branch false t107983 [(2,t107984),(6,t107985),(7,t107986)])
theorem t70008_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,0,0,4,8,5] [] [] t70008 = true := by
  dsimp only [t70008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107983_ok,t107984_ok,t107985_ok,t107986_ok]
  decide +kernel
def t70007 : CertTree := (.conflictDup 1 4 8 11)
theorem t70007_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,0,0,4,8,5] [] [] t70007 = true := by
  decide +kernel
def t70006 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70006_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,0,4,8,5] [9] [] t70006 = true := by
  decide +kernel
def t70005 : CertTree := (.conflictDup 5 7 9 11)
theorem t70005_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,0,4,9,5] [] [] t70005 = true := by
  decide +kernel
def t70004 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t70004_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,9,4,0,5] [] [] t70004 = true := by
  decide +kernel
def t70003 : CertTree := (.dual 21 [(1,p 0x5cb524b96838a4184a0a34618830c2),(1,p 0x2e5a925c941c4a0c2c518828c2)] [])
theorem t70003_ok : checkTreeNode 12 85 10 [2,1,0,7,9,6,8,0,4,0,5] [] [] t70003 = true := by
  decide +kernel
def t70002 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t70002_ok : checkTreeNode 12 85 10 [2,1,9,7,0,6,8,0,4,0,5] [] [] t70002 = true := by
  decide +kernel
def t70001 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70001_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,0,4,0,5] [9] [] t70001 = true := by
  decide +kernel
def t70000 : CertTree := (.conflictDup 4 6 9 11)
theorem t70000_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,0,4,9,5] [] [] t70000 = true := by
  decide +kernel
def t69999 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c839839ca24418820c2)] [])
theorem t69999_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,9,4,0,5] [] [] t69999 = true := by
  decide +kernel
def t69998 : CertTree := (.conflictDup 3 5 5 7)
theorem t69998_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,9,0,4,0,5] [] [] t69998 = true := by
  decide +kernel
def t69997 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t69997_ok : checkTreeNode 12 85 10 [2,1,9,7,8,6,0,0,4,0,5] [] [] t69997 = true := by
  decide +kernel
def t69996 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t69996_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,0,4,0,5] [9] [] t69996 = true := by
  decide +kernel
def t37557 : CertTree := (.conflictDup 7 9 9 11)
theorem t37557_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,8,4,7,5] [] [] t37557 = true := by
  decide +kernel
def t37556 : CertTree := (.branch false t70041 [(2,t70042),(3,t70043),(4,t70044),(7,t70045)])
theorem t37556_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,0,4,7,5] [] [] t37556 = true := by
  dsimp only [t37556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70041_ok,t70042_ok,t70043_ok,t70044_ok,t70045_ok]
  decide +kernel
def t37555 : CertTree := (.branch false t70036 [(2,t70037),(3,t70038),(6,t70039),(7,t70040)])
theorem t37555_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,0,4,7,5] [] [] t37555 = true := by
  dsimp only [t37555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70036_ok,t70037_ok,t70038_ok,t70039_ok,t70040_ok]
  decide +kernel
def t37554 : CertTree := (.branch false t70031 [(2,t70032),(4,t70033),(6,t70034),(7,t70035)])
theorem t37554_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,0,4,7,5] [] [] t37554 = true := by
  dsimp only [t37554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70031_ok,t70032_ok,t70033_ok,t70034_ok,t70035_ok]
  decide +kernel
def t37553 : CertTree := (.conflictDup 0 3 8 10)
theorem t37553_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,0,4,7,5] [] [] t37553 = true := by
  decide +kernel
def t37552 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37552_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,0,4,7,5] [8] [] t37552 = true := by
  decide +kernel
def t37551 : CertTree := (.conflictDup 5 7 9 11)
theorem t37551_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,0,4,8,5] [] [] t37551 = true := by
  decide +kernel
def t37550 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t37550_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,8,4,0,5] [] [] t37550 = true := by
  decide +kernel
def t37549 : CertTree := (.branch false t70026 [(2,t70027),(3,t70028),(7,t70029),(9,t70030)])
theorem t37549_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,7,0,4,0,5] [] [] t37549 = true := by
  dsimp only [t37549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70026_ok,t70027_ok,t70028_ok,t70029_ok,t70030_ok]
  decide +kernel
def t37548 : CertTree := (.branch false t70021 [(2,t70022),(4,t70023),(7,t70024),(9,t70025)])
theorem t37548_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,7,0,4,0,5] [] [] t37548 = true := by
  dsimp only [t37548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70021_ok,t70022_ok,t70023_ok,t70024_ok,t70025_ok]
  decide +kernel
def t37547 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t37547_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,7,0,4,0,5] [] [] t37547 = true := by
  decide +kernel
def t37546 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t37546_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,0,4,0,5] [8] [] t37546 = true := by
  decide +kernel
def t37545 : CertTree := (.conflictDup 4 6 9 11)
theorem t37545_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,0,4,8,5] [] [] t37545 = true := by
  decide +kernel
def t37544 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e60e728d24418820c2)] [])
theorem t37544_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,8,4,0,5] [] [] t37544 = true := by
  decide +kernel
def t37543 : CertTree := (.branch false t70016 [(2,t70017),(3,t70018),(7,t70019),(9,t70020)])
theorem t37543_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,8,0,4,0,5] [] [] t37543 = true := by
  dsimp only [t37543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70016_ok,t70017_ok,t70018_ok,t70019_ok,t70020_ok]
  decide +kernel
def t37542 : CertTree := (.branch false t70011 [(2,t70012),(6,t70013),(7,t70014),(9,t70015)])
theorem t37542_ok : checkTreeNode 12 85 9 [2,1,0,8,7,6,0,0,4,0,5] [] [] t37542 = true := by
  dsimp only [t37542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70011_ok,t70012_ok,t70013_ok,t70014_ok,t70015_ok]
  decide +kernel
def t37541 : CertTree := (.dual 10001 [(370,p 0x172d492ea92730939478c41862083102),(371,p 0x172d492a990730739468a41852082902),(1852,p 0xb94a4933c73982108)] [])
theorem t37541_ok : checkTreeNode 12 85 9 [2,1,8,0,7,6,0,0,4,0,5] [] [] t37541 = true := by
  decide +kernel
def t37540 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t37540_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,0,4,0,5] [8] [] t37540 = true := by
  decide +kernel
def t37539 : CertTree := (.branch false t70006 [(2,t70007),(4,t70008),(6,t70009),(7,t70010)])
theorem t37539_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,0,4,8,5] [] [] t37539 = true := by
  dsimp only [t37539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70006_ok,t70007_ok,t70008_ok,t70009_ok,t70010_ok]
  decide +kernel
def t37538 : CertTree := (.dual 9997 [(208,p 0x172d4916a41728e626414834618830c2),(834,p 0x172d4916a41320e61e314824418820c2),(416,p 0x172d4916a41120e61e314824418820c2),(625,p 0xa528294a)] [])
theorem t37538_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,8,4,0,5] [] [] t37538 = true := by
  decide +kernel
def t37537 : CertTree := (.branch false t70001 [(2,t70002),(4,t70003),(7,t70004),(9,t70005)])
theorem t37537_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,8,0,4,0,5] [] [] t37537 = true := by
  dsimp only [t37537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70001_ok,t70002_ok,t70003_ok,t70004_ok,t70005_ok]
  decide +kernel
def t37536 : CertTree := (.branch false t69996 [(2,t69997),(6,t69998),(7,t69999),(9,t70000)])
theorem t37536_ok : checkTreeNode 12 85 9 [2,1,0,7,8,6,0,0,4,0,5] [] [] t37536 = true := by
  dsimp only [t37536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69996_ok,t69997_ok,t69998_ok,t69999_ok,t70000_ok]
  decide +kernel
def t37535 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t37535_ok : checkTreeNode 12 85 9 [2,1,8,7,0,6,0,0,4,0,5] [] [] t37535 = true := by
  decide +kernel
def t37534 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t37534_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,0,4,0,5] [8] [] t37534 = true := by
  decide +kernel
def t18895 : CertTree := (.branch false t37552 [(2,t37553),(3,t37554),(4,t37555),(6,t37556),(7,t37557)])
theorem t18895_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,0,4,7,5] [] [] t18895 = true := by
  dsimp only [t18895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37552_ok,t37553_ok,t37554_ok,t37555_ok,t37556_ok,t37557_ok]
  decide +kernel
def t18894 : CertTree := (.dual 10001 [(526,p 0x2e5a922d482649cc3cd2c418820c2),(527,p 0x2e5a922d482641cc3cd2c418820c2),(526,p 0x2e5a922d482641cc3cd24418818c2),(526,p 0xa528294a)] [])
theorem t18894_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,7,4,0,5] [] [] t18894 = true := by
  decide +kernel
def t18893 : CertTree := (.branch false t37546 [(2,t37547),(3,t37548),(4,t37549),(7,t37550),(9,t37551)])
theorem t18893_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,7,0,4,0,5] [] [] t18893 = true := by
  dsimp only [t18893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37546_ok,t37547_ok,t37548_ok,t37549_ok,t37550_ok,t37551_ok]
  decide +kernel
def t18892 : CertTree := (.branch false t37540 [(2,t37541),(3,t37542),(6,t37543),(7,t37544),(9,t37545)])
theorem t18892_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,0,0,4,0,5] [] [] t18892 = true := by
  dsimp only [t18892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37540_ok,t37541_ok,t37542_ok,t37543_ok,t37544_ok,t37545_ok]
  decide +kernel
def t18891 : CertTree := (.branch false t37534 [(2,t37535),(4,t37536),(6,t37537),(7,t37538),(9,t37539)])
theorem t18891_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,0,0,4,0,5] [] [] t18891 = true := by
  dsimp only [t18891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37534_ok,t37535_ok,t37536_ok,t37537_ok,t37538_ok,t37539_ok]
  decide +kernel
def t18890 : CertTree := (.dual 10002 [(118,p 0x2e5a925d728e62678c41862083102),(60,p 0x2e5a925d324e62278c41862083102),(118,p 0x2e5a925d324e61e68a41842082102),(769,p 0x2e5a925d320e61e68a41842082102),(118,p 0x2e5a9255320e61e58841842082102),(888,p 0x2e529244f1ce61a2108)] [])
theorem t18890_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,0,0,4,0,5] [] [] t18890 = true := by
  decide +kernel
def t18889 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t18889_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,0,4,0,5] [7] [] t18889 = true := by
  decide +kernel
def t8792 : CertTree := (.branch false t18889 [(2,t18890),(3,t18891),(4,t18892),(6,t18893),(7,t18894),(9,t18895)])
theorem t8792_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,0,0,4,0,5] [] [] t8792 = true := by
  dsimp only [t8792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18889_ok,t18890_ok,t18891_ok,t18892_ok,t18893_ok,t18894_ok,t18895_ok]
  decide +kernel
end Pure12L85
