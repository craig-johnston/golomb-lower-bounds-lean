import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208370 : CertTree := (.conflictDup 4 7 7 11)
theorem t208370_ok : checkTreeNode 12 85 16 [1,7,0,2,12,11,5,15,4,6,3] [] [] t208370 = true := by
  decide +kernel
def t208369 : CertTree := (.conflictDup 0 3 4 6)
theorem t208369_ok : checkTreeNode 12 85 16 [1,7,15,2,12,11,5,0,4,6,3] [] [] t208369 = true := by
  decide +kernel
def t208368 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208368_ok : checkTreeNode 12 85 16 [1,7,0,2,12,11,5,0,4,6,3] [15] [] t208368 = true := by
  decide +kernel
def t202050 : CertTree := (.branch false t208368 [(2,t208369),(7,t208370)])
theorem t202050_ok : checkTreeNode 12 85 15 [1,7,0,2,12,11,5,0,4,6,3] [] [] t202050 = true := by
  dsimp only [t202050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208368_ok,t208369_ok,t208370_ok]
  decide +kernel
def t202049 : CertTree := (.conflictDup 3 6 7 10)
theorem t202049_ok : checkTreeNode 12 85 15 [1,7,0,2,14,5,12,11,4,6,3] [] [] t202049 = true := by
  decide +kernel
def t202048 : CertTree := (.conflictDup 0 4 7 11)
theorem t202048_ok : checkTreeNode 12 85 15 [1,7,14,2,0,5,12,11,4,6,3] [] [] t202048 = true := by
  decide +kernel
def t202047 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202047_ok : checkTreeNode 12 85 15 [1,7,0,2,0,5,12,11,4,6,3] [14] [] t202047 = true := by
  decide +kernel
def t187711 : CertTree := (.advance 3 5 t202050)
theorem t187711_ok : checkTreeNode 12 85 14 [1,7,0,2,12,11,5,0,4,6,3] [] [] t187711 = true := by
  dsimp only [t187711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202050_ok]
  decide +kernel
def t187710 : CertTree := (.branch false t202047 [(2,t202048),(4,t202049)])
theorem t187710_ok : checkTreeNode 12 85 14 [1,7,0,2,0,5,12,11,4,6,3] [] [] t187710 = true := by
  dsimp only [t187710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202047_ok,t202048_ok,t202049_ok]
  decide +kernel
def t160318 : CertTree := (.conflictDup 5 7 7 9)
theorem t160318_ok : checkTreeNode 12 85 13 [1,7,0,2,0,11,5,12,4,6,3] [] [] t160318 = true := by
  decide +kernel
def t160317 : CertTree := (.advance 8 11 t187711)
theorem t160317_ok : checkTreeNode 12 85 13 [1,7,0,2,12,11,5,0,4,6,3] [] [] t160317 = true := by
  dsimp only [t160317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187711_ok]
  decide +kernel
def t160316 : CertTree := (.dual 10000 [(3333,p 0x132107162948),(3334,p 0x294a)] [])
theorem t160316_ok : checkTreeNode 12 85 13 [1,7,12,2,0,11,5,0,4,6,3] [] [] t160316 = true := by
  decide +kernel
def t160315 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160315_ok : checkTreeNode 12 85 13 [1,7,0,2,0,11,5,0,4,6,3] [12] [] t160315 = true := by
  decide +kernel
def t160314 : CertTree := (.advance 8 11 t187710)
theorem t160314_ok : checkTreeNode 12 85 13 [1,7,0,2,0,5,12,11,4,6,3] [] [] t160314 = true := by
  dsimp only [t160314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187710_ok]
  decide +kernel
def t160313 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t160313_ok : checkTreeNode 12 85 13 [1,7,0,2,12,5,0,11,4,6,3] [] [] t160313 = true := by
  decide +kernel
def t160312 : CertTree := (.conflictDup 1 4 7 10)
theorem t160312_ok : checkTreeNode 12 85 13 [1,7,12,2,0,5,0,11,4,6,3] [] [] t160312 = true := by
  decide +kernel
def t160311 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160311_ok : checkTreeNode 12 85 13 [1,7,0,2,0,5,0,11,4,6,3] [12] [] t160311 = true := by
  decide +kernel
def t160310 : CertTree := (.conflictDup 5 7 7 9)
theorem t160310_ok : checkTreeNode 12 85 13 [1,7,0,2,0,5,11,12,4,6,3] [] [] t160310 = true := by
  decide +kernel
def t160309 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t160309_ok : checkTreeNode 12 85 13 [1,7,0,2,12,5,11,0,4,6,3] [] [] t160309 = true := by
  decide +kernel
def t160308 : CertTree := (.dual 9999 [(3333,p 0x29081a2948)] [])
theorem t160308_ok : checkTreeNode 12 85 13 [1,7,12,2,0,5,11,0,4,6,3] [] [] t160308 = true := by
  decide +kernel
def t160307 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160307_ok : checkTreeNode 12 85 13 [1,7,0,2,0,5,11,0,4,6,3] [12] [] t160307 = true := by
  decide +kernel
def t121947 : CertTree := (.dual 10004 [(146,p 0xba241483c718830c2),(631,p 0x89e39482c518820c2),(485,p 0x89e314824418820c2),(49,p 0x7962948),(48,p 0x6962948),(49,p 0x318c)] [])
theorem t121947_ok : checkTreeNode 12 85 12 [1,7,0,2,0,0,5,11,4,6,3] [] [] t121947 = true := by
  decide +kernel
def t121946 : CertTree := (.branch false t160315 [(2,t160316),(4,t160317),(7,t160318)])
theorem t121946_ok : checkTreeNode 12 85 12 [1,7,0,2,0,11,5,0,4,6,3] [] [] t121946 = true := by
  dsimp only [t121946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160315_ok,t160316_ok,t160317_ok,t160318_ok]
  decide +kernel
def t121945 : CertTree := (.conflictDup 3 5 8 11)
theorem t121945_ok : checkTreeNode 12 85 12 [1,7,0,2,11,0,5,0,4,6,3] [] [] t121945 = true := by
  decide +kernel
def t121944 : CertTree := (.conflictDup 2 4 8 11)
theorem t121944_ok : checkTreeNode 12 85 12 [1,7,11,2,0,0,5,0,4,6,3] [] [] t121944 = true := by
  decide +kernel
def t121943 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t121943_ok : checkTreeNode 12 85 12 [1,7,0,2,0,0,5,0,4,6,3] [11] [] t121943 = true := by
  decide +kernel
def t121942 : CertTree := (.conflictDup 6 8 8 11)
theorem t121942_ok : checkTreeNode 12 85 12 [1,6,0,2,8,0,5,11,4,9,3] [] [] t121942 = true := by
  decide +kernel
def t121941 : CertTree := (.conflictDup 5 7 8 11)
theorem t121941_ok : checkTreeNode 12 85 12 [1,6,0,2,8,11,5,0,4,9,3] [] [] t121941 = true := by
  decide +kernel
def t121940 : CertTree := (.conflictDup 2 4 8 10)
theorem t121940_ok : checkTreeNode 12 85 12 [1,6,11,2,8,0,5,0,4,9,3] [] [] t121940 = true := by
  decide +kernel
def t121939 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t121939_ok : checkTreeNode 12 85 12 [1,6,0,2,8,0,5,0,4,9,3] [11] [] t121939 = true := by
  decide +kernel
def t121938 : CertTree := (.branch false t160311 [(2,t160312),(4,t160313),(6,t160314)])
theorem t121938_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,0,11,4,6,3] [] [] t121938 = true := by
  dsimp only [t121938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160311_ok,t160312_ok,t160313_ok,t160314_ok]
  decide +kernel
def t121937 : CertTree := (.branch false t160307 [(2,t160308),(4,t160309),(7,t160310)])
theorem t121937_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,11,0,4,6,3] [] [] t121937 = true := by
  dsimp only [t121937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160307_ok,t160308_ok,t160309_ok,t160310_ok]
  decide +kernel
def t121936 : CertTree := (.conflictDup 3 5 8 11)
theorem t121936_ok : checkTreeNode 12 85 12 [1,7,0,2,11,5,0,0,4,6,3] [] [] t121936 = true := by
  decide +kernel
def t121935 : CertTree := (.conflictDup 2 4 8 11)
theorem t121935_ok : checkTreeNode 12 85 12 [1,7,11,2,0,5,0,0,4,6,3] [] [] t121935 = true := by
  decide +kernel
def t121934 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t121934_ok : checkTreeNode 12 85 12 [1,7,0,2,0,5,0,0,4,6,3] [11] [] t121934 = true := by
  decide +kernel
def t84998 : CertTree := (.branch false t121943 [(2,t121944),(4,t121945),(5,t121946),(7,t121947)])
theorem t84998_ok : checkTreeNode 12 85 11 [1,7,0,2,0,0,5,0,4,6,3] [] [] t84998 = true := by
  dsimp only [t84998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121943_ok,t121944_ok,t121945_ok,t121946_ok,t121947_ok]
  decide +kernel
def t84997 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t84997_ok : checkTreeNode 12 85 11 [1,7,0,2,0,6,5,10,4,9,3] [] [] t84997 = true := by
  decide +kernel
def t84996 : CertTree := (.conflictDup 3 5 9 11)
theorem t84996_ok : checkTreeNode 12 85 11 [1,7,0,2,10,6,5,0,4,9,3] [] [] t84996 = true := by
  decide +kernel
def t84995 : CertTree := (.conflictDup 2 4 9 11)
theorem t84995_ok : checkTreeNode 12 85 11 [1,7,10,2,0,6,5,0,4,9,3] [] [] t84995 = true := by
  decide +kernel
def t84994 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84994_ok : checkTreeNode 12 85 11 [1,7,0,2,0,6,5,0,4,9,3] [10] [] t84994 = true := by
  decide +kernel
def t84993 : CertTree := (.conflictDup 6 8 8 11)
theorem t84993_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,5,10,4,8,3] [] [] t84993 = true := by
  decide +kernel
def t84992 : CertTree := (.conflictDup 3 5 8 10)
theorem t84992_ok : checkTreeNode 12 85 11 [1,6,0,2,10,9,5,0,4,8,3] [] [] t84992 = true := by
  decide +kernel
def t84991 : CertTree := (.conflictDup 2 4 8 10)
theorem t84991_ok : checkTreeNode 12 85 11 [1,6,10,2,0,9,5,0,4,8,3] [] [] t84991 = true := by
  decide +kernel
def t84990 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84990_ok : checkTreeNode 12 85 11 [1,6,0,2,0,9,5,0,4,8,3] [10] [] t84990 = true := by
  decide +kernel
def t84989 : CertTree := (.branch false t121939 [(2,t121940),(5,t121941),(7,t121942)])
theorem t84989_ok : checkTreeNode 12 85 11 [1,6,0,2,8,0,5,0,4,9,3] [] [] t84989 = true := by
  dsimp only [t84989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121939_ok,t121940_ok,t121941_ok,t121942_ok]
  decide +kernel
def t84988 : CertTree := (.branch false t121934 [(2,t121935),(4,t121936),(6,t121937),(7,t121938)])
theorem t84988_ok : checkTreeNode 12 85 11 [1,7,0,2,0,5,0,0,4,6,3] [] [] t84988 = true := by
  dsimp only [t84988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121934_ok,t121935_ok,t121936_ok,t121937_ok,t121938_ok]
  decide +kernel
def t84987 : CertTree := (.conflictDup 6 8 8 11)
theorem t84987_ok : checkTreeNode 12 85 11 [1,7,0,2,0,5,6,10,4,9,3] [] [] t84987 = true := by
  decide +kernel
def t84986 : CertTree := (.conflictDup 3 5 9 11)
theorem t84986_ok : checkTreeNode 12 85 11 [1,7,0,2,10,5,6,0,4,9,3] [] [] t84986 = true := by
  decide +kernel
def t84985 : CertTree := (.conflictDup 2 4 9 11)
theorem t84985_ok : checkTreeNode 12 85 11 [1,7,10,2,0,5,6,0,4,9,3] [] [] t84985 = true := by
  decide +kernel
def t84984 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84984_ok : checkTreeNode 12 85 11 [1,7,0,2,0,5,6,0,4,9,3] [10] [] t84984 = true := by
  decide +kernel
def t84983 : CertTree := (.conflictDup 5 7 8 11)
theorem t84983_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,10,9,4,8,3] [] [] t84983 = true := by
  decide +kernel
def t84982 : CertTree := (.conflictDup 4 6 8 11)
theorem t84982_ok : checkTreeNode 12 85 11 [1,6,0,2,10,5,0,9,4,8,3] [] [] t84982 = true := by
  decide +kernel
def t84981 : CertTree := (.conflictDup 2 4 8 10)
theorem t84981_ok : checkTreeNode 12 85 11 [1,6,10,2,0,5,0,9,4,8,3] [] [] t84981 = true := by
  decide +kernel
def t84980 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t84980_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,0,9,4,8,3] [10] [] t84980 = true := by
  decide +kernel
def t84979 : CertTree := (.conflictDup 5 7 7 9)
theorem t84979_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,9,10,4,8,3] [] [] t84979 = true := by
  decide +kernel
def t84978 : CertTree := (.conflictDup 4 6 8 11)
theorem t84978_ok : checkTreeNode 12 85 11 [1,6,0,2,10,5,9,0,4,8,3] [] [] t84978 = true := by
  decide +kernel
def t84977 : CertTree := (.conflictDup 2 4 8 10)
theorem t84977_ok : checkTreeNode 12 85 11 [1,6,10,2,0,5,9,0,4,8,3] [] [] t84977 = true := by
  decide +kernel
def t84976 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t84976_ok : checkTreeNode 12 85 11 [1,6,0,2,0,5,9,0,4,8,3] [10] [] t84976 = true := by
  decide +kernel
def t49034 : CertTree := (.advance 8 10 t84998)
theorem t49034_ok : checkTreeNode 12 85 10 [1,7,0,2,0,0,5,0,4,6,3] [] [] t49034 = true := by
  dsimp only [t49034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84998_ok]
  decide +kernel
def t49033 : CertTree := (.branch false t84994 [(2,t84995),(4,t84996),(7,t84997)])
theorem t49033_ok : checkTreeNode 12 85 10 [1,7,0,2,0,6,5,0,4,9,3] [] [] t49033 = true := by
  dsimp only [t49033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84994_ok,t84995_ok,t84996_ok,t84997_ok]
  decide +kernel
def t49032 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t49032_ok : checkTreeNode 12 85 10 [1,7,0,2,0,6,5,9,4,0,3] [] [] t49032 = true := by
  decide +kernel
def t49031 : CertTree := (.conflictDup 3 5 5 7)
theorem t49031_ok : checkTreeNode 12 85 10 [1,7,0,2,9,6,5,0,4,0,3] [] [] t49031 = true := by
  decide +kernel
def t49030 : CertTree := (.conflictDup 2 4 5 7)
theorem t49030_ok : checkTreeNode 12 85 10 [1,7,9,2,0,6,5,0,4,0,3] [] [] t49030 = true := by
  decide +kernel
def t49029 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t49029_ok : checkTreeNode 12 85 10 [1,7,0,2,0,6,5,0,4,0,3] [9] [] t49029 = true := by
  decide +kernel
def t49028 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t49028_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,5,9,4,8,3] [] [] t49028 = true := by
  decide +kernel
def t49027 : CertTree := (.branch false t84990 [(2,t84991),(4,t84992),(7,t84993)])
theorem t49027_ok : checkTreeNode 12 85 10 [1,6,0,2,0,9,5,0,4,8,3] [] [] t49027 = true := by
  dsimp only [t49027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84990_ok,t84991_ok,t84992_ok,t84993_ok]
  decide +kernel
def t49026 : CertTree := (.conflictDup 3 5 9 11)
theorem t49026_ok : checkTreeNode 12 85 10 [1,6,0,2,9,0,5,0,4,8,3] [] [] t49026 = true := by
  decide +kernel
def t49025 : CertTree := (.conflictDup 2 4 9 11)
theorem t49025_ok : checkTreeNode 12 85 10 [1,6,9,2,0,0,5,0,4,8,3] [] [] t49025 = true := by
  decide +kernel
def t49024 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t49024_ok : checkTreeNode 12 85 10 [1,6,0,2,0,0,5,0,4,8,3] [9] [] t49024 = true := by
  decide +kernel
def t49023 : CertTree := (.conflictDup 5 7 8 10)
theorem t49023_ok : checkTreeNode 12 85 10 [1,6,0,2,0,8,5,0,4,9,3] [] [] t49023 = true := by
  decide +kernel
def t49022 : CertTree := (.conflictDup 5 7 7 9)
theorem t49022_ok : checkTreeNode 12 85 10 [1,6,0,2,0,8,5,9,4,0,3] [] [] t49022 = true := by
  decide +kernel
def t49021 : CertTree := (.dual 10004 [(455,p 0xb96a4972d071683094144a083c718838c2),(454,p 0x2e5a9254941c420c2c418820c2)] [])
theorem t49021_ok : checkTreeNode 12 85 10 [1,6,0,2,9,8,5,0,4,0,3] [] [] t49021 = true := by
  decide +kernel
def t49020 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t49020_ok : checkTreeNode 12 85 10 [1,6,9,2,0,8,5,0,4,0,3] [] [] t49020 = true := by
  decide +kernel
def t49019 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t49019_ok : checkTreeNode 12 85 10 [1,6,0,2,0,8,5,0,4,0,3] [9] [] t49019 = true := by
  decide +kernel
def t49018 : CertTree := (.advance 3 5 t84989)
theorem t49018_ok : checkTreeNode 12 85 10 [1,6,0,2,8,0,5,0,4,9,3] [] [] t49018 = true := by
  dsimp only [t49018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84989_ok]
  decide +kernel
def t49017 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t49017_ok : checkTreeNode 12 85 10 [1,6,0,2,8,0,5,9,4,0,3] [] [] t49017 = true := by
  decide +kernel
def t49016 : CertTree := (.dual 33 [(1,p 0xb96a4972d071483094144a083c618830c2),(2,p 0x2e5a925ca41c4a0c34518828c2),(10,p 0x5294)] [])
theorem t49016_ok : checkTreeNode 12 85 10 [1,6,0,2,8,9,5,0,4,0,3] [] [] t49016 = true := by
  decide +kernel
def t49015 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49015_ok : checkTreeNode 12 85 10 [1,6,9,2,8,0,5,0,4,0,3] [] [] t49015 = true := by
  decide +kernel
def t49014 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t49014_ok : checkTreeNode 12 85 10 [1,6,0,2,8,0,5,0,4,0,3] [9] [] t49014 = true := by
  decide +kernel
def t49013 : CertTree := (.advance 8 10 t84988)
theorem t49013_ok : checkTreeNode 12 85 10 [1,7,0,2,0,5,0,0,4,6,3] [] [] t49013 = true := by
  dsimp only [t49013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84988_ok]
  decide +kernel
def t49012 : CertTree := (.branch false t84984 [(2,t84985),(4,t84986),(7,t84987)])
theorem t49012_ok : checkTreeNode 12 85 10 [1,7,0,2,0,5,6,0,4,9,3] [] [] t49012 = true := by
  dsimp only [t49012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84984_ok,t84985_ok,t84986_ok,t84987_ok]
  decide +kernel
def t49011 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t49011_ok : checkTreeNode 12 85 10 [1,7,0,2,0,5,6,9,4,0,3] [] [] t49011 = true := by
  decide +kernel
def t49010 : CertTree := (.conflictDup 3 5 5 7)
theorem t49010_ok : checkTreeNode 12 85 10 [1,7,0,2,9,5,6,0,4,0,3] [] [] t49010 = true := by
  decide +kernel
def t49009 : CertTree := (.conflictDup 2 4 5 7)
theorem t49009_ok : checkTreeNode 12 85 10 [1,7,9,2,0,5,6,0,4,0,3] [] [] t49009 = true := by
  decide +kernel
def t49008 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t49008_ok : checkTreeNode 12 85 10 [1,7,0,2,0,5,6,0,4,0,3] [9] [] t49008 = true := by
  decide +kernel
def t49007 : CertTree := (.branch false t84980 [(2,t84981),(4,t84982),(6,t84983)])
theorem t49007_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,0,9,4,8,3] [] [] t49007 = true := by
  dsimp only [t49007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84980_ok,t84981_ok,t84982_ok,t84983_ok]
  decide +kernel
def t49006 : CertTree := (.branch false t84976 [(2,t84977),(4,t84978),(7,t84979)])
theorem t49006_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,9,0,4,8,3] [] [] t49006 = true := by
  dsimp only [t49006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84976_ok,t84977_ok,t84978_ok,t84979_ok]
  decide +kernel
def t49005 : CertTree := (.conflictDup 3 5 9 11)
theorem t49005_ok : checkTreeNode 12 85 10 [1,6,0,2,9,5,0,0,4,8,3] [] [] t49005 = true := by
  decide +kernel
def t49004 : CertTree := (.conflictDup 2 4 9 11)
theorem t49004_ok : checkTreeNode 12 85 10 [1,6,9,2,0,5,0,0,4,8,3] [] [] t49004 = true := by
  decide +kernel
def t49003 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t49003_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,0,0,4,8,3] [9] [] t49003 = true := by
  decide +kernel
def t49002 : CertTree := (.conflictDup 7 9 9 11)
theorem t49002_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,0,8,4,9,3] [] [] t49002 = true := by
  decide +kernel
def t49001 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t49001_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,9,8,4,0,3] [] [] t49001 = true := by
  decide +kernel
def t49000 : CertTree := (.dual 9997 [(333,p 0xb96a48b520b94730939449c834618830c2),(500,p 0xb96a48b520992730739439c834518828c2),(1000,p 0xb96a48739c18c6)] [])
theorem t49000_ok : checkTreeNode 12 85 10 [1,6,0,2,9,5,0,8,4,0,3] [] [] t49000 = true := by
  decide +kernel
def t48999 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t48999_ok : checkTreeNode 12 85 10 [1,6,9,2,0,5,0,8,4,0,3] [] [] t48999 = true := by
  decide +kernel
def t48998 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t48998_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,0,8,4,0,3] [9] [] t48998 = true := by
  decide +kernel
def t48997 : CertTree := (.conflictDup 5 7 8 10)
theorem t48997_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,8,0,4,9,3] [] [] t48997 = true := by
  decide +kernel
def t48996 : CertTree := (.conflictDup 5 7 7 9)
theorem t48996_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,8,9,4,0,3] [] [] t48996 = true := by
  decide +kernel
def t48995 : CertTree := (.dual 33 [(1,p 0xb96a4972d071483094144a083c618830c2),(2,p 0x2e5a925ca41c4a0c34518828c2),(10,p 0x5294)] [])
theorem t48995_ok : checkTreeNode 12 85 10 [1,6,0,2,9,5,8,0,4,0,3] [] [] t48995 = true := by
  decide +kernel
def t48994 : CertTree := (.dual 5000 [(111,p 0xb96a495250712830f1ca40a51852882942),(667,p 0x172d49264a0e21061e2948),(444,p 0xb96a49121071a2948)] [])
theorem t48994_ok : checkTreeNode 12 85 10 [1,6,9,2,0,5,8,0,4,0,3] [] [] t48994 = true := by
  decide +kernel
def t48993 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t48993_ok : checkTreeNode 12 85 10 [1,6,0,2,0,5,8,0,4,0,3] [9] [] t48993 = true := by
  decide +kernel
def t25220 : CertTree := (.conflictDup 6 8 8 11)
theorem t25220_ok : checkTreeNode 12 85 9 [1,0,0,2,0,7,5,8,4,6,3] [] [] t25220 = true := by
  decide +kernel
def t25219 : CertTree := (.conflictDup 3 5 8 10)
theorem t25219_ok : checkTreeNode 12 85 9 [1,0,0,2,8,7,5,0,4,6,3] [] [] t25219 = true := by
  decide +kernel
def t25218 : CertTree := (.conflictDup 2 4 8 10)
theorem t25218_ok : checkTreeNode 12 85 9 [1,0,8,2,0,7,5,0,4,6,3] [] [] t25218 = true := by
  decide +kernel
def t25217 : CertTree := (.conflictDup 0 2 9 11)
theorem t25217_ok : checkTreeNode 12 85 9 [1,8,0,2,0,7,5,0,4,6,3] [] [] t25217 = true := by
  decide +kernel
def t25216 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t25216_ok : checkTreeNode 12 85 9 [1,0,0,2,0,7,5,0,4,6,3] [8] [] t25216 = true := by
  decide +kernel
def t25215 : CertTree := (.advance 9 11 t49034)
theorem t25215_ok : checkTreeNode 12 85 9 [1,7,0,2,0,0,5,0,4,6,3] [] [] t25215 = true := by
  dsimp only [t25215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49034_ok]
  decide +kernel
def t25214 : CertTree := (.branch false t49029 [(2,t49030),(4,t49031),(7,t49032),(9,t49033)])
theorem t25214_ok : checkTreeNode 12 85 9 [1,7,0,2,0,6,5,0,4,0,3] [] [] t25214 = true := by
  dsimp only [t25214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49029_ok,t49030_ok,t49031_ok,t49032_ok,t49033_ok]
  decide +kernel
def t25213 : CertTree := (.branch false t49024 [(2,t49025),(4,t49026),(5,t49027),(7,t49028)])
theorem t25213_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,5,0,4,8,3] [] [] t25213 = true := by
  dsimp only [t25213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49024_ok,t49025_ok,t49026_ok,t49027_ok,t49028_ok]
  decide +kernel
def t25212 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t25212_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,5,8,4,0,3] [] [] t25212 = true := by
  decide +kernel
def t25211 : CertTree := (.branch false t49019 [(2,t49020),(4,t49021),(7,t49022),(9,t49023)])
theorem t25211_ok : checkTreeNode 12 85 9 [1,6,0,2,0,8,5,0,4,0,3] [] [] t25211 = true := by
  dsimp only [t25211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49019_ok,t49020_ok,t49021_ok,t49022_ok,t49023_ok]
  decide +kernel
def t25210 : CertTree := (.branch false t49014 [(2,t49015),(5,t49016),(7,t49017),(9,t49018)])
theorem t25210_ok : checkTreeNode 12 85 9 [1,6,0,2,8,0,5,0,4,0,3] [] [] t25210 = true := by
  dsimp only [t25210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49014_ok,t49015_ok,t49016_ok,t49017_ok,t49018_ok]
  decide +kernel
def t25209 : CertTree := (.dual 10001 [(263,p 0x172d492e5a0e4d11ca40c51852882942),(790,p 0x5cb524b9283913c62902946),(789,p 0x2e5a9244841c79a2948)] [])
theorem t25209_ok : checkTreeNode 12 85 9 [1,6,8,2,0,0,5,0,4,0,3] [] [] t25209 = true := by
  decide +kernel
def t25208 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t25208_ok : checkTreeNode 12 85 9 [1,6,0,2,0,0,5,0,4,0,3] [8] [] t25208 = true := by
  decide +kernel
def t25207 : CertTree := (.conflictDup 5 7 7 9)
theorem t25207_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,7,8,4,6,3] [] [] t25207 = true := by
  decide +kernel
def t25206 : CertTree := (.conflictDup 4 6 8 11)
theorem t25206_ok : checkTreeNode 12 85 9 [1,0,0,2,8,5,7,0,4,6,3] [] [] t25206 = true := by
  decide +kernel
def t25205 : CertTree := (.conflictDup 2 4 8 10)
theorem t25205_ok : checkTreeNode 12 85 9 [1,0,8,2,0,5,7,0,4,6,3] [] [] t25205 = true := by
  decide +kernel
def t25204 : CertTree := (.conflictDup 0 2 9 11)
theorem t25204_ok : checkTreeNode 12 85 9 [1,8,0,2,0,5,7,0,4,6,3] [] [] t25204 = true := by
  decide +kernel
def t25203 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t25203_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,7,0,4,6,3] [8] [] t25203 = true := by
  decide +kernel
def t25202 : CertTree := (.advance 9 11 t49013)
theorem t25202_ok : checkTreeNode 12 85 9 [1,7,0,2,0,5,0,0,4,6,3] [] [] t25202 = true := by
  dsimp only [t25202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49013_ok]
  decide +kernel
def t25201 : CertTree := (.branch false t49008 [(2,t49009),(4,t49010),(7,t49011),(9,t49012)])
theorem t25201_ok : checkTreeNode 12 85 9 [1,7,0,2,0,5,6,0,4,0,3] [] [] t25201 = true := by
  dsimp only [t25201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49008_ok,t49009_ok,t49010_ok,t49011_ok,t49012_ok]
  decide +kernel
def t25200 : CertTree := (.branch false t49003 [(2,t49004),(4,t49005),(6,t49006),(7,t49007)])
theorem t25200_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,0,0,4,8,3] [] [] t25200 = true := by
  dsimp only [t25200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49003_ok,t49004_ok,t49005_ok,t49006_ok,t49007_ok]
  decide +kernel
def t25199 : CertTree := (.branch false t48998 [(2,t48999),(4,t49000),(6,t49001),(9,t49002)])
theorem t25199_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,0,8,4,0,3] [] [] t25199 = true := by
  dsimp only [t25199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48998_ok,t48999_ok,t49000_ok,t49001_ok,t49002_ok]
  decide +kernel
def t25198 : CertTree := (.branch false t48993 [(2,t48994),(4,t48995),(7,t48996),(9,t48997)])
theorem t25198_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,8,0,4,0,3] [] [] t25198 = true := by
  dsimp only [t25198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48993_ok,t48994_ok,t48995_ok,t48996_ok,t48997_ok]
  decide +kernel
def t25197 : CertTree := (.dual 11 [(1,p 0x172d492ea92730739439c834518828c2),(1,p 0xb96a4933c739818c6)] [])
theorem t25197_ok : checkTreeNode 12 85 9 [1,6,0,2,8,5,0,0,4,0,3] [] [] t25197 = true := by
  decide +kernel
def t25196 : CertTree := (.dual 10001 [(263,p 0x172d492eb9273111ca40c51852882942),(790,p 0x5cb524ba641cc3c62902946),(789,p 0x2e5a924511ce61a2948)] [])
theorem t25196_ok : checkTreeNode 12 85 9 [1,6,8,2,0,5,0,0,4,0,3] [] [] t25196 = true := by
  decide +kernel
def t25195 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t25195_ok : checkTreeNode 12 85 9 [1,6,0,2,0,5,0,0,4,0,3] [8] [] t25195 = true := by
  decide +kernel
def t12331 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t12331_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,6,7,4,5,3] [] [] t12331 = true := by
  decide +kernel
def t12330 : CertTree := (.dual 10000 [(909,p 0x5ca41c4a0c3c72905922082),(1818,p 0x42102c529048a1082),(455,p 0xa1082)] [])
theorem t12330_ok : checkTreeNode 12 85 8 [1,0,0,2,0,7,6,0,4,5,3] [] [] t12330 = true := by
  decide +kernel
def t12329 : CertTree := (.conflictDup 3 5 8 10)
theorem t12329_ok : checkTreeNode 12 85 8 [1,0,0,2,7,0,6,0,4,5,3] [] [] t12329 = true := by
  decide +kernel
def t12328 : CertTree := (.conflictDup 2 4 8 10)
theorem t12328_ok : checkTreeNode 12 85 8 [1,0,7,2,0,0,6,0,4,5,3] [] [] t12328 = true := by
  decide +kernel
def t12327 : CertTree := (.conflictDup 0 2 9 11)
theorem t12327_ok : checkTreeNode 12 85 8 [1,7,0,2,0,0,6,0,4,5,3] [] [] t12327 = true := by
  decide +kernel
def t12326 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t12326_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,6,0,4,5,3] [7] [] t12326 = true := by
  decide +kernel
def t12325 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12325_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,7,4,5,3] [] [] t12325 = true := by
  decide +kernel
def t12324 : CertTree := (.dual 10000 [(909,p 0x5ca41c4a0c3c72905922082),(1818,p 0x42102c529048a1082),(455,p 0xa1082)] [])
theorem t12324_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,7,0,4,5,3] [] [] t12324 = true := by
  decide +kernel
def t12323 : CertTree := (.conflictDup 3 5 8 10)
theorem t12323_ok : checkTreeNode 12 85 8 [1,0,0,2,7,6,0,0,4,5,3] [] [] t12323 = true := by
  decide +kernel
def t12322 : CertTree := (.conflictDup 2 4 8 10)
theorem t12322_ok : checkTreeNode 12 85 8 [1,0,7,2,0,6,0,0,4,5,3] [] [] t12322 = true := by
  decide +kernel
def t12321 : CertTree := (.conflictDup 0 2 9 11)
theorem t12321_ok : checkTreeNode 12 85 8 [1,7,0,2,0,6,0,0,4,5,3] [] [] t12321 = true := by
  decide +kernel
def t12320 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12320_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,0,4,5,3] [7] [] t12320 = true := by
  decide +kernel
def t12319 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t12319_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,5,7,4,6,3] [] [] t12319 = true := by
  decide +kernel
def t12318 : CertTree := (.branch false t25216 [(1,t25217),(2,t25218),(4,t25219),(7,t25220)])
theorem t12318_ok : checkTreeNode 12 85 8 [1,0,0,2,0,7,5,0,4,6,3] [] [] t12318 = true := by
  dsimp only [t12318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25216_ok,t25217_ok,t25218_ok,t25219_ok,t25220_ok]
  decide +kernel
def t12317 : CertTree := (.conflictDup 3 5 9 11)
theorem t12317_ok : checkTreeNode 12 85 8 [1,0,0,2,7,0,5,0,4,6,3] [] [] t12317 = true := by
  decide +kernel
def t12316 : CertTree := (.conflictDup 2 4 9 11)
theorem t12316_ok : checkTreeNode 12 85 8 [1,0,7,2,0,0,5,0,4,6,3] [] [] t12316 = true := by
  decide +kernel
def t12315 : CertTree := (.advance 0 2 t25215)
theorem t12315_ok : checkTreeNode 12 85 8 [1,7,0,2,0,0,5,0,4,6,3] [] [] t12315 = true := by
  dsimp only [t12315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25215_ok]
  decide +kernel
def t12314 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t12314_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,5,0,4,6,3] [7] [] t12314 = true := by
  decide +kernel
def t12313 : CertTree := (.conflictDup 5 7 8 10)
theorem t12313_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,5,0,4,7,3] [] [] t12313 = true := by
  decide +kernel
def t12312 : CertTree := (.conflictDup 5 7 7 9)
theorem t12312_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,5,7,4,0,3] [] [] t12312 = true := by
  decide +kernel
def t12311 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t12311_ok : checkTreeNode 12 85 8 [1,0,0,2,7,6,5,0,4,0,3] [] [] t12311 = true := by
  decide +kernel
def t12310 : CertTree := (.dual 10002 [(882,p 0x172d492e4a0e25061e394818a3122082),(294,p 0x172d492e4a0e21061e314814a3122082),(295,p 0x5cb524990838d18a4122082),(588,p 0x1729490a1082)] [])
theorem t12310_ok : checkTreeNode 12 85 8 [1,0,7,2,0,6,5,0,4,0,3] [] [] t12310 = true := by
  decide +kernel
def t12309 : CertTree := (.advance 0 2 t25214)
theorem t12309_ok : checkTreeNode 12 85 8 [1,7,0,2,0,6,5,0,4,0,3] [] [] t12309 = true := by
  dsimp only [t12309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25214_ok]
  decide +kernel
def t12308 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t12308_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,5,0,4,0,3] [7] [] t12308 = true := by
  decide +kernel
def t12307 : CertTree := (.branch false t25208 [(2,t25209),(4,t25210),(5,t25211),(7,t25212),(9,t25213)])
theorem t12307_ok : checkTreeNode 12 85 8 [1,6,0,2,0,0,5,0,4,0,3] [] [] t12307 = true := by
  dsimp only [t12307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25208_ok,t25209_ok,t25210_ok,t25211_ok,t25212_ok,t25213_ok]
  decide +kernel
def t12306 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t12306_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,7,4,6,3] [] [] t12306 = true := by
  decide +kernel
def t12305 : CertTree := (.branch false t25203 [(1,t25204),(2,t25205),(4,t25206),(7,t25207)])
theorem t12305_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,7,0,4,6,3] [] [] t12305 = true := by
  dsimp only [t12305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25203_ok,t25204_ok,t25205_ok,t25206_ok,t25207_ok]
  decide +kernel
def t12304 : CertTree := (.conflictDup 3 5 9 11)
theorem t12304_ok : checkTreeNode 12 85 8 [1,0,0,2,7,5,0,0,4,6,3] [] [] t12304 = true := by
  decide +kernel
def t12303 : CertTree := (.conflictDup 2 4 9 11)
theorem t12303_ok : checkTreeNode 12 85 8 [1,0,7,2,0,5,0,0,4,6,3] [] [] t12303 = true := by
  decide +kernel
def t12302 : CertTree := (.advance 0 2 t25202)
theorem t12302_ok : checkTreeNode 12 85 8 [1,7,0,2,0,5,0,0,4,6,3] [] [] t12302 = true := by
  dsimp only [t12302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25202_ok]
  decide +kernel
def t12301 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t12301_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,0,4,6,3] [7] [] t12301 = true := by
  decide +kernel
def t12300 : CertTree := (.conflictDup 5 7 8 10)
theorem t12300_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,6,0,4,7,3] [] [] t12300 = true := by
  decide +kernel
def t12299 : CertTree := (.conflictDup 5 7 7 9)
theorem t12299_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,6,7,4,0,3] [] [] t12299 = true := by
  decide +kernel
def t12298 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t12298_ok : checkTreeNode 12 85 8 [1,0,0,2,7,5,6,0,4,0,3] [] [] t12298 = true := by
  decide +kernel
def t12297 : CertTree := (.dual 10002 [(882,p 0x172d492e4a0e25061e394818a3122082),(294,p 0x172d492e4a0e21061e314814a3122082),(295,p 0x5cb524990838d18a4122082),(588,p 0x1729490a1082)] [])
theorem t12297_ok : checkTreeNode 12 85 8 [1,0,7,2,0,5,6,0,4,0,3] [] [] t12297 = true := by
  decide +kernel
def t12296 : CertTree := (.advance 0 2 t25201)
theorem t12296_ok : checkTreeNode 12 85 8 [1,7,0,2,0,5,6,0,4,0,3] [] [] t12296 = true := by
  dsimp only [t12296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25201_ok]
  decide +kernel
def t12295 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t12295_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,6,0,4,0,3] [7] [] t12295 = true := by
  decide +kernel
def t12294 : CertTree := (.branch false t25195 [(2,t25196),(4,t25197),(6,t25198),(7,t25199),(9,t25200)])
theorem t12294_ok : checkTreeNode 12 85 8 [1,6,0,2,0,5,0,0,4,0,3] [] [] t12294 = true := by
  dsimp only [t12294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25195_ok,t25196_ok,t25197_ok,t25198_ok,t25199_ok,t25200_ok]
  decide +kernel
def t5196 : CertTree := (.dual 10000 [(278,p 0x5513c72905922082),(833,p 0x4d13c62905922082),(139,p 0x3cf34629048a1082),(972,p 0x3cf2c529048a1082),(556,p 0x3cd14a50a1082)] [])
theorem t5196_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,6,4,5,3] [] [] t5196 = true := by
  decide +kernel
def t5195 : CertTree := (.branch false t12326 [(1,t12327),(2,t12328),(4,t12329),(5,t12330),(7,t12331)])
theorem t5195_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,6,0,4,5,3] [] [] t5195 = true := by
  dsimp only [t5195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12326_ok,t12327_ok,t12328_ok,t12329_ok,t12330_ok,t12331_ok]
  decide +kernel
def t5194 : CertTree := (.branch false t12320 [(1,t12321),(2,t12322),(4,t12323),(6,t12324),(7,t12325)])
theorem t5194_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,0,0,4,5,3] [] [] t5194 = true := by
  dsimp only [t5194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12320_ok,t12321_ok,t12322_ok,t12323_ok,t12324_ok,t12325_ok]
  decide +kernel
def t5193 : CertTree := (.conflictDup 3 5 9 11)
theorem t5193_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,0,0,4,5,3] [] [] t5193 = true := by
  decide +kernel
def t5192 : CertTree := (.conflictDup 2 4 9 11)
theorem t5192_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,0,0,4,5,3] [] [] t5192 = true := by
  decide +kernel
def t5191 : CertTree := (.dual 10000 [(1111,p 0xba679a31482c418820c2),(1111,p 0x113cd2c529020c6),(2222,p 0x2279a294a),(2223,p 0x1e318c)] [])
theorem t5191_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,0,0,4,5,3] [] [] t5191 = true := by
  decide +kernel
def t5190 : CertTree := (.dual 48 [(2,p 0x175d34472906962882),(1,p 0x174d13c62905922082),(2,p 0x174513c62904922082),(3,p 0x1144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t5190_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,0,4,5,3] [6] [] t5190 = true := by
  decide +kernel
def t5189 : CertTree := (.branch false t12314 [(1,t12315),(2,t12316),(4,t12317),(5,t12318),(7,t12319)])
theorem t5189_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,0,4,6,3] [] [] t5189 = true := by
  dsimp only [t5189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12314_ok,t12315_ok,t12316_ok,t12317_ok,t12318_ok,t12319_ok]
  decide +kernel
def t5188 : CertTree := (.dual 10003 [(357,p 0x2e5a922d4816a3934462905922082),(1072,p 0x172d4916a4113c62905922082),(357,p 0x14a50d18a50a1082),(357,p 0x529414a50a1082)] [])
theorem t5188_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,6,4,0,3] [] [] t5188 = true := by
  decide +kernel
def t5187 : CertTree := (.branch false t12308 [(1,t12309),(2,t12310),(4,t12311),(7,t12312),(9,t12313)])
theorem t5187_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,5,0,4,0,3] [] [] t5187 = true := by
  dsimp only [t5187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12308_ok,t12309_ok,t12310_ok,t12311_ok,t12312_ok,t12313_ok]
  decide +kernel
def t5186 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t5186_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,5,0,4,0,3] [] [] t5186 = true := by
  decide +kernel
def t5185 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t5185_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,5,0,4,0,3] [] [] t5185 = true := by
  decide +kernel
def t5184 : CertTree := (.advance 0 2 t12307)
theorem t5184_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,5,0,4,0,3] [] [] t5184 = true := by
  dsimp only [t5184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12307_ok]
  decide +kernel
def t5183 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t5183_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,0,4,0,3] [6] [] t5183 = true := by
  decide +kernel
def t5182 : CertTree := (.branch false t12301 [(1,t12302),(2,t12303),(4,t12304),(6,t12305),(7,t12306)])
theorem t5182_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,0,4,6,3] [] [] t5182 = true := by
  dsimp only [t5182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12301_ok,t12302_ok,t12303_ok,t12304_ok,t12305_ok,t12306_ok]
  decide +kernel
def t5181 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5181_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,6,4,0,3] [] [] t5181 = true := by
  decide +kernel
def t5180 : CertTree := (.branch false t12295 [(1,t12296),(2,t12297),(4,t12298),(7,t12299),(9,t12300)])
theorem t5180_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,6,0,4,0,3] [] [] t5180 = true := by
  dsimp only [t5180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12295_ok,t12296_ok,t12297_ok,t12298_ok,t12299_ok,t12300_ok]
  decide +kernel
def t5179 : CertTree := (.dual 10002 [(531,p 0x2e5a925d724e61072873906962882),(439,p 0x2e5a925d320e60e72873906962882),(151,p 0x2e5a9254739c48a1082),(19,p 0xb96a4931ce70a1082),(15,p 0xb94a4931ce70a1082),(370,p 0xb94a4911ce70a1082),(195,p 0x16a5111ce70a1082),(337,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t5179_ok : checkTreeNode 12 85 7 [1,0,0,2,6,5,0,0,4,0,3] [] [] t5179 = true := by
  decide +kernel
def t5178 : CertTree := (.dual 10004 [(152,p 0x2e5a925d524e61e39481ca31a3082),(1212,p 0x2e5a925d320e61e314814a3122082),(151,p 0x2e5a9244f1ce61a314814a3122082),(152,p 0xb94a48f1ce60a1082),(606,p 0xa52839ce)] [])
theorem t5178_ok : checkTreeNode 12 85 7 [1,0,6,2,0,5,0,0,4,0,3] [] [] t5178 = true := by
  decide +kernel
def t5177 : CertTree := (.advance 0 2 t12294)
theorem t5177_ok : checkTreeNode 12 85 7 [1,6,0,2,0,5,0,0,4,0,3] [] [] t5177 = true := by
  dsimp only [t5177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12294_ok]
  decide +kernel
def t5176 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t5176_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,0,4,0,3] [6] [] t5176 = true := by
  decide +kernel
def t1844 : CertTree := (.conflictDup 3 5 9 11)
theorem t1844_ok : checkTreeNode 12 85 6 [1,0,0,2,5,0,0,0,0,4,3] [] [] t1844 = true := by
  decide +kernel
def t1843 : CertTree := (.conflictDup 2 4 9 11)
theorem t1843_ok : checkTreeNode 12 85 6 [1,0,5,2,0,0,0,0,0,4,3] [] [] t1843 = true := by
  decide +kernel
def t1841 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t1841_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,0,0,4,3] [5] [] t1841 = true := by
  decide +kernel
def t1840 : CertTree := (.branch false t5190 [(1,t5191),(2,t5192),(4,t5193),(5,t5194),(6,t5195),(7,t5196)])
theorem t1840_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,0,4,5,3] [] [] t1840 = true := by
  dsimp only [t1840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5190_ok,t5191_ok,t5192_ok,t5193_ok,t5194_ok,t5195_ok,t5196_ok]
  decide +kernel
def t1839 : CertTree := (.dual 10003 [(476,p 0x5cb5245a905533c72905922082),(953,p 0x5cb5245a904d13c62905922082),(476,p 0x5a9434b14a40a1082)] [])
theorem t1839_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,5,4,0,3] [] [] t1839 = true := by
  decide +kernel
def t1838 : CertTree := (.branch false t5183 [(1,t5184),(2,t5185),(4,t5186),(5,t5187),(7,t5188),(9,t5189)])
theorem t1838_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,5,0,4,0,3] [] [] t1838 = true := by
  dsimp only [t1838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5183_ok,t5184_ok,t5185_ok,t5186_ok,t5187_ok,t5188_ok,t5189_ok]
  decide +kernel
def t1837 : CertTree := (.branch false t5176 [(1,t5177),(2,t5178),(4,t5179),(6,t5180),(7,t5181),(9,t5182)])
theorem t1837_ok : checkTreeNode 12 85 6 [1,0,0,2,0,5,0,0,4,0,3] [] [] t1837 = true := by
  dsimp only [t1837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5176_ok,t5177_ok,t5178_ok,t5179_ok,t5180_ok,t5181_ok,t5182_ok]
  decide +kernel
end Pure12L85
