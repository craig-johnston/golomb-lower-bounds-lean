import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225649 : CertTree := (.conflictDup 2 5 7 9)
theorem t225649_ok : checkTreeNode 11 72 15 [3,9,14,4,1,10,7,13,6,2] [] [] t225649 = true := by
  decide +kernel
def t225648 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225648_ok : checkTreeNode 11 72 15 [3,9,0,4,1,10,7,13,6,2] [14] [] t225648 = true := by
  decide +kernel
def t225647 : CertTree := (.conflictDup 2 6 6 10)
theorem t225647_ok : checkTreeNode 11 72 15 [3,7,14,4,1,11,13,9,6,2] [] [] t225647 = true := by
  decide +kernel
def t225646 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t225646_ok : checkTreeNode 11 72 15 [3,7,0,4,1,11,13,9,6,2] [14] [] t225646 = true := by
  decide +kernel
def t225645 : CertTree := (.conflictDup 2 6 6 10)
theorem t225645_ok : checkTreeNode 11 72 15 [3,6,14,4,1,11,13,7,8,2] [] [] t225645 = true := by
  decide +kernel
def t225644 : CertTree := (.dual 11 [(1,p 0x3c518828c2)] [])
theorem t225644_ok : checkTreeNode 11 72 15 [3,6,0,4,1,11,13,7,8,2] [14] [] t225644 = true := by
  decide +kernel
def t219973 : CertTree := (.branch false t225648 [(2,t225649)])
theorem t219973_ok : checkTreeNode 11 72 14 [3,9,0,4,1,10,7,13,6,2] [] [] t219973 = true := by
  dsimp only [t219973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225648_ok,t225649_ok]
  decide +kernel
def t219972 : CertTree := (.conflictDup 2 4 5 7)
theorem t219972_ok : checkTreeNode 11 72 14 [3,9,13,4,1,10,7,0,6,2] [] [] t219972 = true := by
  decide +kernel
def t219971 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219971_ok : checkTreeNode 11 72 14 [3,9,0,4,1,10,7,0,6,2] [13] [] t219971 = true := by
  decide +kernel
def t219970 : CertTree := (.branch false t225646 [(2,t225647)])
theorem t219970_ok : checkTreeNode 11 72 14 [3,7,0,4,1,11,13,9,6,2] [] [] t219970 = true := by
  dsimp only [t219970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225646_ok,t225647_ok]
  decide +kernel
def t219969 : CertTree := (.conflictDup 2 4 7 10)
theorem t219969_ok : checkTreeNode 11 72 14 [3,7,13,4,1,11,0,9,6,2] [] [] t219969 = true := by
  decide +kernel
def t219968 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t219968_ok : checkTreeNode 11 72 14 [3,7,0,4,1,11,0,9,6,2] [13] [] t219968 = true := by
  decide +kernel
def t219967 : CertTree := (.conflictDup 4 7 7 10)
theorem t219967_ok : checkTreeNode 11 72 14 [3,7,0,4,1,11,9,13,6,2] [] [] t219967 = true := by
  decide +kernel
def t219966 : CertTree := (.conflictDup 1 3 5 7)
theorem t219966_ok : checkTreeNode 11 72 14 [3,7,13,4,1,11,9,0,6,2] [] [] t219966 = true := by
  decide +kernel
def t219965 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t219965_ok : checkTreeNode 11 72 14 [3,7,0,4,1,11,9,0,6,2] [13] [] t219965 = true := by
  decide +kernel
def t219964 : CertTree := (.branch false t225644 [(2,t225645)])
theorem t219964_ok : checkTreeNode 11 72 14 [3,6,0,4,1,11,13,7,8,2] [] [] t219964 = true := by
  dsimp only [t219964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225644_ok,t225645_ok]
  decide +kernel
def t219963 : CertTree := (.conflictDup 2 4 7 10)
theorem t219963_ok : checkTreeNode 11 72 14 [3,6,13,4,1,11,0,7,8,2] [] [] t219963 = true := by
  decide +kernel
def t219962 : CertTree := (.dual 2 [(1,p 0x1ce70e18c4)] [])
theorem t219962_ok : checkTreeNode 11 72 14 [3,6,0,4,1,11,0,7,8,2] [13] [] t219962 = true := by
  decide +kernel
def t219961 : CertTree := (.conflictDup 3 7 7 10)
theorem t219961_ok : checkTreeNode 11 72 14 [3,6,0,4,1,11,7,13,8,2] [] [] t219961 = true := by
  decide +kernel
def t219960 : CertTree := (.conflictDup 2 5 5 7)
theorem t219960_ok : checkTreeNode 11 72 14 [3,6,13,4,1,11,7,0,8,2] [] [] t219960 = true := by
  decide +kernel
def t219959 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t219959_ok : checkTreeNode 11 72 14 [3,6,0,4,1,11,7,0,8,2] [13] [] t219959 = true := by
  decide +kernel
def t207062 : CertTree := (.branch false t219971 [(2,t219972),(7,t219973)])
theorem t207062_ok : checkTreeNode 11 72 13 [3,9,0,4,1,10,7,0,6,2] [] [] t207062 = true := by
  dsimp only [t207062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219971_ok,t219972_ok,t219973_ok]
  decide +kernel
def t207061 : CertTree := (.conflictDup 3 6 7 10)
theorem t207061_ok : checkTreeNode 11 72 13 [3,7,0,4,1,12,11,9,6,2] [] [] t207061 = true := by
  decide +kernel
def t207060 : CertTree := (.conflictDup 2 5 7 10)
theorem t207060_ok : checkTreeNode 11 72 13 [3,7,12,4,1,0,11,9,6,2] [] [] t207060 = true := by
  decide +kernel
def t207059 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207059_ok : checkTreeNode 11 72 13 [3,7,0,4,1,0,11,9,6,2] [12] [] t207059 = true := by
  decide +kernel
def t207058 : CertTree := (.branch false t219968 [(2,t219969),(6,t219970)])
theorem t207058_ok : checkTreeNode 11 72 13 [3,7,0,4,1,11,0,9,6,2] [] [] t207058 = true := by
  dsimp only [t207058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219968_ok,t219969_ok,t219970_ok]
  decide +kernel
def t207057 : CertTree := (.conflictDup 3 6 7 9)
theorem t207057_ok : checkTreeNode 11 72 13 [3,7,0,4,1,12,9,11,6,2] [] [] t207057 = true := by
  decide +kernel
def t207056 : CertTree := (.conflictDup 1 3 7 10)
theorem t207056_ok : checkTreeNode 11 72 13 [3,7,12,4,1,0,9,11,6,2] [] [] t207056 = true := by
  decide +kernel
def t207055 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207055_ok : checkTreeNode 11 72 13 [3,7,0,4,1,0,9,11,6,2] [12] [] t207055 = true := by
  decide +kernel
def t207054 : CertTree := (.branch false t219965 [(2,t219966),(7,t219967)])
theorem t207054_ok : checkTreeNode 11 72 13 [3,7,0,4,1,11,9,0,6,2] [] [] t207054 = true := by
  dsimp only [t207054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219965_ok,t219966_ok,t219967_ok]
  decide +kernel
def t207053 : CertTree := (.conflictDup 4 6 7 9)
theorem t207053_ok : checkTreeNode 11 72 13 [3,8,0,4,1,12,10,6,7,2] [] [] t207053 = true := by
  decide +kernel
def t207052 : CertTree := (.conflictDup 1 5 6 10)
theorem t207052_ok : checkTreeNode 11 72 13 [3,8,12,4,1,0,10,6,7,2] [] [] t207052 = true := by
  decide +kernel
def t207051 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t207051_ok : checkTreeNode 11 72 13 [3,8,0,4,1,0,10,6,7,2] [12] [] t207051 = true := by
  decide +kernel
def t207050 : CertTree := (.conflictDup 3 6 7 10)
theorem t207050_ok : checkTreeNode 11 72 13 [3,7,0,4,1,12,8,6,9,2] [] [] t207050 = true := by
  decide +kernel
def t207049 : CertTree := (.conflictDup 2 5 7 10)
theorem t207049_ok : checkTreeNode 11 72 13 [3,7,12,4,1,0,8,6,9,2] [] [] t207049 = true := by
  decide +kernel
def t207048 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207048_ok : checkTreeNode 11 72 13 [3,7,0,4,1,0,8,6,9,2] [12] [] t207048 = true := by
  decide +kernel
def t207047 : CertTree := (.conflictDup 4 7 7 10)
theorem t207047_ok : checkTreeNode 11 72 13 [3,8,0,4,1,12,6,10,7,2] [] [] t207047 = true := by
  decide +kernel
def t207046 : CertTree := (.conflictDup 2 5 7 9)
theorem t207046_ok : checkTreeNode 11 72 13 [3,8,12,4,1,0,6,10,7,2] [] [] t207046 = true := by
  decide +kernel
def t207045 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t207045_ok : checkTreeNode 11 72 13 [3,8,0,4,1,0,6,10,7,2] [12] [] t207045 = true := by
  decide +kernel
def t207044 : CertTree := (.conflictDup 4 7 7 10)
theorem t207044_ok : checkTreeNode 11 72 13 [3,7,0,4,1,12,6,8,9,2] [] [] t207044 = true := by
  decide +kernel
def t207043 : CertTree := (.conflictDup 1 3 7 10)
theorem t207043_ok : checkTreeNode 11 72 13 [3,7,12,4,1,0,6,8,9,2] [] [] t207043 = true := by
  decide +kernel
def t207042 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207042_ok : checkTreeNode 11 72 13 [3,7,0,4,1,0,6,8,9,2] [12] [] t207042 = true := by
  decide +kernel
def t207041 : CertTree := (.conflictDup 3 6 7 10)
theorem t207041_ok : checkTreeNode 11 72 13 [3,6,0,4,1,12,11,7,8,2] [] [] t207041 = true := by
  decide +kernel
def t207040 : CertTree := (.conflictDup 2 5 7 10)
theorem t207040_ok : checkTreeNode 11 72 13 [3,6,12,4,1,0,11,7,8,2] [] [] t207040 = true := by
  decide +kernel
def t207039 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207039_ok : checkTreeNode 11 72 13 [3,6,0,4,1,0,11,7,8,2] [12] [] t207039 = true := by
  decide +kernel
def t207038 : CertTree := (.branch false t219962 [(2,t219963),(6,t219964)])
theorem t207038_ok : checkTreeNode 11 72 13 [3,6,0,4,1,11,0,7,8,2] [] [] t207038 = true := by
  dsimp only [t207038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219962_ok,t219963_ok,t219964_ok]
  decide +kernel
def t207037 : CertTree := (.conflictDup 5 7 7 9)
theorem t207037_ok : checkTreeNode 11 72 13 [3,6,0,4,1,12,7,11,8,2] [] [] t207037 = true := by
  decide +kernel
def t207036 : CertTree := (.conflictDup 0 3 7 10)
theorem t207036_ok : checkTreeNode 11 72 13 [3,6,12,4,1,0,7,11,8,2] [] [] t207036 = true := by
  decide +kernel
def t207035 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t207035_ok : checkTreeNode 11 72 13 [3,6,0,4,1,0,7,11,8,2] [12] [] t207035 = true := by
  decide +kernel
def t207034 : CertTree := (.branch false t219959 [(2,t219960),(7,t219961)])
theorem t207034_ok : checkTreeNode 11 72 13 [3,6,0,4,1,11,7,0,8,2] [] [] t207034 = true := by
  dsimp only [t207034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219959_ok,t219960_ok,t219961_ok]
  decide +kernel
def t182522 : CertTree := (.conflictDup 0 2 4 6)
theorem t182522_ok : checkTreeNode 11 72 12 [3,9,0,4,1,11,10,7,6,2] [] [] t182522 = true := by
  decide +kernel
def t182521 : CertTree := (.conflictDup 2 4 7 10)
theorem t182521_ok : checkTreeNode 11 72 12 [3,9,11,4,1,0,10,7,6,2] [] [] t182521 = true := by
  decide +kernel
def t182520 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182520_ok : checkTreeNode 11 72 12 [3,9,0,4,1,0,10,7,6,2] [11] [] t182520 = true := by
  decide +kernel
def t182519 : CertTree := (.conflictDup 3 6 6 8)
theorem t182519_ok : checkTreeNode 11 72 12 [3,10,0,4,1,11,7,9,6,2] [] [] t182519 = true := by
  decide +kernel
def t182518 : CertTree := (.conflictDup 2 4 7 9)
theorem t182518_ok : checkTreeNode 11 72 12 [3,10,11,4,1,0,7,9,6,2] [] [] t182518 = true := by
  decide +kernel
def t182517 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182517_ok : checkTreeNode 11 72 12 [3,10,0,4,1,0,7,9,6,2] [11] [] t182517 = true := by
  decide +kernel
def t182516 : CertTree := (.conflictDup 5 7 7 10)
theorem t182516_ok : checkTreeNode 11 72 12 [3,0,9,4,1,11,7,10,6,2] [] [] t182516 = true := by
  decide +kernel
def t182515 : CertTree := (.conflictDup 1 5 6 10)
theorem t182515_ok : checkTreeNode 11 72 12 [3,11,9,4,1,0,7,10,6,2] [] [] t182515 = true := by
  decide +kernel
def t182514 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t182514_ok : checkTreeNode 11 72 12 [3,0,9,4,1,0,7,10,6,2] [11] [] t182514 = true := by
  decide +kernel
def t182513 : CertTree := (.conflictDup 5 7 7 10)
theorem t182513_ok : checkTreeNode 11 72 12 [3,9,0,4,1,11,7,10,6,2] [] [] t182513 = true := by
  decide +kernel
def t182512 : CertTree := (.conflictDup 2 5 7 9)
theorem t182512_ok : checkTreeNode 11 72 12 [3,9,11,4,1,0,7,10,6,2] [] [] t182512 = true := by
  decide +kernel
def t182511 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182511_ok : checkTreeNode 11 72 12 [3,9,0,4,1,0,7,10,6,2] [11] [] t182511 = true := by
  decide +kernel
def t182510 : CertTree := (.advance 0 2 t207062)
theorem t182510_ok : checkTreeNode 11 72 12 [3,9,0,4,1,10,7,0,6,2] [] [] t182510 = true := by
  dsimp only [t182510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207062_ok]
  decide +kernel
def t182509 : CertTree := (.branch false t207059 [(2,t207060),(5,t207061)])
theorem t182509_ok : checkTreeNode 11 72 12 [3,7,0,4,1,0,11,9,6,2] [] [] t182509 = true := by
  dsimp only [t182509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207059_ok,t207060_ok,t207061_ok]
  decide +kernel
def t182508 : CertTree := (.advance 4 6 t207058)
theorem t182508_ok : checkTreeNode 11 72 12 [3,7,0,4,1,11,0,9,6,2] [] [] t182508 = true := by
  dsimp only [t182508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207058_ok]
  decide +kernel
def t182507 : CertTree := (.conflictDup 2 4 7 9)
theorem t182507_ok : checkTreeNode 11 72 12 [3,7,11,4,1,0,0,9,6,2] [] [] t182507 = true := by
  decide +kernel
def t182506 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t182506_ok : checkTreeNode 11 72 12 [3,7,0,4,1,0,0,9,6,2] [11] [] t182506 = true := by
  decide +kernel
def t182505 : CertTree := (.branch false t207055 [(2,t207056),(5,t207057)])
theorem t182505_ok : checkTreeNode 11 72 12 [3,7,0,4,1,0,9,11,6,2] [] [] t182505 = true := by
  dsimp only [t182505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207055_ok,t207056_ok,t207057_ok]
  decide +kernel
def t182504 : CertTree := (.advance 4 6 t207054)
theorem t182504_ok : checkTreeNode 11 72 12 [3,7,0,4,1,11,9,0,6,2] [] [] t182504 = true := by
  dsimp only [t182504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207054_ok]
  decide +kernel
def t182503 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t182503_ok : checkTreeNode 11 72 12 [3,7,11,4,1,0,9,0,6,2] [] [] t182503 = true := by
  decide +kernel
def t182502 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182502_ok : checkTreeNode 11 72 12 [3,7,0,4,1,0,9,0,6,2] [11] [] t182502 = true := by
  decide +kernel
def t182501 : CertTree := (.branch false t207051 [(2,t207052),(5,t207053)])
theorem t182501_ok : checkTreeNode 11 72 12 [3,8,0,4,1,0,10,6,7,2] [] [] t182501 = true := by
  dsimp only [t182501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207051_ok,t207052_ok,t207053_ok]
  decide +kernel
def t182500 : CertTree := (.conflictDup 3 6 7 10)
theorem t182500_ok : checkTreeNode 11 72 12 [3,9,0,4,1,11,7,6,8,2] [] [] t182500 = true := by
  decide +kernel
def t182499 : CertTree := (.conflictDup 2 5 7 10)
theorem t182499_ok : checkTreeNode 11 72 12 [3,9,11,4,1,0,7,6,8,2] [] [] t182499 = true := by
  decide +kernel
def t182498 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182498_ok : checkTreeNode 11 72 12 [3,9,0,4,1,0,7,6,8,2] [11] [] t182498 = true := by
  decide +kernel
def t182497 : CertTree := (.branch false t207048 [(2,t207049),(5,t207050)])
theorem t182497_ok : checkTreeNode 11 72 12 [3,7,0,4,1,0,8,6,9,2] [] [] t182497 = true := by
  dsimp only [t182497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207048_ok,t207049_ok,t207050_ok]
  decide +kernel
def t182496 : CertTree := (.conflictDup 5 7 7 10)
theorem t182496_ok : checkTreeNode 11 72 12 [3,10,0,4,1,11,6,8,7,2] [] [] t182496 = true := by
  decide +kernel
def t182495 : CertTree := (.conflictDup 2 4 7 9)
theorem t182495_ok : checkTreeNode 11 72 12 [3,10,11,4,1,0,6,8,7,2] [] [] t182495 = true := by
  decide +kernel
def t182494 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182494_ok : checkTreeNode 11 72 12 [3,10,0,4,1,0,6,8,7,2] [11] [] t182494 = true := by
  decide +kernel
def t182493 : CertTree := (.branch false t207045 [(2,t207046),(5,t207047)])
theorem t182493_ok : checkTreeNode 11 72 12 [3,8,0,4,1,0,6,10,7,2] [] [] t182493 = true := by
  dsimp only [t182493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207045_ok,t207046_ok,t207047_ok]
  decide +kernel
def t182492 : CertTree := (.conflictDup 5 7 7 10)
theorem t182492_ok : checkTreeNode 11 72 12 [3,9,0,4,1,11,6,7,8,2] [] [] t182492 = true := by
  decide +kernel
def t182491 : CertTree := (.conflictDup 2 4 7 9)
theorem t182491_ok : checkTreeNode 11 72 12 [3,9,11,4,1,0,6,7,8,2] [] [] t182491 = true := by
  decide +kernel
def t182490 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182490_ok : checkTreeNode 11 72 12 [3,9,0,4,1,0,6,7,8,2] [11] [] t182490 = true := by
  decide +kernel
def t182489 : CertTree := (.branch false t207042 [(2,t207043),(5,t207044)])
theorem t182489_ok : checkTreeNode 11 72 12 [3,7,0,4,1,0,6,8,9,2] [] [] t182489 = true := by
  dsimp only [t182489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207042_ok,t207043_ok,t207044_ok]
  decide +kernel
def t182488 : CertTree := (.branch false t207039 [(2,t207040),(5,t207041)])
theorem t182488_ok : checkTreeNode 11 72 12 [3,6,0,4,1,0,11,7,8,2] [] [] t182488 = true := by
  dsimp only [t182488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207039_ok,t207040_ok,t207041_ok]
  decide +kernel
def t182487 : CertTree := (.advance 4 6 t207038)
theorem t182487_ok : checkTreeNode 11 72 12 [3,6,0,4,1,11,0,7,8,2] [] [] t182487 = true := by
  dsimp only [t182487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207038_ok]
  decide +kernel
def t182486 : CertTree := (.conflictDup 1 3 7 10)
theorem t182486_ok : checkTreeNode 11 72 12 [3,6,11,4,1,0,0,7,8,2] [] [] t182486 = true := by
  decide +kernel
def t182485 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t182485_ok : checkTreeNode 11 72 12 [3,6,0,4,1,0,0,7,8,2] [11] [] t182485 = true := by
  decide +kernel
def t182484 : CertTree := (.conflictDup 4 6 8 10)
theorem t182484_ok : checkTreeNode 11 72 12 [3,6,0,4,1,11,8,7,10,2] [] [] t182484 = true := by
  decide +kernel
def t182483 : CertTree := (.conflictDup 1 3 7 9)
theorem t182483_ok : checkTreeNode 11 72 12 [3,6,11,4,1,0,8,7,10,2] [] [] t182483 = true := by
  decide +kernel
def t182482 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182482_ok : checkTreeNode 11 72 12 [3,6,0,4,1,0,8,7,10,2] [11] [] t182482 = true := by
  decide +kernel
def t182481 : CertTree := (.branch false t207035 [(2,t207036),(5,t207037)])
theorem t182481_ok : checkTreeNode 11 72 12 [3,6,0,4,1,0,7,11,8,2] [] [] t182481 = true := by
  dsimp only [t182481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207035_ok,t207036_ok,t207037_ok]
  decide +kernel
def t182480 : CertTree := (.advance 4 6 t207034)
theorem t182480_ok : checkTreeNode 11 72 12 [3,6,0,4,1,11,7,0,8,2] [] [] t182480 = true := by
  dsimp only [t182480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207034_ok]
  decide +kernel
def t182479 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t182479_ok : checkTreeNode 11 72 12 [3,6,11,4,1,0,7,0,8,2] [] [] t182479 = true := by
  decide +kernel
def t182478 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182478_ok : checkTreeNode 11 72 12 [3,6,0,4,1,0,7,0,8,2] [11] [] t182478 = true := by
  decide +kernel
def t182477 : CertTree := (.conflictDup 4 6 8 10)
theorem t182477_ok : checkTreeNode 11 72 12 [3,6,0,4,1,11,7,8,10,2] [] [] t182477 = true := by
  decide +kernel
def t182476 : CertTree := (.conflictDup 0 3 7 10)
theorem t182476_ok : checkTreeNode 11 72 12 [3,6,11,4,1,0,7,8,10,2] [] [] t182476 = true := by
  decide +kernel
def t182475 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t182475_ok : checkTreeNode 11 72 12 [3,6,0,4,1,0,7,8,10,2] [11] [] t182475 = true := by
  decide +kernel
def t149448 : CertTree := (.conflictDup 3 6 7 10)
theorem t149448_ok : checkTreeNode 11 72 11 [3,0,0,4,1,10,9,7,6,2] [] [] t149448 = true := by
  decide +kernel
def t149447 : CertTree := (.conflictDup 2 5 7 10)
theorem t149447_ok : checkTreeNode 11 72 11 [3,0,10,4,1,0,9,7,6,2] [] [] t149447 = true := by
  decide +kernel
def t149446 : CertTree := (.conflictDup 0 2 7 9)
theorem t149446_ok : checkTreeNode 11 72 11 [3,10,0,4,1,0,9,7,6,2] [] [] t149446 = true := by
  decide +kernel
def t149445 : CertTree := (.dual 16 [(1,p 0x99262863106962882),(2,p 0x34631438e1082),(1,p 0x34631438a1082),(1,p 0x18c6)] [])
theorem t149445_ok : checkTreeNode 11 72 11 [3,0,0,4,1,0,9,7,6,2] [10] [] t149445 = true := by
  decide +kernel
def t149444 : CertTree := (.branch false t182520 [(2,t182521),(5,t182522)])
theorem t149444_ok : checkTreeNode 11 72 11 [3,9,0,4,1,0,10,7,6,2] [] [] t149444 = true := by
  dsimp only [t149444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182520_ok,t182521_ok,t182522_ok]
  decide +kernel
def t149443 : CertTree := (.conflictDup 3 6 7 10)
theorem t149443_ok : checkTreeNode 11 72 11 [3,9,0,4,1,10,0,7,6,2] [] [] t149443 = true := by
  decide +kernel
def t149442 : CertTree := (.conflictDup 2 5 7 10)
theorem t149442_ok : checkTreeNode 11 72 11 [3,9,10,4,1,0,0,7,6,2] [] [] t149442 = true := by
  decide +kernel
def t149441 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t149441_ok : checkTreeNode 11 72 11 [3,9,0,4,1,0,0,7,6,2] [10] [] t149441 = true := by
  decide +kernel
def t149440 : CertTree := (.conflictDup 5 7 7 10)
theorem t149440_ok : checkTreeNode 11 72 11 [3,0,0,4,1,10,7,9,6,2] [] [] t149440 = true := by
  decide +kernel
def t149439 : CertTree := (.conflictDup 2 5 7 9)
theorem t149439_ok : checkTreeNode 11 72 11 [3,0,10,4,1,0,7,9,6,2] [] [] t149439 = true := by
  decide +kernel
def t149438 : CertTree := (.branch false t182517 [(2,t182518),(5,t182519)])
theorem t149438_ok : checkTreeNode 11 72 11 [3,10,0,4,1,0,7,9,6,2] [] [] t149438 = true := by
  dsimp only [t149438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182517_ok,t182518_ok,t182519_ok]
  decide +kernel
def t149437 : CertTree := (.dual 10001 [(333,p 0x89062863105922082),(1000,p 0x88e62863105922082),(334,p 0x44731438e1082)] [])
theorem t149437_ok : checkTreeNode 11 72 11 [3,0,0,4,1,0,7,9,6,2] [10] [] t149437 = true := by
  decide +kernel
def t149436 : CertTree := (.branch false t182514 [(1,t182515),(5,t182516)])
theorem t149436_ok : checkTreeNode 11 72 11 [3,0,9,4,1,0,7,10,6,2] [] [] t149436 = true := by
  dsimp only [t149436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182514_ok,t182515_ok,t182516_ok]
  decide +kernel
def t149435 : CertTree := (.dual 10001 [(455,p 0xa94838a418520a21041a3082),(681,p 0x152907162882)] [])
theorem t149435_ok : checkTreeNode 11 72 11 [3,0,9,4,1,10,7,0,6,2] [] [] t149435 = true := by
  decide +kernel
def t149434 : CertTree := (.conflictDup 0 2 2 4)
theorem t149434_ok : checkTreeNode 11 72 11 [3,10,9,4,1,0,7,0,6,2] [] [] t149434 = true := by
  decide +kernel
def t149433 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149433_ok : checkTreeNode 11 72 11 [3,0,9,4,1,0,7,0,6,2] [10] [] t149433 = true := by
  decide +kernel
def t149432 : CertTree := (.branch false t182511 [(2,t182512),(5,t182513)])
theorem t149432_ok : checkTreeNode 11 72 11 [3,9,0,4,1,0,7,10,6,2] [] [] t149432 = true := by
  dsimp only [t149432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182511_ok,t182512_ok,t182513_ok]
  decide +kernel
def t149431 : CertTree := (.advance 4 6 t182510)
theorem t149431_ok : checkTreeNode 11 72 11 [3,9,0,4,1,10,7,0,6,2] [] [] t149431 = true := by
  dsimp only [t149431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182510_ok]
  decide +kernel
def t149430 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t149430_ok : checkTreeNode 11 72 11 [3,9,10,4,1,0,7,0,6,2] [] [] t149430 = true := by
  decide +kernel
def t149429 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t149429_ok : checkTreeNode 11 72 11 [3,9,0,4,1,0,7,0,6,2] [10] [] t149429 = true := by
  decide +kernel
def t149428 : CertTree := (.branch false t182506 [(2,t182507),(5,t182508),(6,t182509)])
theorem t149428_ok : checkTreeNode 11 72 11 [3,7,0,4,1,0,0,9,6,2] [] [] t149428 = true := by
  dsimp only [t149428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182506_ok,t182507_ok,t182508_ok,t182509_ok]
  decide +kernel
def t149427 : CertTree := (.branch false t182502 [(2,t182503),(5,t182504),(7,t182505)])
theorem t149427_ok : checkTreeNode 11 72 11 [3,7,0,4,1,0,9,0,6,2] [] [] t149427 = true := by
  dsimp only [t149427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182502_ok,t182503_ok,t182504_ok,t182505_ok]
  decide +kernel
def t149426 : CertTree := (.conflictDup 3 6 7 10)
theorem t149426_ok : checkTreeNode 11 72 11 [3,0,0,4,1,10,8,6,7,2] [] [] t149426 = true := by
  decide +kernel
def t149425 : CertTree := (.conflictDup 2 5 7 10)
theorem t149425_ok : checkTreeNode 11 72 11 [3,0,10,4,1,0,8,6,7,2] [] [] t149425 = true := by
  decide +kernel
def t149424 : CertTree := (.conflictDup 0 2 7 9)
theorem t149424_ok : checkTreeNode 11 72 11 [3,10,0,4,1,0,8,6,7,2] [] [] t149424 = true := by
  decide +kernel
def t149423 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t149423_ok : checkTreeNode 11 72 11 [3,0,0,4,1,0,8,6,7,2] [10] [] t149423 = true := by
  decide +kernel
def t149422 : CertTree := (.advance 0 2 t182501)
theorem t149422_ok : checkTreeNode 11 72 11 [3,8,0,4,1,0,10,6,7,2] [] [] t149422 = true := by
  dsimp only [t149422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182501_ok]
  decide +kernel
def t149421 : CertTree := (.conflictDup 3 6 7 10)
theorem t149421_ok : checkTreeNode 11 72 11 [3,8,0,4,1,10,0,6,7,2] [] [] t149421 = true := by
  decide +kernel
def t149420 : CertTree := (.conflictDup 2 5 7 10)
theorem t149420_ok : checkTreeNode 11 72 11 [3,8,10,4,1,0,0,6,7,2] [] [] t149420 = true := by
  decide +kernel
def t149419 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t149419_ok : checkTreeNode 11 72 11 [3,8,0,4,1,0,0,6,7,2] [10] [] t149419 = true := by
  decide +kernel
def t149418 : CertTree := (.branch false t182498 [(2,t182499),(5,t182500)])
theorem t149418_ok : checkTreeNode 11 72 11 [3,9,0,4,1,0,7,6,8,2] [] [] t149418 = true := by
  dsimp only [t149418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182498_ok,t182499_ok,t182500_ok]
  decide +kernel
def t149417 : CertTree := (.advance 8 10 t182497)
theorem t149417_ok : checkTreeNode 11 72 11 [3,7,0,4,1,0,8,6,9,2] [] [] t149417 = true := by
  dsimp only [t149417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182497_ok]
  decide +kernel
def t149416 : CertTree := (.conflictDup 4 7 7 10)
theorem t149416_ok : checkTreeNode 11 72 11 [3,0,0,4,1,10,6,8,7,2] [] [] t149416 = true := by
  decide +kernel
def t149415 : CertTree := (.conflictDup 2 5 7 9)
theorem t149415_ok : checkTreeNode 11 72 11 [3,0,10,4,1,0,6,8,7,2] [] [] t149415 = true := by
  decide +kernel
def t149414 : CertTree := (.branch false t182494 [(2,t182495),(5,t182496)])
theorem t149414_ok : checkTreeNode 11 72 11 [3,10,0,4,1,0,6,8,7,2] [] [] t149414 = true := by
  dsimp only [t149414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182494_ok,t182495_ok,t182496_ok]
  decide +kernel
def t149413 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t149413_ok : checkTreeNode 11 72 11 [3,0,0,4,1,0,6,8,7,2] [10] [] t149413 = true := by
  decide +kernel
def t149412 : CertTree := (.advance 0 2 t182493)
theorem t149412_ok : checkTreeNode 11 72 11 [3,8,0,4,1,0,6,10,7,2] [] [] t149412 = true := by
  dsimp only [t149412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182493_ok]
  decide +kernel
def t149411 : CertTree := (.conflictDup 0 2 4 6)
theorem t149411_ok : checkTreeNode 11 72 11 [3,8,0,4,1,10,6,0,7,2] [] [] t149411 = true := by
  decide +kernel
def t149410 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t149410_ok : checkTreeNode 11 72 11 [3,8,10,4,1,0,6,0,7,2] [] [] t149410 = true := by
  decide +kernel
def t149409 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t149409_ok : checkTreeNode 11 72 11 [3,8,0,4,1,0,6,0,7,2] [10] [] t149409 = true := by
  decide +kernel
def t149408 : CertTree := (.branch false t182490 [(2,t182491),(5,t182492)])
theorem t149408_ok : checkTreeNode 11 72 11 [3,9,0,4,1,0,6,7,8,2] [] [] t149408 = true := by
  dsimp only [t149408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182490_ok,t182491_ok,t182492_ok]
  decide +kernel
def t149407 : CertTree := (.advance 8 10 t182489)
theorem t149407_ok : checkTreeNode 11 72 11 [3,7,0,4,1,0,6,8,9,2] [] [] t149407 = true := by
  dsimp only [t149407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182489_ok]
  decide +kernel
def t149406 : CertTree := (.branch false t182485 [(2,t182486),(5,t182487),(6,t182488)])
theorem t149406_ok : checkTreeNode 11 72 11 [3,6,0,4,1,0,0,7,8,2] [] [] t149406 = true := by
  dsimp only [t149406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182485_ok,t182486_ok,t182487_ok,t182488_ok]
  decide +kernel
def t149405 : CertTree := (.branch false t182482 [(2,t182483),(5,t182484)])
theorem t149405_ok : checkTreeNode 11 72 11 [3,6,0,4,1,0,8,7,10,2] [] [] t149405 = true := by
  dsimp only [t149405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182482_ok,t182483_ok,t182484_ok]
  decide +kernel
def t149404 : CertTree := (.conflictDup 3 6 6 8)
theorem t149404_ok : checkTreeNode 11 72 11 [3,6,0,4,1,10,8,7,0,2] [] [] t149404 = true := by
  decide +kernel
def t149403 : CertTree := (.conflictDup 2 5 6 8)
theorem t149403_ok : checkTreeNode 11 72 11 [3,6,10,4,1,0,8,7,0,2] [] [] t149403 = true := by
  decide +kernel
def t149402 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t149402_ok : checkTreeNode 11 72 11 [3,6,0,4,1,0,8,7,0,2] [10] [] t149402 = true := by
  decide +kernel
def t149401 : CertTree := (.branch false t182478 [(2,t182479),(5,t182480),(7,t182481)])
theorem t149401_ok : checkTreeNode 11 72 11 [3,6,0,4,1,0,7,0,8,2] [] [] t149401 = true := by
  dsimp only [t149401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182478_ok,t182479_ok,t182480_ok,t182481_ok]
  decide +kernel
def t149400 : CertTree := (.branch false t182475 [(2,t182476),(5,t182477)])
theorem t149400_ok : checkTreeNode 11 72 11 [3,6,0,4,1,0,7,8,10,2] [] [] t149400 = true := by
  dsimp only [t149400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182475_ok,t182476_ok,t182477_ok]
  decide +kernel
def t149399 : CertTree := (.conflictDup 3 6 6 8)
theorem t149399_ok : checkTreeNode 11 72 11 [3,6,0,4,1,10,7,8,0,2] [] [] t149399 = true := by
  decide +kernel
def t149398 : CertTree := (.conflictDup 2 5 6 8)
theorem t149398_ok : checkTreeNode 11 72 11 [3,6,10,4,1,0,7,8,0,2] [] [] t149398 = true := by
  decide +kernel
def t149397 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t149397_ok : checkTreeNode 11 72 11 [3,6,0,4,1,0,7,8,0,2] [10] [] t149397 = true := by
  decide +kernel
def t110264 : CertTree := (.branch false t149445 [(1,t149446),(2,t149447),(5,t149448)])
theorem t110264_ok : checkTreeNode 11 72 10 [3,0,0,4,1,0,9,7,6,2] [] [] t110264 = true := by
  dsimp only [t110264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149445_ok,t149446_ok,t149447_ok,t149448_ok]
  decide +kernel
def t110263 : CertTree := (.dual 4 [(1,p 0x44739848a1082),(1,p 0x739c48a1082)] [])
theorem t110263_ok : checkTreeNode 11 72 10 [3,0,0,4,1,9,0,7,6,2] [] [] t110263 = true := by
  decide +kernel
def t110262 : CertTree := (.conflictDup 2 4 7 9)
theorem t110262_ok : checkTreeNode 11 72 10 [3,0,9,4,1,0,0,7,6,2] [] [] t110262 = true := by
  decide +kernel
def t110261 : CertTree := (.branch false t149441 [(2,t149442),(5,t149443),(6,t149444)])
theorem t110261_ok : checkTreeNode 11 72 10 [3,9,0,4,1,0,0,7,6,2] [] [] t110261 = true := by
  dsimp only [t110261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149441_ok,t149442_ok,t149443_ok,t149444_ok]
  decide +kernel
def t110260 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t110260_ok : checkTreeNode 11 72 10 [3,0,0,4,1,0,0,7,6,2] [9] [] t110260 = true := by
  decide +kernel
def t110259 : CertTree := (.branch false t149437 [(1,t149438),(2,t149439),(5,t149440)])
theorem t110259_ok : checkTreeNode 11 72 10 [3,0,0,4,1,0,7,9,6,2] [] [] t110259 = true := by
  dsimp only [t110259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149437_ok,t149438_ok,t149439_ok,t149440_ok]
  decide +kernel
def t110258 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828941079a2882),(1429,p 0xe1084),(2143,p 0x1084)] [])
theorem t110258_ok : checkTreeNode 11 72 10 [3,0,0,4,1,9,7,0,6,2] [] [] t110258 = true := by
  decide +kernel
def t110257 : CertTree := (.branch false t149433 [(1,t149434),(5,t149435),(7,t149436)])
theorem t110257_ok : checkTreeNode 11 72 10 [3,0,9,4,1,0,7,0,6,2] [] [] t110257 = true := by
  dsimp only [t110257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149433_ok,t149434_ok,t149435_ok,t149436_ok]
  decide +kernel
def t110256 : CertTree := (.branch false t149429 [(2,t149430),(5,t149431),(7,t149432)])
theorem t110256_ok : checkTreeNode 11 72 10 [3,9,0,4,1,0,7,0,6,2] [] [] t110256 = true := by
  dsimp only [t110256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149429_ok,t149430_ok,t149431_ok,t149432_ok]
  decide +kernel
def t110255 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t110255_ok : checkTreeNode 11 72 10 [3,0,0,4,1,0,7,0,6,2] [9] [] t110255 = true := by
  decide +kernel
def t110254 : CertTree := (.advance 0 2 t149428)
theorem t110254_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,0,9,6,2] [] [] t110254 = true := by
  dsimp only [t110254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149428_ok]
  decide +kernel
def t110253 : CertTree := (.advance 0 2 t149427)
theorem t110253_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,9,0,6,2] [] [] t110253 = true := by
  dsimp only [t110253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149427_ok]
  decide +kernel
def t110252 : CertTree := (.conflictDup 0 2 4 6)
theorem t110252_ok : checkTreeNode 11 72 10 [3,7,0,4,1,9,0,0,6,2] [] [] t110252 = true := by
  decide +kernel
def t110251 : CertTree := (.dual 10002 [(952,p 0xaaa78e62873103186),(477,p 0x5553c73143188),(476,p 0x2a79a318a)] [])
theorem t110251_ok : checkTreeNode 11 72 10 [3,7,9,4,1,0,0,0,6,2] [] [] t110251 = true := by
  decide +kernel
def t110250 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t110250_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,0,0,6,2] [9] [] t110250 = true := by
  decide +kernel
def t110249 : CertTree := (.branch false t149423 [(1,t149424),(2,t149425),(5,t149426)])
theorem t110249_ok : checkTreeNode 11 72 10 [3,0,0,4,1,0,8,6,7,2] [] [] t110249 = true := by
  dsimp only [t110249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149423_ok,t149424_ok,t149425_ok,t149426_ok]
  decide +kernel
def t110248 : CertTree := (.branch false t149419 [(2,t149420),(5,t149421),(6,t149422)])
theorem t110248_ok : checkTreeNode 11 72 10 [3,8,0,4,1,0,0,6,7,2] [] [] t110248 = true := by
  dsimp only [t110248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149419_ok,t149420_ok,t149421_ok,t149422_ok]
  decide +kernel
def t110247 : CertTree := (.conflictDup 4 6 8 10)
theorem t110247_ok : checkTreeNode 11 72 10 [3,0,0,4,1,9,7,6,8,2] [] [] t110247 = true := by
  decide +kernel
def t110246 : CertTree := (.conflictDup 2 5 7 9)
theorem t110246_ok : checkTreeNode 11 72 10 [3,0,9,4,1,0,7,6,8,2] [] [] t110246 = true := by
  decide +kernel
def t110245 : CertTree := (.advance 8 10 t149418)
theorem t110245_ok : checkTreeNode 11 72 10 [3,9,0,4,1,0,7,6,8,2] [] [] t110245 = true := by
  dsimp only [t110245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149418_ok]
  decide +kernel
def t110244 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t110244_ok : checkTreeNode 11 72 10 [3,0,0,4,1,0,7,6,8,2] [9] [] t110244 = true := by
  decide +kernel
def t110243 : CertTree := (.conflictDup 0 2 8 10)
theorem t110243_ok : checkTreeNode 11 72 10 [3,8,0,4,1,0,7,6,9,2] [] [] t110243 = true := by
  decide +kernel
def t110242 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t110242_ok : checkTreeNode 11 72 10 [3,8,0,4,1,9,7,6,0,2] [] [] t110242 = true := by
  decide +kernel
def t110241 : CertTree := (.conflictDup 2 4 6 8)
theorem t110241_ok : checkTreeNode 11 72 10 [3,8,9,4,1,0,7,6,0,2] [] [] t110241 = true := by
  decide +kernel
def t110240 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t110240_ok : checkTreeNode 11 72 10 [3,8,0,4,1,0,7,6,0,2] [9] [] t110240 = true := by
  decide +kernel
def t110239 : CertTree := (.advance 0 2 t149417)
theorem t110239_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,8,6,9,2] [] [] t110239 = true := by
  dsimp only [t110239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149417_ok]
  decide +kernel
def t110238 : CertTree := (.conflictDup 3 6 6 8)
theorem t110238_ok : checkTreeNode 11 72 10 [3,7,0,4,1,9,8,6,0,2] [] [] t110238 = true := by
  decide +kernel
def t110237 : CertTree := (.conflictDup 2 5 6 8)
theorem t110237_ok : checkTreeNode 11 72 10 [3,7,9,4,1,0,8,6,0,2] [] [] t110237 = true := by
  decide +kernel
def t110236 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t110236_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,8,6,0,2] [9] [] t110236 = true := by
  decide +kernel
def t110235 : CertTree := (.branch false t149413 [(1,t149414),(2,t149415),(5,t149416)])
theorem t110235_ok : checkTreeNode 11 72 10 [3,0,0,4,1,0,6,8,7,2] [] [] t110235 = true := by
  dsimp only [t110235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149413_ok,t149414_ok,t149415_ok,t149416_ok]
  decide +kernel
def t110234 : CertTree := (.branch false t149409 [(2,t149410),(5,t149411),(7,t149412)])
theorem t110234_ok : checkTreeNode 11 72 10 [3,8,0,4,1,0,6,0,7,2] [] [] t110234 = true := by
  dsimp only [t110234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149409_ok,t149410_ok,t149411_ok,t149412_ok]
  decide +kernel
def t110233 : CertTree := (.conflictDup 4 6 8 10)
theorem t110233_ok : checkTreeNode 11 72 10 [3,0,0,4,1,9,6,7,8,2] [] [] t110233 = true := by
  decide +kernel
def t110232 : CertTree := (.conflictDup 2 4 6 8)
theorem t110232_ok : checkTreeNode 11 72 10 [3,0,9,4,1,0,6,7,8,2] [] [] t110232 = true := by
  decide +kernel
def t110231 : CertTree := (.advance 8 10 t149408)
theorem t110231_ok : checkTreeNode 11 72 10 [3,9,0,4,1,0,6,7,8,2] [] [] t110231 = true := by
  dsimp only [t110231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149408_ok]
  decide +kernel
def t110230 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t110230_ok : checkTreeNode 11 72 10 [3,0,0,4,1,0,6,7,8,2] [9] [] t110230 = true := by
  decide +kernel
def t110229 : CertTree := (.conflictDup 0 2 8 10)
theorem t110229_ok : checkTreeNode 11 72 10 [3,8,0,4,1,0,6,7,9,2] [] [] t110229 = true := by
  decide +kernel
def t110228 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t110228_ok : checkTreeNode 11 72 10 [3,8,0,4,1,9,6,7,0,2] [] [] t110228 = true := by
  decide +kernel
def t110227 : CertTree := (.conflictDup 2 4 6 8)
theorem t110227_ok : checkTreeNode 11 72 10 [3,8,9,4,1,0,6,7,0,2] [] [] t110227 = true := by
  decide +kernel
def t110226 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t110226_ok : checkTreeNode 11 72 10 [3,8,0,4,1,0,6,7,0,2] [9] [] t110226 = true := by
  decide +kernel
def t110225 : CertTree := (.advance 0 2 t149407)
theorem t110225_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,6,8,9,2] [] [] t110225 = true := by
  dsimp only [t110225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149407_ok]
  decide +kernel
def t110224 : CertTree := (.conflictDup 3 6 6 8)
theorem t110224_ok : checkTreeNode 11 72 10 [3,7,0,4,1,9,6,8,0,2] [] [] t110224 = true := by
  decide +kernel
def t110223 : CertTree := (.conflictDup 2 5 6 8)
theorem t110223_ok : checkTreeNode 11 72 10 [3,7,9,4,1,0,6,8,0,2] [] [] t110223 = true := by
  decide +kernel
def t110222 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t110222_ok : checkTreeNode 11 72 10 [3,7,0,4,1,0,6,8,0,2] [9] [] t110222 = true := by
  decide +kernel
def t110221 : CertTree := (.advance 8 10 t149406)
theorem t110221_ok : checkTreeNode 11 72 10 [3,6,0,4,1,0,0,7,8,2] [] [] t110221 = true := by
  dsimp only [t110221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149406_ok]
  decide +kernel
def t110220 : CertTree := (.branch false t149402 [(2,t149403),(5,t149404),(8,t149405)])
theorem t110220_ok : checkTreeNode 11 72 10 [3,6,0,4,1,0,8,7,0,2] [] [] t110220 = true := by
  dsimp only [t110220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149402_ok,t149403_ok,t149404_ok,t149405_ok]
  decide +kernel
def t110219 : CertTree := (.advance 8 10 t149401)
theorem t110219_ok : checkTreeNode 11 72 10 [3,6,0,4,1,0,7,0,8,2] [] [] t110219 = true := by
  dsimp only [t110219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149401_ok]
  decide +kernel
def t110218 : CertTree := (.branch false t149397 [(2,t149398),(5,t149399),(8,t149400)])
theorem t110218_ok : checkTreeNode 11 72 10 [3,6,0,4,1,0,7,8,0,2] [] [] t110218 = true := by
  dsimp only [t110218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149397_ok,t149398_ok,t149399_ok,t149400_ok]
  decide +kernel
def t70587 : CertTree := (.branch false t110260 [(1,t110261),(2,t110262),(5,t110263),(6,t110264)])
theorem t70587_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,0,7,6,2] [] [] t70587 = true := by
  dsimp only [t70587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110260_ok,t110261_ok,t110262_ok,t110263_ok,t110264_ok]
  decide +kernel
def t70586 : CertTree := (.branch false t110255 [(1,t110256),(2,t110257),(5,t110258),(7,t110259)])
theorem t70586_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,7,0,6,2] [] [] t70586 = true := by
  dsimp only [t70586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110255_ok,t110256_ok,t110257_ok,t110258_ok,t110259_ok]
  decide +kernel
def t70585 : CertTree := (.branch false t110250 [(2,t110251),(5,t110252),(6,t110253),(7,t110254)])
theorem t70585_ok : checkTreeNode 11 72 9 [3,7,0,4,1,0,0,0,6,2] [] [] t70585 = true := by
  dsimp only [t70585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110250_ok,t110251_ok,t110252_ok,t110253_ok,t110254_ok]
  decide +kernel
def t70584 : CertTree := (.advance 8 10 t110249)
theorem t70584_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,8,6,7,2] [] [] t70584 = true := by
  dsimp only [t70584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110249_ok]
  decide +kernel
def t70583 : CertTree := (.conflictDup 4 6 8 10)
theorem t70583_ok : checkTreeNode 11 72 9 [3,0,0,4,1,8,0,6,7,2] [] [] t70583 = true := by
  decide +kernel
def t70582 : CertTree := (.conflictDup 2 5 7 9)
theorem t70582_ok : checkTreeNode 11 72 9 [3,0,8,4,1,0,0,6,7,2] [] [] t70582 = true := by
  decide +kernel
def t70581 : CertTree := (.advance 8 10 t110248)
theorem t70581_ok : checkTreeNode 11 72 9 [3,8,0,4,1,0,0,6,7,2] [] [] t70581 = true := by
  dsimp only [t70581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110248_ok]
  decide +kernel
def t70580 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t70580_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,0,6,7,2] [8] [] t70580 = true := by
  decide +kernel
def t70579 : CertTree := (.branch false t110244 [(1,t110245),(2,t110246),(5,t110247)])
theorem t70579_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,7,6,8,2] [] [] t70579 = true := by
  dsimp only [t70579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110244_ok,t110245_ok,t110246_ok,t110247_ok]
  decide +kernel
def t70578 : CertTree := (.conflictDup 3 6 6 8)
theorem t70578_ok : checkTreeNode 11 72 9 [3,0,0,4,1,8,7,6,0,2] [] [] t70578 = true := by
  decide +kernel
def t70577 : CertTree := (.conflictDup 2 5 6 8)
theorem t70577_ok : checkTreeNode 11 72 9 [3,0,8,4,1,0,7,6,0,2] [] [] t70577 = true := by
  decide +kernel
def t70576 : CertTree := (.branch false t110240 [(2,t110241),(5,t110242),(8,t110243)])
theorem t70576_ok : checkTreeNode 11 72 9 [3,8,0,4,1,0,7,6,0,2] [] [] t70576 = true := by
  dsimp only [t70576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110240_ok,t110241_ok,t110242_ok,t110243_ok]
  decide +kernel
def t70575 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t70575_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,7,6,0,2] [8] [] t70575 = true := by
  decide +kernel
def t70574 : CertTree := (.conflictDup 0 2 8 10)
theorem t70574_ok : checkTreeNode 11 72 9 [3,7,0,4,1,0,0,6,8,2] [] [] t70574 = true := by
  decide +kernel
def t70573 : CertTree := (.branch false t110236 [(2,t110237),(5,t110238),(8,t110239)])
theorem t70573_ok : checkTreeNode 11 72 9 [3,7,0,4,1,0,8,6,0,2] [] [] t70573 = true := by
  dsimp only [t70573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110236_ok,t110237_ok,t110238_ok,t110239_ok]
  decide +kernel
def t70572 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t70572_ok : checkTreeNode 11 72 9 [3,7,0,4,1,8,0,6,0,2] [] [] t70572 = true := by
  decide +kernel
def t70571 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t70571_ok : checkTreeNode 11 72 9 [3,7,8,4,1,0,0,6,0,2] [] [] t70571 = true := by
  decide +kernel
def t70570 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t70570_ok : checkTreeNode 11 72 9 [3,7,0,4,1,0,0,6,0,2] [8] [] t70570 = true := by
  decide +kernel
def t70569 : CertTree := (.advance 8 10 t110235)
theorem t70569_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,6,8,7,2] [] [] t70569 = true := by
  dsimp only [t70569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110235_ok]
  decide +kernel
def t70568 : CertTree := (.conflictDup 4 6 8 10)
theorem t70568_ok : checkTreeNode 11 72 9 [3,0,0,4,1,8,6,0,7,2] [] [] t70568 = true := by
  decide +kernel
def t70567 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t70567_ok : checkTreeNode 11 72 9 [3,0,8,4,1,0,6,0,7,2] [] [] t70567 = true := by
  decide +kernel
def t70566 : CertTree := (.advance 8 10 t110234)
theorem t70566_ok : checkTreeNode 11 72 9 [3,8,0,4,1,0,6,0,7,2] [] [] t70566 = true := by
  dsimp only [t70566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110234_ok]
  decide +kernel
def t70565 : CertTree := (.dual 10008 [(152,p 0x54a41ca94628a31079a2882),(909,p 0x54a41c88e62873106962082),(1363,p 0x84201084)] [])
theorem t70565_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,6,0,7,2] [8] [] t70565 = true := by
  decide +kernel
def t70564 : CertTree := (.branch false t110230 [(1,t110231),(2,t110232),(5,t110233)])
theorem t70564_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,6,7,8,2] [] [] t70564 = true := by
  dsimp only [t70564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110230_ok,t110231_ok,t110232_ok,t110233_ok]
  decide +kernel
def t70563 : CertTree := (.conflictDup 3 6 6 8)
theorem t70563_ok : checkTreeNode 11 72 9 [3,0,0,4,1,8,6,7,0,2] [] [] t70563 = true := by
  decide +kernel
def t70562 : CertTree := (.conflictDup 2 5 6 8)
theorem t70562_ok : checkTreeNode 11 72 9 [3,0,8,4,1,0,6,7,0,2] [] [] t70562 = true := by
  decide +kernel
def t70561 : CertTree := (.branch false t110226 [(2,t110227),(5,t110228),(8,t110229)])
theorem t70561_ok : checkTreeNode 11 72 9 [3,8,0,4,1,0,6,7,0,2] [] [] t70561 = true := by
  dsimp only [t70561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110226_ok,t110227_ok,t110228_ok,t110229_ok]
  decide +kernel
def t70560 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t70560_ok : checkTreeNode 11 72 9 [3,0,0,4,1,0,6,7,0,2] [8] [] t70560 = true := by
  decide +kernel
def t70559 : CertTree := (.conflictDup 0 2 8 10)
theorem t70559_ok : checkTreeNode 11 72 9 [3,7,0,4,1,0,6,0,8,2] [] [] t70559 = true := by
  decide +kernel
def t70558 : CertTree := (.branch false t110222 [(2,t110223),(5,t110224),(8,t110225)])
theorem t70558_ok : checkTreeNode 11 72 9 [3,7,0,4,1,0,6,8,0,2] [] [] t70558 = true := by
  dsimp only [t70558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110222_ok,t110223_ok,t110224_ok,t110225_ok]
  decide +kernel
def t70557 : CertTree := (.dual 10004 [(667,p 0x5552907108308414420834618830c2),(2000,p 0x54842018c6),(2000,p 0x264210)] [])
theorem t70557_ok : checkTreeNode 11 72 9 [3,7,0,4,1,8,6,0,0,2] [] [] t70557 = true := by
  decide +kernel
def t70556 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t70556_ok : checkTreeNode 11 72 9 [3,7,8,4,1,0,6,0,0,2] [] [] t70556 = true := by
  decide +kernel
def t70555 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t70555_ok : checkTreeNode 11 72 9 [3,7,0,4,1,0,6,0,0,2] [8] [] t70555 = true := by
  decide +kernel
def t70554 : CertTree := (.advance 0 2 t110221)
theorem t70554_ok : checkTreeNode 11 72 9 [3,6,0,4,1,0,0,7,8,2] [] [] t70554 = true := by
  dsimp only [t70554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110221_ok]
  decide +kernel
def t70553 : CertTree := (.advance 0 2 t110220)
theorem t70553_ok : checkTreeNode 11 72 9 [3,6,0,4,1,0,8,7,0,2] [] [] t70553 = true := by
  dsimp only [t70553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110220_ok]
  decide +kernel
def t70552 : CertTree := (.conflictDup 0 2 4 6)
theorem t70552_ok : checkTreeNode 11 72 9 [3,6,0,4,1,8,0,7,0,2] [] [] t70552 = true := by
  decide +kernel
def t70551 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t70551_ok : checkTreeNode 11 72 9 [3,6,8,4,1,0,0,7,0,2] [] [] t70551 = true := by
  decide +kernel
def t70550 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t70550_ok : checkTreeNode 11 72 9 [3,6,0,4,1,0,0,7,0,2] [8] [] t70550 = true := by
  decide +kernel
def t70549 : CertTree := (.advance 0 2 t110219)
theorem t70549_ok : checkTreeNode 11 72 9 [3,6,0,4,1,0,7,0,8,2] [] [] t70549 = true := by
  dsimp only [t70549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110219_ok]
  decide +kernel
def t70548 : CertTree := (.advance 0 2 t110218)
theorem t70548_ok : checkTreeNode 11 72 9 [3,6,0,4,1,0,7,8,0,2] [] [] t70548 = true := by
  dsimp only [t70548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110218_ok]
  decide +kernel
def t70547 : CertTree := (.conflictDup 0 2 4 6)
theorem t70547_ok : checkTreeNode 11 72 9 [3,6,0,4,1,8,7,0,0,2] [] [] t70547 = true := by
  decide +kernel
def t70546 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t70546_ok : checkTreeNode 11 72 9 [3,6,8,4,1,0,7,0,0,2] [] [] t70546 = true := by
  decide +kernel
def t70545 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t70545_ok : checkTreeNode 11 72 9 [3,6,0,4,1,0,7,0,0,2] [8] [] t70545 = true := by
  decide +kernel
def t38682 : CertTree := (.advance 8 10 t70587)
theorem t38682_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,0,7,6,2] [] [] t38682 = true := by
  dsimp only [t38682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70587_ok]
  decide +kernel
def t38681 : CertTree := (.advance 8 10 t70586)
theorem t38681_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,7,0,6,2] [] [] t38681 = true := by
  dsimp only [t38681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70586_ok]
  decide +kernel
def t38680 : CertTree := (.conflictDup 4 6 8 10)
theorem t38680_ok : checkTreeNode 11 72 8 [3,0,0,4,1,7,0,0,6,2] [] [] t38680 = true := by
  decide +kernel
def t38679 : CertTree := (.dual 9999 [(1176,p 0x5553c7314398818c3162882),(589,p 0xa9e68c62863101084),(1176,p 0x2239ce)] [])
theorem t38679_ok : checkTreeNode 11 72 8 [3,0,7,4,1,0,0,0,6,2] [] [] t38679 = true := by
  decide +kernel
def t38678 : CertTree := (.advance 8 10 t70585)
theorem t38678_ok : checkTreeNode 11 72 8 [3,7,0,4,1,0,0,0,6,2] [] [] t38678 = true := by
  dsimp only [t38678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70585_ok]
  decide +kernel
def t38677 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t38677_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,0,0,6,2] [7] [] t38677 = true := by
  decide +kernel
def t38676 : CertTree := (.branch false t70580 [(1,t70581),(2,t70582),(5,t70583),(6,t70584)])
theorem t38676_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,0,6,7,2] [] [] t38676 = true := by
  dsimp only [t38676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70580_ok,t70581_ok,t70582_ok,t70583_ok,t70584_ok]
  decide +kernel
def t38675 : CertTree := (.branch false t70575 [(1,t70576),(2,t70577),(5,t70578),(8,t70579)])
theorem t38675_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,7,6,0,2] [] [] t38675 = true := by
  dsimp only [t38675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70575_ok,t70576_ok,t70577_ok,t70578_ok,t70579_ok]
  decide +kernel
def t38674 : CertTree := (.dual 10004 [(290,p 0xa94941528e614728a39079a3082),(435,p 0xa94941520e610728839069a2882),(724,p 0xa92940739c48a1082),(870,p 0x29290a1082)] [])
theorem t38674_ok : checkTreeNode 11 72 8 [3,0,0,4,1,7,0,6,0,2] [] [] t38674 = true := by
  decide +kernel
def t38673 : CertTree := (.dual 10000 [(833,p 0xa949415448314398818c3162882),(417,p 0xa9494153c7314318818c3162882)] [])
theorem t38673_ok : checkTreeNode 11 72 8 [3,0,7,4,1,0,0,6,0,2] [] [] t38673 = true := by
  decide +kernel
def t38672 : CertTree := (.branch false t70570 [(2,t70571),(5,t70572),(6,t70573),(8,t70574)])
theorem t38672_ok : checkTreeNode 11 72 8 [3,7,0,4,1,0,0,6,0,2] [] [] t38672 = true := by
  dsimp only [t38672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70570_ok,t70571_ok,t70572_ok,t70573_ok,t70574_ok]
  decide +kernel
def t38671 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t38671_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,0,6,0,2] [7] [] t38671 = true := by
  decide +kernel
def t38670 : CertTree := (.branch false t70565 [(1,t70566),(2,t70567),(5,t70568),(7,t70569)])
theorem t38670_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,6,0,7,2] [] [] t38670 = true := by
  dsimp only [t38670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70565_ok,t70566_ok,t70567_ok,t70568_ok,t70569_ok]
  decide +kernel
def t38669 : CertTree := (.branch false t70560 [(1,t70561),(2,t70562),(5,t70563),(8,t70564)])
theorem t38669_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,6,7,0,2] [] [] t38669 = true := by
  dsimp only [t38669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70560_ok,t70561_ok,t70562_ok,t70563_ok,t70564_ok]
  decide +kernel
def t38668 : CertTree := (.dual 10 [(1,p 0x55529071483084146962882),(1,p 0x29290a1082)] [])
theorem t38668_ok : checkTreeNode 11 72 8 [3,0,0,4,1,7,6,0,0,2] [] [] t38668 = true := by
  decide +kernel
def t38667 : CertTree := (.dual 5000 [(156,p 0xaaa520e548314398818c3162882),(469,p 0xaaa520e3c7314398818c3162882)] [])
theorem t38667_ok : checkTreeNode 11 72 8 [3,0,7,4,1,0,6,0,0,2] [] [] t38667 = true := by
  decide +kernel
def t38666 : CertTree := (.branch false t70555 [(2,t70556),(5,t70557),(7,t70558),(8,t70559)])
theorem t38666_ok : checkTreeNode 11 72 8 [3,7,0,4,1,0,6,0,0,2] [] [] t38666 = true := by
  dsimp only [t38666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70555_ok,t70556_ok,t70557_ok,t70558_ok,t70559_ok]
  decide +kernel
def t38665 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t38665_ok : checkTreeNode 11 72 8 [3,0,0,4,1,0,6,0,0,2] [7] [] t38665 = true := by
  decide +kernel
def t38664 : CertTree := (.conflictDup 0 2 8 10)
theorem t38664_ok : checkTreeNode 11 72 8 [3,6,0,4,1,0,0,0,7,2] [] [] t38664 = true := by
  decide +kernel
def t38663 : CertTree := (.branch false t70550 [(2,t70551),(5,t70552),(6,t70553),(8,t70554)])
theorem t38663_ok : checkTreeNode 11 72 8 [3,6,0,4,1,0,0,7,0,2] [] [] t38663 = true := by
  dsimp only [t38663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70550_ok,t70551_ok,t70552_ok,t70553_ok,t70554_ok]
  decide +kernel
def t38662 : CertTree := (.branch false t70545 [(2,t70546),(5,t70547),(7,t70548),(8,t70549)])
theorem t38662_ok : checkTreeNode 11 72 8 [3,6,0,4,1,0,7,0,0,2] [] [] t38662 = true := by
  dsimp only [t38662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70545_ok,t70546_ok,t70547_ok,t70548_ok,t70549_ok]
  decide +kernel
def t38661 : CertTree := (.dual 10000 [(769,p 0xaaaa90730839441c834618830c2),(385,p 0x1544739c20c6),(1923,p 0xaa239ce),(385,p 0x2a4210)] [])
theorem t38661_ok : checkTreeNode 11 72 8 [3,6,0,4,1,7,0,0,0,2] [] [] t38661 = true := by
  decide +kernel
def t38660 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t38660_ok : checkTreeNode 11 72 8 [3,6,7,4,1,0,0,0,0,2] [] [] t38660 = true := by
  decide +kernel
def t38659 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t38659_ok : checkTreeNode 11 72 8 [3,6,0,4,1,0,0,0,0,2] [7] [] t38659 = true := by
  decide +kernel
def t18560 : CertTree := (.branch false t38677 [(1,t38678),(2,t38679),(5,t38680),(6,t38681),(7,t38682)])
theorem t18560_ok : checkTreeNode 11 72 7 [3,0,0,4,1,0,0,0,6,2] [] [] t18560 = true := by
  dsimp only [t18560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38677_ok,t38678_ok,t38679_ok,t38680_ok,t38681_ok,t38682_ok]
  decide +kernel
def t18559 : CertTree := (.branch false t38671 [(1,t38672),(2,t38673),(5,t38674),(6,t38675),(8,t38676)])
theorem t18559_ok : checkTreeNode 11 72 7 [3,0,0,4,1,0,0,6,0,2] [] [] t18559 = true := by
  dsimp only [t18559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38671_ok,t38672_ok,t38673_ok,t38674_ok,t38675_ok,t38676_ok]
  decide +kernel
def t18558 : CertTree := (.branch false t38665 [(1,t38666),(2,t38667),(5,t38668),(7,t38669),(8,t38670)])
theorem t18558_ok : checkTreeNode 11 72 7 [3,0,0,4,1,0,6,0,0,2] [] [] t18558 = true := by
  dsimp only [t18558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38665_ok,t38666_ok,t38667_ok,t38668_ok,t38669_ok,t38670_ok]
  decide +kernel
def t18557 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t18557_ok : checkTreeNode 11 72 7 [3,0,0,4,1,6,0,0,0,2] [] [] t18557 = true := by
  decide +kernel
def t18556 : CertTree := (.dual 5000 [(156,p 0x15555548314398818c3162882),(469,p 0x155553c7314398818c3162882)] [])
theorem t18556_ok : checkTreeNode 11 72 7 [3,0,6,4,1,0,0,0,0,2] [] [] t18556 = true := by
  decide +kernel
def t18555 : CertTree := (.branch false t38659 [(2,t38660),(5,t38661),(6,t38662),(7,t38663),(8,t38664)])
theorem t18555_ok : checkTreeNode 11 72 7 [3,6,0,4,1,0,0,0,0,2] [] [] t18555 = true := by
  dsimp only [t18555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38659_ok,t38660_ok,t38661_ok,t38662_ok,t38663_ok,t38664_ok]
  decide +kernel
def t18554 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t18554_ok : checkTreeNode 11 72 7 [3,0,0,4,1,0,0,0,0,2] [6] [] t18554 = true := by
  decide +kernel
def t6755 : CertTree := (.branch false t18554 [(1,t18555),(2,t18556),(5,t18557),(6,t18558),(7,t18559),(8,t18560)])
theorem t6755_ok : checkTreeNode 11 72 6 [3,0,0,4,1,0,0,0,0,2] [] [] t6755 = true := by
  dsimp only [t6755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18554_ok,t18555_ok,t18556_ok,t18557_ok,t18558_ok,t18559_ok,t18560_ok]
  decide +kernel
def t1928 : CertTree := (.advance 3 5 t6755)
theorem t1928_ok : checkTreeNode 11 72 5 [3,0,0,4,1,0,0,0,0,2] [] [] t1928 = true := by
  dsimp only [t1928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6755_ok]
  decide +kernel
end Pure11L72
