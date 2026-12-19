import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210005 : CertTree := (.conflictDup 2 4 8 11)
theorem t210005_ok : checkTreeNode 12 85 16 [3,1,15,5,8,6,10,12,11,7,2] [] [] t210005 = true := by
  decide +kernel
def t210004 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210004_ok : checkTreeNode 12 85 16 [3,1,0,5,8,6,10,12,11,7,2] [15] [] t210004 = true := by
  decide +kernel
def t207223 : CertTree := (.branch false t210004 [(2,t210005)])
theorem t207223_ok : checkTreeNode 12 85 15 [3,1,0,5,8,6,10,12,11,7,2] [] [] t207223 = true := by
  dsimp only [t207223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210004_ok,t210005_ok]
  decide +kernel
def t199491 : CertTree := (.conflictDup 3 6 7 10)
theorem t199491_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,11,10,9,6,2] [] [] t199491 = true := by
  decide +kernel
def t199490 : CertTree := (.conflictDup 0 3 8 11)
theorem t199490_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,11,10,9,6,2] [] [] t199490 = true := by
  decide +kernel
def t199489 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199489_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,11,10,9,6,2] [13] [] t199489 = true := by
  decide +kernel
def t199488 : CertTree := (.conflictDup 3 6 6 8)
theorem t199488_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,13,10,9,6,2] [] [] t199488 = true := by
  decide +kernel
def t199487 : CertTree := (.conflictDup 0 3 8 11)
theorem t199487_ok : checkTreeNode 12 85 14 [3,1,13,5,7,11,0,10,9,6,2] [] [] t199487 = true := by
  decide +kernel
def t199486 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199486_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,0,10,9,6,2] [13] [] t199486 = true := by
  decide +kernel
def t199485 : CertTree := (.conflictDup 4 6 7 9)
theorem t199485_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,10,11,9,6,2] [] [] t199485 = true := by
  decide +kernel
def t199484 : CertTree := (.conflictDup 0 3 8 11)
theorem t199484_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,10,11,9,6,2] [] [] t199484 = true := by
  decide +kernel
def t199483 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199483_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,10,11,9,6,2] [13] [] t199483 = true := by
  decide +kernel
def t199482 : CertTree := (.conflictDup 4 7 7 10)
theorem t199482_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,10,13,9,6,2] [] [] t199482 = true := by
  decide +kernel
def t199481 : CertTree := (.conflictDup 0 3 8 11)
theorem t199481_ok : checkTreeNode 12 85 14 [3,1,13,5,7,11,10,0,9,6,2] [] [] t199481 = true := by
  decide +kernel
def t199480 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199480_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,10,0,9,6,2] [13] [] t199480 = true := by
  decide +kernel
def t199479 : CertTree := (.conflictDup 3 6 7 10)
theorem t199479_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,11,9,10,6,2] [] [] t199479 = true := by
  decide +kernel
def t199478 : CertTree := (.conflictDup 2 4 8 11)
theorem t199478_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,11,9,10,6,2] [] [] t199478 = true := by
  decide +kernel
def t199477 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199477_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,11,9,10,6,2] [13] [] t199477 = true := by
  decide +kernel
def t199476 : CertTree := (.conflictDup 5 7 8 11)
theorem t199476_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,10,9,13,6,2] [] [] t199476 = true := by
  decide +kernel
def t199475 : CertTree := (.conflictDup 1 4 6 8)
theorem t199475_ok : checkTreeNode 12 85 14 [3,1,13,5,7,11,10,9,0,6,2] [] [] t199475 = true := by
  decide +kernel
def t199474 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199474_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,10,9,0,6,2] [13] [] t199474 = true := by
  decide +kernel
def t199473 : CertTree := (.conflictDup 5 7 8 11)
theorem t199473_ok : checkTreeNode 12 85 14 [3,1,0,5,7,10,11,9,13,6,2] [] [] t199473 = true := by
  decide +kernel
def t199472 : CertTree := (.conflictDup 0 3 4 6)
theorem t199472_ok : checkTreeNode 12 85 14 [3,1,13,5,7,10,11,9,0,6,2] [] [] t199472 = true := by
  decide +kernel
def t199471 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199471_ok : checkTreeNode 12 85 14 [3,1,0,5,7,10,11,9,0,6,2] [13] [] t199471 = true := by
  decide +kernel
def t199470 : CertTree := (.conflictDup 4 7 7 11)
theorem t199470_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,9,11,10,6,2] [] [] t199470 = true := by
  decide +kernel
def t199469 : CertTree := (.conflictDup 2 4 8 11)
theorem t199469_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,9,11,10,6,2] [] [] t199469 = true := by
  decide +kernel
def t199468 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199468_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,9,11,10,6,2] [13] [] t199468 = true := by
  decide +kernel
def t199467 : CertTree := (.conflictDup 6 8 8 10)
theorem t199467_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,9,10,13,6,2] [] [] t199467 = true := by
  decide +kernel
def t199466 : CertTree := (.conflictDup 1 4 6 8)
theorem t199466_ok : checkTreeNode 12 85 14 [3,1,13,5,7,11,9,10,0,6,2] [] [] t199466 = true := by
  decide +kernel
def t199465 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199465_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,9,10,0,6,2] [13] [] t199465 = true := by
  decide +kernel
def t199464 : CertTree := (.conflictDup 5 7 8 10)
theorem t199464_ok : checkTreeNode 12 85 14 [3,1,0,5,7,10,9,11,13,6,2] [] [] t199464 = true := by
  decide +kernel
def t199463 : CertTree := (.conflictDup 1 4 5 7)
theorem t199463_ok : checkTreeNode 12 85 14 [3,1,13,5,7,10,9,11,0,6,2] [] [] t199463 = true := by
  decide +kernel
def t199462 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199462_ok : checkTreeNode 12 85 14 [3,1,0,5,7,10,9,11,0,6,2] [13] [] t199462 = true := by
  decide +kernel
def t199423 : CertTree := (.advance 4 6 t207223)
theorem t199423_ok : checkTreeNode 12 85 14 [3,1,0,5,8,6,10,12,11,7,2] [] [] t199423 = true := by
  dsimp only [t199423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207223_ok]
  decide +kernel
def t182073 : CertTree := (.conflictDup 5 7 8 11)
theorem t182073_ok : checkTreeNode 12 85 13 [3,1,0,5,10,12,7,9,11,6,2] [] [] t182073 = true := by
  decide +kernel
def t182072 : CertTree := (.conflictDup 2 4 8 10)
theorem t182072_ok : checkTreeNode 12 85 13 [3,1,12,5,10,0,7,9,11,6,2] [] [] t182072 = true := by
  decide +kernel
def t182071 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182071_ok : checkTreeNode 12 85 13 [3,1,0,5,10,0,7,9,11,6,2] [12] [] t182071 = true := by
  decide +kernel
def t182070 : CertTree := (.conflictDup 5 7 8 10)
theorem t182070_ok : checkTreeNode 12 85 13 [3,1,0,5,10,11,7,9,12,6,2] [] [] t182070 = true := by
  decide +kernel
def t182069 : CertTree := (.conflictDup 0 3 6 8)
theorem t182069_ok : checkTreeNode 12 85 13 [3,1,12,5,10,11,7,9,0,6,2] [] [] t182069 = true := by
  decide +kernel
def t182068 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182068_ok : checkTreeNode 12 85 13 [3,1,0,5,10,11,7,9,0,6,2] [12] [] t182068 = true := by
  decide +kernel
def t182067 : CertTree := (.conflictDup 6 8 8 10)
theorem t182067_ok : checkTreeNode 12 85 13 [3,1,0,5,10,9,7,11,12,6,2] [] [] t182067 = true := by
  decide +kernel
def t182066 : CertTree := (.conflictDup 1 4 6 8)
theorem t182066_ok : checkTreeNode 12 85 13 [3,1,12,5,10,9,7,11,0,6,2] [] [] t182066 = true := by
  decide +kernel
def t182065 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182065_ok : checkTreeNode 12 85 13 [3,1,0,5,10,9,7,11,0,6,2] [12] [] t182065 = true := by
  decide +kernel
def t182064 : CertTree := (.conflictDup 4 6 8 11)
theorem t182064_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,7,10,12,6,2] [] [] t182064 = true := by
  decide +kernel
def t182063 : CertTree := (.conflictDup 2 4 6 8)
theorem t182063_ok : checkTreeNode 12 85 13 [3,1,12,5,9,11,7,10,0,6,2] [] [] t182063 = true := by
  decide +kernel
def t182062 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182062_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,7,10,0,6,2] [12] [] t182062 = true := by
  decide +kernel
def t182061 : CertTree := (.conflictDup 6 8 8 10)
theorem t182061_ok : checkTreeNode 12 85 13 [3,1,0,5,9,10,7,11,12,6,2] [] [] t182061 = true := by
  decide +kernel
def t182060 : CertTree := (.conflictDup 1 4 6 8)
theorem t182060_ok : checkTreeNode 12 85 13 [3,1,12,5,9,10,7,11,0,6,2] [] [] t182060 = true := by
  decide +kernel
def t182059 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182059_ok : checkTreeNode 12 85 13 [3,1,0,5,9,10,7,11,0,6,2] [12] [] t182059 = true := by
  decide +kernel
def t182058 : CertTree := (.conflictDup 3 5 8 11)
theorem t182058_ok : checkTreeNode 12 85 13 [3,1,0,5,12,7,11,10,9,6,2] [] [] t182058 = true := by
  decide +kernel
def t182057 : CertTree := (.conflictDup 2 4 8 11)
theorem t182057_ok : checkTreeNode 12 85 13 [3,1,12,5,0,7,11,10,9,6,2] [] [] t182057 = true := by
  decide +kernel
def t182056 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182056_ok : checkTreeNode 12 85 13 [3,1,0,5,0,7,11,10,9,6,2] [12] [] t182056 = true := by
  decide +kernel
def t182055 : CertTree := (.conflictDup 5 7 7 9)
theorem t182055_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,12,10,9,6,2] [] [] t182055 = true := by
  decide +kernel
def t182054 : CertTree := (.conflictDup 2 4 8 11)
theorem t182054_ok : checkTreeNode 12 85 13 [3,1,12,5,11,7,0,10,9,6,2] [] [] t182054 = true := by
  decide +kernel
def t182053 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182053_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,0,10,9,6,2] [12] [] t182053 = true := by
  decide +kernel
def t182052 : CertTree := (.conflictDup 4 6 8 10)
theorem t182052_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,10,9,12,6,2] [] [] t182052 = true := by
  decide +kernel
def t182051 : CertTree := (.conflictDup 2 4 5 7)
theorem t182051_ok : checkTreeNode 12 85 13 [3,1,12,5,11,7,10,9,0,6,2] [] [] t182051 = true := by
  decide +kernel
def t182050 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182050_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,10,9,0,6,2] [12] [] t182050 = true := by
  decide +kernel
def t182049 : CertTree := (.conflictDup 6 8 8 11)
theorem t182049_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,11,9,12,6,2] [] [] t182049 = true := by
  decide +kernel
def t182048 : CertTree := (.conflictDup 2 5 5 8)
theorem t182048_ok : checkTreeNode 12 85 13 [3,1,12,5,10,7,11,9,0,6,2] [] [] t182048 = true := by
  decide +kernel
def t182047 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182047_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,11,9,0,6,2] [12] [] t182047 = true := by
  decide +kernel
def t182046 : CertTree := (.conflictDup 6 8 8 11)
theorem t182046_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,9,11,12,6,2] [] [] t182046 = true := by
  decide +kernel
def t182045 : CertTree := (.conflictDup 2 5 5 8)
theorem t182045_ok : checkTreeNode 12 85 13 [3,1,12,5,10,7,9,11,0,6,2] [] [] t182045 = true := by
  decide +kernel
def t182044 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182044_ok : checkTreeNode 12 85 13 [3,1,0,5,10,7,9,11,0,6,2] [12] [] t182044 = true := by
  decide +kernel
def t182043 : CertTree := (.branch false t199489 [(2,t199490),(5,t199491)])
theorem t182043_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,11,10,9,6,2] [] [] t182043 = true := by
  dsimp only [t182043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199489_ok,t199490_ok,t199491_ok]
  decide +kernel
def t182042 : CertTree := (.branch false t199486 [(2,t199487),(6,t199488)])
theorem t182042_ok : checkTreeNode 12 85 13 [3,1,0,5,7,11,0,10,9,6,2] [] [] t182042 = true := by
  dsimp only [t182042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199486_ok,t199487_ok,t199488_ok]
  decide +kernel
def t182041 : CertTree := (.branch false t199483 [(2,t199484),(5,t199485)])
theorem t182041_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,10,11,9,6,2] [] [] t182041 = true := by
  dsimp only [t182041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199483_ok,t199484_ok,t199485_ok]
  decide +kernel
def t182040 : CertTree := (.branch false t199480 [(2,t199481),(7,t199482)])
theorem t182040_ok : checkTreeNode 12 85 13 [3,1,0,5,7,11,10,0,9,6,2] [] [] t182040 = true := by
  dsimp only [t182040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199480_ok,t199481_ok,t199482_ok]
  decide +kernel
def t182039 : CertTree := (.branch false t199477 [(2,t199478),(5,t199479)])
theorem t182039_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,11,9,10,6,2] [] [] t182039 = true := by
  dsimp only [t182039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199477_ok,t199478_ok,t199479_ok]
  decide +kernel
def t182038 : CertTree := (.branch false t199474 [(2,t199475),(8,t199476)])
theorem t182038_ok : checkTreeNode 12 85 13 [3,1,0,5,7,11,10,9,0,6,2] [] [] t182038 = true := by
  dsimp only [t182038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199474_ok,t199475_ok,t199476_ok]
  decide +kernel
def t182037 : CertTree := (.branch false t199471 [(2,t199472),(8,t199473)])
theorem t182037_ok : checkTreeNode 12 85 13 [3,1,0,5,7,10,11,9,0,6,2] [] [] t182037 = true := by
  dsimp only [t182037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199471_ok,t199472_ok,t199473_ok]
  decide +kernel
def t182036 : CertTree := (.branch false t199468 [(2,t199469),(5,t199470)])
theorem t182036_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,9,11,10,6,2] [] [] t182036 = true := by
  dsimp only [t182036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199468_ok,t199469_ok,t199470_ok]
  decide +kernel
def t182035 : CertTree := (.branch false t199465 [(2,t199466),(8,t199467)])
theorem t182035_ok : checkTreeNode 12 85 13 [3,1,0,5,7,11,9,10,0,6,2] [] [] t182035 = true := by
  dsimp only [t182035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199465_ok,t199466_ok,t199467_ok]
  decide +kernel
def t182034 : CertTree := (.branch false t199462 [(2,t199463),(8,t199464)])
theorem t182034_ok : checkTreeNode 12 85 13 [3,1,0,5,7,10,9,11,0,6,2] [] [] t182034 = true := by
  dsimp only [t182034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199462_ok,t199463_ok,t199464_ok]
  decide +kernel
def t181913 : CertTree := (.conflictDup 3 5 8 11)
theorem t181913_ok : checkTreeNode 12 85 13 [3,1,0,5,12,6,10,11,8,7,2] [] [] t181913 = true := by
  decide +kernel
def t181912 : CertTree := (.conflictDup 2 4 8 11)
theorem t181912_ok : checkTreeNode 12 85 13 [3,1,12,5,0,6,10,11,8,7,2] [] [] t181912 = true := by
  decide +kernel
def t181911 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181911_ok : checkTreeNode 12 85 13 [3,1,0,5,0,6,10,11,8,7,2] [12] [] t181911 = true := by
  decide +kernel
def t181910 : CertTree := (.conflictDup 6 8 8 11)
theorem t181910_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,12,8,11,7,2] [] [] t181910 = true := by
  decide +kernel
def t181909 : CertTree := (.conflictDup 1 4 8 10)
theorem t181909_ok : checkTreeNode 12 85 13 [3,1,12,5,10,6,0,8,11,7,2] [] [] t181909 = true := by
  decide +kernel
def t181908 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181908_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,0,8,11,7,2] [12] [] t181908 = true := by
  decide +kernel
def t181907 : CertTree := (.conflictDup 3 6 8 11)
theorem t181907_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,11,8,12,7,2] [] [] t181907 = true := by
  decide +kernel
def t181906 : CertTree := (.conflictDup 2 4 5 7)
theorem t181906_ok : checkTreeNode 12 85 13 [3,1,12,5,10,6,11,8,0,7,2] [] [] t181906 = true := by
  decide +kernel
def t181905 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181905_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,11,8,0,7,2] [12] [] t181905 = true := by
  decide +kernel
def t181904 : CertTree := (.conflictDup 3 6 7 9)
theorem t181904_ok : checkTreeNode 12 85 13 [3,1,0,5,11,6,8,10,12,7,2] [] [] t181904 = true := by
  decide +kernel
def t181903 : CertTree := (.conflictDup 1 4 6 8)
theorem t181903_ok : checkTreeNode 12 85 13 [3,1,12,5,11,6,8,10,0,7,2] [] [] t181903 = true := by
  decide +kernel
def t181902 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181902_ok : checkTreeNode 12 85 13 [3,1,0,5,11,6,8,10,0,7,2] [12] [] t181902 = true := by
  decide +kernel
def t181901 : CertTree := (.conflictDup 6 8 8 11)
theorem t181901_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,8,12,11,7,2] [] [] t181901 = true := by
  decide +kernel
def t181900 : CertTree := (.conflictDup 1 4 8 10)
theorem t181900_ok : checkTreeNode 12 85 13 [3,1,12,5,10,6,8,0,11,7,2] [] [] t181900 = true := by
  decide +kernel
def t181899 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181899_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,8,0,11,7,2] [12] [] t181899 = true := by
  decide +kernel
def t181898 : CertTree := (.conflictDup 3 6 8 11)
theorem t181898_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,8,11,12,7,2] [] [] t181898 = true := by
  decide +kernel
def t181897 : CertTree := (.conflictDup 0 3 4 6)
theorem t181897_ok : checkTreeNode 12 85 13 [3,1,12,5,10,6,8,11,0,7,2] [] [] t181897 = true := by
  decide +kernel
def t181896 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181896_ok : checkTreeNode 12 85 13 [3,1,0,5,10,6,8,11,0,7,2] [12] [] t181896 = true := by
  decide +kernel
def t181895 : CertTree := (.conflictDup 5 7 8 10)
theorem t181895_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,12,10,11,7,2] [] [] t181895 = true := by
  decide +kernel
def t181894 : CertTree := (.conflictDup 1 4 8 10)
theorem t181894_ok : checkTreeNode 12 85 13 [3,1,12,5,8,6,0,10,11,7,2] [] [] t181894 = true := by
  decide +kernel
def t181893 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181893_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,0,10,11,7,2] [12] [] t181893 = true := by
  decide +kernel
def t181892 : CertTree := (.conflictDup 6 8 8 11)
theorem t181892_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,11,10,12,7,2] [] [] t181892 = true := by
  decide +kernel
def t181891 : CertTree := (.conflictDup 0 4 6 8)
theorem t181891_ok : checkTreeNode 12 85 13 [3,1,12,5,8,6,11,10,0,7,2] [] [] t181891 = true := by
  decide +kernel
def t181890 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181890_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,11,10,0,7,2] [12] [] t181890 = true := by
  decide +kernel
def t181889 : CertTree := (.advance 3 5 t199423)
theorem t181889_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,10,12,11,7,2] [] [] t181889 = true := by
  dsimp only [t181889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199423_ok]
  decide +kernel
def t181888 : CertTree := (.conflictDup 1 4 8 10)
theorem t181888_ok : checkTreeNode 12 85 13 [3,1,12,5,8,6,10,0,11,7,2] [] [] t181888 = true := by
  decide +kernel
def t181887 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181887_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,10,0,11,7,2] [12] [] t181887 = true := by
  decide +kernel
def t181886 : CertTree := (.conflictDup 6 8 8 11)
theorem t181886_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,10,11,12,7,2] [] [] t181886 = true := by
  decide +kernel
def t181885 : CertTree := (.conflictDup 0 4 6 8)
theorem t181885_ok : checkTreeNode 12 85 13 [3,1,12,5,8,6,10,11,0,7,2] [] [] t181885 = true := by
  decide +kernel
def t181884 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181884_ok : checkTreeNode 12 85 13 [3,1,0,5,8,6,10,11,0,7,2] [12] [] t181884 = true := by
  decide +kernel
def t151703 : CertTree := (.conflictDup 5 7 8 10)
theorem t151703_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,7,9,11,6,2] [] [] t151703 = true := by
  decide +kernel
def t151702 : CertTree := (.conflictDup 3 5 6 8)
theorem t151702_ok : checkTreeNode 12 85 12 [3,1,0,5,11,10,7,9,0,6,2] [] [] t151702 = true := by
  decide +kernel
def t151701 : CertTree := (.conflictDup 2 4 6 8)
theorem t151701_ok : checkTreeNode 12 85 12 [3,1,11,5,0,10,7,9,0,6,2] [] [] t151701 = true := by
  decide +kernel
def t151700 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151700_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,7,9,0,6,2] [11] [] t151700 = true := by
  decide +kernel
def t151699 : CertTree := (.branch false t182071 [(2,t182072),(5,t182073)])
theorem t151699_ok : checkTreeNode 12 85 12 [3,1,0,5,10,0,7,9,11,6,2] [] [] t151699 = true := by
  dsimp only [t151699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182071_ok,t182072_ok,t182073_ok]
  decide +kernel
def t151698 : CertTree := (.branch false t182068 [(2,t182069),(8,t182070)])
theorem t151698_ok : checkTreeNode 12 85 12 [3,1,0,5,10,11,7,9,0,6,2] [] [] t151698 = true := by
  dsimp only [t151698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182068_ok,t182069_ok,t182070_ok]
  decide +kernel
def t151697 : CertTree := (.conflictDup 2 4 6 8)
theorem t151697_ok : checkTreeNode 12 85 12 [3,1,11,5,10,0,7,9,0,6,2] [] [] t151697 = true := by
  decide +kernel
def t151696 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151696_ok : checkTreeNode 12 85 12 [3,1,0,5,10,0,7,9,0,6,2] [11] [] t151696 = true := by
  decide +kernel
def t151695 : CertTree := (.conflictDup 6 8 8 10)
theorem t151695_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,7,10,11,6,2] [] [] t151695 = true := by
  decide +kernel
def t151694 : CertTree := (.conflictDup 3 5 5 7)
theorem t151694_ok : checkTreeNode 12 85 12 [3,1,0,5,11,9,7,10,0,6,2] [] [] t151694 = true := by
  decide +kernel
def t151693 : CertTree := (.conflictDup 1 4 6 8)
theorem t151693_ok : checkTreeNode 12 85 12 [3,1,11,5,0,9,7,10,0,6,2] [] [] t151693 = true := by
  decide +kernel
def t151692 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151692_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,7,10,0,6,2] [11] [] t151692 = true := by
  decide +kernel
def t151691 : CertTree := (.conflictDup 4 6 8 11)
theorem t151691_ok : checkTreeNode 12 85 12 [3,1,0,5,10,9,7,0,11,6,2] [] [] t151691 = true := by
  decide +kernel
def t151690 : CertTree := (.branch false t182065 [(2,t182066),(8,t182067)])
theorem t151690_ok : checkTreeNode 12 85 12 [3,1,0,5,10,9,7,11,0,6,2] [] [] t151690 = true := by
  dsimp only [t151690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182065_ok,t182066_ok,t182067_ok]
  decide +kernel
def t151689 : CertTree := (.conflictDup 2 4 5 7)
theorem t151689_ok : checkTreeNode 12 85 12 [3,1,11,5,10,9,7,0,0,6,2] [] [] t151689 = true := by
  decide +kernel
def t151688 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151688_ok : checkTreeNode 12 85 12 [3,1,0,5,10,9,7,0,0,6,2] [11] [] t151688 = true := by
  decide +kernel
def t151687 : CertTree := (.conflictDup 6 8 8 11)
theorem t151687_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,7,11,10,6,2] [] [] t151687 = true := by
  decide +kernel
def t151686 : CertTree := (.conflictDup 5 7 8 11)
theorem t151686_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,7,0,10,6,2] [] [] t151686 = true := by
  decide +kernel
def t151685 : CertTree := (.conflictDup 2 4 8 10)
theorem t151685_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,7,0,10,6,2] [] [] t151685 = true := by
  decide +kernel
def t151684 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151684_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,7,0,10,6,2] [11] [] t151684 = true := by
  decide +kernel
def t151683 : CertTree := (.conflictDup 6 8 8 10)
theorem t151683_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,7,10,11,6,2] [] [] t151683 = true := by
  decide +kernel
def t151682 : CertTree := (.branch false t182062 [(2,t182063),(8,t182064)])
theorem t151682_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,7,10,0,6,2] [] [] t151682 = true := by
  dsimp only [t151682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182062_ok,t182063_ok,t182064_ok]
  decide +kernel
def t151681 : CertTree := (.conflictDup 1 4 6 8)
theorem t151681_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,7,10,0,6,2] [] [] t151681 = true := by
  decide +kernel
def t151680 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151680_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,7,10,0,6,2] [11] [] t151680 = true := by
  decide +kernel
def t151679 : CertTree := (.conflictDup 4 6 8 11)
theorem t151679_ok : checkTreeNode 12 85 12 [3,1,0,5,9,10,7,0,11,6,2] [] [] t151679 = true := by
  decide +kernel
def t151678 : CertTree := (.branch false t182059 [(2,t182060),(8,t182061)])
theorem t151678_ok : checkTreeNode 12 85 12 [3,1,0,5,9,10,7,11,0,6,2] [] [] t151678 = true := by
  dsimp only [t151678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182059_ok,t182060_ok,t182061_ok]
  decide +kernel
def t151677 : CertTree := (.conflictDup 1 4 5 7)
theorem t151677_ok : checkTreeNode 12 85 12 [3,1,11,5,9,10,7,0,0,6,2] [] [] t151677 = true := by
  decide +kernel
def t151676 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151676_ok : checkTreeNode 12 85 12 [3,1,0,5,9,10,7,0,0,6,2] [11] [] t151676 = true := by
  decide +kernel
def t151675 : CertTree := (.branch false t182056 [(2,t182057),(4,t182058)])
theorem t151675_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,11,10,9,6,2] [] [] t151675 = true := by
  dsimp only [t151675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182056_ok,t182057_ok,t182058_ok]
  decide +kernel
def t151674 : CertTree := (.branch false t182053 [(2,t182054),(6,t182055)])
theorem t151674_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,0,10,9,6,2] [] [] t151674 = true := by
  dsimp only [t151674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182053_ok,t182054_ok,t182055_ok]
  decide +kernel
def t151673 : CertTree := (.conflictDup 1 4 8 11)
theorem t151673_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,0,10,9,6,2] [] [] t151673 = true := by
  decide +kernel
def t151672 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151672_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,0,10,9,6,2] [11] [] t151672 = true := by
  decide +kernel
def t151671 : CertTree := (.conflictDup 5 7 8 11)
theorem t151671_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,11,9,10,6,2] [] [] t151671 = true := by
  decide +kernel
def t151670 : CertTree := (.conflictDup 4 6 8 11)
theorem t151670_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,0,9,10,6,2] [] [] t151670 = true := by
  decide +kernel
def t151669 : CertTree := (.conflictDup 2 4 8 10)
theorem t151669_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,0,9,10,6,2] [] [] t151669 = true := by
  decide +kernel
def t151668 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151668_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,0,9,10,6,2] [11] [] t151668 = true := by
  decide +kernel
def t151667 : CertTree := (.conflictDup 6 8 8 11)
theorem t151667_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,10,9,11,6,2] [] [] t151667 = true := by
  decide +kernel
def t151666 : CertTree := (.branch false t182050 [(2,t182051),(8,t182052)])
theorem t151666_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,10,9,0,6,2] [] [] t151666 = true := by
  dsimp only [t151666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182050_ok,t182051_ok,t182052_ok]
  decide +kernel
def t151665 : CertTree := (.conflictDup 1 4 5 7)
theorem t151665_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,10,9,0,6,2] [] [] t151665 = true := by
  decide +kernel
def t151664 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151664_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,10,9,0,6,2] [11] [] t151664 = true := by
  decide +kernel
def t151663 : CertTree := (.conflictDup 4 6 8 10)
theorem t151663_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,0,9,11,6,2] [] [] t151663 = true := by
  decide +kernel
def t151662 : CertTree := (.branch false t182047 [(2,t182048),(8,t182049)])
theorem t151662_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,11,9,0,6,2] [] [] t151662 = true := by
  dsimp only [t151662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182047_ok,t182048_ok,t182049_ok]
  decide +kernel
def t151661 : CertTree := (.conflictDup 1 4 4 6)
theorem t151661_ok : checkTreeNode 12 85 12 [3,1,11,5,10,7,0,9,0,6,2] [] [] t151661 = true := by
  decide +kernel
def t151660 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151660_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,0,9,0,6,2] [11] [] t151660 = true := by
  decide +kernel
def t151659 : CertTree := (.conflictDup 6 8 8 11)
theorem t151659_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,9,10,11,6,2] [] [] t151659 = true := by
  decide +kernel
def t151658 : CertTree := (.conflictDup 3 5 5 7)
theorem t151658_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,9,10,0,6,2] [] [] t151658 = true := by
  decide +kernel
def t151657 : CertTree := (.conflictDup 2 4 5 7)
theorem t151657_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,9,10,0,6,2] [] [] t151657 = true := by
  decide +kernel
def t151656 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151656_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,9,10,0,6,2] [11] [] t151656 = true := by
  decide +kernel
def t151655 : CertTree := (.conflictDup 4 6 8 10)
theorem t151655_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,9,0,11,6,2] [] [] t151655 = true := by
  decide +kernel
def t151654 : CertTree := (.branch false t182044 [(2,t182045),(8,t182046)])
theorem t151654_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,9,11,0,6,2] [] [] t151654 = true := by
  dsimp only [t151654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182044_ok,t182045_ok,t182046_ok]
  decide +kernel
def t151653 : CertTree := (.conflictDup 2 4 5 7)
theorem t151653_ok : checkTreeNode 12 85 12 [3,1,11,5,10,7,9,0,0,6,2] [] [] t151653 = true := by
  decide +kernel
def t151652 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151652_ok : checkTreeNode 12 85 12 [3,1,0,5,10,7,9,0,0,6,2] [11] [] t151652 = true := by
  decide +kernel
def t151651 : CertTree := (.conflictDup 3 6 7 9)
theorem t151651_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,0,10,11,6,2] [] [] t151651 = true := by
  decide +kernel
def t151650 : CertTree := (.conflictDup 3 6 6 8)
theorem t151650_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,11,10,0,6,2] [] [] t151650 = true := by
  decide +kernel
def t151649 : CertTree := (.conflictDup 2 4 4 6)
theorem t151649_ok : checkTreeNode 12 85 12 [3,1,11,5,9,7,0,10,0,6,2] [] [] t151649 = true := by
  decide +kernel
def t151648 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151648_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,0,10,0,6,2] [11] [] t151648 = true := by
  decide +kernel
def t151647 : CertTree := (.conflictDup 5 7 8 10)
theorem t151647_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,10,0,11,6,2] [] [] t151647 = true := by
  decide +kernel
def t151646 : CertTree := (.conflictDup 3 6 6 8)
theorem t151646_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,10,11,0,6,2] [] [] t151646 = true := by
  decide +kernel
def t151645 : CertTree := (.conflictDup 1 4 5 7)
theorem t151645_ok : checkTreeNode 12 85 12 [3,1,11,5,9,7,10,0,0,6,2] [] [] t151645 = true := by
  decide +kernel
def t151644 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151644_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,10,0,0,6,2] [11] [] t151644 = true := by
  decide +kernel
def t151643 : CertTree := (.advance 3 5 t182043)
theorem t151643_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,11,10,9,6,2] [] [] t151643 = true := by
  dsimp only [t151643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182043_ok]
  decide +kernel
def t151642 : CertTree := (.advance 3 5 t182042)
theorem t151642_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,0,10,9,6,2] [] [] t151642 = true := by
  dsimp only [t151642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182042_ok]
  decide +kernel
def t151641 : CertTree := (.conflictDup 1 4 8 11)
theorem t151641_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,0,10,9,6,2] [] [] t151641 = true := by
  decide +kernel
def t151640 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151640_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,0,10,9,6,2] [11] [] t151640 = true := by
  decide +kernel
def t151639 : CertTree := (.advance 3 5 t182041)
theorem t151639_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,10,11,9,6,2] [] [] t151639 = true := by
  dsimp only [t151639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182041_ok]
  decide +kernel
def t151638 : CertTree := (.advance 3 5 t182040)
theorem t151638_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,10,0,9,6,2] [] [] t151638 = true := by
  dsimp only [t151638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182040_ok]
  decide +kernel
def t151637 : CertTree := (.conflictDup 1 4 8 11)
theorem t151637_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,10,0,9,6,2] [] [] t151637 = true := by
  decide +kernel
def t151636 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151636_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,10,0,9,6,2] [11] [] t151636 = true := by
  decide +kernel
def t151635 : CertTree := (.advance 3 5 t182039)
theorem t151635_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,11,9,10,6,2] [] [] t151635 = true := by
  dsimp only [t151635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182039_ok]
  decide +kernel
def t151634 : CertTree := (.conflictDup 4 6 8 11)
theorem t151634_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,0,9,10,6,2] [] [] t151634 = true := by
  decide +kernel
def t151633 : CertTree := (.conflictDup 2 4 8 10)
theorem t151633_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,0,9,10,6,2] [] [] t151633 = true := by
  decide +kernel
def t151632 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151632_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,0,9,10,6,2] [11] [] t151632 = true := by
  decide +kernel
def t151631 : CertTree := (.conflictDup 6 8 8 11)
theorem t151631_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,10,9,11,6,2] [] [] t151631 = true := by
  decide +kernel
def t151630 : CertTree := (.advance 3 5 t182038)
theorem t151630_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,10,9,0,6,2] [] [] t151630 = true := by
  dsimp only [t151630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182038_ok]
  decide +kernel
def t151629 : CertTree := (.conflictDup 1 3 3 5)
theorem t151629_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,10,9,0,6,2] [] [] t151629 = true := by
  decide +kernel
def t151628 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151628_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,10,9,0,6,2] [11] [] t151628 = true := by
  decide +kernel
def t151627 : CertTree := (.conflictDup 4 6 8 10)
theorem t151627_ok : checkTreeNode 12 85 12 [3,1,0,5,7,10,0,9,11,6,2] [] [] t151627 = true := by
  decide +kernel
def t151626 : CertTree := (.advance 3 5 t182037)
theorem t151626_ok : checkTreeNode 12 85 12 [3,1,0,5,7,10,11,9,0,6,2] [] [] t151626 = true := by
  dsimp only [t151626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182037_ok]
  decide +kernel
def t151625 : CertTree := (.conflictDup 1 4 4 6)
theorem t151625_ok : checkTreeNode 12 85 12 [3,1,11,5,7,10,0,9,0,6,2] [] [] t151625 = true := by
  decide +kernel
def t151624 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151624_ok : checkTreeNode 12 85 12 [3,1,0,5,7,10,0,9,0,6,2] [11] [] t151624 = true := by
  decide +kernel
def t151623 : CertTree := (.advance 3 5 t182036)
theorem t151623_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,9,11,10,6,2] [] [] t151623 = true := by
  dsimp only [t151623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182036_ok]
  decide +kernel
def t151622 : CertTree := (.conflictDup 4 6 8 11)
theorem t151622_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,9,0,10,6,2] [] [] t151622 = true := by
  decide +kernel
def t151621 : CertTree := (.conflictDup 2 4 8 10)
theorem t151621_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,9,0,10,6,2] [] [] t151621 = true := by
  decide +kernel
def t151620 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151620_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,9,0,10,6,2] [11] [] t151620 = true := by
  decide +kernel
def t151619 : CertTree := (.conflictDup 6 8 8 11)
theorem t151619_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,9,10,11,6,2] [] [] t151619 = true := by
  decide +kernel
def t151618 : CertTree := (.advance 3 5 t182035)
theorem t151618_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,9,10,0,6,2] [] [] t151618 = true := by
  dsimp only [t151618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182035_ok]
  decide +kernel
def t151617 : CertTree := (.conflictDup 1 3 3 5)
theorem t151617_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,9,10,0,6,2] [] [] t151617 = true := by
  decide +kernel
def t151616 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151616_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,9,10,0,6,2] [11] [] t151616 = true := by
  decide +kernel
def t151615 : CertTree := (.conflictDup 5 7 8 11)
theorem t151615_ok : checkTreeNode 12 85 12 [3,1,0,5,7,10,9,0,11,6,2] [] [] t151615 = true := by
  decide +kernel
def t151614 : CertTree := (.advance 3 5 t182034)
theorem t151614_ok : checkTreeNode 12 85 12 [3,1,0,5,7,10,9,11,0,6,2] [] [] t151614 = true := by
  dsimp only [t151614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182034_ok]
  decide +kernel
def t151613 : CertTree := (.conflictDup 1 4 4 6)
theorem t151613_ok : checkTreeNode 12 85 12 [3,1,11,5,7,10,9,0,0,6,2] [] [] t151613 = true := by
  decide +kernel
def t151612 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151612_ok : checkTreeNode 12 85 12 [3,1,0,5,7,10,9,0,0,6,2] [11] [] t151612 = true := by
  decide +kernel
def t151611 : CertTree := (.conflictDup 3 6 7 9)
theorem t151611_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,0,10,11,6,2] [] [] t151611 = true := by
  decide +kernel
def t151610 : CertTree := (.conflictDup 3 6 6 8)
theorem t151610_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,11,10,0,6,2] [] [] t151610 = true := by
  decide +kernel
def t151609 : CertTree := (.conflictDup 2 4 4 6)
theorem t151609_ok : checkTreeNode 12 85 12 [3,1,11,5,7,9,0,10,0,6,2] [] [] t151609 = true := by
  decide +kernel
def t151608 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151608_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,0,10,0,6,2] [11] [] t151608 = true := by
  decide +kernel
def t151607 : CertTree := (.conflictDup 5 7 8 11)
theorem t151607_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,10,0,11,6,2] [] [] t151607 = true := by
  decide +kernel
def t151606 : CertTree := (.conflictDup 3 6 6 8)
theorem t151606_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,10,11,0,6,2] [] [] t151606 = true := by
  decide +kernel
def t151605 : CertTree := (.conflictDup 2 4 4 6)
theorem t151605_ok : checkTreeNode 12 85 12 [3,1,11,5,7,9,10,0,0,6,2] [] [] t151605 = true := by
  decide +kernel
def t151604 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151604_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,10,0,0,6,2] [11] [] t151604 = true := by
  decide +kernel
def t151410 : CertTree := (.conflictDup 5 7 8 11)
theorem t151410_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,11,10,8,7,2] [] [] t151410 = true := by
  decide +kernel
def t151409 : CertTree := (.conflictDup 4 6 8 11)
theorem t151409_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,0,10,8,7,2] [] [] t151409 = true := by
  decide +kernel
def t151408 : CertTree := (.conflictDup 1 4 8 11)
theorem t151408_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,0,10,8,7,2] [] [] t151408 = true := by
  decide +kernel
def t151407 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151407_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,0,10,8,7,2] [11] [] t151407 = true := by
  decide +kernel
def t151406 : CertTree := (.branch false t181911 [(2,t181912),(4,t181913)])
theorem t151406_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,10,11,8,7,2] [] [] t151406 = true := by
  dsimp only [t151406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181911_ok,t181912_ok,t181913_ok]
  decide +kernel
def t151405 : CertTree := (.conflictDup 4 6 8 11)
theorem t151405_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,10,0,8,7,2] [] [] t151405 = true := by
  decide +kernel
def t151404 : CertTree := (.conflictDup 1 4 8 11)
theorem t151404_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,10,0,8,7,2] [] [] t151404 = true := by
  decide +kernel
def t151403 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151403_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,10,0,8,7,2] [11] [] t151403 = true := by
  decide +kernel
def t151402 : CertTree := (.conflictDup 6 8 8 11)
theorem t151402_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,11,8,10,7,2] [] [] t151402 = true := by
  decide +kernel
def t151401 : CertTree := (.conflictDup 4 6 8 10)
theorem t151401_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,0,8,10,7,2] [] [] t151401 = true := by
  decide +kernel
def t151400 : CertTree := (.conflictDup 1 4 8 10)
theorem t151400_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,0,8,10,7,2] [] [] t151400 = true := by
  decide +kernel
def t151399 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151399_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,0,8,10,7,2] [11] [] t151399 = true := by
  decide +kernel
def t151398 : CertTree := (.conflictDup 6 8 8 10)
theorem t151398_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,10,8,11,7,2] [] [] t151398 = true := by
  decide +kernel
def t151397 : CertTree := (.conflictDup 3 5 5 7)
theorem t151397_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,10,8,0,7,2] [] [] t151397 = true := by
  decide +kernel
def t151396 : CertTree := (.conflictDup 2 4 5 7)
theorem t151396_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,10,8,0,7,2] [] [] t151396 = true := by
  decide +kernel
def t151395 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151395_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,10,8,0,7,2] [11] [] t151395 = true := by
  decide +kernel
def t151394 : CertTree := (.branch false t181908 [(2,t181909),(6,t181910)])
theorem t151394_ok : checkTreeNode 12 85 12 [3,1,0,5,10,6,0,8,11,7,2] [] [] t151394 = true := by
  dsimp only [t151394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181908_ok,t181909_ok,t181910_ok]
  decide +kernel
def t151393 : CertTree := (.branch false t181905 [(2,t181906),(8,t181907)])
theorem t151393_ok : checkTreeNode 12 85 12 [3,1,0,5,10,6,11,8,0,7,2] [] [] t151393 = true := by
  dsimp only [t151393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181905_ok,t181906_ok,t181907_ok]
  decide +kernel
def t151392 : CertTree := (.conflictDup 2 4 4 6)
theorem t151392_ok : checkTreeNode 12 85 12 [3,1,11,5,10,6,0,8,0,7,2] [] [] t151392 = true := by
  decide +kernel
def t151391 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151391_ok : checkTreeNode 12 85 12 [3,1,0,5,10,6,0,8,0,7,2] [11] [] t151391 = true := by
  decide +kernel
def t151390 : CertTree := (.conflictDup 6 8 8 11)
theorem t151390_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,8,11,10,7,2] [] [] t151390 = true := by
  decide +kernel
def t151389 : CertTree := (.conflictDup 4 6 8 10)
theorem t151389_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,8,0,10,7,2] [] [] t151389 = true := by
  decide +kernel
def t151388 : CertTree := (.conflictDup 1 4 8 10)
theorem t151388_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,8,0,10,7,2] [] [] t151388 = true := by
  decide +kernel
def t151387 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151387_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,8,0,10,7,2] [11] [] t151387 = true := by
  decide +kernel
def t151386 : CertTree := (.conflictDup 6 8 8 10)
theorem t151386_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,8,10,11,7,2] [] [] t151386 = true := by
  decide +kernel
def t151385 : CertTree := (.branch false t181902 [(2,t181903),(8,t181904)])
theorem t151385_ok : checkTreeNode 12 85 12 [3,1,0,5,11,6,8,10,0,7,2] [] [] t151385 = true := by
  dsimp only [t151385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181902_ok,t181903_ok,t181904_ok]
  decide +kernel
def t151384 : CertTree := (.dual 4 [(1,p 0x1725281a3148)] [])
theorem t151384_ok : checkTreeNode 12 85 12 [3,1,11,5,0,6,8,10,0,7,2] [] [] t151384 = true := by
  decide +kernel
def t151383 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151383_ok : checkTreeNode 12 85 12 [3,1,0,5,0,6,8,10,0,7,2] [11] [] t151383 = true := by
  decide +kernel
def t151382 : CertTree := (.branch false t181899 [(2,t181900),(7,t181901)])
theorem t151382_ok : checkTreeNode 12 85 12 [3,1,0,5,10,6,8,0,11,7,2] [] [] t151382 = true := by
  dsimp only [t151382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181899_ok,t181900_ok,t181901_ok]
  decide +kernel
def t151381 : CertTree := (.branch false t181896 [(2,t181897),(8,t181898)])
theorem t151381_ok : checkTreeNode 12 85 12 [3,1,0,5,10,6,8,11,0,7,2] [] [] t151381 = true := by
  dsimp only [t151381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181896_ok,t181897_ok,t181898_ok]
  decide +kernel
def t151380 : CertTree := (.conflictDup 2 4 4 6)
theorem t151380_ok : checkTreeNode 12 85 12 [3,1,11,5,10,6,8,0,0,7,2] [] [] t151380 = true := by
  decide +kernel
def t151379 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151379_ok : checkTreeNode 12 85 12 [3,1,0,5,10,6,8,0,0,7,2] [11] [] t151379 = true := by
  decide +kernel
def t151378 : CertTree := (.branch false t181893 [(2,t181894),(6,t181895)])
theorem t151378_ok : checkTreeNode 12 85 12 [3,1,0,5,8,6,0,10,11,7,2] [] [] t151378 = true := by
  dsimp only [t151378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181893_ok,t181894_ok,t181895_ok]
  decide +kernel
def t151377 : CertTree := (.branch false t181890 [(2,t181891),(8,t181892)])
theorem t151377_ok : checkTreeNode 12 85 12 [3,1,0,5,8,6,11,10,0,7,2] [] [] t151377 = true := by
  dsimp only [t151377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181890_ok,t181891_ok,t181892_ok]
  decide +kernel
def t151376 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t151376_ok : checkTreeNode 12 85 12 [3,1,11,5,8,6,0,10,0,7,2] [] [] t151376 = true := by
  decide +kernel
def t151375 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151375_ok : checkTreeNode 12 85 12 [3,1,0,5,8,6,0,10,0,7,2] [11] [] t151375 = true := by
  decide +kernel
def t151374 : CertTree := (.branch false t181887 [(2,t181888),(7,t181889)])
theorem t151374_ok : checkTreeNode 12 85 12 [3,1,0,5,8,6,10,0,11,7,2] [] [] t151374 = true := by
  dsimp only [t151374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181887_ok,t181888_ok,t181889_ok]
  decide +kernel
def t151373 : CertTree := (.branch false t181884 [(2,t181885),(8,t181886)])
theorem t151373_ok : checkTreeNode 12 85 12 [3,1,0,5,8,6,10,11,0,7,2] [] [] t151373 = true := by
  dsimp only [t151373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181884_ok,t181885_ok,t181886_ok]
  decide +kernel
def t151372 : CertTree := (.conflictDup 2 4 5 7)
theorem t151372_ok : checkTreeNode 12 85 12 [3,1,11,5,8,6,10,0,0,7,2] [] [] t151372 = true := by
  decide +kernel
def t151371 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151371_ok : checkTreeNode 12 85 12 [3,1,0,5,8,6,10,0,0,7,2] [11] [] t151371 = true := by
  decide +kernel
def t111987 : CertTree := (.conflictDup 6 8 8 11)
theorem t111987_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,7,10,9,6,2] [] [] t111987 = true := by
  decide +kernel
def t111986 : CertTree := (.conflictDup 5 7 8 11)
theorem t111986_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,7,0,9,6,2] [] [] t111986 = true := by
  decide +kernel
def t111985 : CertTree := (.conflictDup 3 5 8 10)
theorem t111985_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,7,0,9,6,2] [] [] t111985 = true := by
  decide +kernel
def t111984 : CertTree := (.conflictDup 2 4 8 10)
theorem t111984_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,7,0,9,6,2] [] [] t111984 = true := by
  decide +kernel
def t111983 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t111983_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,7,0,9,6,2] [10] [] t111983 = true := by
  decide +kernel
def t111982 : CertTree := (.conflictDup 6 8 8 10)
theorem t111982_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,7,9,10,6,2] [] [] t111982 = true := by
  decide +kernel
def t111981 : CertTree := (.branch false t151700 [(2,t151701),(4,t151702),(8,t151703)])
theorem t111981_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,7,9,0,6,2] [] [] t111981 = true := by
  dsimp only [t111981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151700_ok,t151701_ok,t151702_ok,t151703_ok]
  decide +kernel
def t111980 : CertTree := (.branch false t151696 [(2,t151697),(5,t151698),(8,t151699)])
theorem t111980_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,7,9,0,6,2] [] [] t111980 = true := by
  dsimp only [t111980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151696_ok,t151697_ok,t151698_ok,t151699_ok]
  decide +kernel
def t111979 : CertTree := (.conflictDup 1 4 6 8)
theorem t111979_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,7,9,0,6,2] [] [] t111979 = true := by
  decide +kernel
def t111978 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111978_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,7,9,0,6,2] [10] [] t111978 = true := by
  decide +kernel
def t111977 : CertTree := (.conflictDup 5 7 8 10)
theorem t111977_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,7,0,10,6,2] [] [] t111977 = true := by
  decide +kernel
def t111976 : CertTree := (.branch false t151692 [(2,t151693),(4,t151694),(8,t151695)])
theorem t111976_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,7,10,0,6,2] [] [] t111976 = true := by
  dsimp only [t111976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151692_ok,t151693_ok,t151694_ok,t151695_ok]
  decide +kernel
def t111975 : CertTree := (.branch false t151688 [(2,t151689),(7,t151690),(8,t151691)])
theorem t111975_ok : checkTreeNode 12 85 11 [3,1,0,5,10,9,7,0,0,6,2] [] [] t111975 = true := by
  dsimp only [t111975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151688_ok,t151689_ok,t151690_ok,t151691_ok]
  decide +kernel
def t111974 : CertTree := (.conflictDup 1 4 5 7)
theorem t111974_ok : checkTreeNode 12 85 11 [3,1,10,5,0,9,7,0,0,6,2] [] [] t111974 = true := by
  decide +kernel
def t111973 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111973_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,7,0,0,6,2] [10] [] t111973 = true := by
  decide +kernel
def t111972 : CertTree := (.branch false t151684 [(2,t151685),(5,t151686),(7,t151687)])
theorem t111972_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,7,0,10,6,2] [] [] t111972 = true := by
  dsimp only [t111972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151684_ok,t151685_ok,t151686_ok,t151687_ok]
  decide +kernel
def t111971 : CertTree := (.branch false t151680 [(2,t151681),(5,t151682),(8,t151683)])
theorem t111971_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,7,10,0,6,2] [] [] t111971 = true := by
  dsimp only [t111971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151680_ok,t151681_ok,t151682_ok,t151683_ok]
  decide +kernel
def t111970 : CertTree := (.branch false t151676 [(2,t151677),(7,t151678),(8,t151679)])
theorem t111970_ok : checkTreeNode 12 85 11 [3,1,0,5,9,10,7,0,0,6,2] [] [] t111970 = true := by
  dsimp only [t111970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151676_ok,t151677_ok,t151678_ok,t151679_ok]
  decide +kernel
def t111969 : CertTree := (.conflictDup 0 3 3 5)
theorem t111969_ok : checkTreeNode 12 85 11 [3,1,10,5,9,0,7,0,0,6,2] [] [] t111969 = true := by
  decide +kernel
def t111968 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111968_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,7,0,0,6,2] [10] [] t111968 = true := by
  decide +kernel
def t111967 : CertTree := (.branch false t151672 [(2,t151673),(4,t151674),(6,t151675)])
theorem t111967_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,10,9,6,2] [] [] t111967 = true := by
  dsimp only [t111967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151672_ok,t151673_ok,t151674_ok,t151675_ok]
  decide +kernel
def t111966 : CertTree := (.conflictDup 5 7 8 11)
theorem t111966_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,10,0,9,6,2] [] [] t111966 = true := by
  decide +kernel
def t111965 : CertTree := (.conflictDup 4 6 8 11)
theorem t111965_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,0,0,9,6,2] [] [] t111965 = true := by
  decide +kernel
def t111964 : CertTree := (.conflictDup 2 4 8 10)
theorem t111964_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,0,0,9,6,2] [] [] t111964 = true := by
  decide +kernel
def t111963 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t111963_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,0,9,6,2] [10] [] t111963 = true := by
  decide +kernel
def t111962 : CertTree := (.branch false t151668 [(2,t151669),(4,t151670),(6,t151671)])
theorem t111962_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,9,10,6,2] [] [] t111962 = true := by
  dsimp only [t111962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151668_ok,t151669_ok,t151670_ok,t151671_ok]
  decide +kernel
def t111961 : CertTree := (.branch false t151664 [(2,t151665),(4,t151666),(8,t151667)])
theorem t111961_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,10,9,0,6,2] [] [] t111961 = true := by
  dsimp only [t111961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151664_ok,t151665_ok,t151666_ok,t151667_ok]
  decide +kernel
def t111960 : CertTree := (.branch false t151660 [(2,t151661),(6,t151662),(8,t151663)])
theorem t111960_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,0,9,0,6,2] [] [] t111960 = true := by
  dsimp only [t111960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151660_ok,t151661_ok,t151662_ok,t151663_ok]
  decide +kernel
def t111959 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a3148),(1,p 0x739c294a)] [])
theorem t111959_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,0,9,0,6,2] [] [] t111959 = true := by
  decide +kernel
def t111958 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111958_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,9,0,6,2] [10] [] t111958 = true := by
  decide +kernel
def t111957 : CertTree := (.conflictDup 5 7 8 10)
theorem t111957_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,9,0,10,6,2] [] [] t111957 = true := by
  decide +kernel
def t111956 : CertTree := (.branch false t151656 [(2,t151657),(4,t151658),(8,t151659)])
theorem t111956_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,9,10,0,6,2] [] [] t111956 = true := by
  dsimp only [t111956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151656_ok,t151657_ok,t151658_ok,t151659_ok]
  decide +kernel
def t111955 : CertTree := (.branch false t151652 [(2,t151653),(7,t151654),(8,t151655)])
theorem t111955_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,9,0,0,6,2] [] [] t111955 = true := by
  dsimp only [t111955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151652_ok,t151653_ok,t151654_ok,t151655_ok]
  decide +kernel
def t111954 : CertTree := (.conflictDup 1 4 5 7)
theorem t111954_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,9,0,0,6,2] [] [] t111954 = true := by
  decide +kernel
def t111953 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111953_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,9,0,0,6,2] [10] [] t111953 = true := by
  decide +kernel
def t111952 : CertTree := (.conflictDup 4 6 8 10)
theorem t111952_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,0,0,10,6,2] [] [] t111952 = true := by
  decide +kernel
def t111951 : CertTree := (.branch false t151648 [(2,t151649),(6,t151650),(8,t151651)])
theorem t111951_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,0,10,0,6,2] [] [] t111951 = true := by
  dsimp only [t111951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151648_ok,t151649_ok,t151650_ok,t151651_ok]
  decide +kernel
def t111950 : CertTree := (.branch false t151644 [(2,t151645),(7,t151646),(8,t151647)])
theorem t111950_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,10,0,0,6,2] [] [] t111950 = true := by
  dsimp only [t111950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151644_ok,t151645_ok,t151646_ok,t151647_ok]
  decide +kernel
def t111949 : CertTree := (.conflictDup 1 4 4 6)
theorem t111949_ok : checkTreeNode 12 85 11 [3,1,10,5,9,7,0,0,0,6,2] [] [] t111949 = true := by
  decide +kernel
def t111948 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111948_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,0,0,0,6,2] [10] [] t111948 = true := by
  decide +kernel
def t111947 : CertTree := (.branch false t151640 [(2,t151641),(5,t151642),(6,t151643)])
theorem t111947_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,0,10,9,6,2] [] [] t111947 = true := by
  dsimp only [t111947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151640_ok,t151641_ok,t151642_ok,t151643_ok]
  decide +kernel
def t111946 : CertTree := (.branch false t151636 [(2,t151637),(5,t151638),(7,t151639)])
theorem t111946_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,10,0,9,6,2] [] [] t111946 = true := by
  dsimp only [t111946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151636_ok,t151637_ok,t151638_ok,t151639_ok]
  decide +kernel
def t111945 : CertTree := (.conflictDup 4 6 8 11)
theorem t111945_ok : checkTreeNode 12 85 11 [3,1,0,5,7,10,0,0,9,6,2] [] [] t111945 = true := by
  decide +kernel
def t111944 : CertTree := (.conflictDup 2 4 8 10)
theorem t111944_ok : checkTreeNode 12 85 11 [3,1,10,5,7,0,0,0,9,6,2] [] [] t111944 = true := by
  decide +kernel
def t111943 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t111943_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,0,0,9,6,2] [10] [] t111943 = true := by
  decide +kernel
def t111942 : CertTree := (.branch false t151632 [(2,t151633),(5,t151634),(6,t151635)])
theorem t111942_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,0,9,10,6,2] [] [] t111942 = true := by
  dsimp only [t111942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151632_ok,t151633_ok,t151634_ok,t151635_ok]
  decide +kernel
def t111941 : CertTree := (.branch false t151628 [(2,t151629),(5,t151630),(8,t151631)])
theorem t111941_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,10,9,0,6,2] [] [] t111941 = true := by
  dsimp only [t111941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151628_ok,t151629_ok,t151630_ok,t151631_ok]
  decide +kernel
def t111940 : CertTree := (.branch false t151624 [(2,t151625),(6,t151626),(8,t151627)])
theorem t111940_ok : checkTreeNode 12 85 11 [3,1,0,5,7,10,0,9,0,6,2] [] [] t111940 = true := by
  dsimp only [t111940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151624_ok,t151625_ok,t151626_ok,t151627_ok]
  decide +kernel
def t111939 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t111939_ok : checkTreeNode 12 85 11 [3,1,10,5,7,0,0,9,0,6,2] [] [] t111939 = true := by
  decide +kernel
def t111938 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111938_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,0,9,0,6,2] [10] [] t111938 = true := by
  decide +kernel
def t111937 : CertTree := (.branch false t151620 [(2,t151621),(5,t151622),(7,t151623)])
theorem t111937_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,9,0,10,6,2] [] [] t111937 = true := by
  dsimp only [t111937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151620_ok,t151621_ok,t151622_ok,t151623_ok]
  decide +kernel
def t111936 : CertTree := (.branch false t151616 [(2,t151617),(5,t151618),(8,t151619)])
theorem t111936_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,9,10,0,6,2] [] [] t111936 = true := by
  dsimp only [t111936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151616_ok,t151617_ok,t151618_ok,t151619_ok]
  decide +kernel
def t111935 : CertTree := (.branch false t151612 [(2,t151613),(7,t151614),(8,t151615)])
theorem t111935_ok : checkTreeNode 12 85 11 [3,1,0,5,7,10,9,0,0,6,2] [] [] t111935 = true := by
  dsimp only [t111935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151612_ok,t151613_ok,t151614_ok,t151615_ok]
  decide +kernel
def t111934 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t111934_ok : checkTreeNode 12 85 11 [3,1,10,5,7,0,9,0,0,6,2] [] [] t111934 = true := by
  decide +kernel
def t111933 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111933_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,9,0,0,6,2] [10] [] t111933 = true := by
  decide +kernel
def t111932 : CertTree := (.conflictDup 4 6 8 10)
theorem t111932_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,0,0,10,6,2] [] [] t111932 = true := by
  decide +kernel
def t111931 : CertTree := (.branch false t151608 [(2,t151609),(6,t151610),(8,t151611)])
theorem t111931_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,0,10,0,6,2] [] [] t111931 = true := by
  dsimp only [t111931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151608_ok,t151609_ok,t151610_ok,t151611_ok]
  decide +kernel
def t111930 : CertTree := (.branch false t151604 [(2,t151605),(7,t151606),(8,t151607)])
theorem t111930_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,10,0,0,6,2] [] [] t111930 = true := by
  dsimp only [t111930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151604_ok,t151605_ok,t151606_ok,t151607_ok]
  decide +kernel
def t111929 : CertTree := (.conflictDup 1 4 4 6)
theorem t111929_ok : checkTreeNode 12 85 11 [3,1,10,5,7,9,0,0,0,6,2] [] [] t111929 = true := by
  decide +kernel
def t111928 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111928_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,0,0,0,6,2] [10] [] t111928 = true := by
  decide +kernel
def t111724 : CertTree := (.branch false t151407 [(2,t151408),(4,t151409),(6,t151410)])
theorem t111724_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,0,10,8,7,2] [] [] t111724 = true := by
  dsimp only [t111724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151407_ok,t151408_ok,t151409_ok,t151410_ok]
  decide +kernel
def t111723 : CertTree := (.branch false t151403 [(2,t151404),(4,t151405),(7,t151406)])
theorem t111723_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,10,0,8,7,2] [] [] t111723 = true := by
  dsimp only [t111723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151403_ok,t151404_ok,t151405_ok,t151406_ok]
  decide +kernel
def t111722 : CertTree := (.conflictDup 3 5 8 10)
theorem t111722_ok : checkTreeNode 12 85 11 [3,1,0,5,10,6,0,0,8,7,2] [] [] t111722 = true := by
  decide +kernel
def t111721 : CertTree := (.conflictDup 2 4 8 10)
theorem t111721_ok : checkTreeNode 12 85 11 [3,1,10,5,0,6,0,0,8,7,2] [] [] t111721 = true := by
  decide +kernel
def t111720 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t111720_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,0,0,8,7,2] [10] [] t111720 = true := by
  decide +kernel
def t111719 : CertTree := (.branch false t151399 [(2,t151400),(4,t151401),(6,t151402)])
theorem t111719_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,0,8,10,7,2] [] [] t111719 = true := by
  dsimp only [t111719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151399_ok,t151400_ok,t151401_ok,t151402_ok]
  decide +kernel
def t111718 : CertTree := (.branch false t151395 [(2,t151396),(4,t151397),(8,t151398)])
theorem t111718_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,10,8,0,7,2] [] [] t111718 = true := by
  dsimp only [t111718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151395_ok,t151396_ok,t151397_ok,t151398_ok]
  decide +kernel
def t111717 : CertTree := (.branch false t151391 [(2,t151392),(6,t151393),(8,t151394)])
theorem t111717_ok : checkTreeNode 12 85 11 [3,1,0,5,10,6,0,8,0,7,2] [] [] t111717 = true := by
  dsimp only [t111717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151391_ok,t151392_ok,t151393_ok,t151394_ok]
  decide +kernel
def t111716 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t111716_ok : checkTreeNode 12 85 11 [3,1,10,5,0,6,0,8,0,7,2] [] [] t111716 = true := by
  decide +kernel
def t111715 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111715_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,0,8,0,7,2] [10] [] t111715 = true := by
  decide +kernel
def t111714 : CertTree := (.branch false t151387 [(2,t151388),(4,t151389),(7,t151390)])
theorem t111714_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,8,0,10,7,2] [] [] t111714 = true := by
  dsimp only [t111714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151387_ok,t151388_ok,t151389_ok,t151390_ok]
  decide +kernel
def t111713 : CertTree := (.branch false t151383 [(2,t151384),(4,t151385),(8,t151386)])
theorem t111713_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,8,10,0,7,2] [] [] t111713 = true := by
  dsimp only [t111713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151383_ok,t151384_ok,t151385_ok,t151386_ok]
  decide +kernel
def t111712 : CertTree := (.branch false t151379 [(2,t151380),(7,t151381),(8,t151382)])
theorem t111712_ok : checkTreeNode 12 85 11 [3,1,0,5,10,6,8,0,0,7,2] [] [] t111712 = true := by
  dsimp only [t111712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151379_ok,t151380_ok,t151381_ok,t151382_ok]
  decide +kernel
def t111711 : CertTree := (.conflictDup 0 3 5 7)
theorem t111711_ok : checkTreeNode 12 85 11 [3,1,10,5,0,6,8,0,0,7,2] [] [] t111711 = true := by
  decide +kernel
def t111710 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111710_ok : checkTreeNode 12 85 11 [3,1,0,5,0,6,8,0,0,7,2] [10] [] t111710 = true := by
  decide +kernel
def t111709 : CertTree := (.conflictDup 3 6 8 11)
theorem t111709_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,0,10,7,2] [] [] t111709 = true := by
  decide +kernel
def t111708 : CertTree := (.branch false t151375 [(2,t151376),(6,t151377),(8,t151378)])
theorem t111708_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,10,0,7,2] [] [] t111708 = true := by
  dsimp only [t111708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151375_ok,t151376_ok,t151377_ok,t151378_ok]
  decide +kernel
def t111707 : CertTree := (.branch false t151371 [(2,t151372),(7,t151373),(8,t151374)])
theorem t111707_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,10,0,0,7,2] [] [] t111707 = true := by
  dsimp only [t111707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151371_ok,t151372_ok,t151373_ok,t151374_ok]
  decide +kernel
def t111706 : CertTree := (.conflictDup 0 3 4 6)
theorem t111706_ok : checkTreeNode 12 85 11 [3,1,10,5,8,6,0,0,0,7,2] [] [] t111706 = true := by
  decide +kernel
def t111705 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111705_ok : checkTreeNode 12 85 11 [3,1,0,5,8,6,0,0,0,7,2] [10] [] t111705 = true := by
  decide +kernel
def t73501 : CertTree := (.branch false t111983 [(2,t111984),(4,t111985),(5,t111986),(7,t111987)])
theorem t73501_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,7,0,9,6,2] [] [] t73501 = true := by
  dsimp only [t73501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111983_ok,t111984_ok,t111985_ok,t111986_ok,t111987_ok]
  decide +kernel
def t73500 : CertTree := (.branch false t111978 [(2,t111979),(4,t111980),(5,t111981),(8,t111982)])
theorem t73500_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,7,9,0,6,2] [] [] t73500 = true := by
  dsimp only [t73500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111978_ok,t111979_ok,t111980_ok,t111981_ok,t111982_ok]
  decide +kernel
def t73499 : CertTree := (.branch false t111973 [(2,t111974),(4,t111975),(7,t111976),(8,t111977)])
theorem t73499_ok : checkTreeNode 12 85 10 [3,1,0,5,0,9,7,0,0,6,2] [] [] t73499 = true := by
  dsimp only [t73499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111973_ok,t111974_ok,t111975_ok,t111976_ok,t111977_ok]
  decide +kernel
def t73498 : CertTree := (.branch false t111968 [(2,t111969),(5,t111970),(7,t111971),(8,t111972)])
theorem t73498_ok : checkTreeNode 12 85 10 [3,1,0,5,9,0,7,0,0,6,2] [] [] t73498 = true := by
  dsimp only [t73498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111968_ok,t111969_ok,t111970_ok,t111971_ok,t111972_ok]
  decide +kernel
def t73497 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t73497_ok : checkTreeNode 12 85 10 [3,1,9,5,0,0,7,0,0,6,2] [] [] t73497 = true := by
  decide +kernel
def t73496 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t73496_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,7,0,0,6,2] [9] [] t73496 = true := by
  decide +kernel
def t73495 : CertTree := (.branch false t111963 [(2,t111964),(4,t111965),(6,t111966),(7,t111967)])
theorem t73495_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,0,9,6,2] [] [] t73495 = true := by
  dsimp only [t73495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111963_ok,t111964_ok,t111965_ok,t111966_ok,t111967_ok]
  decide +kernel
def t73494 : CertTree := (.branch false t111958 [(2,t111959),(4,t111960),(6,t111961),(8,t111962)])
theorem t73494_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,9,0,6,2] [] [] t73494 = true := by
  dsimp only [t73494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111958_ok,t111959_ok,t111960_ok,t111961_ok,t111962_ok]
  decide +kernel
def t73493 : CertTree := (.branch false t111953 [(2,t111954),(4,t111955),(7,t111956),(8,t111957)])
theorem t73493_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,9,0,0,6,2] [] [] t73493 = true := by
  dsimp only [t73493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111953_ok,t111954_ok,t111955_ok,t111956_ok,t111957_ok]
  decide +kernel
def t73492 : CertTree := (.branch false t111948 [(2,t111949),(6,t111950),(7,t111951),(8,t111952)])
theorem t73492_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,0,0,0,6,2] [] [] t73492 = true := by
  dsimp only [t73492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111948_ok,t111949_ok,t111950_ok,t111951_ok,t111952_ok]
  decide +kernel
def t73491 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t73491_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,0,0,0,6,2] [] [] t73491 = true := by
  decide +kernel
def t73490 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t73490_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,0,0,6,2] [9] [] t73490 = true := by
  decide +kernel
def t73489 : CertTree := (.branch false t111943 [(2,t111944),(5,t111945),(6,t111946),(7,t111947)])
theorem t73489_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,0,9,6,2] [] [] t73489 = true := by
  dsimp only [t73489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111943_ok,t111944_ok,t111945_ok,t111946_ok,t111947_ok]
  decide +kernel
def t73488 : CertTree := (.branch false t111938 [(2,t111939),(5,t111940),(6,t111941),(8,t111942)])
theorem t73488_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,9,0,6,2] [] [] t73488 = true := by
  dsimp only [t73488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111938_ok,t111939_ok,t111940_ok,t111941_ok,t111942_ok]
  decide +kernel
def t73487 : CertTree := (.branch false t111933 [(2,t111934),(5,t111935),(7,t111936),(8,t111937)])
theorem t73487_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,9,0,0,6,2] [] [] t73487 = true := by
  dsimp only [t73487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111933_ok,t111934_ok,t111935_ok,t111936_ok,t111937_ok]
  decide +kernel
def t73486 : CertTree := (.branch false t111928 [(2,t111929),(6,t111930),(7,t111931),(8,t111932)])
theorem t73486_ok : checkTreeNode 12 85 10 [3,1,0,5,7,9,0,0,0,6,2] [] [] t73486 = true := by
  dsimp only [t73486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111928_ok,t111929_ok,t111930_ok,t111931_ok,t111932_ok]
  decide +kernel
def t73485 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t73485_ok : checkTreeNode 12 85 10 [3,1,9,5,7,0,0,0,0,6,2] [] [] t73485 = true := by
  decide +kernel
def t73484 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t73484_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,0,0,6,2] [9] [] t73484 = true := by
  decide +kernel
def t73298 : CertTree := (.branch false t111720 [(2,t111721),(4,t111722),(6,t111723),(7,t111724)])
theorem t73298_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,0,8,7,2] [] [] t73298 = true := by
  dsimp only [t73298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111720_ok,t111721_ok,t111722_ok,t111723_ok,t111724_ok]
  decide +kernel
def t73297 : CertTree := (.branch false t111715 [(2,t111716),(4,t111717),(6,t111718),(8,t111719)])
theorem t73297_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,0,8,0,7,2] [] [] t73297 = true := by
  dsimp only [t73297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111715_ok,t111716_ok,t111717_ok,t111718_ok,t111719_ok]
  decide +kernel
def t73296 : CertTree := (.branch false t111710 [(2,t111711),(4,t111712),(7,t111713),(8,t111714)])
theorem t73296_ok : checkTreeNode 12 85 10 [3,1,0,5,0,6,8,0,0,7,2] [] [] t73296 = true := by
  dsimp only [t73296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111710_ok,t111711_ok,t111712_ok,t111713_ok,t111714_ok]
  decide +kernel
def t73295 : CertTree := (.branch false t111705 [(2,t111706),(6,t111707),(7,t111708),(8,t111709)])
theorem t73295_ok : checkTreeNode 12 85 10 [3,1,0,5,8,6,0,0,0,7,2] [] [] t73295 = true := by
  dsimp only [t73295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111705_ok,t111706_ok,t111707_ok,t111708_ok,t111709_ok]
  decide +kernel
def t39647 : CertTree := (.branch false t73496 [(2,t73497),(4,t73498),(5,t73499),(7,t73500),(8,t73501)])
theorem t39647_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,7,0,0,6,2] [] [] t39647 = true := by
  dsimp only [t39647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73496_ok,t73497_ok,t73498_ok,t73499_ok,t73500_ok,t73501_ok]
  decide +kernel
def t39646 : CertTree := (.branch false t73490 [(2,t73491),(4,t73492),(6,t73493),(7,t73494),(8,t73495)])
theorem t39646_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,0,0,0,6,2] [] [] t39646 = true := by
  dsimp only [t39646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73490_ok,t73491_ok,t73492_ok,t73493_ok,t73494_ok,t73495_ok]
  decide +kernel
def t39645 : CertTree := (.branch false t73484 [(2,t73485),(5,t73486),(6,t73487),(7,t73488),(8,t73489)])
theorem t39645_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,0,0,0,6,2] [] [] t39645 = true := by
  dsimp only [t39645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73484_ok,t73485_ok,t73486_ok,t73487_ok,t73488_ok,t73489_ok]
  decide +kernel
def t39554 : CertTree := (.advance 9 11 t73298)
theorem t39554_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,0,0,8,7,2] [] [] t39554 = true := by
  dsimp only [t39554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73298_ok]
  decide +kernel
def t39553 : CertTree := (.advance 9 11 t73297)
theorem t39553_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,0,8,0,7,2] [] [] t39553 = true := by
  dsimp only [t39553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73297_ok]
  decide +kernel
def t39552 : CertTree := (.advance 9 11 t73296)
theorem t39552_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,8,0,0,7,2] [] [] t39552 = true := by
  dsimp only [t39552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73296_ok]
  decide +kernel
def t39551 : CertTree := (.advance 9 11 t73295)
theorem t39551_ok : checkTreeNode 12 85 9 [3,1,0,5,8,6,0,0,0,7,2] [] [] t39551 = true := by
  dsimp only [t39551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73295_ok]
  decide +kernel
def t39550 : CertTree := (.conflictDup 1 3 9 11)
theorem t39550_ok : checkTreeNode 12 85 9 [3,1,8,5,0,6,0,0,0,7,2] [] [] t39550 = true := by
  decide +kernel
def t39549 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t39549_ok : checkTreeNode 12 85 9 [3,1,0,5,0,6,0,0,0,7,2] [8] [] t39549 = true := by
  decide +kernel
def t19648 : CertTree := (.advance 9 11 t39647)
theorem t19648_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,7,0,0,6,2] [] [] t19648 = true := by
  dsimp only [t19648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39647_ok]
  decide +kernel
def t19647 : CertTree := (.advance 9 11 t39646)
theorem t19647_ok : checkTreeNode 12 85 8 [3,1,0,5,0,7,0,0,0,6,2] [] [] t19647 = true := by
  dsimp only [t19647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39646_ok]
  decide +kernel
def t19646 : CertTree := (.advance 9 11 t39645)
theorem t19646_ok : checkTreeNode 12 85 8 [3,1,0,5,7,0,0,0,0,6,2] [] [] t19646 = true := by
  dsimp only [t19646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39645_ok]
  decide +kernel
def t19645 : CertTree := (.conflictDup 1 3 9 11)
theorem t19645_ok : checkTreeNode 12 85 8 [3,1,7,5,0,0,0,0,0,6,2] [] [] t19645 = true := by
  decide +kernel
def t19644 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t19644_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,0,0,6,2] [7] [] t19644 = true := by
  decide +kernel
def t19622 : CertTree := (.branch false t39549 [(2,t39550),(4,t39551),(6,t39552),(7,t39553),(8,t39554)])
theorem t19622_ok : checkTreeNode 12 85 8 [3,1,0,5,0,6,0,0,0,7,2] [] [] t19622 = true := by
  dsimp only [t19622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39549_ok,t39550_ok,t39551_ok,t39552_ok,t39553_ok,t39554_ok]
  decide +kernel
end Pure12L85
