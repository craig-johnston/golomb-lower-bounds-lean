import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208521 : CertTree := (.conflictDup 5 7 8 11)
theorem t208521_ok : checkTreeNode 12 85 16 [1,5,0,11,7,2,15,8,4,10,3] [] [] t208521 = true := by
  decide +kernel
def t208520 : CertTree := (.conflictDup 1 3 3 6)
theorem t208520_ok : checkTreeNode 12 85 16 [1,5,15,11,7,2,0,8,4,10,3] [] [] t208520 = true := by
  decide +kernel
def t208519 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t208519_ok : checkTreeNode 12 85 16 [1,5,0,11,7,2,0,8,4,10,3] [15] [] t208519 = true := by
  decide +kernel
def t208518 : CertTree := (.conflictDup 5 7 8 11)
theorem t208518_ok : checkTreeNode 12 85 16 [1,5,0,7,9,2,15,8,4,10,3] [] [] t208518 = true := by
  decide +kernel
def t208517 : CertTree := (.conflictDup 2 4 7 10)
theorem t208517_ok : checkTreeNode 12 85 16 [1,5,15,7,9,2,0,8,4,10,3] [] [] t208517 = true := by
  decide +kernel
def t208516 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t208516_ok : checkTreeNode 12 85 16 [1,5,0,7,9,2,0,8,4,10,3] [15] [] t208516 = true := by
  decide +kernel
def t202467 : CertTree := (.conflictDup 0 4 7 11)
theorem t202467_ok : checkTreeNode 12 85 15 [1,5,13,10,0,2,7,14,4,8,3] [] [] t202467 = true := by
  decide +kernel
def t202466 : CertTree := (.conflictDup 2 4 4 7)
theorem t202466_ok : checkTreeNode 12 85 15 [1,5,13,10,14,2,7,0,4,8,3] [] [] t202466 = true := by
  decide +kernel
def t202465 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202465_ok : checkTreeNode 12 85 15 [1,5,13,10,0,2,7,0,4,8,3] [14] [] t202465 = true := by
  decide +kernel
def t202464 : CertTree := (.branch false t208519 [(2,t208520),(6,t208521)])
theorem t202464_ok : checkTreeNode 12 85 15 [1,5,0,11,7,2,0,8,4,10,3] [] [] t202464 = true := by
  dsimp only [t202464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208519_ok,t208520_ok,t208521_ok]
  decide +kernel
def t202463 : CertTree := (.branch false t208516 [(2,t208517),(6,t208518)])
theorem t202463_ok : checkTreeNode 12 85 15 [1,5,0,7,9,2,0,8,4,10,3] [] [] t202463 = true := by
  dsimp only [t202463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208516_ok,t208517_ok,t208518_ok]
  decide +kernel
def t188825 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t188825_ok : checkTreeNode 12 85 14 [1,5,0,10,0,2,7,13,4,8,3] [] [] t188825 = true := by
  decide +kernel
def t188824 : CertTree := (.conflictDup 4 6 8 11)
theorem t188824_ok : checkTreeNode 12 85 14 [1,5,0,10,13,2,7,0,4,8,3] [] [] t188824 = true := by
  decide +kernel
def t188823 : CertTree := (.branch false t202465 [(4,t202466),(7,t202467)])
theorem t188823_ok : checkTreeNode 12 85 14 [1,5,13,10,0,2,7,0,4,8,3] [] [] t188823 = true := by
  dsimp only [t188823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202465_ok,t202466_ok,t202467_ok]
  decide +kernel
def t188822 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t188822_ok : checkTreeNode 12 85 14 [1,5,0,10,0,2,7,0,4,8,3] [13] [] t188822 = true := by
  decide +kernel
def t188821 : CertTree := (.advance 8 10 t202464)
theorem t188821_ok : checkTreeNode 12 85 14 [1,5,0,11,7,2,0,8,4,10,3] [] [] t188821 = true := by
  dsimp only [t188821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202464_ok]
  decide +kernel
def t188820 : CertTree := (.conflictDup 5 7 8 10)
theorem t188820_ok : checkTreeNode 12 85 14 [1,5,0,10,7,2,13,8,4,11,3] [] [] t188820 = true := by
  decide +kernel
def t188819 : CertTree := (.conflictDup 1 3 8 11)
theorem t188819_ok : checkTreeNode 12 85 14 [1,5,13,10,7,2,0,8,4,11,3] [] [] t188819 = true := by
  decide +kernel
def t188818 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188818_ok : checkTreeNode 12 85 14 [1,5,0,10,7,2,0,8,4,11,3] [13] [] t188818 = true := by
  decide +kernel
def t188817 : CertTree := (.advance 8 10 t202463)
theorem t188817_ok : checkTreeNode 12 85 14 [1,5,0,7,9,2,0,8,4,10,3] [] [] t188817 = true := by
  dsimp only [t188817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202463_ok]
  decide +kernel
def t162089 : CertTree := (.conflictDup 0 3 9 11)
theorem t162089_ok : checkTreeNode 12 85 13 [1,5,9,0,8,2,0,7,4,12,3] [] [] t162089 = true := by
  decide +kernel
def t162088 : CertTree := (.conflictDup 1 3 5 7)
theorem t162088_ok : checkTreeNode 12 85 13 [1,5,9,0,8,2,12,7,4,0,3] [] [] t162088 = true := by
  decide +kernel
def t162087 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t162087_ok : checkTreeNode 12 85 13 [1,5,9,12,8,2,0,7,4,0,3] [] [] t162087 = true := by
  decide +kernel
def t162086 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t162086_ok : checkTreeNode 12 85 13 [1,5,9,0,8,2,0,7,4,0,3] [12] [] t162086 = true := by
  decide +kernel
def t162085 : CertTree := (.branch false t188822 [(2,t188823),(4,t188824),(7,t188825)])
theorem t162085_ok : checkTreeNode 12 85 13 [1,5,0,10,0,2,7,0,4,8,3] [] [] t162085 = true := by
  dsimp only [t162085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188822_ok,t188823_ok,t188824_ok,t188825_ok]
  decide +kernel
def t162084 : CertTree := (.advance 9 11 t188821)
theorem t162084_ok : checkTreeNode 12 85 13 [1,5,0,11,7,2,0,8,4,10,3] [] [] t162084 = true := by
  dsimp only [t162084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188821_ok]
  decide +kernel
def t162083 : CertTree := (.branch false t188818 [(2,t188819),(6,t188820)])
theorem t162083_ok : checkTreeNode 12 85 13 [1,5,0,10,7,2,0,8,4,11,3] [] [] t162083 = true := by
  dsimp only [t162083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188818_ok,t188819_ok,t188820_ok]
  decide +kernel
def t162082 : CertTree := (.advance 9 11 t188817)
theorem t162082_ok : checkTreeNode 12 85 13 [1,5,0,7,9,2,0,8,4,10,3] [] [] t162082 = true := by
  dsimp only [t162082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188817_ok]
  decide +kernel
def t124090 : CertTree := (.branch false t162086 [(3,t162087),(6,t162088),(9,t162089)])
theorem t124090_ok : checkTreeNode 12 85 12 [1,5,9,0,8,2,0,7,4,0,3] [] [] t124090 = true := by
  dsimp only [t124090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162086_ok,t162087_ok,t162088_ok,t162089_ok]
  decide +kernel
def t124089 : CertTree := (.advance 8 10 t162085)
theorem t124089_ok : checkTreeNode 12 85 12 [1,5,0,10,0,2,7,0,4,8,3] [] [] t124089 = true := by
  dsimp only [t124089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162085_ok]
  decide +kernel
def t124088 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t124088_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,7,11,4,10,3] [] [] t124088 = true := by
  decide +kernel
def t124087 : CertTree := (.conflictDup 4 6 9 11)
theorem t124087_ok : checkTreeNode 12 85 12 [1,5,0,8,11,2,7,0,4,10,3] [] [] t124087 = true := by
  decide +kernel
def t124086 : CertTree := (.conflictDup 0 3 8 11)
theorem t124086_ok : checkTreeNode 12 85 12 [1,5,11,8,0,2,7,0,4,10,3] [] [] t124086 = true := by
  decide +kernel
def t124085 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124085_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,7,0,4,10,3] [11] [] t124085 = true := by
  decide +kernel
def t124084 : CertTree := (.conflictDup 5 7 9 11)
theorem t124084_ok : checkTreeNode 12 85 12 [1,5,0,0,7,2,11,8,4,10,3] [] [] t124084 = true := by
  decide +kernel
def t124083 : CertTree := (.advance 7 9 t162084)
theorem t124083_ok : checkTreeNode 12 85 12 [1,5,0,11,7,2,0,8,4,10,3] [] [] t124083 = true := by
  dsimp only [t124083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162084_ok]
  decide +kernel
def t124082 : CertTree := (.conflictDup 0 3 8 11)
theorem t124082_ok : checkTreeNode 12 85 12 [1,5,11,0,7,2,0,8,4,10,3] [] [] t124082 = true := by
  decide +kernel
def t124081 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t124081_ok : checkTreeNode 12 85 12 [1,5,0,0,7,2,0,8,4,10,3] [11] [] t124081 = true := by
  decide +kernel
def t124080 : CertTree := (.advance 7 9 t162083)
theorem t124080_ok : checkTreeNode 12 85 12 [1,5,0,10,7,2,0,8,4,11,3] [] [] t124080 = true := by
  dsimp only [t124080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162083_ok]
  decide +kernel
def t124079 : CertTree := (.conflictDup 3 6 6 8)
theorem t124079_ok : checkTreeNode 12 85 12 [1,5,0,10,7,2,11,8,4,0,3] [] [] t124079 = true := by
  decide +kernel
def t124078 : CertTree := (.conflictDup 0 3 3 5)
theorem t124078_ok : checkTreeNode 12 85 12 [1,5,11,10,7,2,0,8,4,0,3] [] [] t124078 = true := by
  decide +kernel
def t124077 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t124077_ok : checkTreeNode 12 85 12 [1,5,0,10,7,2,0,8,4,0,3] [11] [] t124077 = true := by
  decide +kernel
def t124076 : CertTree := (.conflictDup 1 3 8 10)
theorem t124076_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,0,8,4,11,3] [] [] t124076 = true := by
  decide +kernel
def t124075 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t124075_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,11,8,4,0,3] [] [] t124075 = true := by
  decide +kernel
def t124074 : CertTree := (.dual 9998 [(1136,p 0x5cb5245a904c939841ca),(455,p 0x172d491e39cc),(454,p 0x2e5292)] [])
theorem t124074_ok : checkTreeNode 12 85 12 [1,5,10,11,7,2,0,8,4,0,3] [] [] t124074 = true := by
  decide +kernel
def t124073 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t124073_ok : checkTreeNode 12 85 12 [1,5,10,0,7,2,0,8,4,0,3] [11] [] t124073 = true := by
  decide +kernel
def t124072 : CertTree := (.advance 7 9 t162082)
theorem t124072_ok : checkTreeNode 12 85 12 [1,5,0,7,9,2,0,8,4,10,3] [] [] t124072 = true := by
  dsimp only [t124072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162082_ok]
  decide +kernel
def t124071 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t124071_ok : checkTreeNode 12 85 12 [1,5,0,7,0,2,8,11,4,9,3] [] [] t124071 = true := by
  decide +kernel
def t124070 : CertTree := (.conflictDup 4 6 8 10)
theorem t124070_ok : checkTreeNode 12 85 12 [1,5,0,7,11,2,8,0,4,9,3] [] [] t124070 = true := by
  decide +kernel
def t124069 : CertTree := (.conflictDup 1 3 8 11)
theorem t124069_ok : checkTreeNode 12 85 12 [1,5,11,7,0,2,8,0,4,9,3] [] [] t124069 = true := by
  decide +kernel
def t124068 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124068_ok : checkTreeNode 12 85 12 [1,5,0,7,0,2,8,0,4,9,3] [11] [] t124068 = true := by
  decide +kernel
def t124067 : CertTree := (.conflictDup 3 5 8 10)
theorem t124067_ok : checkTreeNode 12 85 12 [1,5,0,7,8,2,0,9,4,11,3] [] [] t124067 = true := by
  decide +kernel
def t124066 : CertTree := (.conflictDup 5 7 7 9)
theorem t124066_ok : checkTreeNode 12 85 12 [1,5,0,7,8,2,11,9,4,0,3] [] [] t124066 = true := by
  decide +kernel
def t124065 : CertTree := (.conflictDup 0 3 3 6)
theorem t124065_ok : checkTreeNode 12 85 12 [1,5,11,7,8,2,0,9,4,0,3] [] [] t124065 = true := by
  decide +kernel
def t124064 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t124064_ok : checkTreeNode 12 85 12 [1,5,0,7,8,2,0,9,4,0,3] [11] [] t124064 = true := by
  decide +kernel
def t87068 : CertTree := (.advance 7 9 t124090)
theorem t87068_ok : checkTreeNode 12 85 11 [1,5,9,0,8,2,0,7,4,0,3] [] [] t87068 = true := by
  dsimp only [t87068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124090_ok]
  decide +kernel
def t87067 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t87067_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,7,10,4,8,3] [] [] t87067 = true := by
  decide +kernel
def t87066 : CertTree := (.conflictDup 4 6 8 10)
theorem t87066_ok : checkTreeNode 12 85 11 [1,5,0,0,10,2,7,0,4,8,3] [] [] t87066 = true := by
  decide +kernel
def t87065 : CertTree := (.advance 9 11 t124089)
theorem t87065_ok : checkTreeNode 12 85 11 [1,5,0,10,0,2,7,0,4,8,3] [] [] t87065 = true := by
  dsimp only [t87065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124089_ok]
  decide +kernel
def t87064 : CertTree := (.conflictDup 1 3 8 11)
theorem t87064_ok : checkTreeNode 12 85 11 [1,5,10,0,0,2,7,0,4,8,3] [] [] t87064 = true := by
  decide +kernel
def t87063 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t87063_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,7,0,4,8,3] [10] [] t87063 = true := by
  decide +kernel
def t87062 : CertTree := (.branch false t124085 [(2,t124086),(4,t124087),(7,t124088)])
theorem t87062_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,7,0,4,10,3] [] [] t87062 = true := by
  dsimp only [t87062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124085_ok,t124086_ok,t124087_ok,t124088_ok]
  decide +kernel
def t87061 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t87061_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,7,10,4,0,3] [] [] t87061 = true := by
  decide +kernel
def t87060 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t87060_ok : checkTreeNode 12 85 11 [1,5,0,8,10,2,7,0,4,0,3] [] [] t87060 = true := by
  decide +kernel
def t87059 : CertTree := (.dual 10 [(1,p 0x172d49264a0e25061e3148),(1,p 0x172d4926420e21061e3148)] [])
theorem t87059_ok : checkTreeNode 12 85 11 [1,5,10,8,0,2,7,0,4,0,3] [] [] t87059 = true := by
  decide +kernel
def t87058 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t87058_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,7,0,4,0,3] [10] [] t87058 = true := by
  decide +kernel
def t87057 : CertTree := (.conflictDup 1 3 9 11)
theorem t87057_ok : checkTreeNode 12 85 11 [1,5,8,0,0,2,7,0,4,10,3] [] [] t87057 = true := by
  decide +kernel
def t87056 : CertTree := (.conflictDup 0 3 7 9)
theorem t87056_ok : checkTreeNode 12 85 11 [1,5,8,0,0,2,7,10,4,0,3] [] [] t87056 = true := by
  decide +kernel
def t87055 : CertTree := (.dual 9997 [(508,p 0xb96a4972d0716830941488e41872083902),(1187,p 0xb96a4894202108),(169,p 0xa5282108)] [])
theorem t87055_ok : checkTreeNode 12 85 11 [1,5,8,0,10,2,7,0,4,0,3] [] [] t87055 = true := by
  decide +kernel
def t87054 : CertTree := (.dual 10 [(1,p 0x172d49264a0e25061e3148),(1,p 0x172d4926420e21061e3148)] [])
theorem t87054_ok : checkTreeNode 12 85 11 [1,5,8,10,0,2,7,0,4,0,3] [] [] t87054 = true := by
  decide +kernel
def t87053 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t87053_ok : checkTreeNode 12 85 11 [1,5,8,0,0,2,7,0,4,0,3] [10] [] t87053 = true := by
  decide +kernel
def t87052 : CertTree := (.branch false t124081 [(2,t124082),(3,t124083),(6,t124084)])
theorem t87052_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,0,8,4,10,3] [] [] t87052 = true := by
  dsimp only [t87052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124081_ok,t124082_ok,t124083_ok,t124084_ok]
  decide +kernel
def t87051 : CertTree := (.conflictDup 5 7 7 9)
theorem t87051_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,10,8,4,0,3] [] [] t87051 = true := by
  decide +kernel
def t87050 : CertTree := (.branch false t124077 [(2,t124078),(6,t124079),(9,t124080)])
theorem t87050_ok : checkTreeNode 12 85 11 [1,5,0,10,7,2,0,8,4,0,3] [] [] t87050 = true := by
  dsimp only [t87050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124077_ok,t124078_ok,t124079_ok,t124080_ok]
  decide +kernel
def t87049 : CertTree := (.branch false t124073 [(3,t124074),(6,t124075),(9,t124076)])
theorem t87049_ok : checkTreeNode 12 85 11 [1,5,10,0,7,2,0,8,4,0,3] [] [] t87049 = true := by
  dsimp only [t87049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124073_ok,t124074_ok,t124075_ok,t124076_ok]
  decide +kernel
def t87048 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t87048_ok : checkTreeNode 12 85 11 [1,5,0,0,7,2,0,8,4,0,3] [10] [] t87048 = true := by
  decide +kernel
def t87047 : CertTree := (.conflictDup 3 6 8 11)
theorem t87047_ok : checkTreeNode 12 85 11 [1,5,0,8,7,2,0,0,4,10,3] [] [] t87047 = true := by
  decide +kernel
def t87046 : CertTree := (.dual 9997 [(278,p 0xb96a48b520b94730939441c834618830c2),(555,p 0xb96a48b520a92730939439c834618830c2)] [])
theorem t87046_ok : checkTreeNode 12 85 11 [1,5,0,8,7,2,0,10,4,0,3] [] [] t87046 = true := by
  decide +kernel
def t87045 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t87045_ok : checkTreeNode 12 85 11 [1,5,0,8,7,2,10,0,4,0,3] [] [] t87045 = true := by
  decide +kernel
def t87044 : CertTree := (.conflictDup 1 3 3 5)
theorem t87044_ok : checkTreeNode 12 85 11 [1,5,10,8,7,2,0,0,4,0,3] [] [] t87044 = true := by
  decide +kernel
def t87043 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t87043_ok : checkTreeNode 12 85 11 [1,5,0,8,7,2,0,0,4,0,3] [10] [] t87043 = true := by
  decide +kernel
def t87042 : CertTree := (.conflictDup 5 7 8 10)
theorem t87042_ok : checkTreeNode 12 85 11 [1,5,0,7,0,2,10,9,4,8,3] [] [] t87042 = true := by
  decide +kernel
def t87041 : CertTree := (.conflictDup 4 6 8 10)
theorem t87041_ok : checkTreeNode 12 85 11 [1,5,0,7,10,2,0,9,4,8,3] [] [] t87041 = true := by
  decide +kernel
def t87040 : CertTree := (.conflictDup 1 3 8 11)
theorem t87040_ok : checkTreeNode 12 85 11 [1,5,10,7,0,2,0,9,4,8,3] [] [] t87040 = true := by
  decide +kernel
def t87039 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t87039_ok : checkTreeNode 12 85 11 [1,5,0,7,0,2,0,9,4,8,3] [10] [] t87039 = true := by
  decide +kernel
def t87038 : CertTree := (.advance 4 6 t124072)
theorem t87038_ok : checkTreeNode 12 85 11 [1,5,0,7,9,2,0,8,4,10,3] [] [] t87038 = true := by
  dsimp only [t87038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124072_ok]
  decide +kernel
def t87037 : CertTree := (.conflictDup 5 7 7 9)
theorem t87037_ok : checkTreeNode 12 85 11 [1,5,0,7,9,2,10,8,4,0,3] [] [] t87037 = true := by
  decide +kernel
def t87036 : CertTree := (.conflictDup 0 3 3 5)
theorem t87036_ok : checkTreeNode 12 85 11 [1,5,10,7,9,2,0,8,4,0,3] [] [] t87036 = true := by
  decide +kernel
def t87035 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t87035_ok : checkTreeNode 12 85 11 [1,5,0,7,9,2,0,8,4,0,3] [10] [] t87035 = true := by
  decide +kernel
def t87034 : CertTree := (.branch false t124068 [(2,t124069),(4,t124070),(7,t124071)])
theorem t87034_ok : checkTreeNode 12 85 11 [1,5,0,7,0,2,8,0,4,9,3] [] [] t87034 = true := by
  dsimp only [t87034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124068_ok,t124069_ok,t124070_ok,t124071_ok]
  decide +kernel
def t87033 : CertTree := (.branch false t124064 [(2,t124065),(6,t124066),(9,t124067)])
theorem t87033_ok : checkTreeNode 12 85 11 [1,5,0,7,8,2,0,9,4,0,3] [] [] t87033 = true := by
  dsimp only [t87033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124064_ok,t124065_ok,t124066_ok,t124067_ok]
  decide +kernel
def t51145 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t51145_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,9,4,7,3] [] [] t51145 = true := by
  decide +kernel
def t51144 : CertTree := (.conflictDup 5 7 8 10)
theorem t51144_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,9,0,4,7,3] [] [] t51144 = true := by
  decide +kernel
def t51143 : CertTree := (.conflictDup 4 6 8 10)
theorem t51143_ok : checkTreeNode 12 85 10 [1,5,0,8,9,2,0,0,4,7,3] [] [] t51143 = true := by
  decide +kernel
def t51142 : CertTree := (.conflictDup 1 3 8 11)
theorem t51142_ok : checkTreeNode 12 85 10 [1,5,9,8,0,2,0,0,4,7,3] [] [] t51142 = true := by
  decide +kernel
def t51141 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t51141_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,0,4,7,3] [9] [] t51141 = true := by
  decide +kernel
def t51140 : CertTree := (.dual 2 [(1,p 0xf1ce61218c6),(1,p 0x1218c6)] [])
theorem t51140_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,7,4,9,3] [] [] t51140 = true := by
  decide +kernel
def t51139 : CertTree := (.conflictDup 5 7 7 9)
theorem t51139_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,9,7,4,0,3] [] [] t51139 = true := by
  decide +kernel
def t51138 : CertTree := (.dual 9998 [(278,p 0xb96a48b520b94730939441c834618830c2),(555,p 0xb96a48b520a92730939439c834618830c2),(3611,p 0x5294)] [])
theorem t51138_ok : checkTreeNode 12 85 10 [1,5,0,9,8,2,0,7,4,0,3] [] [] t51138 = true := by
  decide +kernel
def t51137 : CertTree := (.advance 4 6 t87068)
theorem t51137_ok : checkTreeNode 12 85 10 [1,5,9,0,8,2,0,7,4,0,3] [] [] t51137 = true := by
  dsimp only [t51137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87068_ok]
  decide +kernel
def t51136 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t51136_ok : checkTreeNode 12 85 10 [1,5,0,0,8,2,0,7,4,0,3] [9] [] t51136 = true := by
  decide +kernel
def t51135 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t51135_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,7,4,9,3] [] [] t51135 = true := by
  decide +kernel
def t51134 : CertTree := (.conflictDup 5 7 7 9)
theorem t51134_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,9,7,4,0,3] [] [] t51134 = true := by
  decide +kernel
def t51133 : CertTree := (.conflictDup 4 6 7 9)
theorem t51133_ok : checkTreeNode 12 85 10 [1,5,0,8,9,2,0,7,4,0,3] [] [] t51133 = true := by
  decide +kernel
def t51132 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t51132_ok : checkTreeNode 12 85 10 [1,5,9,8,0,2,0,7,4,0,3] [] [] t51132 = true := by
  decide +kernel
def t51131 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t51131_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,7,4,0,3] [9] [] t51131 = true := by
  decide +kernel
def t51130 : CertTree := (.branch false t87063 [(2,t87064),(3,t87065),(4,t87066),(7,t87067)])
theorem t51130_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,7,0,4,8,3] [] [] t51130 = true := by
  dsimp only [t51130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87063_ok,t87064_ok,t87065_ok,t87066_ok,t87067_ok]
  decide +kernel
def t51129 : CertTree := (.branch false t87058 [(2,t87059),(4,t87060),(7,t87061),(9,t87062)])
theorem t51129_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,7,0,4,0,3] [] [] t51129 = true := by
  dsimp only [t51129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87058_ok,t87059_ok,t87060_ok,t87061_ok,t87062_ok]
  decide +kernel
def t51128 : CertTree := (.branch false t87053 [(3,t87054),(4,t87055),(7,t87056),(9,t87057)])
theorem t51128_ok : checkTreeNode 12 85 10 [1,5,8,0,0,2,7,0,4,0,3] [] [] t51128 = true := by
  dsimp only [t51128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87053_ok,t87054_ok,t87055_ok,t87056_ok,t87057_ok]
  decide +kernel
def t51127 : CertTree := (.branch false t87048 [(2,t87049),(3,t87050),(6,t87051),(9,t87052)])
theorem t51127_ok : checkTreeNode 12 85 10 [1,5,0,0,7,2,0,8,4,0,3] [] [] t51127 = true := by
  dsimp only [t51127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87048_ok,t87049_ok,t87050_ok,t87051_ok,t87052_ok]
  decide +kernel
def t51126 : CertTree := (.branch false t87043 [(2,t87044),(6,t87045),(7,t87046),(9,t87047)])
theorem t51126_ok : checkTreeNode 12 85 10 [1,5,0,8,7,2,0,0,4,0,3] [] [] t51126 = true := by
  dsimp only [t51126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87043_ok,t87044_ok,t87045_ok,t87046_ok,t87047_ok]
  decide +kernel
def t51125 : CertTree := (.branch false t87039 [(2,t87040),(4,t87041),(6,t87042)])
theorem t51125_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,9,4,8,3] [] [] t51125 = true := by
  dsimp only [t51125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87039_ok,t87040_ok,t87041_ok,t87042_ok]
  decide +kernel
def t51124 : CertTree := (.conflictDup 5 7 9 11)
theorem t51124_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,9,0,4,8,3] [] [] t51124 = true := by
  decide +kernel
def t51123 : CertTree := (.conflictDup 4 6 9 11)
theorem t51123_ok : checkTreeNode 12 85 10 [1,5,0,7,9,2,0,0,4,8,3] [] [] t51123 = true := by
  decide +kernel
def t51122 : CertTree := (.conflictDup 0 3 8 11)
theorem t51122_ok : checkTreeNode 12 85 10 [1,5,9,7,0,2,0,0,4,8,3] [] [] t51122 = true := by
  decide +kernel
def t51121 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t51121_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,0,4,8,3] [9] [] t51121 = true := by
  decide +kernel
def t51120 : CertTree := (.conflictDup 7 9 9 11)
theorem t51120_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,8,4,9,3] [] [] t51120 = true := by
  decide +kernel
def t51119 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t51119_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,9,8,4,0,3] [] [] t51119 = true := by
  decide +kernel
def t51118 : CertTree := (.branch false t87035 [(2,t87036),(6,t87037),(9,t87038)])
theorem t51118_ok : checkTreeNode 12 85 10 [1,5,0,7,9,2,0,8,4,0,3] [] [] t51118 = true := by
  dsimp only [t51118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87035_ok,t87036_ok,t87037_ok,t87038_ok]
  decide +kernel
def t51117 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t51117_ok : checkTreeNode 12 85 10 [1,5,9,7,0,2,0,8,4,0,3] [] [] t51117 = true := by
  decide +kernel
def t51116 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t51116_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,8,4,0,3] [9] [] t51116 = true := by
  decide +kernel
def t51115 : CertTree := (.advance 5 7 t87034)
theorem t51115_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,8,0,4,9,3] [] [] t51115 = true := by
  dsimp only [t51115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87034_ok]
  decide +kernel
def t51114 : CertTree := (.dual 10001 [(127,p 0xb96a48b5205a8e2d462a49483c718838c2),(126,p 0xb96a48b5205a8e2d4626394834618830c2),(253,p 0x2e5a922d481e31482c418820c2),(633,p 0x2e5a922d481e314824418820c2),(507,p 0x2e5a9218a50e18c4)] [])
theorem t51114_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,8,9,4,0,3] [] [] t51114 = true := by
  decide +kernel
def t51113 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2),(1111,p 0x5294)] [])
theorem t51113_ok : checkTreeNode 12 85 10 [1,5,0,7,9,2,8,0,4,0,3] [] [] t51113 = true := by
  decide +kernel
def t51112 : CertTree := (.dual 10001 [(1667,p 0x172d4926420e21061e3148),(833,p 0x5cb5249908388418314a)] [])
theorem t51112_ok : checkTreeNode 12 85 10 [1,5,9,7,0,2,8,0,4,0,3] [] [] t51112 = true := by
  decide +kernel
def t51111 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t51111_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,8,0,4,0,3] [9] [] t51111 = true := by
  decide +kernel
def t51110 : CertTree := (.dual 16 [(1,p 0x2e992730739439c834618830c2),(4,p 0x133c739818c6)] [])
theorem t51110_ok : checkTreeNode 12 85 10 [1,5,0,7,8,2,0,0,4,9,3] [] [] t51110 = true := by
  decide +kernel
def t51109 : CertTree := (.advance 4 6 t87033)
theorem t51109_ok : checkTreeNode 12 85 10 [1,5,0,7,8,2,0,9,4,0,3] [] [] t51109 = true := by
  dsimp only [t51109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87033_ok]
  decide +kernel
def t51108 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2),(1111,p 0x5294)] [])
theorem t51108_ok : checkTreeNode 12 85 10 [1,5,0,7,8,2,9,0,4,0,3] [] [] t51108 = true := by
  decide +kernel
def t51107 : CertTree := (.conflictDup 0 3 3 5)
theorem t51107_ok : checkTreeNode 12 85 10 [1,5,9,7,8,2,0,0,4,0,3] [] [] t51107 = true := by
  decide +kernel
def t51106 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t51106_ok : checkTreeNode 12 85 10 [1,5,0,7,8,2,0,0,4,0,3] [9] [] t51106 = true := by
  decide +kernel
def t51105 : CertTree := (.conflictDup 1 3 9 11)
theorem t51105_ok : checkTreeNode 12 85 10 [1,5,7,0,0,2,8,0,4,9,3] [] [] t51105 = true := by
  decide +kernel
def t51104 : CertTree := (.conflictDup 0 3 7 9)
theorem t51104_ok : checkTreeNode 12 85 10 [1,5,7,0,0,2,8,9,4,0,3] [] [] t51104 = true := by
  decide +kernel
def t51103 : CertTree := (.dual 9998 [(714,p 0xb96a497290712830941478e41862083102),(2143,p 0xa5284210),(2857,p 0x5294)] [])
theorem t51103_ok : checkTreeNode 12 85 10 [1,5,7,0,9,2,8,0,4,0,3] [] [] t51103 = true := by
  decide +kernel
def t51102 : CertTree := (.dual 10001 [(1667,p 0x172d4926420e21061e3148),(833,p 0x5cb5249908388418314a)] [])
theorem t51102_ok : checkTreeNode 12 85 10 [1,5,7,9,0,2,8,0,4,0,3] [] [] t51102 = true := by
  decide +kernel
def t51101 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t51101_ok : checkTreeNode 12 85 10 [1,5,7,0,0,2,8,0,4,0,3] [9] [] t51101 = true := by
  decide +kernel
def t26779 : CertTree := (.conflictDup 1 3 9 11)
theorem t26779_ok : checkTreeNode 12 85 9 [1,6,5,0,0,2,0,0,4,8,3] [] [] t26779 = true := by
  decide +kernel
def t26778 : CertTree := (.conflictDup 0 3 7 9)
theorem t26778_ok : checkTreeNode 12 85 9 [1,6,5,0,0,2,0,8,4,0,3] [] [] t26778 = true := by
  decide +kernel
def t26777 : CertTree := (.dual 10003 [(385,p 0x172d492e5a0e2d062678e41862083102),(384,p 0x172d49264a0e25061e68841842082102),(1154,p 0xb96a4894206922106)] [])
theorem t26777_ok : checkTreeNode 12 85 9 [1,6,5,0,0,2,8,0,4,0,3] [] [] t26777 = true := by
  decide +kernel
def t26776 : CertTree := (.dual 16 [(1,p 0x172d492e992730939478c41862083102),(1,p 0xb96a4933c73982108),(2,p 0xb94a4933c73982108)] [])
theorem t26776_ok : checkTreeNode 12 85 9 [1,6,5,0,8,2,0,0,4,0,3] [] [] t26776 = true := by
  decide +kernel
def t26775 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26775_ok : checkTreeNode 12 85 9 [1,6,5,8,0,2,0,0,4,0,3] [] [] t26775 = true := by
  decide +kernel
def t26774 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t26774_ok : checkTreeNode 12 85 9 [1,6,5,0,0,2,0,0,4,0,3] [8] [] t26774 = true := by
  decide +kernel
def t26773 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t26773_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,8,4,7,3] [] [] t26773 = true := by
  decide +kernel
def t26772 : CertTree := (.conflictDup 5 7 9 11)
theorem t26772_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,8,0,4,7,3] [] [] t26772 = true := by
  decide +kernel
def t26771 : CertTree := (.conflictDup 4 6 9 11)
theorem t26771_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,0,0,4,7,3] [] [] t26771 = true := by
  decide +kernel
def t26770 : CertTree := (.branch false t51141 [(2,t51142),(4,t51143),(6,t51144),(7,t51145)])
theorem t26770_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,0,0,4,7,3] [] [] t26770 = true := by
  dsimp only [t26770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51141_ok,t51142_ok,t51143_ok,t51144_ok,t51145_ok]
  decide +kernel
def t26769 : CertTree := (.conflictDup 0 3 8 11)
theorem t26769_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,0,0,4,7,3] [] [] t26769 = true := by
  decide +kernel
def t26768 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26768_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,0,4,7,3] [8] [] t26768 = true := by
  decide +kernel
def t26767 : CertTree := (.conflictDup 7 9 9 11)
theorem t26767_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,7,4,8,3] [] [] t26767 = true := by
  decide +kernel
def t26766 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26766_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,8,7,4,0,3] [] [] t26766 = true := by
  decide +kernel
def t26765 : CertTree := (.branch false t51136 [(2,t51137),(3,t51138),(6,t51139),(9,t51140)])
theorem t26765_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,0,7,4,0,3] [] [] t26765 = true := by
  dsimp only [t26765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51136_ok,t51137_ok,t51138_ok,t51139_ok,t51140_ok]
  decide +kernel
def t26764 : CertTree := (.branch false t51131 [(2,t51132),(4,t51133),(6,t51134),(9,t51135)])
theorem t26764_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,0,7,4,0,3] [] [] t26764 = true := by
  dsimp only [t26764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51131_ok,t51132_ok,t51133_ok,t51134_ok,t51135_ok]
  decide +kernel
def t26763 : CertTree := (.dual 10001 [(938,p 0x172d4916a41324e61e68c41842082102),(312,p 0x172d4916a41324e61e68841842082102),(625,p 0xb96a48f1ce61a2108)] [])
theorem t26763_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,0,7,4,0,3] [] [] t26763 = true := by
  decide +kernel
def t26762 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t26762_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,7,4,0,3] [8] [] t26762 = true := by
  decide +kernel
def t26761 : CertTree := (.advance 5 7 t51130)
theorem t26761_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,7,0,4,8,3] [] [] t26761 = true := by
  dsimp only [t26761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51130_ok]
  decide +kernel
def t26760 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26760_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,7,8,4,0,3] [] [] t26760 = true := by
  decide +kernel
def t26759 : CertTree := (.dual 10000 [(476,p 0x172d492e5a0e2d061482933c718838c2),(238,p 0x172d4912840d1c318818c2),(715,p 0x172d491284091c318818c2),(952,p 0x5294)] [])
theorem t26759_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,7,0,4,0,3] [] [] t26759 = true := by
  decide +kernel
def t26758 : CertTree := (.advance 5 7 t51129)
theorem t26758_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,7,0,4,0,3] [] [] t26758 = true := by
  dsimp only [t26758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51129_ok]
  decide +kernel
def t26757 : CertTree := (.advance 5 7 t51128)
theorem t26757_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,7,0,4,0,3] [] [] t26757 = true := by
  dsimp only [t26757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51128_ok]
  decide +kernel
def t26756 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t26756_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,7,0,4,0,3] [8] [] t26756 = true := by
  decide +kernel
def t26755 : CertTree := (.dual 10001 [(1429,p 0x54f1ce60e728d1c318818c2),(1428,p 0x2678e730d1c318818c2),(1429,p 0x4cf1ce61218c6)] [])
theorem t26755_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,0,4,8,3] [] [] t26755 = true := by
  decide +kernel
def t26754 : CertTree := (.advance 4 6 t51127)
theorem t26754_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,8,4,0,3] [] [] t26754 = true := by
  dsimp only [t26754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51127_ok]
  decide +kernel
def t26753 : CertTree := (.dual 33 [(1,p 0x172d492e5a0e2d061282913c718838c2),(2,p 0xb96a493210710830d1c318818c2),(3,p 0x5cb524990838d1c318818c2),(1,p 0x1729491084091c318818c2)] [])
theorem t26753_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,8,0,4,0,3] [] [] t26753 = true := by
  decide +kernel
def t26752 : CertTree := (.advance 4 6 t51126)
theorem t26752_ok : checkTreeNode 12 85 9 [1,5,0,8,7,2,0,0,4,0,3] [] [] t26752 = true := by
  dsimp only [t26752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51126_ok]
  decide +kernel
def t26751 : CertTree := (.dual 16 [(1,p 0x172d492e992730939478c41862083102),(1,p 0xb96a4933c73982108),(2,p 0xb94a4933c73982108)] [])
theorem t26751_ok : checkTreeNode 12 85 9 [1,5,8,0,7,2,0,0,4,0,3] [] [] t26751 = true := by
  decide +kernel
def t26750 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t26750_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,0,4,0,3] [8] [] t26750 = true := by
  decide +kernel
def t26749 : CertTree := (.branch false t51121 [(2,t51122),(4,t51123),(6,t51124),(7,t51125)])
theorem t26749_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,0,4,8,3] [] [] t26749 = true := by
  dsimp only [t26749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51121_ok,t51122_ok,t51123_ok,t51124_ok,t51125_ok]
  decide +kernel
def t26748 : CertTree := (.branch false t51116 [(2,t51117),(4,t51118),(6,t51119),(9,t51120)])
theorem t26748_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,8,4,0,3] [] [] t26748 = true := by
  dsimp only [t26748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51116_ok,t51117_ok,t51118_ok,t51119_ok,t51120_ok]
  decide +kernel
def t26747 : CertTree := (.branch false t51111 [(2,t51112),(4,t51113),(7,t51114),(9,t51115)])
theorem t26747_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,8,0,4,0,3] [] [] t26747 = true := by
  dsimp only [t26747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51111_ok,t51112_ok,t51113_ok,t51114_ok,t51115_ok]
  decide +kernel
def t26746 : CertTree := (.branch false t51106 [(2,t51107),(6,t51108),(7,t51109),(9,t51110)])
theorem t26746_ok : checkTreeNode 12 85 9 [1,5,0,7,8,2,0,0,4,0,3] [] [] t26746 = true := by
  dsimp only [t26746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51106_ok,t51107_ok,t51108_ok,t51109_ok,t51110_ok]
  decide +kernel
def t26745 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26745_ok : checkTreeNode 12 85 9 [1,5,8,7,0,2,0,0,4,0,3] [] [] t26745 = true := by
  decide +kernel
def t26744 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26744_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,0,4,0,3] [8] [] t26744 = true := by
  decide +kernel
def t26743 : CertTree := (.conflictDup 1 3 8 10)
theorem t26743_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,0,0,4,8,3] [] [] t26743 = true := by
  decide +kernel
def t26742 : CertTree := (.conflictDup 1 3 7 9)
theorem t26742_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,0,8,4,0,3] [] [] t26742 = true := by
  decide +kernel
def t26741 : CertTree := (.branch false t51101 [(3,t51102),(4,t51103),(7,t51104),(9,t51105)])
theorem t26741_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,8,0,4,0,3] [] [] t26741 = true := by
  dsimp only [t26741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51101_ok,t51102_ok,t51103_ok,t51104_ok,t51105_ok]
  decide +kernel
def t26740 : CertTree := (.dual 33 [(1,p 0x172d492e992730939478c41862083102),(1,p 0x172d492e992730839478c41862083102),(7,p 0xb94a4933c73982108)] [])
theorem t26740_ok : checkTreeNode 12 85 9 [1,5,7,0,8,2,0,0,4,0,3] [] [] t26740 = true := by
  decide +kernel
def t26739 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26739_ok : checkTreeNode 12 85 9 [1,5,7,8,0,2,0,0,4,0,3] [] [] t26739 = true := by
  decide +kernel
def t26738 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t26738_ok : checkTreeNode 12 85 9 [1,5,7,0,0,2,0,0,4,0,3] [8] [] t26738 = true := by
  decide +kernel
def t13327 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t13327_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,7,4,6,3] [] [] t13327 = true := by
  decide +kernel
def t13326 : CertTree := (.conflictDup 5 7 9 11)
theorem t13326_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,7,0,4,6,3] [] [] t13326 = true := by
  decide +kernel
def t13325 : CertTree := (.conflictDup 4 6 9 11)
theorem t13325_ok : checkTreeNode 12 85 8 [1,0,5,0,7,2,0,0,4,6,3] [] [] t13325 = true := by
  decide +kernel
def t13324 : CertTree := (.dual 10000 [(303,p 0x5d324e61e394818a3122082),(606,p 0x5d324e61e314818a3122082),(303,p 0x5d320e61e314818a3122082),(606,p 0x89e39cc18a50e1882),(152,p 0xf1ce60a1082)] [])
theorem t13324_ok : checkTreeNode 12 85 8 [1,0,5,7,0,2,0,0,4,6,3] [] [] t13324 = true := by
  decide +kernel
def t13323 : CertTree := (.conflictDup 0 3 8 11)
theorem t13323_ok : checkTreeNode 12 85 8 [1,7,5,0,0,2,0,0,4,6,3] [] [] t13323 = true := by
  decide +kernel
def t13322 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t13322_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,0,0,4,6,3] [7] [] t13322 = true := by
  decide +kernel
def t13321 : CertTree := (.dual 16 [(1,p 0x5cb41c5a0c44f1c83162882),(1,p 0x4a1034910830e1882),(1,p 0x421034910830e1882)] [])
theorem t13321_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,6,0,4,7,3] [] [] t13321 = true := by
  decide +kernel
def t13320 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t13320_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,6,7,4,0,3] [] [] t13320 = true := by
  decide +kernel
def t13319 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682931c831e3882),(1250,p 0x172d4922420e14840e1882)] [])
theorem t13319_ok : checkTreeNode 12 85 8 [1,0,5,0,7,2,6,0,4,0,3] [] [] t13319 = true := by
  decide +kernel
def t13318 : CertTree := (.dual 10002 [(882,p 0x172d492e4a0e25061e394818a3122082),(294,p 0x172d492e4a0e21061e314814a3122082),(295,p 0x5cb524990838d18a4122082),(588,p 0x1729490a1082)] [])
theorem t13318_ok : checkTreeNode 12 85 8 [1,0,5,7,0,2,6,0,4,0,3] [] [] t13318 = true := by
  decide +kernel
def t13317 : CertTree := (.conflictDup 0 2 5 7)
theorem t13317_ok : checkTreeNode 12 85 8 [1,7,5,0,0,2,6,0,4,0,3] [] [] t13317 = true := by
  decide +kernel
def t13316 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t13316_ok : checkTreeNode 12 85 8 [1,0,5,0,0,2,6,0,4,0,3] [7] [] t13316 = true := by
  decide +kernel
def t13315 : CertTree := (.dual 8 [(1,p 0x5d120e60e728d18830e1882),(1,p 0x4cf1ce60e728910830e1882)] [])
theorem t13315_ok : checkTreeNode 12 85 8 [1,0,5,0,6,2,0,0,4,7,3] [] [] t13315 = true := by
  decide +kernel
def t13314 : CertTree := (.dual 16 [(2,p 0x172d4916a41324e610728d1883122082),(1,p 0x172d490e1882)] [])
theorem t13314_ok : checkTreeNode 12 85 8 [1,0,5,0,6,2,0,7,4,0,3] [] [] t13314 = true := by
  decide +kernel
def t13313 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682931c831e3882),(1250,p 0x172d4922420e14840e1882)] [])
theorem t13313_ok : checkTreeNode 12 85 8 [1,0,5,0,6,2,7,0,4,0,3] [] [] t13313 = true := by
  decide +kernel
def t13312 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t13312_ok : checkTreeNode 12 85 8 [1,0,5,7,6,2,0,0,4,0,3] [] [] t13312 = true := by
  decide +kernel
def t13311 : CertTree := (.conflictDup 0 2 4 6)
theorem t13311_ok : checkTreeNode 12 85 8 [1,7,5,0,6,2,0,0,4,0,3] [] [] t13311 = true := by
  decide +kernel
def t13310 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t13310_ok : checkTreeNode 12 85 8 [1,0,5,0,6,2,0,0,4,0,3] [7] [] t13310 = true := by
  decide +kernel
def t13309 : CertTree := (.branch false t26774 [(3,t26775),(4,t26776),(6,t26777),(7,t26778),(9,t26779)])
theorem t13309_ok : checkTreeNode 12 85 8 [1,6,5,0,0,2,0,0,4,0,3] [] [] t13309 = true := by
  dsimp only [t13309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26774_ok,t26775_ok,t26776_ok,t26777_ok,t26778_ok,t26779_ok]
  decide +kernel
def t13308 : CertTree := (.branch false t26768 [(2,t26769),(3,t26770),(4,t26771),(6,t26772),(7,t26773)])
theorem t13308_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,0,4,7,3] [] [] t13308 = true := by
  dsimp only [t13308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26768_ok,t26769_ok,t26770_ok,t26771_ok,t26772_ok,t26773_ok]
  decide +kernel
def t13307 : CertTree := (.branch false t26762 [(2,t26763),(3,t26764),(4,t26765),(6,t26766),(9,t26767)])
theorem t13307_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,7,4,0,3] [] [] t13307 = true := by
  dsimp only [t13307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26762_ok,t26763_ok,t26764_ok,t26765_ok,t26766_ok,t26767_ok]
  decide +kernel
def t13306 : CertTree := (.branch false t26756 [(2,t26757),(3,t26758),(4,t26759),(7,t26760),(9,t26761)])
theorem t13306_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,7,0,4,0,3] [] [] t13306 = true := by
  dsimp only [t13306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26756_ok,t26757_ok,t26758_ok,t26759_ok,t26760_ok,t26761_ok]
  decide +kernel
def t13305 : CertTree := (.branch false t26750 [(2,t26751),(3,t26752),(6,t26753),(7,t26754),(9,t26755)])
theorem t13305_ok : checkTreeNode 12 85 8 [1,5,0,0,7,2,0,0,4,0,3] [] [] t13305 = true := by
  dsimp only [t13305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26750_ok,t26751_ok,t26752_ok,t26753_ok,t26754_ok,t26755_ok]
  decide +kernel
def t13304 : CertTree := (.branch false t26744 [(2,t26745),(4,t26746),(6,t26747),(7,t26748),(9,t26749)])
theorem t13304_ok : checkTreeNode 12 85 8 [1,5,0,7,0,2,0,0,4,0,3] [] [] t13304 = true := by
  dsimp only [t13304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26744_ok,t26745_ok,t26746_ok,t26747_ok,t26748_ok,t26749_ok]
  decide +kernel
def t13303 : CertTree := (.branch false t26738 [(3,t26739),(4,t26740),(6,t26741),(7,t26742),(9,t26743)])
theorem t13303_ok : checkTreeNode 12 85 8 [1,5,7,0,0,2,0,0,4,0,3] [] [] t13303 = true := by
  dsimp only [t13303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26738_ok,t26739_ok,t26740_ok,t26741_ok,t26742_ok,t26743_ok]
  decide +kernel
def t13302 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t13302_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,0,4,0,3] [7] [] t13302 = true := by
  decide +kernel
def t5889 : CertTree := (.branch false t13322 [(1,t13323),(3,t13324),(4,t13325),(6,t13326),(7,t13327)])
theorem t5889_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,0,4,6,3] [] [] t5889 = true := by
  dsimp only [t5889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13322_ok,t13323_ok,t13324_ok,t13325_ok,t13326_ok,t13327_ok]
  decide +kernel
def t5888 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t5888_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,6,4,0,3] [] [] t5888 = true := by
  decide +kernel
def t5887 : CertTree := (.branch false t13316 [(1,t13317),(3,t13318),(4,t13319),(7,t13320),(9,t13321)])
theorem t5887_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,6,0,4,0,3] [] [] t5887 = true := by
  dsimp only [t5887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13316_ok,t13317_ok,t13318_ok,t13319_ok,t13320_ok,t13321_ok]
  decide +kernel
def t5886 : CertTree := (.branch false t13310 [(1,t13311),(3,t13312),(6,t13313),(7,t13314),(9,t13315)])
theorem t5886_ok : checkTreeNode 12 85 7 [1,0,5,0,6,2,0,0,4,0,3] [] [] t5886 = true := by
  dsimp only [t5886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13310_ok,t13311_ok,t13312_ok,t13313_ok,t13314_ok,t13315_ok]
  decide +kernel
def t5885 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t5885_ok : checkTreeNode 12 85 7 [1,0,5,6,0,2,0,0,4,0,3] [] [] t5885 = true := by
  decide +kernel
def t5884 : CertTree := (.advance 0 2 t13309)
theorem t5884_ok : checkTreeNode 12 85 7 [1,6,5,0,0,2,0,0,4,0,3] [] [] t5884 = true := by
  dsimp only [t5884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13309_ok]
  decide +kernel
def t5883 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t5883_ok : checkTreeNode 12 85 7 [1,0,5,0,0,2,0,0,4,0,3] [6] [] t5883 = true := by
  decide +kernel
def t5882 : CertTree := (.branch false t13302 [(2,t13303),(3,t13304),(4,t13305),(6,t13306),(7,t13307),(9,t13308)])
theorem t5882_ok : checkTreeNode 12 85 7 [1,5,0,0,0,2,0,0,4,0,3] [] [] t5882 = true := by
  dsimp only [t5882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13302_ok,t13303_ok,t13304_ok,t13305_ok,t13306_ok,t13307_ok,t13308_ok]
  decide +kernel
def t2171 : CertTree := (.branch false t5883 [(1,t5884),(3,t5885),(4,t5886),(6,t5887),(7,t5888),(9,t5889)])
theorem t2171_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,0,0,4,0,3] [] [] t2171 = true := by
  dsimp only [t2171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5883_ok,t5884_ok,t5885_ok,t5886_ok,t5887_ok,t5888_ok,t5889_ok]
  decide +kernel
def t2170 : CertTree := (.advance 0 2 t5882)
theorem t2170_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,0,0,4,0,3] [] [] t2170 = true := by
  dsimp only [t2170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5882_ok]
  decide +kernel
end Pure12L85
