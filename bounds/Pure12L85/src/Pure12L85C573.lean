import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209025 : CertTree := (.conflictDup 1 4 8 11)
theorem t209025_ok : checkTreeNode 12 85 16 [1,3,6,15,7,11,12,5,8,14,2] [] [] t209025 = true := by
  decide +kernel
def t209024 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209024_ok : checkTreeNode 12 85 16 [1,3,6,0,7,11,12,5,8,14,2] [15] [] t209024 = true := by
  decide +kernel
def t204415 : CertTree := (.conflictDup 6 8 9 11)
theorem t204415_ok : checkTreeNode 12 85 15 [1,3,6,0,12,7,11,5,8,14,2] [] [] t204415 = true := by
  decide +kernel
def t204414 : CertTree := (.conflictDup 0 4 6 9)
theorem t204414_ok : checkTreeNode 12 85 15 [1,3,6,14,12,7,11,5,8,0,2] [] [] t204414 = true := by
  decide +kernel
def t204413 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204413_ok : checkTreeNode 12 85 15 [1,3,6,0,12,7,11,5,8,0,2] [14] [] t204413 = true := by
  decide +kernel
def t204412 : CertTree := (.conflictDup 5 8 8 11)
theorem t204412_ok : checkTreeNode 12 85 15 [1,3,6,0,11,7,12,5,8,14,2] [] [] t204412 = true := by
  decide +kernel
def t204411 : CertTree := (.conflictDup 3 5 6 9)
theorem t204411_ok : checkTreeNode 12 85 15 [1,3,6,14,11,7,12,5,8,0,2] [] [] t204411 = true := by
  decide +kernel
def t204410 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204410_ok : checkTreeNode 12 85 15 [1,3,6,0,11,7,12,5,8,0,2] [14] [] t204410 = true := by
  decide +kernel
def t204409 : CertTree := (.branch false t209024 [(3,t209025)])
theorem t204409_ok : checkTreeNode 12 85 15 [1,3,6,0,7,11,12,5,8,14,2] [] [] t204409 = true := by
  dsimp only [t204409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209024_ok,t209025_ok]
  decide +kernel
def t204408 : CertTree := (.conflictDup 1 4 5 7)
theorem t204408_ok : checkTreeNode 12 85 15 [1,3,6,14,7,11,12,5,8,0,2] [] [] t204408 = true := by
  decide +kernel
def t204407 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204407_ok : checkTreeNode 12 85 15 [1,3,6,0,7,11,12,5,8,0,2] [14] [] t204407 = true := by
  decide +kernel
def t204406 : CertTree := (.conflictDup 4 7 8 10)
theorem t204406_ok : checkTreeNode 12 85 15 [1,3,6,0,7,11,8,5,12,14,2] [] [] t204406 = true := by
  decide +kernel
def t204405 : CertTree := (.conflictDup 0 4 5 8)
theorem t204405_ok : checkTreeNode 12 85 15 [1,3,6,14,7,11,8,5,12,0,2] [] [] t204405 = true := by
  decide +kernel
def t204404 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204404_ok : checkTreeNode 12 85 15 [1,3,6,0,7,11,8,5,12,0,2] [14] [] t204404 = true := by
  decide +kernel
def t193216 : CertTree := (.branch false t204413 [(3,t204414),(9,t204415)])
theorem t193216_ok : checkTreeNode 12 85 14 [1,3,6,0,12,7,11,5,8,0,2] [] [] t193216 = true := by
  dsimp only [t193216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204413_ok,t204414_ok,t204415_ok]
  decide +kernel
def t193215 : CertTree := (.branch false t204410 [(3,t204411),(9,t204412)])
theorem t193215_ok : checkTreeNode 12 85 14 [1,3,6,0,11,7,12,5,8,0,2] [] [] t193215 = true := by
  dsimp only [t193215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204410_ok,t204411_ok,t204412_ok]
  decide +kernel
def t193214 : CertTree := (.conflictDup 4 6 9 11)
theorem t193214_ok : checkTreeNode 12 85 14 [1,3,6,0,8,7,12,5,11,13,2] [] [] t193214 = true := by
  decide +kernel
def t193213 : CertTree := (.conflictDup 3 6 6 9)
theorem t193213_ok : checkTreeNode 12 85 14 [1,3,6,13,8,7,12,5,11,0,2] [] [] t193213 = true := by
  decide +kernel
def t193212 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t193212_ok : checkTreeNode 12 85 14 [1,3,6,0,8,7,12,5,11,0,2] [13] [] t193212 = true := by
  decide +kernel
def t193211 : CertTree := (.branch false t204407 [(3,t204408),(9,t204409)])
theorem t193211_ok : checkTreeNode 12 85 14 [1,3,6,0,7,11,12,5,8,0,2] [] [] t193211 = true := by
  dsimp only [t193211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204407_ok,t204408_ok,t204409_ok]
  decide +kernel
def t193210 : CertTree := (.branch false t204404 [(3,t204405),(9,t204406)])
theorem t193210_ok : checkTreeNode 12 85 14 [1,3,6,0,7,11,8,5,12,0,2] [] [] t193210 = true := by
  dsimp only [t193210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204404_ok,t204405_ok,t204406_ok]
  decide +kernel
def t170093 : CertTree := (.dual 10000 [(3333,p 0x6922106),(3334,p 0x162108)] [])
theorem t170093_ok : checkTreeNode 12 85 13 [1,3,6,0,0,7,11,5,8,12,2] [] [] t170093 = true := by
  decide +kernel
def t170092 : CertTree := (.advance 7 9 t193216)
theorem t170092_ok : checkTreeNode 12 85 13 [1,3,6,0,12,7,11,5,8,0,2] [] [] t170092 = true := by
  dsimp only [t170092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193216_ok]
  decide +kernel
def t170091 : CertTree := (.conflictDup 2 4 5 7)
theorem t170091_ok : checkTreeNode 12 85 13 [1,3,6,12,0,7,11,5,8,0,2] [] [] t170091 = true := by
  decide +kernel
def t170090 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t170090_ok : checkTreeNode 12 85 13 [1,3,6,0,0,7,11,5,8,0,2] [12] [] t170090 = true := by
  decide +kernel
def t170089 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170089_ok : checkTreeNode 12 85 13 [1,3,6,0,11,7,0,5,8,12,2] [] [] t170089 = true := by
  decide +kernel
def t170088 : CertTree := (.advance 7 9 t193215)
theorem t170088_ok : checkTreeNode 12 85 13 [1,3,6,0,11,7,12,5,8,0,2] [] [] t170088 = true := by
  dsimp only [t170088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193215_ok]
  decide +kernel
def t170087 : CertTree := (.conflictDup 2 4 4 6)
theorem t170087_ok : checkTreeNode 12 85 13 [1,3,6,12,11,7,0,5,8,0,2] [] [] t170087 = true := by
  decide +kernel
def t170086 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170086_ok : checkTreeNode 12 85 13 [1,3,6,0,11,7,0,5,8,0,2] [12] [] t170086 = true := by
  decide +kernel
def t170085 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170085_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,0,5,11,12,2] [] [] t170085 = true := by
  decide +kernel
def t170084 : CertTree := (.branch false t193212 [(3,t193213),(9,t193214)])
theorem t170084_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,12,5,11,0,2] [] [] t170084 = true := by
  dsimp only [t170084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193212_ok,t193213_ok,t193214_ok]
  decide +kernel
def t170083 : CertTree := (.dual 10000 [(714,p 0x5cb5245a904c939841ca),(1429,p 0x172d492239cc)] [])
theorem t170083_ok : checkTreeNode 12 85 13 [1,3,6,12,8,7,0,5,11,0,2] [] [] t170083 = true := by
  decide +kernel
def t170082 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170082_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,0,5,11,0,2] [12] [] t170082 = true := by
  decide +kernel
def t170081 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t170081_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,11,5,0,12,2] [] [] t170081 = true := by
  decide +kernel
def t170080 : CertTree := (.dual 9998 [(714,p 0xb96a48b52068c41852082902),(2857,p 0xb5282108)] [])
theorem t170080_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,11,5,12,0,2] [] [] t170080 = true := by
  decide +kernel
def t170079 : CertTree := (.conflictDup 2 4 5 7)
theorem t170079_ok : checkTreeNode 12 85 13 [1,3,6,12,8,7,11,5,0,0,2] [] [] t170079 = true := by
  decide +kernel
def t170078 : CertTree := (.dual 48 [(2,p 0x5d72d2816938949878c41852082902),(1,p 0x2eb96940949c68a41842082102),(2,p 0x175cb4a068841842082102),(3,p 0x5cb4a42908),(1,p 0xb5282108)] [])
theorem t170078_ok : checkTreeNode 12 85 13 [1,3,6,0,8,7,11,5,0,0,2] [12] [] t170078 = true := by
  decide +kernel
def t170077 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170077_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,0,5,8,12,2] [] [] t170077 = true := by
  decide +kernel
def t170076 : CertTree := (.advance 7 9 t193211)
theorem t170076_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,12,5,8,0,2] [] [] t170076 = true := by
  dsimp only [t170076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193211_ok]
  decide +kernel
def t170075 : CertTree := (.conflictDup 2 4 4 6)
theorem t170075_ok : checkTreeNode 12 85 13 [1,3,6,12,7,11,0,5,8,0,2] [] [] t170075 = true := by
  decide +kernel
def t170074 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170074_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,0,5,8,0,2] [12] [] t170074 = true := by
  decide +kernel
def t170073 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t170073_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,8,5,0,12,2] [] [] t170073 = true := by
  decide +kernel
def t170072 : CertTree := (.advance 6 8 t193210)
theorem t170072_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,8,5,12,0,2] [] [] t170072 = true := by
  dsimp only [t170072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193210_ok]
  decide +kernel
def t170071 : CertTree := (.conflictDup 3 5 5 7)
theorem t170071_ok : checkTreeNode 12 85 13 [1,3,6,12,7,11,8,5,0,0,2] [] [] t170071 = true := by
  decide +kernel
def t170070 : CertTree := (.dual 48 [(2,p 0x5d72d2816938949878c41852082902),(1,p 0x2eb96940949c68a41842082102),(2,p 0x175cb4a068841842082102),(3,p 0x5cb4a42908),(1,p 0xb5282108)] [])
theorem t170070_ok : checkTreeNode 12 85 13 [1,3,6,0,7,11,8,5,0,0,2] [12] [] t170070 = true := by
  decide +kernel
def t170069 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t170069_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,0,5,11,12,2] [] [] t170069 = true := by
  decide +kernel
def t170068 : CertTree := (.dual 9998 [(714,p 0xb96a48b52068c41852082902),(2857,p 0xb5282108)] [])
theorem t170068_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,12,5,11,0,2] [] [] t170068 = true := by
  decide +kernel
def t170067 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t170067_ok : checkTreeNode 12 85 13 [1,3,6,12,7,8,0,5,11,0,2] [] [] t170067 = true := by
  decide +kernel
def t170066 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t170066_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,0,5,11,0,2] [12] [] t170066 = true := by
  decide +kernel
def t170065 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t170065_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,11,5,0,12,2] [] [] t170065 = true := by
  decide +kernel
def t170064 : CertTree := (.dual 9998 [(714,p 0xb96a48b52068c41852082902),(2857,p 0xb5282108)] [])
theorem t170064_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,11,5,12,0,2] [] [] t170064 = true := by
  decide +kernel
def t170063 : CertTree := (.conflictDup 3 5 5 7)
theorem t170063_ok : checkTreeNode 12 85 13 [1,3,6,12,7,8,11,5,0,0,2] [] [] t170063 = true := by
  decide +kernel
def t170062 : CertTree := (.dual 48 [(2,p 0x5d72d2816938949878c41852082902),(1,p 0x2eb96940949c68a41842082102),(2,p 0x175cb4a068841842082102),(3,p 0x5cb4a42908),(1,p 0xb5282108)] [])
theorem t170062_ok : checkTreeNode 12 85 13 [1,3,6,0,7,8,11,5,0,0,2] [12] [] t170062 = true := by
  decide +kernel
def t134907 : CertTree := (.conflictDup 7 9 9 11)
theorem t134907_ok : checkTreeNode 12 85 12 [1,3,6,0,0,7,0,5,8,11,2] [] [] t134907 = true := by
  decide +kernel
def t134906 : CertTree := (.branch false t170090 [(3,t170091),(4,t170092),(9,t170093)])
theorem t134906_ok : checkTreeNode 12 85 12 [1,3,6,0,0,7,11,5,8,0,2] [] [] t134906 = true := by
  dsimp only [t134906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170090_ok,t170091_ok,t170092_ok,t170093_ok]
  decide +kernel
def t134905 : CertTree := (.branch false t170086 [(3,t170087),(6,t170088),(9,t170089)])
theorem t134905_ok : checkTreeNode 12 85 12 [1,3,6,0,11,7,0,5,8,0,2] [] [] t134905 = true := by
  dsimp only [t134905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170086_ok,t170087_ok,t170088_ok,t170089_ok]
  decide +kernel
def t134904 : CertTree := (.dual 10003 [(556,p 0xb96a48b520992730f18a40a51852882942),(1111,p 0x2e5a922d482641cc3462902946)] [])
theorem t134904_ok : checkTreeNode 12 85 12 [1,3,6,11,0,7,0,5,8,0,2] [] [] t134904 = true := by
  decide +kernel
def t134903 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t134903_ok : checkTreeNode 12 85 12 [1,3,6,0,0,7,0,5,8,0,2] [11] [] t134903 = true := by
  decide +kernel
def t134902 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t134902_ok : checkTreeNode 12 85 12 [1,3,6,0,8,7,0,5,0,11,2] [] [] t134902 = true := by
  decide +kernel
def t134901 : CertTree := (.branch false t170082 [(3,t170083),(6,t170084),(9,t170085)])
theorem t134901_ok : checkTreeNode 12 85 12 [1,3,6,0,8,7,0,5,11,0,2] [] [] t134901 = true := by
  dsimp only [t134901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170082_ok,t170083_ok,t170084_ok,t170085_ok]
  decide +kernel
def t134900 : CertTree := (.branch false t170078 [(3,t170079),(8,t170080),(9,t170081)])
theorem t134900_ok : checkTreeNode 12 85 12 [1,3,6,0,8,7,11,5,0,0,2] [] [] t134900 = true := by
  dsimp only [t134900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170078_ok,t170079_ok,t170080_ok,t170081_ok]
  decide +kernel
def t134899 : CertTree := (.dual 10000 [(1250,p 0xbae5a5054839841ca),(1250,p 0x5294)] [])
theorem t134899_ok : checkTreeNode 12 85 12 [1,3,6,11,8,7,0,5,0,0,2] [] [] t134899 = true := by
  decide +kernel
def t134898 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t134898_ok : checkTreeNode 12 85 12 [1,3,6,0,8,7,0,5,0,0,2] [11] [] t134898 = true := by
  decide +kernel
def t134897 : CertTree := (.conflictDup 7 9 9 11)
theorem t134897_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,0,5,8,11,2] [] [] t134897 = true := by
  decide +kernel
def t134896 : CertTree := (.dual 9998 [(833,p 0x5cb5245a9044831468a41852082902),(2500,p 0x16a5063182108)] [])
theorem t134896_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,11,5,8,0,2] [] [] t134896 = true := by
  decide +kernel
def t134895 : CertTree := (.branch false t170074 [(3,t170075),(6,t170076),(9,t170077)])
theorem t134895_ok : checkTreeNode 12 85 12 [1,3,6,0,7,11,0,5,8,0,2] [] [] t134895 = true := by
  dsimp only [t134895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170074_ok,t170075_ok,t170076_ok,t170077_ok]
  decide +kernel
def t134894 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t134894_ok : checkTreeNode 12 85 12 [1,3,6,11,7,0,0,5,8,0,2] [] [] t134894 = true := by
  decide +kernel
def t134893 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t134893_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,0,5,8,0,2] [11] [] t134893 = true := by
  decide +kernel
def t134892 : CertTree := (.conflictDup 6 8 9 11)
theorem t134892_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,8,5,0,11,2] [] [] t134892 = true := by
  decide +kernel
def t134891 : CertTree := (.dual 9998 [(833,p 0x5cb5245a9044831468a41852082902),(2500,p 0x16a5063182108)] [])
theorem t134891_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,8,5,11,0,2] [] [] t134891 = true := by
  decide +kernel
def t134890 : CertTree := (.branch false t170070 [(3,t170071),(8,t170072),(9,t170073)])
theorem t134890_ok : checkTreeNode 12 85 12 [1,3,6,0,7,11,8,5,0,0,2] [] [] t134890 = true := by
  dsimp only [t134890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170070_ok,t170071_ok,t170072_ok,t170073_ok]
  decide +kernel
def t134889 : CertTree := (.dual 10000 [(1250,p 0x175cb4a0524e4483143188),(1250,p 0xa528318c)] [])
theorem t134889_ok : checkTreeNode 12 85 12 [1,3,6,11,7,0,8,5,0,0,2] [] [] t134889 = true := by
  decide +kernel
def t134888 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t134888_ok : checkTreeNode 12 85 12 [1,3,6,0,7,0,8,5,0,0,2] [11] [] t134888 = true := by
  decide +kernel
def t134887 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t134887_ok : checkTreeNode 12 85 12 [1,3,6,0,7,8,0,5,0,11,2] [] [] t134887 = true := by
  decide +kernel
def t134886 : CertTree := (.branch false t170066 [(3,t170067),(6,t170068),(9,t170069)])
theorem t134886_ok : checkTreeNode 12 85 12 [1,3,6,0,7,8,0,5,11,0,2] [] [] t134886 = true := by
  dsimp only [t134886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170066_ok,t170067_ok,t170068_ok,t170069_ok]
  decide +kernel
def t134885 : CertTree := (.branch false t170062 [(3,t170063),(8,t170064),(9,t170065)])
theorem t134885_ok : checkTreeNode 12 85 12 [1,3,6,0,7,8,11,5,0,0,2] [] [] t134885 = true := by
  dsimp only [t134885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170062_ok,t170063_ok,t170064_ok,t170065_ok]
  decide +kernel
def t134884 : CertTree := (.dual 10000 [(1250,p 0xbae5a5054839841ca),(1250,p 0x5294)] [])
theorem t134884_ok : checkTreeNode 12 85 12 [1,3,6,11,7,8,0,5,0,0,2] [] [] t134884 = true := by
  decide +kernel
def t134883 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t134883_ok : checkTreeNode 12 85 12 [1,3,6,0,7,8,0,5,0,0,2] [11] [] t134883 = true := by
  decide +kernel
def t96651 : CertTree := (.branch false t134903 [(3,t134904),(4,t134905),(6,t134906),(9,t134907)])
theorem t96651_ok : checkTreeNode 12 85 11 [1,3,6,0,0,7,0,5,8,0,2] [] [] t96651 = true := by
  dsimp only [t96651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134903_ok,t134904_ok,t134905_ok,t134906_ok,t134907_ok]
  decide +kernel
def t96650 : CertTree := (.branch false t134898 [(3,t134899),(6,t134900),(8,t134901),(9,t134902)])
theorem t96650_ok : checkTreeNode 12 85 11 [1,3,6,0,8,7,0,5,0,0,2] [] [] t96650 = true := by
  dsimp only [t96650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134898_ok,t134899_ok,t134900_ok,t134901_ok,t134902_ok]
  decide +kernel
def t96649 : CertTree := (.branch false t134893 [(3,t134894),(5,t134895),(6,t134896),(9,t134897)])
theorem t96649_ok : checkTreeNode 12 85 11 [1,3,6,0,7,0,0,5,8,0,2] [] [] t96649 = true := by
  dsimp only [t96649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134893_ok,t134894_ok,t134895_ok,t134896_ok,t134897_ok]
  decide +kernel
def t96648 : CertTree := (.branch false t134888 [(3,t134889),(5,t134890),(8,t134891),(9,t134892)])
theorem t96648_ok : checkTreeNode 12 85 11 [1,3,6,0,7,0,8,5,0,0,2] [] [] t96648 = true := by
  dsimp only [t96648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134888_ok,t134889_ok,t134890_ok,t134891_ok,t134892_ok]
  decide +kernel
def t96647 : CertTree := (.branch false t134883 [(3,t134884),(6,t134885),(8,t134886),(9,t134887)])
theorem t96647_ok : checkTreeNode 12 85 11 [1,3,6,0,7,8,0,5,0,0,2] [] [] t96647 = true := by
  dsimp only [t96647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134883_ok,t134884_ok,t134885_ok,t134886_ok,t134887_ok]
  decide +kernel
def t59158 : CertTree := (.advance 0 3 t96651)
theorem t59158_ok : checkTreeNode 12 85 10 [1,3,6,0,0,7,0,5,8,0,2] [] [] t59158 = true := by
  dsimp only [t59158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96651_ok]
  decide +kernel
def t59157 : CertTree := (.advance 0 3 t96650)
theorem t59157_ok : checkTreeNode 12 85 10 [1,3,6,0,8,7,0,5,0,0,2] [] [] t59157 = true := by
  dsimp only [t59157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96650_ok]
  decide +kernel
def t59156 : CertTree := (.advance 0 3 t96649)
theorem t59156_ok : checkTreeNode 12 85 10 [1,3,6,0,7,0,0,5,8,0,2] [] [] t59156 = true := by
  dsimp only [t59156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96649_ok]
  decide +kernel
def t59155 : CertTree := (.advance 0 3 t96648)
theorem t59155_ok : checkTreeNode 12 85 10 [1,3,6,0,7,0,8,5,0,0,2] [] [] t59155 = true := by
  dsimp only [t59155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96648_ok]
  decide +kernel
def t59154 : CertTree := (.advance 0 3 t96647)
theorem t59154_ok : checkTreeNode 12 85 10 [1,3,6,0,7,8,0,5,0,0,2] [] [] t59154 = true := by
  dsimp only [t59154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96647_ok]
  decide +kernel
def t31350 : CertTree := (.conflictDup 0 3 9 11)
theorem t31350_ok : checkTreeNode 12 85 9 [1,3,6,0,0,7,0,5,0,8,2] [] [] t31350 = true := by
  decide +kernel
def t31349 : CertTree := (.advance 1 3 t59158)
theorem t31349_ok : checkTreeNode 12 85 9 [1,3,6,0,0,7,0,5,8,0,2] [] [] t31349 = true := by
  dsimp only [t31349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59158_ok]
  decide +kernel
def t31348 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t31348_ok : checkTreeNode 12 85 9 [1,3,6,0,0,7,8,5,0,0,2] [] [] t31348 = true := by
  decide +kernel
def t31347 : CertTree := (.advance 1 3 t59157)
theorem t31347_ok : checkTreeNode 12 85 9 [1,3,6,0,8,7,0,5,0,0,2] [] [] t31347 = true := by
  dsimp only [t31347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59157_ok]
  decide +kernel
def t31346 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t31346_ok : checkTreeNode 12 85 9 [1,3,6,8,0,7,0,5,0,0,2] [] [] t31346 = true := by
  decide +kernel
def t31345 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t31345_ok : checkTreeNode 12 85 9 [1,3,6,0,0,7,0,5,0,0,2] [8] [] t31345 = true := by
  decide +kernel
def t31344 : CertTree := (.conflictDup 0 3 9 11)
theorem t31344_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,0,5,0,8,2] [] [] t31344 = true := by
  decide +kernel
def t31343 : CertTree := (.advance 1 3 t59156)
theorem t31343_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,0,5,8,0,2] [] [] t31343 = true := by
  dsimp only [t31343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59156_ok]
  decide +kernel
def t31342 : CertTree := (.advance 1 3 t59155)
theorem t31342_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,8,5,0,0,2] [] [] t31342 = true := by
  dsimp only [t31342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59155_ok]
  decide +kernel
def t31341 : CertTree := (.advance 1 3 t59154)
theorem t31341_ok : checkTreeNode 12 85 9 [1,3,6,0,7,8,0,5,0,0,2] [] [] t31341 = true := by
  dsimp only [t31341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59154_ok]
  decide +kernel
def t31340 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t31340_ok : checkTreeNode 12 85 9 [1,3,6,8,7,0,0,5,0,0,2] [] [] t31340 = true := by
  decide +kernel
def t31339 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t31339_ok : checkTreeNode 12 85 9 [1,3,6,0,7,0,0,5,0,0,2] [8] [] t31339 = true := by
  decide +kernel
def t15630 : CertTree := (.conflictDup 1 3 9 11)
theorem t15630_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,0,5,0,7,2] [] [] t15630 = true := by
  decide +kernel
def t15629 : CertTree := (.dual 2 [(1,p 0x2d4a1e6962108),(1,p 0x1e6962108)] [])
theorem t15629_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,0,5,7,0,2] [] [] t15629 = true := by
  decide +kernel
def t15628 : CertTree := (.dual 1 [(1,p 0x5494a46962108)] [])
theorem t15628_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,7,5,0,0,2] [] [] t15628 = true := by
  decide +kernel
def t15627 : CertTree := (.branch false t31345 [(3,t31346),(4,t31347),(6,t31348),(8,t31349),(9,t31350)])
theorem t15627_ok : checkTreeNode 12 85 8 [1,3,6,0,0,7,0,5,0,0,2] [] [] t15627 = true := by
  dsimp only [t15627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31345_ok,t31346_ok,t31347_ok,t31348_ok,t31349_ok,t31350_ok]
  decide +kernel
def t15626 : CertTree := (.branch false t31339 [(3,t31340),(5,t31341),(6,t31342),(8,t31343),(9,t31344)])
theorem t15626_ok : checkTreeNode 12 85 8 [1,3,6,0,7,0,0,5,0,0,2] [] [] t15626 = true := by
  dsimp only [t15626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31339_ok,t31340_ok,t31341_ok,t31342_ok,t31343_ok,t31344_ok]
  decide +kernel
def t15625 : CertTree := (.dual 10000 [(833,p 0xbae5a504d13c62902946),(417,p 0xbae4a504513452902946),(417,p 0x5d725282279a2948),(416,p 0x1725292279a2948),(417,p 0x172529226962948)] [])
theorem t15625_ok : checkTreeNode 12 85 8 [1,3,6,7,0,0,0,5,0,0,2] [] [] t15625 = true := by
  decide +kernel
def t15624 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a278c41852082902),(1,p 0x5d72d282689e68a41842082102),(2,p 0x5d72d282289e68841842082102),(3,p 0x172d292279a2908),(1,p 0x2d4a1e6962108)] [])
theorem t15624_ok : checkTreeNode 12 85 8 [1,3,6,0,0,0,0,5,0,0,2] [7] [] t15624 = true := by
  decide +kernel
def t7234 : CertTree := (.branch false t15624 [(3,t15625),(4,t15626),(5,t15627),(6,t15628),(8,t15629),(9,t15630)])
theorem t7234_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,0,5,0,0,2] [] [] t7234 = true := by
  dsimp only [t7234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15624_ok,t15625_ok,t15626_ok,t15627_ok,t15628_ok,t15629_ok,t15630_ok]
  decide +kernel
end Pure12L85
