import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208695 : CertTree := (.conflictDup 4 6 7 9)
theorem t208695_ok : checkTreeNode 12 85 16 [1,7,0,6,4,13,5,15,2,9,3] [] [] t208695 = true := by
  decide +kernel
def t208694 : CertTree := (.conflictDup 1 3 4 7)
theorem t208694_ok : checkTreeNode 12 85 16 [1,7,15,6,4,13,5,0,2,9,3] [] [] t208694 = true := by
  decide +kernel
def t208693 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208693_ok : checkTreeNode 12 85 16 [1,7,0,6,4,13,5,0,2,9,3] [15] [] t208693 = true := by
  decide +kernel
def t203066 : CertTree := (.branch false t208693 [(2,t208694),(7,t208695)])
theorem t203066_ok : checkTreeNode 12 85 15 [1,7,0,6,4,13,5,0,2,9,3] [] [] t203066 = true := by
  dsimp only [t203066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208693_ok,t208694_ok,t208695_ok]
  decide +kernel
def t190069 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t190069_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,5,13,2,9,3] [] [] t190069 = true := by
  decide +kernel
def t190068 : CertTree := (.advance 8 11 t203066)
theorem t190068_ok : checkTreeNode 12 85 14 [1,7,0,6,4,13,5,0,2,9,3] [] [] t190068 = true := by
  dsimp only [t190068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203066_ok]
  decide +kernel
def t190067 : CertTree := (.dual 10 [(1,p 0x2e520e3c73143988),(1,p 0x1321071e398a)] [])
theorem t190067_ok : checkTreeNode 12 85 14 [1,7,13,6,4,0,5,0,2,9,3] [] [] t190067 = true := by
  decide +kernel
def t190066 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t190066_ok : checkTreeNode 12 85 14 [1,7,0,6,4,0,5,0,2,9,3] [13] [] t190066 = true := by
  decide +kernel
def t164101 : CertTree := (.branch false t190066 [(2,t190067),(5,t190068),(7,t190069)])
theorem t164101_ok : checkTreeNode 12 85 13 [1,7,0,6,4,0,5,0,2,9,3] [] [] t164101 = true := by
  dsimp only [t164101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190066_ok,t190067_ok,t190068_ok,t190069_ok]
  decide +kernel
def t164100 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t164100_ok : checkTreeNode 12 85 13 [1,6,9,0,4,0,5,12,2,8,3] [] [] t164100 = true := by
  decide +kernel
def t164099 : CertTree := (.conflictDup 0 3 4 6)
theorem t164099_ok : checkTreeNode 12 85 13 [1,6,9,0,4,12,5,0,2,8,3] [] [] t164099 = true := by
  decide +kernel
def t164098 : CertTree := (.conflictDup 0 3 3 5)
theorem t164098_ok : checkTreeNode 12 85 13 [1,6,9,12,4,0,5,0,2,8,3] [] [] t164098 = true := by
  decide +kernel
def t164097 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t164097_ok : checkTreeNode 12 85 13 [1,6,9,0,4,0,5,0,2,8,3] [12] [] t164097 = true := by
  decide +kernel
def t164096 : CertTree := (.conflictDup 1 3 8 11)
theorem t164096_ok : checkTreeNode 12 85 13 [1,6,11,0,4,5,0,8,2,12,3] [] [] t164096 = true := by
  decide +kernel
def t164095 : CertTree := (.conflictDup 1 3 5 7)
theorem t164095_ok : checkTreeNode 12 85 13 [1,6,11,0,4,5,12,8,2,0,3] [] [] t164095 = true := by
  decide +kernel
def t164094 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t164094_ok : checkTreeNode 12 85 13 [1,6,11,12,4,5,0,8,2,0,3] [] [] t164094 = true := by
  decide +kernel
def t164093 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t164093_ok : checkTreeNode 12 85 13 [1,6,11,0,4,5,0,8,2,0,3] [12] [] t164093 = true := by
  decide +kernel
def t126659 : CertTree := (.advance 9 11 t164101)
theorem t126659_ok : checkTreeNode 12 85 12 [1,7,0,6,4,0,5,0,2,9,3] [] [] t126659 = true := by
  dsimp only [t126659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164101_ok]
  decide +kernel
def t126658 : CertTree := (.branch false t164097 [(3,t164098),(5,t164099),(7,t164100)])
theorem t126658_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,5,0,2,8,3] [] [] t126658 = true := by
  dsimp only [t126658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164097_ok,t164098_ok,t164099_ok,t164100_ok]
  decide +kernel
def t126657 : CertTree := (.dual 5 [(1,p 0x131ce60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t126657_ok : checkTreeNode 12 85 12 [1,6,0,0,4,5,0,8,2,11,3] [] [] t126657 = true := by
  decide +kernel
def t126656 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t126656_ok : checkTreeNode 12 85 12 [1,6,0,0,4,5,11,8,2,0,3] [] [] t126656 = true := by
  decide +kernel
def t126655 : CertTree := (.dual 12 [(1,p 0xb96a48b520b92730939439c834618830c2)] [])
theorem t126655_ok : checkTreeNode 12 85 12 [1,6,0,11,4,5,0,8,2,0,3] [] [] t126655 = true := by
  decide +kernel
def t126654 : CertTree := (.branch false t164093 [(3,t164094),(6,t164095),(9,t164096)])
theorem t126654_ok : checkTreeNode 12 85 12 [1,6,11,0,4,5,0,8,2,0,3] [] [] t126654 = true := by
  dsimp only [t126654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164093_ok,t164094_ok,t164095_ok,t164096_ok]
  decide +kernel
def t126653 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t126653_ok : checkTreeNode 12 85 12 [1,6,0,0,4,5,0,8,2,0,3] [11] [] t126653 = true := by
  decide +kernel
def t126652 : CertTree := (.conflictDup 7 9 9 11)
theorem t126652_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,8,11,2,10,3] [] [] t126652 = true := by
  decide +kernel
def t126651 : CertTree := (.conflictDup 4 6 8 11)
theorem t126651_ok : checkTreeNode 12 85 12 [1,6,0,5,4,11,8,0,2,10,3] [] [] t126651 = true := by
  decide +kernel
def t126650 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t126650_ok : checkTreeNode 12 85 12 [1,6,11,5,4,0,8,0,2,10,3] [] [] t126650 = true := by
  decide +kernel
def t126649 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126649_ok : checkTreeNode 12 85 12 [1,6,0,5,4,0,8,0,2,10,3] [11] [] t126649 = true := by
  decide +kernel
def t89820 : CertTree := (.advance 8 10 t126659)
theorem t89820_ok : checkTreeNode 12 85 11 [1,7,0,6,4,0,5,0,2,9,3] [] [] t89820 = true := by
  dsimp only [t89820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126659_ok]
  decide +kernel
def t89819 : CertTree := (.advance 9 11 t126658)
theorem t89819_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,5,0,2,8,3] [] [] t89819 = true := by
  dsimp only [t89819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126658_ok]
  decide +kernel
def t89818 : CertTree := (.branch false t126653 [(2,t126654),(3,t126655),(6,t126656),(9,t126657)])
theorem t89818_ok : checkTreeNode 12 85 11 [1,6,0,0,4,5,0,8,2,0,3] [] [] t89818 = true := by
  dsimp only [t89818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126653_ok,t126654_ok,t126655_ok,t126656_ok,t126657_ok]
  decide +kernel
def t89817 : CertTree := (.branch false t126649 [(2,t126650),(5,t126651),(7,t126652)])
theorem t89817_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,8,0,2,10,3] [] [] t89817 = true := by
  dsimp only [t89817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126649_ok,t126650_ok,t126651_ok,t126652_ok]
  decide +kernel
def t89816 : CertTree := (.dual 20 [(1,p 0xb96a48b5205a8e4c931439882c518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(1,p 0x5cb5245a903c6314318824318818c2)] [])
theorem t89816_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,8,10,2,0,3] [] [] t89816 = true := by
  decide +kernel
def t89815 : CertTree := (.dual 10003 [(769,p 0x5cb524b968389418420a34518828c2),(257,p 0x172d492e4a0e2c518828c2)] [])
theorem t89815_ok : checkTreeNode 12 85 11 [1,6,0,5,4,10,8,0,2,0,3] [] [] t89815 = true := by
  decide +kernel
def t89814 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t89814_ok : checkTreeNode 12 85 11 [1,6,10,5,4,0,8,0,2,0,3] [] [] t89814 = true := by
  decide +kernel
def t89813 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t89813_ok : checkTreeNode 12 85 11 [1,6,0,5,4,0,8,0,2,0,3] [10] [] t89813 = true := by
  decide +kernel
def t54059 : CertTree := (.advance 3 5 t89820)
theorem t54059_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,5,0,2,9,3] [] [] t54059 = true := by
  dsimp only [t54059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89820_ok]
  decide +kernel
def t54058 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t54058_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,5,9,2,0,3] [] [] t54058 = true := by
  decide +kernel
def t54057 : CertTree := (.dual 9998 [(526,p 0xb96a4972d0716830a4144a083c718838c2),(263,p 0x172d49264a0e2c318818c2),(790,p 0x5cb52418c6)] [])
theorem t54057_ok : checkTreeNode 12 85 10 [1,7,0,6,4,9,5,0,2,0,3] [] [] t54057 = true := by
  decide +kernel
def t54056 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t54056_ok : checkTreeNode 12 85 10 [1,7,9,6,4,0,5,0,2,0,3] [] [] t54056 = true := by
  decide +kernel
def t54055 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t54055_ok : checkTreeNode 12 85 10 [1,7,0,6,4,0,5,0,2,0,3] [9] [] t54055 = true := by
  decide +kernel
def t54054 : CertTree := (.conflictDup 7 9 9 11)
theorem t54054_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,5,9,2,8,3] [] [] t54054 = true := by
  decide +kernel
def t54053 : CertTree := (.conflictDup 4 6 8 11)
theorem t54053_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,5,0,2,8,3] [] [] t54053 = true := by
  decide +kernel
def t54052 : CertTree := (.conflictDup 3 5 8 11)
theorem t54052_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,5,0,2,8,3] [] [] t54052 = true := by
  decide +kernel
def t54051 : CertTree := (.advance 8 10 t89819)
theorem t54051_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,5,0,2,8,3] [] [] t54051 = true := by
  dsimp only [t54051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89819_ok]
  decide +kernel
def t54050 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t54050_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,5,0,2,8,3] [9] [] t54050 = true := by
  decide +kernel
def t54049 : CertTree := (.conflictDup 4 6 9 11)
theorem t54049_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,5,0,2,9,3] [] [] t54049 = true := by
  decide +kernel
def t54048 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t54048_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,5,9,2,0,3] [] [] t54048 = true := by
  decide +kernel
def t54047 : CertTree := (.conflictDup 3 5 5 7)
theorem t54047_ok : checkTreeNode 12 85 10 [1,6,0,9,4,8,5,0,2,0,3] [] [] t54047 = true := by
  decide +kernel
def t54046 : CertTree := (.dual 10007 [(313,p 0xb96a4972d0712830941478e41862083102),(625,p 0xb96a4932507162106),(1250,p 0xb96a4932107162106)] [])
theorem t54046_ok : checkTreeNode 12 85 10 [1,6,9,0,4,8,5,0,2,0,3] [] [] t54046 = true := by
  decide +kernel
def t54045 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t54045_ok : checkTreeNode 12 85 10 [1,6,0,0,4,8,5,0,2,0,3] [9] [] t54045 = true := by
  decide +kernel
def t54044 : CertTree := (.conflictDup 3 5 9 11)
theorem t54044_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,5,0,2,9,3] [] [] t54044 = true := by
  decide +kernel
def t54043 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2),(370,p 0x2e5292)] [])
theorem t54043_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,5,9,2,0,3] [] [] t54043 = true := by
  decide +kernel
def t54042 : CertTree := (.dual 9998 [(526,p 0xb96a4972d0716830a4144a083c718838c2),(263,p 0x172d49264a0e2c318818c2),(790,p 0x5cb52418c6)] [])
theorem t54042_ok : checkTreeNode 12 85 10 [1,6,0,8,4,9,5,0,2,0,3] [] [] t54042 = true := by
  decide +kernel
def t54041 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t54041_ok : checkTreeNode 12 85 10 [1,6,9,8,4,0,5,0,2,0,3] [] [] t54041 = true := by
  decide +kernel
def t54040 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t54040_ok : checkTreeNode 12 85 10 [1,6,0,8,4,0,5,0,2,0,3] [9] [] t54040 = true := by
  decide +kernel
def t54039 : CertTree := (.conflictDup 1 3 8 11)
theorem t54039_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,5,0,2,9,3] [] [] t54039 = true := by
  decide +kernel
def t54038 : CertTree := (.conflictDup 1 3 6 8)
theorem t54038_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,5,9,2,0,3] [] [] t54038 = true := by
  decide +kernel
def t54037 : CertTree := (.conflictDup 1 3 5 7)
theorem t54037_ok : checkTreeNode 12 85 10 [1,6,8,0,4,9,5,0,2,0,3] [] [] t54037 = true := by
  decide +kernel
def t54036 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t54036_ok : checkTreeNode 12 85 10 [1,6,8,9,4,0,5,0,2,0,3] [] [] t54036 = true := by
  decide +kernel
def t54035 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t54035_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,5,0,2,0,3] [9] [] t54035 = true := by
  decide +kernel
def t54034 : CertTree := (.advance 7 9 t89818)
theorem t54034_ok : checkTreeNode 12 85 10 [1,6,0,0,4,5,0,8,2,0,3] [] [] t54034 = true := by
  dsimp only [t54034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89818_ok]
  decide +kernel
def t54033 : CertTree := (.branch false t89813 [(2,t89814),(5,t89815),(7,t89816),(9,t89817)])
theorem t54033_ok : checkTreeNode 12 85 10 [1,6,0,5,4,0,8,0,2,0,3] [] [] t54033 = true := by
  dsimp only [t54033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89813_ok,t89814_ok,t89815_ok,t89816_ok,t89817_ok]
  decide +kernel
def t54032 : CertTree := (.conflictDup 0 3 9 11)
theorem t54032_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,8,0,2,9,3] [] [] t54032 = true := by
  decide +kernel
def t54031 : CertTree := (.conflictDup 1 3 7 9)
theorem t54031_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,8,9,2,0,3] [] [] t54031 = true := by
  decide +kernel
def t54030 : CertTree := (.dual 10007 [(313,p 0xb96a4972d0712830941478e41862083102),(625,p 0xb96a4932507162106),(1250,p 0xb96a4932107162106)] [])
theorem t54030_ok : checkTreeNode 12 85 10 [1,6,5,0,4,9,8,0,2,0,3] [] [] t54030 = true := by
  decide +kernel
def t54029 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t54029_ok : checkTreeNode 12 85 10 [1,6,5,9,4,0,8,0,2,0,3] [] [] t54029 = true := by
  decide +kernel
def t54028 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t54028_ok : checkTreeNode 12 85 10 [1,6,5,0,4,0,8,0,2,0,3] [9] [] t54028 = true := by
  decide +kernel
def t28797 : CertTree := (.branch false t54055 [(2,t54056),(5,t54057),(7,t54058),(9,t54059)])
theorem t28797_ok : checkTreeNode 12 85 9 [1,7,0,6,4,0,5,0,2,0,3] [] [] t28797 = true := by
  dsimp only [t28797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54055_ok,t54056_ok,t54057_ok,t54058_ok,t54059_ok]
  decide +kernel
def t28796 : CertTree := (.branch false t54050 [(2,t54051),(3,t54052),(5,t54053),(7,t54054)])
theorem t28796_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,5,0,2,8,3] [] [] t28796 = true := by
  dsimp only [t28796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54050_ok,t54051_ok,t54052_ok,t54053_ok,t54054_ok]
  decide +kernel
def t28795 : CertTree := (.dual 10000 [(476,p 0x172d4916a40b51ca92628f2c518828c2),(476,p 0x172d4916a40b51c98e628d2c518828c2),(477,p 0x5cb52478c628b1c318818c2)] [])
theorem t28795_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,5,8,2,0,3] [] [] t28795 = true := by
  decide +kernel
def t28794 : CertTree := (.branch false t54045 [(2,t54046),(3,t54047),(7,t54048),(9,t54049)])
theorem t28794_ok : checkTreeNode 12 85 9 [1,6,0,0,4,8,5,0,2,0,3] [] [] t28794 = true := by
  dsimp only [t28794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54045_ok,t54046_ok,t54047_ok,t54048_ok,t54049_ok]
  decide +kernel
def t28793 : CertTree := (.branch false t54040 [(2,t54041),(5,t54042),(7,t54043),(9,t54044)])
theorem t28793_ok : checkTreeNode 12 85 9 [1,6,0,8,4,0,5,0,2,0,3] [] [] t28793 = true := by
  dsimp only [t28793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54040_ok,t54041_ok,t54042_ok,t54043_ok,t54044_ok]
  decide +kernel
def t28792 : CertTree := (.branch false t54035 [(3,t54036),(5,t54037),(7,t54038),(9,t54039)])
theorem t28792_ok : checkTreeNode 12 85 9 [1,6,8,0,4,0,5,0,2,0,3] [] [] t28792 = true := by
  dsimp only [t28792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54035_ok,t54036_ok,t54037_ok,t54038_ok,t54039_ok]
  decide +kernel
def t28791 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28791_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,5,0,2,0,3] [8] [] t28791 = true := by
  decide +kernel
def t28790 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t28790_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,0,2,8,3] [] [] t28790 = true := by
  decide +kernel
def t28789 : CertTree := (.advance 4 6 t54034)
theorem t28789_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,8,2,0,3] [] [] t28789 = true := by
  dsimp only [t28789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54034_ok]
  decide +kernel
def t28788 : CertTree := (.dual 10002 [(244,p 0x172d492e5a0e290612828f3c618830c2),(244,p 0x172d492e5a0e250612828f34518828c2),(488,p 0x5cb524992838d1c318818c2),(487,p 0x172d4912840d1c318818c2),(488,p 0x172d4912840b1c318818c2)] [])
theorem t28788_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,8,0,2,0,3] [] [] t28788 = true := by
  decide +kernel
def t28787 : CertTree := (.dual 9997 [(123,p 0x172d492eb94730939449c834618830c2),(741,p 0x172d492e992730739439c834518828c2),(1111,p 0xb96a4933c739818c6)] [])
theorem t28787_ok : checkTreeNode 12 85 9 [1,6,0,8,4,5,0,0,2,0,3] [] [] t28787 = true := by
  decide +kernel
def t28786 : CertTree := (.dual 10004 [(667,p 0x172d492ea92730939478c41862083102),(1333,p 0xb96a4933c73982108)] [])
theorem t28786_ok : checkTreeNode 12 85 9 [1,6,8,0,4,5,0,0,2,0,3] [] [] t28786 = true := by
  decide +kernel
def t28785 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t28785_ok : checkTreeNode 12 85 9 [1,6,0,0,4,5,0,0,2,0,3] [8] [] t28785 = true := by
  decide +kernel
def t28784 : CertTree := (.dual 9 [(1,p 0x5d33c731439882c518828c2),(3,p 0x89e318c)] [])
theorem t28784_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,0,0,2,8,3] [] [] t28784 = true := by
  decide +kernel
def t28783 : CertTree := (.dual 10003 [(556,p 0x172d4916a4174c9314398834518828c2),(555,p 0x172d4916a4133c731431882c418820c2),(556,p 0xb96a48f34631418c6)] [])
theorem t28783_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,0,8,2,0,3] [] [] t28783 = true := by
  decide +kernel
def t28782 : CertTree := (.advance 3 5 t54033)
theorem t28782_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,8,0,2,0,3] [] [] t28782 = true := by
  dsimp only [t28782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54033_ok]
  decide +kernel
def t28781 : CertTree := (.dual 9997 [(123,p 0x172d492eb94730939449c834618830c2),(741,p 0x172d492e992730739439c834518828c2),(1111,p 0xb96a4933c739818c6)] [])
theorem t28781_ok : checkTreeNode 12 85 9 [1,6,0,5,4,8,0,0,2,0,3] [] [] t28781 = true := by
  decide +kernel
def t28780 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28780_ok : checkTreeNode 12 85 9 [1,6,8,5,4,0,0,0,2,0,3] [] [] t28780 = true := by
  decide +kernel
def t28779 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t28779_ok : checkTreeNode 12 85 9 [1,6,0,5,4,0,0,0,2,0,3] [8] [] t28779 = true := by
  decide +kernel
def t28778 : CertTree := (.conflictDup 1 3 9 11)
theorem t28778_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,0,0,2,8,3] [] [] t28778 = true := by
  decide +kernel
def t28777 : CertTree := (.dual 10000 [(714,p 0x172d4916a4174c931468c41852082902),(238,p 0x172d4916a41344731468a41852082902),(715,p 0xb96a48f3463142108)] [])
theorem t28777_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,0,8,2,0,3] [] [] t28777 = true := by
  decide +kernel
def t28776 : CertTree := (.branch false t54028 [(3,t54029),(5,t54030),(7,t54031),(9,t54032)])
theorem t28776_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,8,0,2,0,3] [] [] t28776 = true := by
  dsimp only [t28776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54028_ok,t54029_ok,t54030_ok,t54031_ok,t54032_ok]
  decide +kernel
def t28775 : CertTree := (.conflictDup 0 3 4 6)
theorem t28775_ok : checkTreeNode 12 85 9 [1,6,5,0,4,8,0,0,2,0,3] [] [] t28775 = true := by
  decide +kernel
def t28774 : CertTree := (.conflictDup 0 3 3 5)
theorem t28774_ok : checkTreeNode 12 85 9 [1,6,5,8,4,0,0,0,2,0,3] [] [] t28774 = true := by
  decide +kernel
def t28773 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t28773_ok : checkTreeNode 12 85 9 [1,6,5,0,4,0,0,0,2,0,3] [8] [] t28773 = true := by
  decide +kernel
def t14528 : CertTree := (.conflictDup 7 9 9 11)
theorem t14528_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,5,7,2,6,3] [] [] t14528 = true := by
  decide +kernel
def t14527 : CertTree := (.conflictDup 4 6 8 11)
theorem t14527_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,5,0,2,6,3] [] [] t14527 = true := by
  decide +kernel
def t14526 : CertTree := (.conflictDup 3 5 8 11)
theorem t14526_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,5,0,2,6,3] [] [] t14526 = true := by
  decide +kernel
def t14525 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t14525_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,5,0,2,6,3] [] [] t14525 = true := by
  decide +kernel
def t14524 : CertTree := (.conflictDup 0 2 8 10)
theorem t14524_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,5,0,2,6,3] [] [] t14524 = true := by
  decide +kernel
def t14523 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t14523_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,5,0,2,6,3] [7] [] t14523 = true := by
  decide +kernel
def t14522 : CertTree := (.conflictDup 3 5 9 11)
theorem t14522_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,5,0,2,7,3] [] [] t14522 = true := by
  decide +kernel
def t14521 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c99062873106962882),(1,p 0xb96a48b52088e62863105922082),(2,p 0xb96a48b52088e62863104922082),(3,p 0x2e5a923c631438e1882),(1,p 0x5a9418c60a1082)] [])
theorem t14521_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,5,7,2,0,3] [] [] t14521 = true := by
  decide +kernel
def t14520 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d0616828941079e3882),(1250,p 0x2e5a9244841c38e1882)] [])
theorem t14520_ok : checkTreeNode 12 85 8 [1,0,0,6,4,7,5,0,2,0,3] [] [] t14520 = true := by
  decide +kernel
def t14519 : CertTree := (.dual 10003 [(93,p 0x172d492e5a0e4c9314398818c3162882),(561,p 0x172d492e5a0e4c8314398818c3162882),(94,p 0xb96a4972d0726418a1cc4162882),(327,p 0x172d4912840f1cc50e1882),(514,p 0x172d4912840d18c50e1882),(93,p 0xb96a48d18c50a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t14519_ok : checkTreeNode 12 85 8 [1,0,7,6,4,0,5,0,2,0,3] [] [] t14519 = true := by
  decide +kernel
def t14518 : CertTree := (.advance 0 2 t28797)
theorem t14518_ok : checkTreeNode 12 85 8 [1,7,0,6,4,0,5,0,2,0,3] [] [] t14518 = true := by
  dsimp only [t14518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28797_ok]
  decide +kernel
def t14517 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t14517_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,5,0,2,0,3] [7] [] t14517 = true := by
  decide +kernel
def t14516 : CertTree := (.branch false t28791 [(2,t28792),(3,t28793),(5,t28794),(7,t28795),(9,t28796)])
theorem t14516_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,5,0,2,0,3] [] [] t14516 = true := by
  dsimp only [t14516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28791_ok,t28792_ok,t28793_ok,t28794_ok,t28795_ok,t28796_ok]
  decide +kernel
def t14515 : CertTree := (.conflictDup 4 6 8 10)
theorem t14515_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,0,2,7,3] [] [] t14515 = true := by
  decide +kernel
def t14514 : CertTree := (.conflictDup 4 6 7 9)
theorem t14514_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,7,2,0,3] [] [] t14514 = true := by
  decide +kernel
def t14513 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14513_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,7,0,2,0,3] [] [] t14513 = true := by
  decide +kernel
def t14512 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t14512_ok : checkTreeNode 12 85 8 [1,0,6,7,4,5,0,0,2,0,3] [] [] t14512 = true := by
  decide +kernel
def t14511 : CertTree := (.dual 10004 [(667,p 0x172d492ea92730939478c41862083102),(1333,p 0xb96a4933c73982108)] [])
theorem t14511_ok : checkTreeNode 12 85 8 [1,7,6,0,4,5,0,0,2,0,3] [] [] t14511 = true := by
  decide +kernel
def t14510 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t14510_ok : checkTreeNode 12 85 8 [1,0,6,0,4,5,0,0,2,0,3] [7] [] t14510 = true := by
  decide +kernel
def t14509 : CertTree := (.branch false t28785 [(2,t28786),(3,t28787),(6,t28788),(7,t28789),(9,t28790)])
theorem t14509_ok : checkTreeNode 12 85 8 [1,6,0,0,4,5,0,0,2,0,3] [] [] t14509 = true := by
  dsimp only [t14509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28785_ok,t28786_ok,t28787_ok,t28788_ok,t28789_ok,t28790_ok]
  decide +kernel
def t14508 : CertTree := (.branch false t28779 [(2,t28780),(5,t28781),(6,t28782),(7,t28783),(9,t28784)])
theorem t14508_ok : checkTreeNode 12 85 8 [1,6,0,5,4,0,0,0,2,0,3] [] [] t14508 = true := by
  dsimp only [t14508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28779_ok,t28780_ok,t28781_ok,t28782_ok,t28783_ok,t28784_ok]
  decide +kernel
def t14507 : CertTree := (.conflictDup 4 6 9 11)
theorem t14507_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,0,2,7,3] [] [] t14507 = true := by
  decide +kernel
def t14506 : CertTree := (.dual 16 [(2,p 0x172d4916a41324e610728d1883122082),(1,p 0x172d490e1882)] [])
theorem t14506_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,7,2,0,3] [] [] t14506 = true := by
  decide +kernel
def t14505 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14505_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,7,0,2,0,3] [] [] t14505 = true := by
  decide +kernel
def t14504 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t14504_ok : checkTreeNode 12 85 8 [1,0,5,7,4,6,0,0,2,0,3] [] [] t14504 = true := by
  decide +kernel
def t14503 : CertTree := (.dual 10004 [(667,p 0x172d492ea92730939478c41862083102),(1333,p 0xb96a4933c73982108)] [])
theorem t14503_ok : checkTreeNode 12 85 8 [1,7,5,0,4,6,0,0,2,0,3] [] [] t14503 = true := by
  decide +kernel
def t14502 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t14502_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,0,2,0,3] [7] [] t14502 = true := by
  decide +kernel
def t14501 : CertTree := (.branch false t28773 [(3,t28774),(5,t28775),(6,t28776),(7,t28777),(9,t28778)])
theorem t14501_ok : checkTreeNode 12 85 8 [1,6,5,0,4,0,0,0,2,0,3] [] [] t14501 = true := by
  dsimp only [t14501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28773_ok,t28774_ok,t28775_ok,t28776_ok,t28777_ok,t28778_ok]
  decide +kernel
def t6771 : CertTree := (.branch false t14523 [(1,t14524),(2,t14525),(3,t14526),(5,t14527),(7,t14528)])
theorem t6771_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,5,0,2,6,3] [] [] t6771 = true := by
  dsimp only [t6771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14523_ok,t14524_ok,t14525_ok,t14526_ok,t14527_ok,t14528_ok]
  decide +kernel
def t6770 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39320c51e6962882),(1,p 0x172d4916a4111cc51a5922082),(2,p 0x172d4916a4111cc51a4922082),(3,p 0xb96a48f18c51638e1882),(1,p 0xb528318c10840a1082)] [])
theorem t6770_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,5,6,2,0,3] [] [] t6770 = true := by
  decide +kernel
def t6769 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t6769_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,5,0,2,0,3] [] [] t6769 = true := by
  decide +kernel
def t6768 : CertTree := (.branch false t14517 [(1,t14518),(2,t14519),(5,t14520),(7,t14521),(9,t14522)])
theorem t6768_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,5,0,2,0,3] [] [] t6768 = true := by
  dsimp only [t6768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14517_ok,t14518_ok,t14519_ok,t14520_ok,t14521_ok,t14522_ok]
  decide +kernel
def t6767 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6767_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,5,0,2,0,3] [] [] t6767 = true := by
  decide +kernel
def t6766 : CertTree := (.advance 0 2 t14516)
theorem t6766_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,5,0,2,0,3] [] [] t6766 = true := by
  dsimp only [t6766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14516_ok]
  decide +kernel
def t6765 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6765_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,5,0,2,0,3] [6] [] t6765 = true := by
  decide +kernel
def t6764 : CertTree := (.conflictDup 4 6 9 11)
theorem t6764_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,0,2,6,3] [] [] t6764 = true := by
  decide +kernel
def t6763 : CertTree := (.dual 10003 [(824,p 0x2e5a922d482a49cc24e51a6962882),(176,p 0x2e5a922d482649cc1ce51a48e1882),(265,p 0x5cb5245a901ce71638e1882),(264,p 0x5cb5245a901ce71638a1082)] [])
theorem t6763_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,6,2,0,3] [] [] t6763 = true := by
  decide +kernel
def t6762 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t6762_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,6,0,2,0,3] [] [] t6762 = true := by
  decide +kernel
def t6761 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t6761_ok : checkTreeNode 12 85 7 [1,0,0,6,4,5,0,0,2,0,3] [] [] t6761 = true := by
  decide +kernel
def t6760 : CertTree := (.branch false t14510 [(1,t14511),(3,t14512),(6,t14513),(7,t14514),(9,t14515)])
theorem t6760_ok : checkTreeNode 12 85 7 [1,0,6,0,4,5,0,0,2,0,3] [] [] t6760 = true := by
  dsimp only [t6760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14510_ok,t14511_ok,t14512_ok,t14513_ok,t14514_ok,t14515_ok]
  decide +kernel
def t6759 : CertTree := (.advance 0 2 t14509)
theorem t6759_ok : checkTreeNode 12 85 7 [1,6,0,0,4,5,0,0,2,0,3] [] [] t6759 = true := by
  dsimp only [t6759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14509_ok]
  decide +kernel
def t6758 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t6758_ok : checkTreeNode 12 85 7 [1,0,0,0,4,5,0,0,2,0,3] [6] [] t6758 = true := by
  decide +kernel
def t6757 : CertTree := (.conflictDup 3 5 9 11)
theorem t6757_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,0,0,2,6,3] [] [] t6757 = true := by
  decide +kernel
def t6756 : CertTree := (.dual 10002 [(531,p 0x2e5a922d482e99062873106962882),(439,p 0x2e5a922d482688e62873106962882),(151,p 0x2e5a9229481e68c628631048a1082),(19,p 0x5cb52479a318a18c40a1082),(34,p 0x5ca52479a318a18c40a1082),(351,p 0xb94a48f18c60a1082),(215,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t6756_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,0,6,2,0,3] [] [] t6756 = true := by
  decide +kernel
def t6755 : CertTree := (.dual 10002 [(351,p 0x2e5a925cb41c99062873106962882),(526,p 0x2e5a925cb41c98e62873106962882),(176,p 0x2e5a9254941c78e62873105922082),(701,p 0x2e529218c60a1082)] [])
theorem t6755_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,6,0,2,0,3] [] [] t6755 = true := by
  decide +kernel
def t6754 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t6754_ok : checkTreeNode 12 85 7 [1,0,0,5,4,6,0,0,2,0,3] [] [] t6754 = true := by
  decide +kernel
def t6753 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t6753_ok : checkTreeNode 12 85 7 [1,0,6,5,4,0,0,0,2,0,3] [] [] t6753 = true := by
  decide +kernel
def t6752 : CertTree := (.advance 0 2 t14508)
theorem t6752_ok : checkTreeNode 12 85 7 [1,6,0,5,4,0,0,0,2,0,3] [] [] t6752 = true := by
  dsimp only [t6752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14508_ok]
  decide +kernel
def t6751 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873106962882),(1,p 0x5cb524ba688e62863105922082),(2,p 0x5cb524ba288e62863104922082),(3,p 0x2e5a924513c631438e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t6751_ok : checkTreeNode 12 85 7 [1,0,0,5,4,0,0,0,2,0,3] [6] [] t6751 = true := by
  decide +kernel
def t6750 : CertTree := (.dual 10000 [(526,p 0xba678e628d14830e1882),(658,p 0xba678e628b14830e1882),(263,p 0xa9e78e628b14830e1882),(527,p 0x99e78e628b14830e1882),(263,p 0x99e78c628b14830e1882),(263,p 0x2679e318a14840e1882)] [])
theorem t6750_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,0,2,6,3] [] [] t6750 = true := by
  decide +kernel
def t6749 : CertTree := (.dual 10002 [(347,p 0x2e5a922d482e992628d1883162882),(925,p 0x2e5a922d482688e628d1483122082),(57,p 0xb96a48a52099e318a10840e1882),(87,p 0x5cb52452903cd18c50e1882),(231,p 0x2e52923cd18c50e1882),(87,p 0x2e52923cd18c50a1082)] [])
theorem t6749_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,6,2,0,3] [] [] t6749 = true := by
  decide +kernel
def t6748 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6748_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,6,0,2,0,3] [] [] t6748 = true := by
  decide +kernel
def t6747 : CertTree := (.branch false t14502 [(1,t14503),(3,t14504),(6,t14505),(7,t14506),(9,t14507)])
theorem t6747_ok : checkTreeNode 12 85 7 [1,0,5,0,4,6,0,0,2,0,3] [] [] t6747 = true := by
  dsimp only [t6747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14502_ok,t14503_ok,t14504_ok,t14505_ok,t14506_ok,t14507_ok]
  decide +kernel
def t6746 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t6746_ok : checkTreeNode 12 85 7 [1,0,5,6,4,0,0,0,2,0,3] [] [] t6746 = true := by
  decide +kernel
def t6745 : CertTree := (.advance 0 2 t14501)
theorem t6745_ok : checkTreeNode 12 85 7 [1,6,5,0,4,0,0,0,2,0,3] [] [] t6745 = true := by
  dsimp only [t6745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14501_ok]
  decide +kernel
def t6744 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t6744_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,0,2,0,3] [6] [] t6744 = true := by
  decide +kernel
def t2547 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e6962882),(1,p 0xb96a4974c839879a5922082),(2,p 0xb96a49744839879a4922082),(3,p 0xb96a49144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t2547_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,0,2,0,3] [5] [] t2547 = true := by
  decide +kernel
def t2546 : CertTree := (.dual 10002 [(1667,p 0x174cf1cc51a58e1882),(833,p 0x3cd18c51238a1082),(833,p 0x1ce71238a1082)] [])
theorem t2546_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,0,2,5,3] [] [] t2546 = true := by
  decide +kernel
def t2545 : CertTree := (.dual 10002 [(612,p 0x5cb5245a905d324c51a6962882),(204,p 0x5cb5245a9055324c51a6962882),(613,p 0x5cb5245a9044d18c51a38e1882)] [])
theorem t2545_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,5,2,0,3] [] [] t2545 = true := by
  decide +kernel
def t2544 : CertTree := (.branch false t6765 [(1,t6766),(2,t6767),(3,t6768),(5,t6769),(7,t6770),(9,t6771)])
theorem t2544_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,5,0,2,0,3] [] [] t2544 = true := by
  dsimp only [t2544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6765_ok,t6766_ok,t6767_ok,t6768_ok,t6769_ok,t6770_ok,t6771_ok]
  decide +kernel
def t2543 : CertTree := (.branch false t6758 [(1,t6759),(2,t6760),(3,t6761),(6,t6762),(7,t6763),(9,t6764)])
theorem t2543_ok : checkTreeNode 12 85 6 [1,0,0,0,4,5,0,0,2,0,3] [] [] t2543 = true := by
  dsimp only [t2543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6758_ok,t6759_ok,t6760_ok,t6761_ok,t6762_ok,t6763_ok,t6764_ok]
  decide +kernel
def t2542 : CertTree := (.branch false t6751 [(1,t6752),(2,t6753),(5,t6754),(6,t6755),(7,t6756),(9,t6757)])
theorem t2542_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,0,0,2,0,3] [] [] t2542 = true := by
  dsimp only [t2542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6751_ok,t6752_ok,t6753_ok,t6754_ok,t6755_ok,t6756_ok,t6757_ok]
  decide +kernel
def t2541 : CertTree := (.branch false t6744 [(1,t6745),(3,t6746),(5,t6747),(6,t6748),(7,t6749),(9,t6750)])
theorem t2541_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,0,0,2,0,3] [] [] t2541 = true := by
  dsimp only [t2541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6744_ok,t6745_ok,t6746_ok,t6747_ok,t6748_ok,t6749_ok,t6750_ok]
  decide +kernel
end Pure12L85
