import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t161127 : CertTree := (.conflictDup 0 3 9 11)
theorem t161127_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,0,7,4,12,3] [] [] t161127 = true := by
  decide +kernel
def t161126 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t161126_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,12,7,4,0,3] [] [] t161126 = true := by
  decide +kernel
def t161125 : CertTree := (.conflictDup 1 3 3 5)
theorem t161125_ok : checkTreeNode 12 85 13 [1,5,9,12,2,8,0,7,4,0,3] [] [] t161125 = true := by
  decide +kernel
def t161124 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t161124_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,0,7,4,0,3] [12] [] t161124 = true := by
  decide +kernel
def t122890 : CertTree := (.branch false t161124 [(3,t161125),(6,t161126),(9,t161127)])
theorem t122890_ok : checkTreeNode 12 85 12 [1,5,9,0,2,8,0,7,4,0,3] [] [] t122890 = true := by
  dsimp only [t122890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161124_ok,t161125_ok,t161126_ok,t161127_ok]
  decide +kernel
def t122889 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t122889_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,7,11,4,9,3] [] [] t122889 = true := by
  decide +kernel
def t122888 : CertTree := (.conflictDup 4 6 8 10)
theorem t122888_ok : checkTreeNode 12 85 12 [1,5,0,8,2,11,7,0,4,9,3] [] [] t122888 = true := by
  decide +kernel
def t122887 : CertTree := (.conflictDup 1 3 8 11)
theorem t122887_ok : checkTreeNode 12 85 12 [1,5,11,8,2,0,7,0,4,9,3] [] [] t122887 = true := by
  decide +kernel
def t122886 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122886_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,7,0,4,9,3] [11] [] t122886 = true := by
  decide +kernel
def t122885 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t122885_ok : checkTreeNode 12 85 12 [1,5,0,0,2,7,11,8,4,10,3] [] [] t122885 = true := by
  decide +kernel
def t122884 : CertTree := (.conflictDup 3 5 9 11)
theorem t122884_ok : checkTreeNode 12 85 12 [1,5,0,11,2,7,0,8,4,10,3] [] [] t122884 = true := by
  decide +kernel
def t122883 : CertTree := (.conflictDup 0 3 8 11)
theorem t122883_ok : checkTreeNode 12 85 12 [1,5,11,0,2,7,0,8,4,10,3] [] [] t122883 = true := by
  decide +kernel
def t122882 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122882_ok : checkTreeNode 12 85 12 [1,5,0,0,2,7,0,8,4,10,3] [11] [] t122882 = true := by
  decide +kernel
def t122881 : CertTree := (.conflictDup 1 3 8 10)
theorem t122881_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,0,8,4,11,3] [] [] t122881 = true := by
  decide +kernel
def t122880 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t122880_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,11,8,4,0,3] [] [] t122880 = true := by
  decide +kernel
def t122879 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t122879_ok : checkTreeNode 12 85 12 [1,5,10,11,2,7,0,8,4,0,3] [] [] t122879 = true := by
  decide +kernel
def t122878 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t122878_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,0,8,4,0,3] [11] [] t122878 = true := by
  decide +kernel
def t122877 : CertTree := (.dual 10 [(1,p 0x4c8314398834518828c2)] [])
theorem t122877_ok : checkTreeNode 12 85 12 [1,5,0,7,2,0,8,11,4,10,3] [] [] t122877 = true := by
  decide +kernel
def t122876 : CertTree := (.conflictDup 4 6 9 11)
theorem t122876_ok : checkTreeNode 12 85 12 [1,5,0,7,2,11,8,0,4,10,3] [] [] t122876 = true := by
  decide +kernel
def t122875 : CertTree := (.conflictDup 0 3 8 11)
theorem t122875_ok : checkTreeNode 12 85 12 [1,5,11,7,2,0,8,0,4,10,3] [] [] t122875 = true := by
  decide +kernel
def t122874 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122874_ok : checkTreeNode 12 85 12 [1,5,0,7,2,0,8,0,4,10,3] [11] [] t122874 = true := by
  decide +kernel
def t85872 : CertTree := (.advance 7 9 t122890)
theorem t85872_ok : checkTreeNode 12 85 11 [1,5,9,0,2,8,0,7,4,0,3] [] [] t85872 = true := by
  dsimp only [t85872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122890_ok]
  decide +kernel
def t85871 : CertTree := (.branch false t122886 [(2,t122887),(5,t122888),(7,t122889)])
theorem t85871_ok : checkTreeNode 12 85 11 [1,5,0,8,2,0,7,0,4,9,3] [] [] t85871 = true := by
  dsimp only [t85871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122886_ok,t122887_ok,t122888_ok,t122889_ok]
  decide +kernel
def t85870 : CertTree := (.branch false t122882 [(2,t122883),(3,t122884),(6,t122885)])
theorem t85870_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,0,8,4,10,3] [] [] t85870 = true := by
  dsimp only [t85870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122882_ok,t122883_ok,t122884_ok,t122885_ok]
  decide +kernel
def t85869 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t85869_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,10,8,4,0,3] [] [] t85869 = true := by
  decide +kernel
def t85868 : CertTree := (.conflictDup 3 5 7 9)
theorem t85868_ok : checkTreeNode 12 85 11 [1,5,0,10,2,7,0,8,4,0,3] [] [] t85868 = true := by
  decide +kernel
def t85867 : CertTree := (.branch false t122878 [(3,t122879),(6,t122880),(9,t122881)])
theorem t85867_ok : checkTreeNode 12 85 11 [1,5,10,0,2,7,0,8,4,0,3] [] [] t85867 = true := by
  dsimp only [t85867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122878_ok,t122879_ok,t122880_ok,t122881_ok]
  decide +kernel
def t85866 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t85866_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,0,8,4,0,3] [10] [] t85866 = true := by
  decide +kernel
def t85865 : CertTree := (.conflictDup 1 3 9 11)
theorem t85865_ok : checkTreeNode 12 85 11 [1,5,8,0,2,7,0,0,4,10,3] [] [] t85865 = true := by
  decide +kernel
def t85864 : CertTree := (.conflictDup 0 3 7 9)
theorem t85864_ok : checkTreeNode 12 85 11 [1,5,8,0,2,7,0,10,4,0,3] [] [] t85864 = true := by
  decide +kernel
def t85863 : CertTree := (.dual 9998 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(526,p 0xb96a4894202908)] [])
theorem t85863_ok : checkTreeNode 12 85 11 [1,5,8,0,2,7,10,0,4,0,3] [] [] t85863 = true := by
  decide +kernel
def t85862 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t85862_ok : checkTreeNode 12 85 11 [1,5,8,10,2,7,0,0,4,0,3] [] [] t85862 = true := by
  decide +kernel
def t85861 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t85861_ok : checkTreeNode 12 85 11 [1,5,8,0,2,7,0,0,4,0,3] [10] [] t85861 = true := by
  decide +kernel
def t85860 : CertTree := (.branch false t122874 [(2,t122875),(5,t122876),(7,t122877)])
theorem t85860_ok : checkTreeNode 12 85 11 [1,5,0,7,2,0,8,0,4,10,3] [] [] t85860 = true := by
  dsimp only [t85860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122874_ok,t122875_ok,t122876_ok,t122877_ok]
  decide +kernel
def t85859 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t85859_ok : checkTreeNode 12 85 11 [1,5,0,7,2,0,8,10,4,0,3] [] [] t85859 = true := by
  decide +kernel
def t85858 : CertTree := (.dual 34 [(2,p 0xb96a4972d07128309414420834618830c2),(1,p 0x2e5a925c941c4a0c34518828c2)] [])
theorem t85858_ok : checkTreeNode 12 85 11 [1,5,0,7,2,10,8,0,4,0,3] [] [] t85858 = true := by
  decide +kernel
def t85857 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t85857_ok : checkTreeNode 12 85 11 [1,5,10,7,2,0,8,0,4,0,3] [] [] t85857 = true := by
  decide +kernel
def t85856 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t85856_ok : checkTreeNode 12 85 11 [1,5,0,7,2,0,8,0,4,0,3] [10] [] t85856 = true := by
  decide +kernel
def t50046 : CertTree := (.conflictDup 0 3 9 11)
theorem t50046_ok : checkTreeNode 12 85 10 [1,6,5,0,2,0,8,0,4,9,3] [] [] t50046 = true := by
  decide +kernel
def t50045 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t50045_ok : checkTreeNode 12 85 10 [1,6,5,0,2,0,8,9,4,0,3] [] [] t50045 = true := by
  decide +kernel
def t50044 : CertTree := (.conflictDup 1 3 4 6)
theorem t50044_ok : checkTreeNode 12 85 10 [1,6,5,0,2,9,8,0,4,0,3] [] [] t50044 = true := by
  decide +kernel
def t50043 : CertTree := (.conflictDup 1 3 3 5)
theorem t50043_ok : checkTreeNode 12 85 10 [1,6,5,9,2,0,8,0,4,0,3] [] [] t50043 = true := by
  decide +kernel
def t50042 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t50042_ok : checkTreeNode 12 85 10 [1,6,5,0,2,0,8,0,4,0,3] [9] [] t50042 = true := by
  decide +kernel
def t50041 : CertTree := (.conflictDup 0 3 9 11)
theorem t50041_ok : checkTreeNode 12 85 10 [1,6,5,0,2,8,0,0,4,9,3] [] [] t50041 = true := by
  decide +kernel
def t50040 : CertTree := (.dual 10 [(1,p 0xb96a48b520a92730939468c41852082902),(3,p 0x5294)] [])
theorem t50040_ok : checkTreeNode 12 85 10 [1,6,5,0,2,8,0,9,4,0,3] [] [] t50040 = true := by
  decide +kernel
def t50039 : CertTree := (.dual 10005 [(462,p 0xb96a497290712830941478e41862083102),(153,p 0xb96a4932107162106),(1385,p 0x2e5a924c841c2908),(154,p 0xb96a4894202908)] [])
theorem t50039_ok : checkTreeNode 12 85 10 [1,6,5,0,2,8,9,0,4,0,3] [] [] t50039 = true := by
  decide +kernel
def t50038 : CertTree := (.conflictDup 1 3 3 5)
theorem t50038_ok : checkTreeNode 12 85 10 [1,6,5,9,2,8,0,0,4,0,3] [] [] t50038 = true := by
  decide +kernel
def t50037 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t50037_ok : checkTreeNode 12 85 10 [1,6,5,0,2,8,0,0,4,0,3] [9] [] t50037 = true := by
  decide +kernel
def t50036 : CertTree := (.dual 10000 [(588,p 0x78c628d2c318818c2),(588,p 0x78c628b1c318818c2),(1177,p 0x68c628b1c318818c2),(1765,p 0xd18c51618c6)] [])
theorem t50036_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,9,4,7,3] [] [] t50036 = true := by
  decide +kernel
def t50035 : CertTree := (.conflictDup 4 6 8 10)
theorem t50035_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,8,0,4,7,3] [] [] t50035 = true := by
  decide +kernel
def t50034 : CertTree := (.conflictDup 3 5 8 10)
theorem t50034_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,8,0,4,7,3] [] [] t50034 = true := by
  decide +kernel
def t50033 : CertTree := (.conflictDup 1 3 8 11)
theorem t50033_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,8,0,4,7,3] [] [] t50033 = true := by
  decide +kernel
def t50032 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t50032_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,8,0,4,7,3] [9] [] t50032 = true := by
  decide +kernel
def t50031 : CertTree := (.dual 2 [(1,p 0x1ce71618c6),(1,p 0x739c18c6)] [])
theorem t50031_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,7,4,9,3] [] [] t50031 = true := by
  decide +kernel
def t50030 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t50030_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,9,7,4,0,3] [] [] t50030 = true := by
  decide +kernel
def t50029 : CertTree := (.conflictDup 3 5 7 9)
theorem t50029_ok : checkTreeNode 12 85 10 [1,5,0,9,2,8,0,7,4,0,3] [] [] t50029 = true := by
  decide +kernel
def t50028 : CertTree := (.advance 4 6 t85872)
theorem t50028_ok : checkTreeNode 12 85 10 [1,5,9,0,2,8,0,7,4,0,3] [] [] t50028 = true := by
  dsimp only [t50028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85872_ok]
  decide +kernel
def t50027 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t50027_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,7,4,0,3] [9] [] t50027 = true := by
  decide +kernel
def t50026 : CertTree := (.dual 2 [(1,p 0xf34631418c6),(1,p 0x739c18c6)] [])
theorem t50026_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,7,4,9,3] [] [] t50026 = true := by
  decide +kernel
def t50025 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t50025_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,9,7,4,0,3] [] [] t50025 = true := by
  decide +kernel
def t50024 : CertTree := (.conflictDup 4 6 7 9)
theorem t50024_ok : checkTreeNode 12 85 10 [1,5,0,8,2,9,0,7,4,0,3] [] [] t50024 = true := by
  decide +kernel
def t50023 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t50023_ok : checkTreeNode 12 85 10 [1,5,9,8,2,0,0,7,4,0,3] [] [] t50023 = true := by
  decide +kernel
def t50022 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t50022_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,7,4,0,3] [9] [] t50022 = true := by
  decide +kernel
def t50021 : CertTree := (.conflictDup 1 3 8 10)
theorem t50021_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,7,4,9,3] [] [] t50021 = true := by
  decide +kernel
def t50020 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t50020_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,9,7,4,0,3] [] [] t50020 = true := by
  decide +kernel
def t50019 : CertTree := (.conflictDup 4 6 7 9)
theorem t50019_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,0,7,4,0,3] [] [] t50019 = true := by
  decide +kernel
def t50018 : CertTree := (.conflictDup 3 5 7 9)
theorem t50018_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,0,7,4,0,3] [] [] t50018 = true := by
  decide +kernel
def t50017 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t50017_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,7,4,0,3] [9] [] t50017 = true := by
  decide +kernel
def t50016 : CertTree := (.dual 10000 [(588,p 0x78c628d2c318818c2),(588,p 0x78c628b1c318818c2),(1177,p 0x68c628b1c318818c2),(1765,p 0xd18c51618c6)] [])
theorem t50016_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,7,9,4,8,3] [] [] t50016 = true := by
  decide +kernel
def t50015 : CertTree := (.conflictDup 4 6 9 11)
theorem t50015_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,7,0,4,8,3] [] [] t50015 = true := by
  decide +kernel
def t50014 : CertTree := (.conflictDup 3 5 9 11)
theorem t50014_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,7,0,4,8,3] [] [] t50014 = true := by
  decide +kernel
def t50013 : CertTree := (.conflictDup 0 3 8 11)
theorem t50013_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,7,0,4,8,3] [] [] t50013 = true := by
  decide +kernel
def t50012 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t50012_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,7,0,4,8,3] [9] [] t50012 = true := by
  decide +kernel
def t50011 : CertTree := (.advance 3 5 t85871)
theorem t50011_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,7,0,4,9,3] [] [] t50011 = true := by
  dsimp only [t50011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85871_ok]
  decide +kernel
def t50010 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t50010_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,7,9,4,0,3] [] [] t50010 = true := by
  decide +kernel
def t50009 : CertTree := (.dual 33 [(1,p 0xb96a4972d071483094144a083c618830c2),(2,p 0x2e5a925ca41c4a0c34518828c2),(10,p 0x5294)] [])
theorem t50009_ok : checkTreeNode 12 85 10 [1,5,0,8,2,9,7,0,4,0,3] [] [] t50009 = true := by
  decide +kernel
def t50008 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t50008_ok : checkTreeNode 12 85 10 [1,5,9,8,2,0,7,0,4,0,3] [] [] t50008 = true := by
  decide +kernel
def t50007 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t50007_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,7,0,4,0,3] [9] [] t50007 = true := by
  decide +kernel
def t50006 : CertTree := (.conflictDup 1 3 8 10)
theorem t50006_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,7,0,4,9,3] [] [] t50006 = true := by
  decide +kernel
def t50005 : CertTree := (.conflictDup 1 3 7 9)
theorem t50005_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,7,9,4,0,3] [] [] t50005 = true := by
  decide +kernel
def t50004 : CertTree := (.dual 10005 [(462,p 0xb96a497290712830941478e41862083102),(153,p 0xb96a4932107162106),(1385,p 0x2e5a924c841c2908),(154,p 0xb96a4894202908)] [])
theorem t50004_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,7,0,4,0,3] [] [] t50004 = true := by
  decide +kernel
def t50003 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t50003_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,7,0,4,0,3] [] [] t50003 = true := by
  decide +kernel
def t50002 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t50002_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,7,0,4,0,3] [9] [] t50002 = true := by
  decide +kernel
def t50001 : CertTree := (.branch false t85866 [(2,t85867),(3,t85868),(6,t85869),(9,t85870)])
theorem t50001_ok : checkTreeNode 12 85 10 [1,5,0,0,2,7,0,8,4,0,3] [] [] t50001 = true := by
  dsimp only [t50001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85866_ok,t85867_ok,t85868_ok,t85869_ok,t85870_ok]
  decide +kernel
def t50000 : CertTree := (.branch false t85861 [(3,t85862),(6,t85863),(7,t85864),(9,t85865)])
theorem t50000_ok : checkTreeNode 12 85 10 [1,5,8,0,2,7,0,0,4,0,3] [] [] t50000 = true := by
  dsimp only [t50000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85861_ok,t85862_ok,t85863_ok,t85864_ok,t85865_ok]
  decide +kernel
def t49999 : CertTree := (.branch false t85856 [(2,t85857),(5,t85858),(7,t85859),(9,t85860)])
theorem t49999_ok : checkTreeNode 12 85 10 [1,5,0,7,2,0,8,0,4,0,3] [] [] t49999 = true := by
  dsimp only [t49999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85856_ok,t85857_ok,t85858_ok,t85859_ok,t85860_ok]
  decide +kernel
def t49998 : CertTree := (.conflictDup 1 3 9 11)
theorem t49998_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,8,0,4,9,3] [] [] t49998 = true := by
  decide +kernel
def t49997 : CertTree := (.conflictDup 0 3 7 9)
theorem t49997_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,8,9,4,0,3] [] [] t49997 = true := by
  decide +kernel
def t49996 : CertTree := (.dual 10005 [(462,p 0xb96a497290712830941478e41862083102),(153,p 0xb96a4932107162106),(1385,p 0x2e5a924c841c2908),(154,p 0xb96a4894202908)] [])
theorem t49996_ok : checkTreeNode 12 85 10 [1,5,7,0,2,9,8,0,4,0,3] [] [] t49996 = true := by
  decide +kernel
def t49995 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49995_ok : checkTreeNode 12 85 10 [1,5,7,9,2,0,8,0,4,0,3] [] [] t49995 = true := by
  decide +kernel
def t49994 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49994_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,8,0,4,0,3] [9] [] t49994 = true := by
  decide +kernel
def t49993 : CertTree := (.conflictDup 1 3 9 11)
theorem t49993_ok : checkTreeNode 12 85 10 [1,5,7,0,2,8,0,0,4,9,3] [] [] t49993 = true := by
  decide +kernel
def t49992 : CertTree := (.conflictDup 0 3 7 9)
theorem t49992_ok : checkTreeNode 12 85 10 [1,5,7,0,2,8,0,9,4,0,3] [] [] t49992 = true := by
  decide +kernel
def t49991 : CertTree := (.dual 10002 [(484,p 0xb96a4972d0712830941478e41862083102),(1290,p 0x2e5a924c841c2908),(323,p 0xb94a4884202908)] [])
theorem t49991_ok : checkTreeNode 12 85 10 [1,5,7,0,2,8,9,0,4,0,3] [] [] t49991 = true := by
  decide +kernel
def t49990 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t49990_ok : checkTreeNode 12 85 10 [1,5,7,9,2,8,0,0,4,0,3] [] [] t49990 = true := by
  decide +kernel
def t49989 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t49989_ok : checkTreeNode 12 85 10 [1,5,7,0,2,8,0,0,4,0,3] [9] [] t49989 = true := by
  decide +kernel
def t25988 : CertTree := (.dual 9998 [(161,p 0x5d72ce614728f1c831a3082),(1129,p 0x5d11ce60e728d14830e1882),(54,p 0x4cf1ce60e728d14830e1882),(914,p 0x133c739839ca14840e1882)] [])
theorem t25988_ok : checkTreeNode 12 85 9 [1,0,6,0,2,5,0,0,4,8,3] [] [] t25988 = true := by
  decide +kernel
def t25987 : CertTree := (.dual 10002 [(403,p 0x172d4916a41324e612728d1883162882),(726,p 0x172d4916a41320e610728d18830e1882),(323,p 0x172d4916a4111ce60e728d14830e1882),(1290,p 0x294a0a1082)] [])
theorem t25987_ok : checkTreeNode 12 85 9 [1,0,6,0,2,5,0,8,4,0,3] [] [] t25987 = true := by
  decide +kernel
def t25986 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t25986_ok : checkTreeNode 12 85 9 [1,0,6,0,2,5,8,0,4,0,3] [] [] t25986 = true := by
  decide +kernel
def t25985 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t25985_ok : checkTreeNode 12 85 9 [1,0,6,8,2,5,0,0,4,0,3] [] [] t25985 = true := by
  decide +kernel
def t25984 : CertTree := (.dual 10000 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0x172d492678e73073942908),(1176,p 0xa5284210)] [])
theorem t25984_ok : checkTreeNode 12 85 9 [1,8,6,0,2,5,0,0,4,0,3] [] [] t25984 = true := by
  decide +kernel
def t25983 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t25983_ok : checkTreeNode 12 85 9 [1,0,6,0,2,5,0,0,4,0,3] [8] [] t25983 = true := by
  decide +kernel
def t25982 : CertTree := (.conflictDup 1 3 9 11)
theorem t25982_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,0,0,4,8,3] [] [] t25982 = true := by
  decide +kernel
def t25981 : CertTree := (.conflictDup 0 3 7 9)
theorem t25981_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,0,8,4,0,3] [] [] t25981 = true := by
  decide +kernel
def t25980 : CertTree := (.branch false t50042 [(3,t50043),(5,t50044),(7,t50045),(9,t50046)])
theorem t25980_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,8,0,4,0,3] [] [] t25980 = true := by
  dsimp only [t25980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50042_ok,t50043_ok,t50044_ok,t50045_ok,t50046_ok]
  decide +kernel
def t25979 : CertTree := (.branch false t50037 [(3,t50038),(6,t50039),(7,t50040),(9,t50041)])
theorem t25979_ok : checkTreeNode 12 85 9 [1,6,5,0,2,8,0,0,4,0,3] [] [] t25979 = true := by
  dsimp only [t25979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50037_ok,t50038_ok,t50039_ok,t50040_ok,t50041_ok]
  decide +kernel
def t25978 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t25978_ok : checkTreeNode 12 85 9 [1,6,5,8,2,0,0,0,4,0,3] [] [] t25978 = true := by
  decide +kernel
def t25977 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t25977_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,0,0,4,0,3] [8] [] t25977 = true := by
  decide +kernel
def t25976 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t25976_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,8,4,7,3] [] [] t25976 = true := by
  decide +kernel
def t25975 : CertTree := (.branch false t50032 [(2,t50033),(3,t50034),(5,t50035),(7,t50036)])
theorem t25975_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,8,0,4,7,3] [] [] t25975 = true := by
  dsimp only [t25975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50032_ok,t50033_ok,t50034_ok,t50035_ok,t50036_ok]
  decide +kernel
def t25974 : CertTree := (.conflictDup 4 6 9 11)
theorem t25974_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,0,0,4,7,3] [] [] t25974 = true := by
  decide +kernel
def t25973 : CertTree := (.conflictDup 3 5 9 11)
theorem t25973_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,0,0,4,7,3] [] [] t25973 = true := by
  decide +kernel
def t25972 : CertTree := (.conflictDup 0 3 8 11)
theorem t25972_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,0,0,4,7,3] [] [] t25972 = true := by
  decide +kernel
def t25971 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25971_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,0,4,7,3] [8] [] t25971 = true := by
  decide +kernel
def t25970 : CertTree := (.conflictDup 7 9 9 11)
theorem t25970_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,7,4,8,3] [] [] t25970 = true := by
  decide +kernel
def t25969 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25969_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,8,7,4,0,3] [] [] t25969 = true := by
  decide +kernel
def t25968 : CertTree := (.branch false t50027 [(2,t50028),(3,t50029),(6,t50030),(9,t50031)])
theorem t25968_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,0,7,4,0,3] [] [] t25968 = true := by
  dsimp only [t25968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50027_ok,t50028_ok,t50029_ok,t50030_ok,t50031_ok]
  decide +kernel
def t25967 : CertTree := (.branch false t50022 [(2,t50023),(5,t50024),(6,t50025),(9,t50026)])
theorem t25967_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,0,7,4,0,3] [] [] t25967 = true := by
  dsimp only [t25967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50022_ok,t50023_ok,t50024_ok,t50025_ok,t50026_ok]
  decide +kernel
def t25966 : CertTree := (.branch false t50017 [(3,t50018),(5,t50019),(6,t50020),(9,t50021)])
theorem t25966_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,0,7,4,0,3] [] [] t25966 = true := by
  dsimp only [t25966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50017_ok,t50018_ok,t50019_ok,t50020_ok,t50021_ok]
  decide +kernel
def t25965 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t25965_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,7,4,0,3] [8] [] t25965 = true := by
  decide +kernel
def t25964 : CertTree := (.branch false t50012 [(2,t50013),(3,t50014),(5,t50015),(7,t50016)])
theorem t25964_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,7,0,4,8,3] [] [] t25964 = true := by
  dsimp only [t25964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50012_ok,t50013_ok,t50014_ok,t50015_ok,t50016_ok]
  decide +kernel
def t25963 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25963_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,7,8,4,0,3] [] [] t25963 = true := by
  decide +kernel
def t25962 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t25962_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,7,0,4,0,3] [] [] t25962 = true := by
  decide +kernel
def t25961 : CertTree := (.branch false t50007 [(2,t50008),(5,t50009),(7,t50010),(9,t50011)])
theorem t25961_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,7,0,4,0,3] [] [] t25961 = true := by
  dsimp only [t25961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50007_ok,t50008_ok,t50009_ok,t50010_ok,t50011_ok]
  decide +kernel
def t25960 : CertTree := (.branch false t50002 [(3,t50003),(5,t50004),(7,t50005),(9,t50006)])
theorem t25960_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,7,0,4,0,3] [] [] t25960 = true := by
  dsimp only [t25960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50002_ok,t50003_ok,t50004_ok,t50005_ok,t50006_ok]
  decide +kernel
def t25959 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25959_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,7,0,4,0,3] [8] [] t25959 = true := by
  decide +kernel
def t25958 : CertTree := (.dual 10000 [(1538,p 0x5511ce60e728d1c318818c2),(770,p 0x4cf1ce60e728d1c318818c2),(769,p 0x98e738b1c318818c2),(769,p 0x111ce71618c6)] [])
theorem t25958_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,0,4,8,3] [] [] t25958 = true := by
  decide +kernel
def t25957 : CertTree := (.advance 4 6 t50001)
theorem t25957_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,8,4,0,3] [] [] t25957 = true := by
  dsimp only [t25957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50001_ok]
  decide +kernel
def t25956 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t25956_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,8,0,4,0,3] [] [] t25956 = true := by
  decide +kernel
def t25955 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t25955_ok : checkTreeNode 12 85 9 [1,5,0,8,2,7,0,0,4,0,3] [] [] t25955 = true := by
  decide +kernel
def t25954 : CertTree := (.advance 4 6 t50000)
theorem t25954_ok : checkTreeNode 12 85 9 [1,5,8,0,2,7,0,0,4,0,3] [] [] t25954 = true := by
  dsimp only [t25954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50000_ok]
  decide +kernel
def t25953 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t25953_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,0,4,0,3] [8] [] t25953 = true := by
  decide +kernel
def t25952 : CertTree := (.dual 9998 [(833,p 0x5d33c731439882c518828c2),(2500,p 0x4cf34631418c6),(2500,p 0x39ce)] [])
theorem t25952_ok : checkTreeNode 12 85 9 [1,5,0,7,2,0,0,0,4,8,3] [] [] t25952 = true := by
  decide +kernel
def t25951 : CertTree := (.dual 10003 [(565,p 0x172d4916a4174c9314398834518828c2),(80,p 0x172d4916a4174c831439882c518828c2),(323,p 0x172d4916a4133c731431882c518828c2),(726,p 0xb96a48f34631418c6)] [])
theorem t25951_ok : checkTreeNode 12 85 9 [1,5,0,7,2,0,0,8,4,0,3] [] [] t25951 = true := by
  decide +kernel
def t25950 : CertTree := (.advance 3 5 t49999)
theorem t25950_ok : checkTreeNode 12 85 9 [1,5,0,7,2,0,8,0,4,0,3] [] [] t25950 = true := by
  dsimp only [t25950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49999_ok]
  decide +kernel
def t25949 : CertTree := (.dual 10 [(1,p 0x172d492e990730839439c834518828c2),(2,p 0x2d4a2239ce)] [])
theorem t25949_ok : checkTreeNode 12 85 9 [1,5,0,7,2,8,0,0,4,0,3] [] [] t25949 = true := by
  decide +kernel
def t25948 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t25948_ok : checkTreeNode 12 85 9 [1,5,8,7,2,0,0,0,4,0,3] [] [] t25948 = true := by
  decide +kernel
def t25947 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t25947_ok : checkTreeNode 12 85 9 [1,5,0,7,2,0,0,0,4,0,3] [8] [] t25947 = true := by
  decide +kernel
def t25946 : CertTree := (.conflictDup 1 3 8 10)
theorem t25946_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,0,0,4,8,3] [] [] t25946 = true := by
  decide +kernel
def t25945 : CertTree := (.conflictDup 1 3 7 9)
theorem t25945_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,0,8,4,0,3] [] [] t25945 = true := by
  decide +kernel
def t25944 : CertTree := (.branch false t49994 [(3,t49995),(5,t49996),(7,t49997),(9,t49998)])
theorem t25944_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,8,0,4,0,3] [] [] t25944 = true := by
  dsimp only [t25944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49994_ok,t49995_ok,t49996_ok,t49997_ok,t49998_ok]
  decide +kernel
def t25943 : CertTree := (.branch false t49989 [(3,t49990),(6,t49991),(7,t49992),(9,t49993)])
theorem t25943_ok : checkTreeNode 12 85 9 [1,5,7,0,2,8,0,0,4,0,3] [] [] t25943 = true := by
  dsimp only [t25943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49989_ok,t49990_ok,t49991_ok,t49992_ok,t49993_ok]
  decide +kernel
def t25942 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t25942_ok : checkTreeNode 12 85 9 [1,5,7,8,2,0,0,0,4,0,3] [] [] t25942 = true := by
  decide +kernel
def t25941 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t25941_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,0,0,4,0,3] [8] [] t25941 = true := by
  decide +kernel
def t12799 : CertTree := (.branch false t25983 [(1,t25984),(3,t25985),(6,t25986),(7,t25987),(9,t25988)])
theorem t12799_ok : checkTreeNode 12 85 8 [1,0,6,0,2,5,0,0,4,0,3] [] [] t12799 = true := by
  dsimp only [t12799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25983_ok,t25984_ok,t25985_ok,t25986_ok,t25987_ok,t25988_ok]
  decide +kernel
def t12798 : CertTree := (.dual 4 [(1,p 0x5511ce60e728b14830e1882)] [])
theorem t12798_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,0,0,4,7,3] [] [] t12798 = true := by
  decide +kernel
def t12797 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t12797_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,0,7,4,0,3] [] [] t12797 = true := by
  decide +kernel
def t12796 : CertTree := (.dual 10006 [(556,p 0x172d492e5a0e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t12796_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,7,0,4,0,3] [] [] t12796 = true := by
  decide +kernel
def t12795 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t12795_ok : checkTreeNode 12 85 8 [1,0,5,7,2,6,0,0,4,0,3] [] [] t12795 = true := by
  decide +kernel
def t12794 : CertTree := (.conflictDup 0 2 4 6)
theorem t12794_ok : checkTreeNode 12 85 8 [1,7,5,0,2,6,0,0,4,0,3] [] [] t12794 = true := by
  decide +kernel
def t12793 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t12793_ok : checkTreeNode 12 85 8 [1,0,5,0,2,6,0,0,4,0,3] [7] [] t12793 = true := by
  decide +kernel
def t12792 : CertTree := (.branch false t25977 [(3,t25978),(5,t25979),(6,t25980),(7,t25981),(9,t25982)])
theorem t12792_ok : checkTreeNode 12 85 8 [1,6,5,0,2,0,0,0,4,0,3] [] [] t12792 = true := by
  dsimp only [t12792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25977_ok,t25978_ok,t25979_ok,t25980_ok,t25981_ok,t25982_ok]
  decide +kernel
def t12791 : CertTree := (.branch false t25971 [(2,t25972),(3,t25973),(5,t25974),(6,t25975),(7,t25976)])
theorem t12791_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,0,4,7,3] [] [] t12791 = true := by
  dsimp only [t12791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25971_ok,t25972_ok,t25973_ok,t25974_ok,t25975_ok,t25976_ok]
  decide +kernel
def t12790 : CertTree := (.branch false t25965 [(2,t25966),(3,t25967),(5,t25968),(6,t25969),(9,t25970)])
theorem t12790_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,7,4,0,3] [] [] t12790 = true := by
  dsimp only [t12790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25965_ok,t25966_ok,t25967_ok,t25968_ok,t25969_ok,t25970_ok]
  decide +kernel
def t12789 : CertTree := (.branch false t25959 [(2,t25960),(3,t25961),(5,t25962),(7,t25963),(9,t25964)])
theorem t12789_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,7,0,4,0,3] [] [] t12789 = true := by
  dsimp only [t12789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25959_ok,t25960_ok,t25961_ok,t25962_ok,t25963_ok,t25964_ok]
  decide +kernel
def t12788 : CertTree := (.branch false t25953 [(2,t25954),(3,t25955),(6,t25956),(7,t25957),(9,t25958)])
theorem t12788_ok : checkTreeNode 12 85 8 [1,5,0,0,2,7,0,0,4,0,3] [] [] t12788 = true := by
  dsimp only [t12788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25953_ok,t25954_ok,t25955_ok,t25956_ok,t25957_ok,t25958_ok]
  decide +kernel
def t12787 : CertTree := (.branch false t25947 [(2,t25948),(5,t25949),(6,t25950),(7,t25951),(9,t25952)])
theorem t12787_ok : checkTreeNode 12 85 8 [1,5,0,7,2,0,0,0,4,0,3] [] [] t12787 = true := by
  dsimp only [t12787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25947_ok,t25948_ok,t25949_ok,t25950_ok,t25951_ok,t25952_ok]
  decide +kernel
def t12786 : CertTree := (.branch false t25941 [(3,t25942),(5,t25943),(6,t25944),(7,t25945),(9,t25946)])
theorem t12786_ok : checkTreeNode 12 85 8 [1,5,7,0,2,0,0,0,4,0,3] [] [] t12786 = true := by
  dsimp only [t12786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25941_ok,t25942_ok,t25943_ok,t25944_ok,t25945_ok,t25946_ok]
  decide +kernel
def t12785 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t12785_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,0,4,0,3] [7] [] t12785 = true := by
  decide +kernel
def t5529 : CertTree := (.dual 10001 [(110,p 0xbae59cc2ce52279a3082),(769,p 0xba239cc1ce51a58e1882),(275,p 0xa9e39cc1ce51a58e1882),(384,p 0xa9e39cc1ce51a38e1882),(330,p 0xa9e39cc1ce51638e1882),(275,p 0x99e39cc1ce51638e1882),(384,p 0x99e39cc1ce51638a1082)] [])
theorem t5529_ok : checkTreeNode 12 85 7 [1,0,0,0,2,5,0,0,4,6,3] [] [] t5529 = true := by
  decide +kernel
def t5528 : CertTree := (.dual 9998 [(312,p 0x2e5a922d482e59cc2ce52269a3082),(469,p 0x2e5a922d482649cc24e51a6962882),(469,p 0x5cb52452901ce71638a1082),(1094,p 0xa52838a1082)] [])
theorem t5528_ok : checkTreeNode 12 85 7 [1,0,0,0,2,5,0,6,4,0,3] [] [] t5528 = true := by
  decide +kernel
def t5527 : CertTree := (.dual 9999 [(392,p 0x2e5a925cb41c5a0c25052279e3882),(294,p 0x2e5a925cb41c5a0c25051e6922082),(687,p 0x1729491238a1082),(1078,p 0xa52838a1082)] [])
theorem t5527_ok : checkTreeNode 12 85 7 [1,0,0,0,2,5,6,0,4,0,3] [] [] t5527 = true := by
  decide +kernel
def t5526 : CertTree := (.dual 10005 [(347,p 0x2e5a925d72ce612728739069a3082),(209,p 0x2e5a925d324e612728739069a3082),(833,p 0x172d492a78e730739438e1882),(278,p 0xb96a4933c739838e1882)] [])
theorem t5526_ok : checkTreeNode 12 85 7 [1,0,0,6,2,5,0,0,4,0,3] [] [] t5526 = true := by
  decide +kernel
def t5525 : CertTree := (.advance 4 6 t12799)
theorem t5525_ok : checkTreeNode 12 85 7 [1,0,6,0,2,5,0,0,4,0,3] [] [] t5525 = true := by
  dsimp only [t5525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12799_ok]
  decide +kernel
def t5524 : CertTree := (.conflictDup 0 2 4 6)
theorem t5524_ok : checkTreeNode 12 85 7 [1,6,0,0,2,5,0,0,4,0,3] [] [] t5524 = true := by
  decide +kernel
def t5523 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t5523_ok : checkTreeNode 12 85 7 [1,0,0,0,2,5,0,0,4,0,3] [6] [] t5523 = true := by
  decide +kernel
def t5522 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t5522_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,0,4,6,3] [] [] t5522 = true := by
  decide +kernel
def t5521 : CertTree := (.dual 10003 [(179,p 0x2e5a922d482e992628d1883162882),(535,p 0x2e5a922d4826992628d1883162882),(715,p 0x2e5a922d482678c628b14830e1882),(357,p 0x2e52923cd18c50e1882)] [])
theorem t5521_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,6,4,0,3] [] [] t5521 = true := by
  decide +kernel
def t5520 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5520_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,6,0,4,0,3] [] [] t5520 = true := by
  decide +kernel
def t5519 : CertTree := (.branch false t12793 [(1,t12794),(3,t12795),(6,t12796),(7,t12797),(9,t12798)])
theorem t5519_ok : checkTreeNode 12 85 7 [1,0,5,0,2,6,0,0,4,0,3] [] [] t5519 = true := by
  dsimp only [t5519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12793_ok,t12794_ok,t12795_ok,t12796_ok,t12797_ok,t12798_ok]
  decide +kernel
def t5518 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398818c3162882),(1,p 0x172d492e9a2398a18c4122082),(2,p 0x172d492e8a2398a18c4122082),(3,p 0xb96a49144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t5518_ok : checkTreeNode 12 85 7 [1,0,5,6,2,0,0,0,4,0,3] [] [] t5518 = true := by
  decide +kernel
def t5517 : CertTree := (.advance 0 2 t12792)
theorem t5517_ok : checkTreeNode 12 85 7 [1,6,5,0,2,0,0,0,4,0,3] [] [] t5517 = true := by
  dsimp only [t5517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12792_ok]
  decide +kernel
def t5516 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f1883162882),(1,p 0x5cb524ba688e628d1483122082),(2,p 0x5cb524ba288e628d1083122082),(3,p 0x172d492289e318a14840e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t5516_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,0,4,0,3] [6] [] t5516 = true := by
  decide +kernel
def t5515 : CertTree := (.branch false t12785 [(2,t12786),(3,t12787),(5,t12788),(6,t12789),(7,t12790),(9,t12791)])
theorem t5515_ok : checkTreeNode 12 85 7 [1,5,0,0,2,0,0,0,4,0,3] [] [] t5515 = true := by
  dsimp only [t5515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12785_ok,t12786_ok,t12787_ok,t12788_ok,t12789_ok,t12790_ok,t12791_ok]
  decide +kernel
def t2000 : CertTree := (.branch false t5523 [(1,t5524),(2,t5525),(3,t5526),(6,t5527),(7,t5528),(9,t5529)])
theorem t2000_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,0,0,4,0,3] [] [] t2000 = true := by
  dsimp only [t2000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5523_ok,t5524_ok,t5525_ok,t5526_ok,t5527_ok,t5528_ok,t5529_ok]
  decide +kernel
def t1999 : CertTree := (.dual 10004 [(455,p 0x5cb524bae99062873106962882),(606,p 0x5cb524ba688e62873105962882),(101,p 0xb96a4933cd18c50a1082),(353,p 0xb96a4913cd18c50a1082),(101,p 0x2e5a9244f18c60a1082),(101,p 0x2e529244f18c60a1082),(101,p 0x16a50f18c60a1082)] [])
theorem t1999_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,0,0,4,0,3] [] [] t1999 = true := by
  decide +kernel
def t1998 : CertTree := (.branch false t5516 [(1,t5517),(3,t5518),(5,t5519),(6,t5520),(7,t5521),(9,t5522)])
theorem t1998_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,0,0,4,0,3] [] [] t1998 = true := by
  dsimp only [t1998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5516_ok,t5517_ok,t5518_ok,t5519_ok,t5520_ok,t5521_ok,t5522_ok]
  decide +kernel
def t1997 : CertTree := (.advance 0 2 t5515)
theorem t1997_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,0,0,4,0,3] [] [] t1997 = true := by
  dsimp only [t1997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5515_ok]
  decide +kernel
end Pure12L85
