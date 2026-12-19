import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t117079 : CertTree := (.conflictDup 6 8 8 11)
theorem t117079_ok : checkTreeNode 12 85 11 [3,4,8,0,1,0,6,10,5,9,2] [] [] t117079 = true := by
  decide +kernel
def t117078 : CertTree := (.conflictDup 4 6 9 11)
theorem t117078_ok : checkTreeNode 12 85 11 [3,4,8,0,1,10,6,0,5,9,2] [] [] t117078 = true := by
  decide +kernel
def t117077 : CertTree := (.conflictDup 3 5 9 11)
theorem t117077_ok : checkTreeNode 12 85 11 [3,4,8,10,1,0,6,0,5,9,2] [] [] t117077 = true := by
  decide +kernel
def t117076 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117076_ok : checkTreeNode 12 85 11 [3,4,8,0,1,0,6,0,5,9,2] [10] [] t117076 = true := by
  decide +kernel
def t78114 : CertTree := (.conflictDup 6 8 8 11)
theorem t78114_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,6,9,5,8,2] [] [] t78114 = true := by
  decide +kernel
def t78113 : CertTree := (.conflictDup 4 6 9 11)
theorem t78113_ok : checkTreeNode 12 85 10 [3,4,0,0,1,9,6,0,5,8,2] [] [] t78113 = true := by
  decide +kernel
def t78112 : CertTree := (.conflictDup 3 5 9 11)
theorem t78112_ok : checkTreeNode 12 85 10 [3,4,0,9,1,0,6,0,5,8,2] [] [] t78112 = true := by
  decide +kernel
def t78111 : CertTree := (.conflictDup 1 3 8 10)
theorem t78111_ok : checkTreeNode 12 85 10 [3,4,9,0,1,0,6,0,5,8,2] [] [] t78111 = true := by
  decide +kernel
def t78110 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78110_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,6,0,5,8,2] [9] [] t78110 = true := by
  decide +kernel
def t78109 : CertTree := (.branch false t117076 [(3,t117077),(5,t117078),(7,t117079)])
theorem t78109_ok : checkTreeNode 12 85 10 [3,4,8,0,1,0,6,0,5,9,2] [] [] t78109 = true := by
  dsimp only [t78109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117076_ok,t117077_ok,t117078_ok,t117079_ok]
  decide +kernel
def t78108 : CertTree := (.conflictDup 0 3 6 8)
theorem t78108_ok : checkTreeNode 12 85 10 [3,4,8,0,1,0,6,9,5,0,2] [] [] t78108 = true := by
  decide +kernel
def t78107 : CertTree := (.conflictDup 0 3 5 7)
theorem t78107_ok : checkTreeNode 12 85 10 [3,4,8,0,1,9,6,0,5,0,2] [] [] t78107 = true := by
  decide +kernel
def t78106 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t78106_ok : checkTreeNode 12 85 10 [3,4,8,9,1,0,6,0,5,0,2] [] [] t78106 = true := by
  decide +kernel
def t78105 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t78105_ok : checkTreeNode 12 85 10 [3,4,8,0,1,0,6,0,5,0,2] [9] [] t78105 = true := by
  decide +kernel
def t78104 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t78104_ok : checkTreeNode 12 85 10 [3,4,6,0,1,0,8,0,5,9,2] [] [] t78104 = true := by
  decide +kernel
def t78103 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931468a41852082902)] [])
theorem t78103_ok : checkTreeNode 12 85 10 [3,4,6,0,1,0,8,9,5,0,2] [] [] t78103 = true := by
  decide +kernel
def t78102 : CertTree := (.conflictDup 1 3 4 6)
theorem t78102_ok : checkTreeNode 12 85 10 [3,4,6,0,1,9,8,0,5,0,2] [] [] t78102 = true := by
  decide +kernel
def t78101 : CertTree := (.conflictDup 1 3 3 5)
theorem t78101_ok : checkTreeNode 12 85 10 [3,4,6,9,1,0,8,0,5,0,2] [] [] t78101 = true := by
  decide +kernel
def t78100 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t78100_ok : checkTreeNode 12 85 10 [3,4,6,0,1,0,8,0,5,0,2] [9] [] t78100 = true := by
  decide +kernel
def t42414 : CertTree := (.branch false t78110 [(2,t78111),(3,t78112),(5,t78113),(7,t78114)])
theorem t42414_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,6,0,5,8,2] [] [] t42414 = true := by
  dsimp only [t42414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78110_ok,t78111_ok,t78112_ok,t78113_ok,t78114_ok]
  decide +kernel
def t42413 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42413_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,6,8,5,0,2] [] [] t42413 = true := by
  decide +kernel
def t42412 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t42412_ok : checkTreeNode 12 85 9 [3,4,0,0,1,8,6,0,5,0,2] [] [] t42412 = true := by
  decide +kernel
def t42411 : CertTree := (.dual 20 [(1,p 0x172d492e5a0e4c9314398834618828c2),(1,p 0x172d492e4a0e44831439882c518828c2),(6,p 0x5294)] [])
theorem t42411_ok : checkTreeNode 12 85 9 [3,4,0,8,1,0,6,0,5,0,2] [] [] t42411 = true := by
  decide +kernel
def t42410 : CertTree := (.branch false t78105 [(3,t78106),(5,t78107),(7,t78108),(9,t78109)])
theorem t42410_ok : checkTreeNode 12 85 9 [3,4,8,0,1,0,6,0,5,0,2] [] [] t42410 = true := by
  dsimp only [t42410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78105_ok,t78106_ok,t78107_ok,t78108_ok,t78109_ok]
  decide +kernel
def t42409 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42409_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,6,0,5,0,2] [8] [] t42409 = true := by
  decide +kernel
def t42408 : CertTree := (.conflictDup 1 3 9 11)
theorem t42408_ok : checkTreeNode 12 85 9 [3,4,6,0,1,0,0,0,5,8,2] [] [] t42408 = true := by
  decide +kernel
def t42407 : CertTree := (.conflictDup 0 3 7 9)
theorem t42407_ok : checkTreeNode 12 85 9 [3,4,6,0,1,0,0,8,5,0,2] [] [] t42407 = true := by
  decide +kernel
def t42406 : CertTree := (.branch false t78100 [(3,t78101),(5,t78102),(7,t78103),(9,t78104)])
theorem t42406_ok : checkTreeNode 12 85 9 [3,4,6,0,1,0,8,0,5,0,2] [] [] t42406 = true := by
  dsimp only [t42406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78100_ok,t78101_ok,t78102_ok,t78103_ok,t78104_ok]
  decide +kernel
def t42405 : CertTree := (.dual 9999 [(769,p 0x172d492e992730939478c41862083102),(2308,p 0x2d4a2239ce),(769,p 0x5294)] [])
theorem t42405_ok : checkTreeNode 12 85 9 [3,4,6,0,1,8,0,0,5,0,2] [] [] t42405 = true := by
  decide +kernel
def t42404 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t42404_ok : checkTreeNode 12 85 9 [3,4,6,8,1,0,0,0,5,0,2] [] [] t42404 = true := by
  decide +kernel
def t42403 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t42403_ok : checkTreeNode 12 85 9 [3,4,6,0,1,0,0,0,5,0,2] [8] [] t42403 = true := by
  decide +kernel
def t21156 : CertTree := (.branch false t42409 [(2,t42410),(3,t42411),(5,t42412),(7,t42413),(9,t42414)])
theorem t21156_ok : checkTreeNode 12 85 8 [3,4,0,0,1,0,6,0,5,0,2] [] [] t21156 = true := by
  dsimp only [t21156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42409_ok,t42410_ok,t42411_ok,t42412_ok,t42413_ok,t42414_ok]
  decide +kernel
def t21155 : CertTree := (.branch false t42403 [(3,t42404),(5,t42405),(6,t42406),(7,t42407),(9,t42408)])
theorem t21155_ok : checkTreeNode 12 85 8 [3,4,6,0,1,0,0,0,5,0,2] [] [] t21155 = true := by
  dsimp only [t21155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42403_ok,t42404_ok,t42405_ok,t42406_ok,t42407_ok,t42408_ok]
  decide +kernel
def t10067 : CertTree := (.dual 4 [(1,p 0x99e68c628b1c318818c2),(1,p 0x133cd18c51618c6),(2,p 0x39ce)] [])
theorem t10067_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,0,0,5,6,2] [] [] t10067 = true := by
  decide +kernel
def t10066 : CertTree := (.dual 10003 [(732,p 0x2e5a922d482e992628f34518828c2),(244,p 0x2e5a9229482268c628b1c318818c2),(487,p 0x172d491e68c628b1c318818c2),(244,p 0xb96a48f34631458e18c4)] [])
theorem t10066_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,0,6,5,0,2] [] [] t10066 = true := by
  decide +kernel
def t10065 : CertTree := (.advance 0 2 t21156)
theorem t10065_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,6,0,5,0,2] [] [] t10065 = true := by
  dsimp only [t10065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21156_ok]
  decide +kernel
def t10064 : CertTree := (.conflictDup 0 2 4 6)
theorem t10064_ok : checkTreeNode 12 85 7 [3,4,0,0,1,6,0,0,5,0,2] [] [] t10064 = true := by
  decide +kernel
def t10063 : CertTree := (.conflictDup 0 2 3 5)
theorem t10063_ok : checkTreeNode 12 85 7 [3,4,0,6,1,0,0,0,5,0,2] [] [] t10063 = true := by
  decide +kernel
def t10062 : CertTree := (.advance 0 2 t21155)
theorem t10062_ok : checkTreeNode 12 85 7 [3,4,6,0,1,0,0,0,5,0,2] [] [] t10062 = true := by
  dsimp only [t10062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21155_ok]
  decide +kernel
def t10061 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t10061_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,0,0,5,0,2] [6] [] t10061 = true := by
  decide +kernel
def t4095 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t4095_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,0,0,4,2] [5] [] t4095 = true := by
  decide +kernel
def t4061 : CertTree := (.conflictDup 0 2 9 11)
theorem t4061_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,0,0,0,5,2] [] [] t4061 = true := by
  decide +kernel
def t4060 : CertTree := (.branch false t10061 [(2,t10062),(3,t10063),(5,t10064),(6,t10065),(7,t10066),(9,t10067)])
theorem t4060_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,0,0,5,0,2] [] [] t4060 = true := by
  dsimp only [t4060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10061_ok,t10062_ok,t10063_ok,t10064_ok,t10065_ok,t10066_ok,t10067_ok]
  decide +kernel
end Pure12L85
