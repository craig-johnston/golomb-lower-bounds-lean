import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226122 : CertTree := (.conflictDup 2 5 5 7)
theorem t226122_ok : checkTreeNode 11 72 16 [1,11,5,15,2,8,14,4,3,6] [] [] t226122 = true := by
  decide +kernel
def t226121 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226121_ok : checkTreeNode 11 72 16 [1,11,5,0,2,8,14,4,3,6] [15] [] t226121 = true := by
  decide +kernel
def t220966 : CertTree := (.branch false t226121 [(3,t226122)])
theorem t220966_ok : checkTreeNode 11 72 15 [1,11,5,0,2,8,14,4,3,6] [] [] t220966 = true := by
  dsimp only [t220966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226121_ok,t226122_ok]
  decide +kernel
def t220965 : CertTree := (.conflictDup 1 3 3 5)
theorem t220965_ok : checkTreeNode 11 72 15 [1,11,5,14,2,8,0,4,3,6] [] [] t220965 = true := by
  decide +kernel
def t220964 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t220964_ok : checkTreeNode 11 72 15 [1,11,5,0,2,8,0,4,3,6] [14] [] t220964 = true := by
  decide +kernel
def t209119 : CertTree := (.branch false t220964 [(3,t220965),(6,t220966)])
theorem t209119_ok : checkTreeNode 11 72 14 [1,11,5,0,2,8,0,4,3,6] [] [] t209119 = true := by
  dsimp only [t209119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220964_ok,t220965_ok,t220966_ok]
  decide +kernel
def t209118 : CertTree := (.conflictDup 4 6 6 8)
theorem t209118_ok : checkTreeNode 11 72 14 [1,5,0,8,2,13,11,4,3,9] [] [] t209118 = true := by
  decide +kernel
def t209117 : CertTree := (.conflictDup 0 4 6 10)
theorem t209117_ok : checkTreeNode 11 72 14 [1,5,13,8,2,0,11,4,3,9] [] [] t209117 = true := by
  decide +kernel
def t209116 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209116_ok : checkTreeNode 11 72 14 [1,5,0,8,2,0,11,4,3,9] [13] [] t209116 = true := by
  decide +kernel
def t186506 : CertTree := (.advance 7 10 t209119)
theorem t186506_ok : checkTreeNode 11 72 13 [1,11,5,0,2,8,0,4,3,6] [] [] t186506 = true := by
  dsimp only [t186506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209119_ok]
  decide +kernel
def t186505 : CertTree := (.branch false t209116 [(2,t209117),(5,t209118)])
theorem t186505_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,11,4,3,9] [] [] t186505 = true := by
  dsimp only [t186505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209116_ok,t209117_ok,t209118_ok]
  decide +kernel
def t155237 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t155237_ok : checkTreeNode 11 72 12 [1,0,5,0,2,8,11,4,3,6] [] [] t155237 = true := by
  decide +kernel
def t155236 : CertTree := (.conflictDup 3 5 7 10)
theorem t155236_ok : checkTreeNode 11 72 12 [1,0,5,11,2,8,0,4,3,6] [] [] t155236 = true := by
  decide +kernel
def t155235 : CertTree := (.advance 0 2 t186506)
theorem t155235_ok : checkTreeNode 11 72 12 [1,11,5,0,2,8,0,4,3,6] [] [] t155235 = true := by
  dsimp only [t155235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186506_ok]
  decide +kernel
def t155234 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t155234_ok : checkTreeNode 11 72 12 [1,0,5,0,2,8,0,4,3,6] [11] [] t155234 = true := by
  decide +kernel
def t155233 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155233_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,11,4,3,9] [] [] t155233 = true := by
  decide +kernel
def t155232 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t155232_ok : checkTreeNode 11 72 12 [1,5,0,11,2,8,0,4,3,9] [] [] t155232 = true := by
  decide +kernel
def t155231 : CertTree := (.conflictDup 1 3 7 10)
theorem t155231_ok : checkTreeNode 11 72 12 [1,5,11,0,2,8,0,4,3,9] [] [] t155231 = true := by
  decide +kernel
def t155230 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155230_ok : checkTreeNode 11 72 12 [1,5,0,0,2,8,0,4,3,9] [11] [] t155230 = true := by
  decide +kernel
def t155229 : CertTree := (.advance 8 10 t186505)
theorem t155229_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,11,4,3,9] [] [] t155229 = true := by
  dsimp only [t155229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186505_ok]
  decide +kernel
def t155228 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t155228_ok : checkTreeNode 11 72 12 [1,5,0,8,2,11,0,4,3,9] [] [] t155228 = true := by
  decide +kernel
def t155227 : CertTree := (.conflictDup 1 3 7 10)
theorem t155227_ok : checkTreeNode 11 72 12 [1,5,11,8,2,0,0,4,3,9] [] [] t155227 = true := by
  decide +kernel
def t155226 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t155226_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,0,4,3,9] [11] [] t155226 = true := by
  decide +kernel
def t117741 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(1666,p 0xa1082)] [])
theorem t117741_ok : checkTreeNode 11 72 11 [1,0,6,0,2,9,10,4,3,5] [] [] t117741 = true := by
  decide +kernel
def t117740 : CertTree := (.conflictDup 3 5 7 10)
theorem t117740_ok : checkTreeNode 11 72 11 [1,0,6,10,2,9,0,4,3,5] [] [] t117740 = true := by
  decide +kernel
def t117739 : CertTree := (.conflictDup 0 2 4 6)
theorem t117739_ok : checkTreeNode 11 72 11 [1,10,6,0,2,9,0,4,3,5] [] [] t117739 = true := by
  decide +kernel
def t117738 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117738_ok : checkTreeNode 11 72 11 [1,0,6,0,2,9,0,4,3,5] [10] [] t117738 = true := by
  decide +kernel
def t117737 : CertTree := (.branch false t155234 [(1,t155235),(3,t155236),(6,t155237)])
theorem t117737_ok : checkTreeNode 11 72 11 [1,0,5,0,2,8,0,4,3,6] [] [] t117737 = true := by
  dsimp only [t117737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155234_ok,t155235_ok,t155236_ok,t155237_ok]
  decide +kernel
def t117736 : CertTree := (.branch false t155230 [(2,t155231),(3,t155232),(6,t155233)])
theorem t117736_ok : checkTreeNode 11 72 11 [1,5,0,0,2,8,0,4,3,9] [] [] t117736 = true := by
  dsimp only [t117736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155230_ok,t155231_ok,t155232_ok,t155233_ok]
  decide +kernel
def t117735 : CertTree := (.branch false t155226 [(2,t155227),(5,t155228),(6,t155229)])
theorem t117735_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,0,4,3,9] [] [] t117735 = true := by
  dsimp only [t117735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155226_ok,t155227_ok,t155228_ok,t155229_ok]
  decide +kernel
def t79288 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t79288_ok : checkTreeNode 11 72 10 [1,0,6,0,2,0,9,4,3,5] [] [] t79288 = true := by
  decide +kernel
def t79287 : CertTree := (.branch false t117738 [(1,t117739),(3,t117740),(6,t117741)])
theorem t79287_ok : checkTreeNode 11 72 10 [1,0,6,0,2,9,0,4,3,5] [] [] t79287 = true := by
  dsimp only [t79287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117738_ok,t117739_ok,t117740_ok,t117741_ok]
  decide +kernel
def t79286 : CertTree := (.dual 2 [(1,p 0x44d18c50a1082)] [])
theorem t79286_ok : checkTreeNode 11 72 10 [1,0,6,9,2,0,0,4,3,5] [] [] t79286 = true := by
  decide +kernel
def t79285 : CertTree := (.dual 4 [(1,p 0x133463142908),(1,p 0xf3463142908)] [])
theorem t79285_ok : checkTreeNode 11 72 10 [1,9,6,0,2,0,0,4,3,5] [] [] t79285 = true := by
  decide +kernel
def t79284 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t79284_ok : checkTreeNode 11 72 10 [1,0,6,0,2,0,0,4,3,5] [9] [] t79284 = true := by
  decide +kernel
def t79283 : CertTree := (.advance 4 6 t117737)
theorem t79283_ok : checkTreeNode 11 72 10 [1,0,5,0,2,8,0,4,3,6] [] [] t79283 = true := by
  dsimp only [t79283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117737_ok]
  decide +kernel
def t79282 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t79282_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,9,4,3,8] [] [] t79282 = true := by
  decide +kernel
def t79281 : CertTree := (.conflictDup 4 6 8 10)
theorem t79281_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,0,4,3,8] [] [] t79281 = true := by
  decide +kernel
def t79280 : CertTree := (.conflictDup 3 5 8 10)
theorem t79280_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,0,4,3,8] [] [] t79280 = true := by
  decide +kernel
def t79279 : CertTree := (.conflictDup 0 3 7 10)
theorem t79279_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,0,4,3,8] [] [] t79279 = true := by
  decide +kernel
def t79278 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t79278_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,0,4,3,8] [9] [] t79278 = true := by
  decide +kernel
def t79277 : CertTree := (.advance 4 6 t117736)
theorem t79277_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,0,4,3,9] [] [] t79277 = true := by
  dsimp only [t79277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117736_ok]
  decide +kernel
def t79276 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t79276_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,9,4,3,0] [] [] t79276 = true := by
  decide +kernel
def t79275 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t79275_ok : checkTreeNode 11 72 10 [1,5,0,9,2,8,0,4,3,0] [] [] t79275 = true := by
  decide +kernel
def t79274 : CertTree := (.dual 16 [(1,p 0xa94a48a520a92730939468c41852082902),(2,p 0x15294914a40939c2908),(1,p 0xa94a48a5202908),(3,p 0x5294)] [])
theorem t79274_ok : checkTreeNode 11 72 10 [1,5,9,0,2,8,0,4,3,0] [] [] t79274 = true := by
  decide +kernel
def t79273 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t79273_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,0,4,3,0] [9] [] t79273 = true := by
  decide +kernel
def t79272 : CertTree := (.advance 3 5 t117735)
theorem t79272_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,0,4,3,9] [] [] t79272 = true := by
  dsimp only [t79272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117735_ok]
  decide +kernel
def t79271 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c9314318834518828c2),(2,p 0x15294914a40d18c50e18c4),(1,p 0x54a524529034631418c6),(1,p 0xa52818c6),(2,p 0x5294)] [])
theorem t79271_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,9,4,3,0] [] [] t79271 = true := by
  decide +kernel
def t79270 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t79270_ok : checkTreeNode 11 72 10 [1,5,0,8,2,9,0,4,3,0] [] [] t79270 = true := by
  decide +kernel
def t79269 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t79269_ok : checkTreeNode 11 72 10 [1,5,9,8,2,0,0,4,3,0] [] [] t79269 = true := by
  decide +kernel
def t79268 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t79268_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,0,4,3,0] [9] [] t79268 = true := by
  decide +kernel
def t45883 : CertTree := (.branch false t79284 [(1,t79285),(3,t79286),(5,t79287),(6,t79288)])
theorem t45883_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,0,4,3,5] [] [] t45883 = true := by
  dsimp only [t45883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79284_ok,t79285_ok,t79286_ok,t79287_ok,t79288_ok]
  decide +kernel
def t45882 : CertTree := (.dual 10000 [(833,p 0x98e628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t45882_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,8,4,3,6] [] [] t45882 = true := by
  decide +kernel
def t45881 : CertTree := (.advance 8 10 t79283)
theorem t45881_ok : checkTreeNode 11 72 9 [1,0,5,0,2,8,0,4,3,6] [] [] t45881 = true := by
  dsimp only [t45881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79283_ok]
  decide +kernel
def t45880 : CertTree := (.conflictDup 2 4 7 10)
theorem t45880_ok : checkTreeNode 11 72 9 [1,0,5,8,2,0,0,4,3,6] [] [] t45880 = true := by
  decide +kernel
def t45879 : CertTree := (.conflictDup 0 2 8 10)
theorem t45879_ok : checkTreeNode 11 72 9 [1,8,5,0,2,0,0,4,3,6] [] [] t45879 = true := by
  decide +kernel
def t45878 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t45878_ok : checkTreeNode 11 72 9 [1,0,5,0,2,0,0,4,3,6] [8] [] t45878 = true := by
  decide +kernel
def t45877 : CertTree := (.branch false t79278 [(2,t79279),(3,t79280),(5,t79281),(6,t79282)])
theorem t45877_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,4,3,8] [] [] t45877 = true := by
  dsimp only [t45877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79278_ok,t79279_ok,t79280_ok,t79281_ok,t79282_ok]
  decide +kernel
def t45876 : CertTree := (.dual 10002 [(149,p 0x15294914a40a51c992628f2c518828c2),(150,p 0x15294914a40a51c88e628d2c418820c2),(2537,p 0xa94a48a52078c628b1c318818c2),(1194,p 0xa5282908)] [])
theorem t45876_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,8,4,3,0] [] [] t45876 = true := by
  decide +kernel
def t45875 : CertTree := (.branch false t79273 [(2,t79274),(3,t79275),(6,t79276),(9,t79277)])
theorem t45875_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,0,4,3,0] [] [] t45875 = true := by
  dsimp only [t45875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79273_ok,t79274_ok,t79275_ok,t79276_ok,t79277_ok]
  decide +kernel
def t45874 : CertTree := (.branch false t79268 [(2,t79269),(5,t79270),(6,t79271),(9,t79272)])
theorem t45874_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,0,4,3,0] [] [] t45874 = true := by
  dsimp only [t45874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79268_ok,t79269_ok,t79270_ok,t79271_ok,t79272_ok]
  decide +kernel
def t45873 : CertTree := (.dual 10004 [(455,p 0x15294914a4154c931468c41852082902),(2727,p 0x15294914a4113463142908)] [])
theorem t45873_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,0,4,3,0] [] [] t45873 = true := by
  decide +kernel
def t45872 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t45872_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,4,3,0] [8] [] t45872 = true := by
  decide +kernel
def t22751 : CertTree := (.advance 8 10 t45883)
theorem t22751_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,0,4,3,5] [] [] t22751 = true := by
  dsimp only [t22751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45883_ok]
  decide +kernel
def t22750 : CertTree := (.branch false t45878 [(1,t45879),(3,t45880),(5,t45881),(6,t45882)])
theorem t22750_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,0,4,3,6] [] [] t22750 = true := by
  dsimp only [t22750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45878_ok,t45879_ok,t45880_ok,t45881_ok,t45882_ok]
  decide +kernel
def t22749 : CertTree := (.branch false t45872 [(2,t45873),(3,t45874),(5,t45875),(6,t45876),(9,t45877)])
theorem t22749_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,0,4,3,0] [] [] t22749 = true := by
  dsimp only [t22749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45872_ok,t45873_ok,t45874_ok,t45875_ok,t45876_ok,t45877_ok]
  decide +kernel
def t8752 : CertTree := (.dual 10002 [(1667,p 0x1120c51658e1882),(1666,p 0x1638a1082)] [])
theorem t8752_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,6,4,3,5] [] [] t8752 = true := by
  decide +kernel
def t8751 : CertTree := (.conflictDup 4 6 8 10)
theorem t8751_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,0,4,3,5] [] [] t8751 = true := by
  decide +kernel
def t8750 : CertTree := (.conflictDup 3 5 8 10)
theorem t8750_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,0,4,3,5] [] [] t8750 = true := by
  decide +kernel
def t8749 : CertTree := (.advance 7 9 t22751)
theorem t8749_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,0,4,3,5] [] [] t8749 = true := by
  dsimp only [t8749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22751_ok]
  decide +kernel
def t8748 : CertTree := (.conflictDup 0 2 7 9)
theorem t8748_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,0,4,3,5] [] [] t8748 = true := by
  decide +kernel
def t8747 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8747_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,0,4,3,5] [6] [] t8747 = true := by
  decide +kernel
def t8746 : CertTree := (.advance 7 9 t22750)
theorem t8746_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,4,3,6] [] [] t8746 = true := by
  dsimp only [t8746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22750_ok]
  decide +kernel
def t8745 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8745_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,6,4,3,0] [] [] t8745 = true := by
  decide +kernel
def t8744 : CertTree := (.dual 20 [(2,p 0x15294914a41524e612728d1883162882),(1,p 0x1529490e1882),(10,p 0x5294)] [])
theorem t8744_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,0,4,3,0] [] [] t8744 = true := by
  decide +kernel
def t8743 : CertTree := (.dual 10000 [(833,p 0x15294914a4154c9314318818c3162882),(417,p 0x54a52452904cd18c50e1882),(417,p 0x54a52452903cd18c50e1882),(4166,p 0x5294)] [])
theorem t8743_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,0,4,3,0] [] [] t8743 = true := by
  decide +kernel
def t8742 : CertTree := (.conflictDup 0 2 7 9)
theorem t8742_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,0,4,3,0] [] [] t8742 = true := by
  decide +kernel
def t8741 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t8741_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,4,3,0] [6] [] t8741 = true := by
  decide +kernel
def t8740 : CertTree := (.advance 7 9 t22749)
theorem t8740_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,0,4,3,0] [] [] t8740 = true := by
  dsimp only [t8740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22749_ok]
  decide +kernel
def t2633 : CertTree := (.branch false t8747 [(1,t8748),(2,t8749),(3,t8750),(5,t8751),(6,t8752)])
theorem t2633_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,4,3,5] [] [] t2633 = true := by
  dsimp only [t2633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8747_ok,t8748_ok,t8749_ok,t8750_ok,t8751_ok,t8752_ok]
  decide +kernel
def t2632 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t2632_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,5,4,3,0] [] [] t2632 = true := by
  decide +kernel
def t2631 : CertTree := (.conflictDup 4 6 7 9)
theorem t2631_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,0,4,3,0] [] [] t2631 = true := by
  decide +kernel
def t2630 : CertTree := (.conflictDup 3 5 7 9)
theorem t2630_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,0,4,3,0] [] [] t2630 = true := by
  decide +kernel
def t2629 : CertTree := (.branch false t8741 [(1,t8742),(3,t8743),(5,t8744),(6,t8745),(9,t8746)])
theorem t2629_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,0,4,3,0] [] [] t2629 = true := by
  dsimp only [t2629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8741_ok,t8742_ok,t8743_ok,t8744_ok,t8745_ok,t8746_ok]
  decide +kernel
def t2628 : CertTree := (.advance 0 2 t8740)
theorem t2628_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,0,4,3,0] [] [] t2628 = true := by
  dsimp only [t2628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8740_ok]
  decide +kernel
def t2627 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t2627_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,4,3,0] [5] [] t2627 = true := by
  decide +kernel
def t554 : CertTree := (.dual 30 [(1,p 0x55555520c51e6962882),(2,p 0x5555511cc51a5922082),(2,p 0x5553cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t554_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,0,0,0,3] [4] [] t554 = true := by
  decide +kernel
def t552 : CertTree := (.branch false t2627 [(1,t2628),(2,t2629),(3,t2630),(5,t2631),(6,t2632),(9,t2633)])
theorem t552_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,0,4,3,0] [] [] t552 = true := by
  dsimp only [t552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2627_ok,t2628_ok,t2629_ok,t2630_ok,t2631_ok,t2632_ok,t2633_ok]
  decide +kernel
end Pure11L72
