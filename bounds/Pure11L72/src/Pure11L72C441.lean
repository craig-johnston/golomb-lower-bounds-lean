import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226266 : CertTree := (.conflictDup 2 5 6 10)
theorem t226266_ok : checkTreeNode 11 72 16 [1,10,7,6,14,2,15,4,5,3] [] [] t226266 = true := by
  decide +kernel
def t226265 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t226265_ok : checkTreeNode 11 72 16 [1,10,7,6,14,2,0,4,5,3] [15] [] t226265 = true := by
  decide +kernel
def t221332 : CertTree := (.conflictDup 1 4 6 9)
theorem t221332_ok : checkTreeNode 11 72 15 [1,10,7,6,0,2,14,4,5,3] [] [] t221332 = true := by
  decide +kernel
def t221331 : CertTree := (.branch false t226265 [(6,t226266)])
theorem t221331_ok : checkTreeNode 11 72 15 [1,10,7,6,14,2,0,4,5,3] [] [] t221331 = true := by
  dsimp only [t221331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226265_ok,t226266_ok]
  decide +kernel
def t221330 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t221330_ok : checkTreeNode 11 72 15 [1,10,7,6,0,2,0,4,5,3] [14] [] t221330 = true := by
  decide +kernel
def t221329 : CertTree := (.conflictDup 1 4 6 9)
theorem t221329_ok : checkTreeNode 11 72 15 [1,10,6,7,0,2,14,4,5,3] [] [] t221329 = true := by
  decide +kernel
def t221328 : CertTree := (.conflictDup 1 3 4 6)
theorem t221328_ok : checkTreeNode 11 72 15 [1,10,6,7,14,2,0,4,5,3] [] [] t221328 = true := by
  decide +kernel
def t221327 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t221327_ok : checkTreeNode 11 72 15 [1,10,6,7,0,2,0,4,5,3] [14] [] t221327 = true := by
  decide +kernel
def t221326 : CertTree := (.conflictDup 3 6 6 9)
theorem t221326_ok : checkTreeNode 11 72 15 [1,6,0,10,11,2,14,4,5,3] [] [] t221326 = true := by
  decide +kernel
def t221325 : CertTree := (.conflictDup 0 3 3 5)
theorem t221325_ok : checkTreeNode 11 72 15 [1,6,14,10,11,2,0,4,5,3] [] [] t221325 = true := by
  decide +kernel
def t221324 : CertTree := (.dual 1 [] [])
theorem t221324_ok : checkTreeNode 11 72 15 [1,6,0,10,11,2,0,4,5,3] [14] [] t221324 = true := by
  decide +kernel
def t221323 : CertTree := (.conflictDup 3 5 6 9)
theorem t221323_ok : checkTreeNode 11 72 15 [1,6,11,10,13,2,14,4,5,3] [] [] t221323 = true := by
  decide +kernel
def t221322 : CertTree := (.dual 4 [(1,p 0x2241cc)] [])
theorem t221322_ok : checkTreeNode 11 72 15 [1,6,11,10,13,2,0,4,5,3] [14] [] t221322 = true := by
  decide +kernel
def t221321 : CertTree := (.conflictDup 3 6 6 10)
theorem t221321_ok : checkTreeNode 11 72 15 [1,6,10,11,13,2,14,4,5,3] [] [] t221321 = true := by
  decide +kernel
def t221320 : CertTree := (.dual 5 [(1,p 0x2641cc)] [])
theorem t221320_ok : checkTreeNode 11 72 15 [1,6,10,11,13,2,0,4,5,3] [14] [] t221320 = true := by
  decide +kernel
def t221319 : CertTree := (.conflictDup 0 3 5 8)
theorem t221319_ok : checkTreeNode 11 72 15 [1,11,8,0,5,2,14,4,6,3] [] [] t221319 = true := by
  decide +kernel
def t221318 : CertTree := (.conflictDup 1 3 3 5)
theorem t221318_ok : checkTreeNode 11 72 15 [1,11,8,14,5,2,0,4,6,3] [] [] t221318 = true := by
  decide +kernel
def t221317 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t221317_ok : checkTreeNode 11 72 15 [1,11,8,0,5,2,0,4,6,3] [14] [] t221317 = true := by
  decide +kernel
def t209947 : CertTree := (.branch false t221330 [(4,t221331),(6,t221332)])
theorem t209947_ok : checkTreeNode 11 72 14 [1,10,7,6,0,2,0,4,5,3] [] [] t209947 = true := by
  dsimp only [t209947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221330_ok,t221331_ok,t221332_ok]
  decide +kernel
def t209946 : CertTree := (.branch false t221327 [(4,t221328),(6,t221329)])
theorem t209946_ok : checkTreeNode 11 72 14 [1,10,6,7,0,2,0,4,5,3] [] [] t209946 = true := by
  dsimp only [t209946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221327_ok,t221328_ok,t221329_ok]
  decide +kernel
def t209945 : CertTree := (.branch false t221324 [(2,t221325),(6,t221326)])
theorem t209945_ok : checkTreeNode 11 72 14 [1,6,0,10,11,2,0,4,5,3] [] [] t209945 = true := by
  dsimp only [t209945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221324_ok,t221325_ok,t221326_ok]
  decide +kernel
def t209944 : CertTree := (.conflictDup 1 3 6 8)
theorem t209944_ok : checkTreeNode 11 72 14 [1,6,11,10,0,2,13,4,5,3] [] [] t209944 = true := by
  decide +kernel
def t209943 : CertTree := (.branch false t221322 [(6,t221323)])
theorem t209943_ok : checkTreeNode 11 72 14 [1,6,11,10,13,2,0,4,5,3] [] [] t209943 = true := by
  dsimp only [t209943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221322_ok,t221323_ok]
  decide +kernel
def t209942 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209942_ok : checkTreeNode 11 72 14 [1,6,11,10,0,2,0,4,5,3] [13] [] t209942 = true := by
  decide +kernel
def t209941 : CertTree := (.conflictDup 0 3 6 8)
theorem t209941_ok : checkTreeNode 11 72 14 [1,6,10,11,0,2,13,4,5,3] [] [] t209941 = true := by
  decide +kernel
def t209940 : CertTree := (.branch false t221320 [(6,t221321)])
theorem t209940_ok : checkTreeNode 11 72 14 [1,6,10,11,13,2,0,4,5,3] [] [] t209940 = true := by
  dsimp only [t209940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221320_ok,t221321_ok]
  decide +kernel
def t209939 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209939_ok : checkTreeNode 11 72 14 [1,6,10,11,0,2,0,4,5,3] [13] [] t209939 = true := by
  decide +kernel
def t209938 : CertTree := (.branch false t221317 [(3,t221318),(6,t221319)])
theorem t209938_ok : checkTreeNode 11 72 14 [1,11,8,0,5,2,0,4,6,3] [] [] t209938 = true := by
  dsimp only [t209938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221317_ok,t221318_ok,t221319_ok]
  decide +kernel
def t187873 : CertTree := (.advance 2 4 t209947)
theorem t187873_ok : checkTreeNode 11 72 13 [1,10,7,6,0,2,0,4,5,3] [] [] t187873 = true := by
  dsimp only [t187873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209947_ok]
  decide +kernel
def t187872 : CertTree := (.advance 2 4 t209946)
theorem t187872_ok : checkTreeNode 11 72 13 [1,10,6,7,0,2,0,4,5,3] [] [] t187872 = true := by
  dsimp only [t187872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209946_ok]
  decide +kernel
def t187871 : CertTree := (.advance 4 6 t209945)
theorem t187871_ok : checkTreeNode 11 72 13 [1,6,0,10,11,2,0,4,5,3] [] [] t187871 = true := by
  dsimp only [t187871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209945_ok]
  decide +kernel
def t187870 : CertTree := (.branch false t209942 [(4,t209943),(6,t209944)])
theorem t187870_ok : checkTreeNode 11 72 13 [1,6,11,10,0,2,0,4,5,3] [] [] t187870 = true := by
  dsimp only [t187870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209942_ok,t209943_ok,t209944_ok]
  decide +kernel
def t187869 : CertTree := (.branch false t209939 [(4,t209940),(6,t209941)])
theorem t187869_ok : checkTreeNode 11 72 13 [1,6,10,11,0,2,0,4,5,3] [] [] t187869 = true := by
  dsimp only [t187869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209939_ok,t209940_ok,t209941_ok]
  decide +kernel
def t187868 : CertTree := (.conflictDup 3 5 6 8)
theorem t187868_ok : checkTreeNode 11 72 13 [1,0,8,11,5,2,12,4,6,3] [] [] t187868 = true := by
  decide +kernel
def t187867 : CertTree := (.conflictDup 0 2 7 10)
theorem t187867_ok : checkTreeNode 11 72 13 [1,12,8,11,5,2,0,4,6,3] [] [] t187867 = true := by
  decide +kernel
def t187866 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t187866_ok : checkTreeNode 11 72 13 [1,0,8,11,5,2,0,4,6,3] [12] [] t187866 = true := by
  decide +kernel
def t187865 : CertTree := (.advance 7 10 t209938)
theorem t187865_ok : checkTreeNode 11 72 13 [1,11,8,0,5,2,0,4,6,3] [] [] t187865 = true := by
  dsimp only [t187865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209938_ok]
  decide +kernel
def t157045 : CertTree := (.advance 7 10 t187873)
theorem t157045_ok : checkTreeNode 11 72 12 [1,10,7,6,0,2,0,4,5,3] [] [] t157045 = true := by
  dsimp only [t157045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187873_ok]
  decide +kernel
def t157044 : CertTree := (.advance 7 10 t187872)
theorem t157044_ok : checkTreeNode 11 72 12 [1,10,6,7,0,2,0,4,5,3] [] [] t157044 = true := by
  dsimp only [t157044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187872_ok]
  decide +kernel
def t157043 : CertTree := (.dual 8 [(2,p 0x1a314824318818c2)] [])
theorem t157043_ok : checkTreeNode 11 72 12 [1,6,0,10,0,2,11,4,5,3] [] [] t157043 = true := by
  decide +kernel
def t157042 : CertTree := (.advance 7 10 t187871)
theorem t157042_ok : checkTreeNode 11 72 12 [1,6,0,10,11,2,0,4,5,3] [] [] t157042 = true := by
  dsimp only [t157042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187871_ok]
  decide +kernel
def t157041 : CertTree := (.advance 7 10 t187870)
theorem t157041_ok : checkTreeNode 11 72 12 [1,6,11,10,0,2,0,4,5,3] [] [] t157041 = true := by
  dsimp only [t157041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187870_ok]
  decide +kernel
def t157040 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t157040_ok : checkTreeNode 11 72 12 [1,6,0,10,0,2,0,4,5,3] [11] [] t157040 = true := by
  decide +kernel
def t157039 : CertTree := (.conflictDup 0 3 5 8)
theorem t157039_ok : checkTreeNode 11 72 12 [1,6,10,0,0,2,11,4,5,3] [] [] t157039 = true := by
  decide +kernel
def t157038 : CertTree := (.dual 10000 [(3333,p 0x4473982108),(6667,p 0x2108)] [])
theorem t157038_ok : checkTreeNode 11 72 12 [1,6,10,0,11,2,0,4,5,3] [] [] t157038 = true := by
  decide +kernel
def t157037 : CertTree := (.advance 7 10 t187869)
theorem t157037_ok : checkTreeNode 11 72 12 [1,6,10,11,0,2,0,4,5,3] [] [] t157037 = true := by
  dsimp only [t157037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187869_ok]
  decide +kernel
def t157036 : CertTree := (.dual 10000 [(455,p 0x1524e61a68841842082102),(227,p 0x1320e61a68841842082102),(454,p 0x990730d34420c2104),(1591,p 0x20e71a2908),(228,p 0x1ce71a2108),(227,p 0x162108)] [])
theorem t157036_ok : checkTreeNode 11 72 12 [1,6,10,0,0,2,0,4,5,3] [11] [] t157036 = true := by
  decide +kernel
def t157035 : CertTree := (.conflictDup 5 7 7 10)
theorem t157035_ok : checkTreeNode 11 72 12 [1,0,8,0,5,2,11,4,6,3] [] [] t157035 = true := by
  decide +kernel
def t157034 : CertTree := (.branch false t187866 [(1,t187867),(6,t187868)])
theorem t157034_ok : checkTreeNode 11 72 12 [1,0,8,11,5,2,0,4,6,3] [] [] t157034 = true := by
  dsimp only [t157034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187866_ok,t187867_ok,t187868_ok]
  decide +kernel
def t157033 : CertTree := (.advance 0 2 t187865)
theorem t157033_ok : checkTreeNode 11 72 12 [1,11,8,0,5,2,0,4,6,3] [] [] t157033 = true := by
  dsimp only [t157033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187865_ok]
  decide +kernel
def t157032 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18831a3082),(555,p 0x3c739839ca18840e1882),(556,p 0x1e39cc14840e1882)] [])
theorem t157032_ok : checkTreeNode 11 72 12 [1,0,8,0,5,2,0,4,6,3] [11] [] t157032 = true := by
  decide +kernel
def t120008 : CertTree := (.conflictDup 5 7 7 10)
theorem t120008_ok : checkTreeNode 11 72 11 [1,0,7,6,0,2,10,4,5,3] [] [] t120008 = true := by
  decide +kernel
def t120007 : CertTree := (.conflictDup 4 6 7 10)
theorem t120007_ok : checkTreeNode 11 72 11 [1,0,7,6,10,2,0,4,5,3] [] [] t120007 = true := by
  decide +kernel
def t120006 : CertTree := (.advance 0 2 t157045)
theorem t120006_ok : checkTreeNode 11 72 11 [1,10,7,6,0,2,0,4,5,3] [] [] t120006 = true := by
  dsimp only [t120006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157045_ok]
  decide +kernel
def t120005 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t120005_ok : checkTreeNode 11 72 11 [1,0,7,6,0,2,0,4,5,3] [10] [] t120005 = true := by
  decide +kernel
def t120004 : CertTree := (.conflictDup 5 7 7 10)
theorem t120004_ok : checkTreeNode 11 72 11 [1,0,6,7,0,2,10,4,5,3] [] [] t120004 = true := by
  decide +kernel
def t120003 : CertTree := (.conflictDup 4 6 7 10)
theorem t120003_ok : checkTreeNode 11 72 11 [1,0,6,7,10,2,0,4,5,3] [] [] t120003 = true := by
  decide +kernel
def t120002 : CertTree := (.advance 0 2 t157044)
theorem t120002_ok : checkTreeNode 11 72 11 [1,10,6,7,0,2,0,4,5,3] [] [] t120002 = true := by
  dsimp only [t120002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157044_ok]
  decide +kernel
def t120001 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t120001_ok : checkTreeNode 11 72 11 [1,0,6,7,0,2,0,4,5,3] [10] [] t120001 = true := by
  decide +kernel
def t120000 : CertTree := (.conflictDup 5 7 7 10)
theorem t120000_ok : checkTreeNode 11 72 11 [1,6,0,0,0,2,10,4,5,3] [] [] t120000 = true := by
  decide +kernel
def t119999 : CertTree := (.conflictDup 4 6 7 10)
theorem t119999_ok : checkTreeNode 11 72 11 [1,6,0,0,10,2,0,4,5,3] [] [] t119999 = true := by
  decide +kernel
def t119998 : CertTree := (.branch false t157040 [(2,t157041),(4,t157042),(6,t157043)])
theorem t119998_ok : checkTreeNode 11 72 11 [1,6,0,10,0,2,0,4,5,3] [] [] t119998 = true := by
  dsimp only [t119998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157040_ok,t157041_ok,t157042_ok,t157043_ok]
  decide +kernel
def t119997 : CertTree := (.branch false t157036 [(3,t157037),(4,t157038),(6,t157039)])
theorem t119997_ok : checkTreeNode 11 72 11 [1,6,10,0,0,2,0,4,5,3] [] [] t119997 = true := by
  dsimp only [t119997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157036_ok,t157037_ok,t157038_ok,t157039_ok]
  decide +kernel
def t119996 : CertTree := (.dual 10000 [(455,p 0x2a49cc34d24418820c2),(227,p 0x2641cc34d24418820c2),(454,p 0x2641cc34d24418818c2),(1591,p 0x20e71a58e18c4),(228,p 0x1ce71a48e18c4),(227,p 0x162108)] [])
theorem t119996_ok : checkTreeNode 11 72 11 [1,6,0,0,0,2,0,4,5,3] [10] [] t119996 = true := by
  decide +kernel
def t119995 : CertTree := (.branch false t157032 [(1,t157033),(3,t157034),(6,t157035)])
theorem t119995_ok : checkTreeNode 11 72 11 [1,0,8,0,5,2,0,4,6,3] [] [] t119995 = true := by
  dsimp only [t119995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157032_ok,t157033_ok,t157034_ok,t157035_ok]
  decide +kernel
def t119994 : CertTree := (.conflictDup 3 6 8 10)
theorem t119994_ok : checkTreeNode 11 72 11 [1,8,0,6,5,2,0,4,10,3] [] [] t119994 = true := by
  decide +kernel
def t119993 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t119993_ok : checkTreeNode 11 72 11 [1,8,0,6,5,2,10,4,0,3] [] [] t119993 = true := by
  decide +kernel
def t119992 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8),(3,p 0x4a52)] [])
theorem t119992_ok : checkTreeNode 11 72 11 [1,8,10,6,5,2,0,4,0,3] [] [] t119992 = true := by
  decide +kernel
def t119991 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t119991_ok : checkTreeNode 11 72 11 [1,8,0,6,5,2,0,4,0,3] [10] [] t119991 = true := by
  decide +kernel
def t119990 : CertTree := (.conflictDup 1 3 7 9)
theorem t119990_ok : checkTreeNode 11 72 11 [1,8,6,0,5,2,0,4,10,3] [] [] t119990 = true := by
  decide +kernel
def t119989 : CertTree := (.conflictDup 1 3 6 8)
theorem t119989_ok : checkTreeNode 11 72 11 [1,8,6,0,5,2,10,4,0,3] [] [] t119989 = true := by
  decide +kernel
def t119988 : CertTree := (.conflictDup 0 3 3 5)
theorem t119988_ok : checkTreeNode 11 72 11 [1,8,6,10,5,2,0,4,0,3] [] [] t119988 = true := by
  decide +kernel
def t119987 : CertTree := (.dual 8 [(1,p 0x1529282241cc1ce51a2106),(1,p 0xa9494111ce61a2106)] [])
theorem t119987_ok : checkTreeNode 11 72 11 [1,8,6,0,5,2,0,4,0,3] [10] [] t119987 = true := by
  decide +kernel
def t81528 : CertTree := (.branch false t120005 [(1,t120006),(4,t120007),(6,t120008)])
theorem t81528_ok : checkTreeNode 11 72 10 [1,0,7,6,0,2,0,4,5,3] [] [] t81528 = true := by
  dsimp only [t81528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120005_ok,t120006_ok,t120007_ok,t120008_ok]
  decide +kernel
def t81527 : CertTree := (.branch false t120001 [(1,t120002),(4,t120003),(6,t120004)])
theorem t81527_ok : checkTreeNode 11 72 10 [1,0,6,7,0,2,0,4,5,3] [] [] t81527 = true := by
  dsimp only [t81527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120001_ok,t120002_ok,t120003_ok,t120004_ok]
  decide +kernel
def t81526 : CertTree := (.branch false t119996 [(2,t119997),(3,t119998),(4,t119999),(6,t120000)])
theorem t81526_ok : checkTreeNode 11 72 10 [1,6,0,0,0,2,0,4,5,3] [] [] t81526 = true := by
  dsimp only [t81526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119996_ok,t119997_ok,t119998_ok,t119999_ok,t120000_ok]
  decide +kernel
def t81525 : CertTree := (.advance 7 9 t119995)
theorem t81525_ok : checkTreeNode 11 72 10 [1,0,8,0,5,2,0,4,6,3] [] [] t81525 = true := by
  dsimp only [t81525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119995_ok]
  decide +kernel
def t81524 : CertTree := (.conflictDup 3 6 7 9)
theorem t81524_ok : checkTreeNode 11 72 10 [1,0,8,6,5,2,0,4,9,3] [] [] t81524 = true := by
  decide +kernel
def t81523 : CertTree := (.conflictDup 3 6 6 8)
theorem t81523_ok : checkTreeNode 11 72 10 [1,0,8,6,5,2,9,4,0,3] [] [] t81523 = true := by
  decide +kernel
def t81522 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t81522_ok : checkTreeNode 11 72 10 [1,9,8,6,5,2,0,4,0,3] [] [] t81522 = true := by
  decide +kernel
def t81521 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t81521_ok : checkTreeNode 11 72 10 [1,0,8,6,5,2,0,4,0,3] [9] [] t81521 = true := by
  decide +kernel
def t81520 : CertTree := (.branch false t119991 [(2,t119992),(6,t119993),(8,t119994)])
theorem t81520_ok : checkTreeNode 11 72 10 [1,8,0,6,5,2,0,4,0,3] [] [] t81520 = true := by
  dsimp only [t81520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119991_ok,t119992_ok,t119993_ok,t119994_ok]
  decide +kernel
def t81519 : CertTree := (.conflictDup 5 7 8 10)
theorem t81519_ok : checkTreeNode 11 72 10 [1,0,6,0,5,2,9,4,8,3] [] [] t81519 = true := by
  decide +kernel
def t81518 : CertTree := (.conflictDup 2 4 7 10)
theorem t81518_ok : checkTreeNode 11 72 10 [1,0,6,9,5,2,0,4,8,3] [] [] t81518 = true := by
  decide +kernel
def t81517 : CertTree := (.conflictDup 1 3 7 10)
theorem t81517_ok : checkTreeNode 11 72 10 [1,9,6,0,5,2,0,4,8,3] [] [] t81517 = true := by
  decide +kernel
def t81516 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t81516_ok : checkTreeNode 11 72 10 [1,0,6,0,5,2,0,4,8,3] [9] [] t81516 = true := by
  decide +kernel
def t81515 : CertTree := (.conflictDup 3 5 7 9)
theorem t81515_ok : checkTreeNode 11 72 10 [1,0,6,8,5,2,0,4,9,3] [] [] t81515 = true := by
  decide +kernel
def t81514 : CertTree := (.conflictDup 3 5 6 8)
theorem t81514_ok : checkTreeNode 11 72 10 [1,0,6,8,5,2,9,4,0,3] [] [] t81514 = true := by
  decide +kernel
def t81513 : CertTree := (.conflictDup 1 3 3 6)
theorem t81513_ok : checkTreeNode 11 72 10 [1,9,6,8,5,2,0,4,0,3] [] [] t81513 = true := by
  decide +kernel
def t81512 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t81512_ok : checkTreeNode 11 72 10 [1,0,6,8,5,2,0,4,0,3] [9] [] t81512 = true := by
  decide +kernel
def t81511 : CertTree := (.branch false t119987 [(3,t119988),(6,t119989),(8,t119990)])
theorem t81511_ok : checkTreeNode 11 72 10 [1,8,6,0,5,2,0,4,0,3] [] [] t81511 = true := by
  dsimp only [t81511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119987_ok,t119988_ok,t119989_ok,t119990_ok]
  decide +kernel
def t47699 : CertTree := (.advance 7 9 t81528)
theorem t47699_ok : checkTreeNode 11 72 9 [1,0,7,6,0,2,0,4,5,3] [] [] t47699 = true := by
  dsimp only [t47699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81528_ok]
  decide +kernel
def t47698 : CertTree := (.advance 7 9 t81527)
theorem t47698_ok : checkTreeNode 11 72 9 [1,0,6,7,0,2,0,4,5,3] [] [] t47698 = true := by
  dsimp only [t47698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81527_ok]
  decide +kernel
def t47697 : CertTree := (.advance 7 9 t81526)
theorem t47697_ok : checkTreeNode 11 72 9 [1,6,0,0,0,2,0,4,5,3] [] [] t47697 = true := by
  dsimp only [t47697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81526_ok]
  decide +kernel
def t47696 : CertTree := (.conflictDup 5 7 7 9)
theorem t47696_ok : checkTreeNode 11 72 9 [1,0,0,0,5,2,8,4,6,3] [] [] t47696 = true := by
  decide +kernel
def t47695 : CertTree := (.conflictDup 3 5 7 10)
theorem t47695_ok : checkTreeNode 11 72 9 [1,0,0,8,5,2,0,4,6,3] [] [] t47695 = true := by
  decide +kernel
def t47694 : CertTree := (.advance 8 10 t81525)
theorem t47694_ok : checkTreeNode 11 72 9 [1,0,8,0,5,2,0,4,6,3] [] [] t47694 = true := by
  dsimp only [t47694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81525_ok]
  decide +kernel
def t47693 : CertTree := (.conflictDup 0 2 8 10)
theorem t47693_ok : checkTreeNode 11 72 9 [1,8,0,0,5,2,0,4,6,3] [] [] t47693 = true := by
  decide +kernel
def t47692 : CertTree := (.dual 8 [(1,p 0x2a41cc1ce51a5922082),(1,p 0x1ce71238a1082)] [])
theorem t47692_ok : checkTreeNode 11 72 9 [1,0,0,0,5,2,0,4,6,3] [8] [] t47692 = true := by
  decide +kernel
def t47691 : CertTree := (.conflictDup 3 5 8 10)
theorem t47691_ok : checkTreeNode 11 72 9 [1,0,0,6,5,2,0,4,8,3] [] [] t47691 = true := by
  decide +kernel
def t47690 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t47690_ok : checkTreeNode 11 72 9 [1,0,0,6,5,2,8,4,0,3] [] [] t47690 = true := by
  decide +kernel
def t47689 : CertTree := (.branch false t81521 [(1,t81522),(6,t81523),(8,t81524)])
theorem t47689_ok : checkTreeNode 11 72 9 [1,0,8,6,5,2,0,4,0,3] [] [] t47689 = true := by
  dsimp only [t47689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81521_ok,t81522_ok,t81523_ok,t81524_ok]
  decide +kernel
def t47688 : CertTree := (.advance 0 2 t81520)
theorem t47688_ok : checkTreeNode 11 72 9 [1,8,0,6,5,2,0,4,0,3] [] [] t47688 = true := by
  dsimp only [t47688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81520_ok]
  decide +kernel
def t47687 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t47687_ok : checkTreeNode 11 72 9 [1,0,0,6,5,2,0,4,0,3] [8] [] t47687 = true := by
  decide +kernel
def t47686 : CertTree := (.branch false t81516 [(1,t81517),(3,t81518),(6,t81519)])
theorem t47686_ok : checkTreeNode 11 72 9 [1,0,6,0,5,2,0,4,8,3] [] [] t47686 = true := by
  dsimp only [t47686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81516_ok,t81517_ok,t81518_ok,t81519_ok]
  decide +kernel
def t47685 : CertTree := (.dual 4 [(1,p 0xa94940d10830e1882)] [])
theorem t47685_ok : checkTreeNode 11 72 9 [1,0,6,0,5,2,8,4,0,3] [] [] t47685 = true := by
  decide +kernel
def t47684 : CertTree := (.branch false t81512 [(1,t81513),(6,t81514),(8,t81515)])
theorem t47684_ok : checkTreeNode 11 72 9 [1,0,6,8,5,2,0,4,0,3] [] [] t47684 = true := by
  dsimp only [t47684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81512_ok,t81513_ok,t81514_ok,t81515_ok]
  decide +kernel
def t47683 : CertTree := (.advance 0 2 t81511)
theorem t47683_ok : checkTreeNode 11 72 9 [1,8,6,0,5,2,0,4,0,3] [] [] t47683 = true := by
  dsimp only [t47683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81511_ok]
  decide +kernel
def t47682 : CertTree := (.dual 10000 [(714,p 0xa94941528e614728f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t47682_ok : checkTreeNode 11 72 9 [1,0,6,0,5,2,0,4,0,3] [8] [] t47682 = true := by
  decide +kernel
def t23996 : CertTree := (.conflictDup 5 7 7 9)
theorem t23996_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,7,4,5,3] [] [] t23996 = true := by
  decide +kernel
def t23995 : CertTree := (.conflictDup 4 6 7 9)
theorem t23995_ok : checkTreeNode 11 72 8 [1,0,0,6,7,2,0,4,5,3] [] [] t23995 = true := by
  decide +kernel
def t23994 : CertTree := (.advance 8 10 t47699)
theorem t23994_ok : checkTreeNode 11 72 8 [1,0,7,6,0,2,0,4,5,3] [] [] t23994 = true := by
  dsimp only [t23994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47699_ok]
  decide +kernel
def t23993 : CertTree := (.conflictDup 0 2 8 10)
theorem t23993_ok : checkTreeNode 11 72 8 [1,7,0,6,0,2,0,4,5,3] [] [] t23993 = true := by
  decide +kernel
def t23992 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t23992_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,0,4,5,3] [7] [] t23992 = true := by
  decide +kernel
def t23991 : CertTree := (.conflictDup 5 7 7 9)
theorem t23991_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,7,4,5,3] [] [] t23991 = true := by
  decide +kernel
def t23990 : CertTree := (.conflictDup 4 6 7 9)
theorem t23990_ok : checkTreeNode 11 72 8 [1,0,6,0,7,2,0,4,5,3] [] [] t23990 = true := by
  decide +kernel
def t23989 : CertTree := (.advance 8 10 t47698)
theorem t23989_ok : checkTreeNode 11 72 8 [1,0,6,7,0,2,0,4,5,3] [] [] t23989 = true := by
  dsimp only [t23989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47698_ok]
  decide +kernel
def t23988 : CertTree := (.conflictDup 0 2 8 10)
theorem t23988_ok : checkTreeNode 11 72 8 [1,7,6,0,0,2,0,4,5,3] [] [] t23988 = true := by
  decide +kernel
def t23987 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23987_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,0,4,5,3] [7] [] t23987 = true := by
  decide +kernel
def t23986 : CertTree := (.advance 8 10 t47697)
theorem t23986_ok : checkTreeNode 11 72 8 [1,6,0,0,0,2,0,4,5,3] [] [] t23986 = true := by
  dsimp only [t23986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47697_ok]
  decide +kernel
def t23985 : CertTree := (.branch false t47692 [(1,t47693),(2,t47694),(3,t47695),(6,t47696)])
theorem t23985_ok : checkTreeNode 11 72 8 [1,0,0,0,5,2,0,4,6,3] [] [] t23985 = true := by
  dsimp only [t23985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47692_ok,t47693_ok,t47694_ok,t47695_ok,t47696_ok]
  decide +kernel
def t23984 : CertTree := (.branch false t47687 [(1,t47688),(2,t47689),(6,t47690),(8,t47691)])
theorem t23984_ok : checkTreeNode 11 72 8 [1,0,0,6,5,2,0,4,0,3] [] [] t23984 = true := by
  dsimp only [t23984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47687_ok,t47688_ok,t47689_ok,t47690_ok,t47691_ok]
  decide +kernel
def t23983 : CertTree := (.branch false t47682 [(1,t47683),(3,t47684),(6,t47685),(8,t47686)])
theorem t23983_ok : checkTreeNode 11 72 8 [1,0,6,0,5,2,0,4,0,3] [] [] t23983 = true := by
  dsimp only [t23983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47682_ok,t47683_ok,t47684_ok,t47685_ok,t47686_ok]
  decide +kernel
def t9448 : CertTree := (.conflictDup 5 7 8 10)
theorem t9448_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,6,4,5,3] [] [] t9448 = true := by
  decide +kernel
def t9447 : CertTree := (.conflictDup 4 6 8 10)
theorem t9447_ok : checkTreeNode 11 72 7 [1,0,0,0,6,2,0,4,5,3] [] [] t9447 = true := by
  decide +kernel
def t9446 : CertTree := (.branch false t23992 [(1,t23993),(2,t23994),(4,t23995),(6,t23996)])
theorem t9446_ok : checkTreeNode 11 72 7 [1,0,0,6,0,2,0,4,5,3] [] [] t9446 = true := by
  dsimp only [t9446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23992_ok,t23993_ok,t23994_ok,t23995_ok,t23996_ok]
  decide +kernel
def t9445 : CertTree := (.branch false t23987 [(1,t23988),(3,t23989),(4,t23990),(6,t23991)])
theorem t9445_ok : checkTreeNode 11 72 7 [1,0,6,0,0,2,0,4,5,3] [] [] t9445 = true := by
  dsimp only [t9445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23987_ok,t23988_ok,t23989_ok,t23990_ok,t23991_ok]
  decide +kernel
def t9444 : CertTree := (.advance 0 2 t23986)
theorem t9444_ok : checkTreeNode 11 72 7 [1,6,0,0,0,2,0,4,5,3] [] [] t9444 = true := by
  dsimp only [t9444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23986_ok]
  decide +kernel
def t9443 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t9443_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,0,4,5,3] [6] [] t9443 = true := by
  decide +kernel
def t9442 : CertTree := (.advance 4 6 t23985)
theorem t9442_ok : checkTreeNode 11 72 7 [1,0,0,0,5,2,0,4,6,3] [] [] t9442 = true := by
  dsimp only [t9442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23985_ok]
  decide +kernel
def t9441 : CertTree := (.dual 10001 [(304,p 0xa94940a49c524c29252279e3882),(237,p 0xa94940a49c524c29251e7922082),(168,p 0x54a4a0524e29261e48e1882),(507,p 0x29291238e1882),(1115,p 0x29291238a1082)] [])
theorem t9441_ok : checkTreeNode 11 72 7 [1,0,0,0,5,2,6,4,0,3] [] [] t9441 = true := by
  decide +kernel
def t9440 : CertTree := (.advance 4 6 t23984)
theorem t9440_ok : checkTreeNode 11 72 7 [1,0,0,6,5,2,0,4,0,3] [] [] t9440 = true := by
  dsimp only [t9440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23984_ok]
  decide +kernel
def t9439 : CertTree := (.advance 4 6 t23983)
theorem t9439_ok : checkTreeNode 11 72 7 [1,0,6,0,5,2,0,4,0,3] [] [] t9439 = true := by
  dsimp only [t9439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23983_ok]
  decide +kernel
def t9438 : CertTree := (.conflictDup 0 2 4 6)
theorem t9438_ok : checkTreeNode 11 72 7 [1,6,0,0,5,2,0,4,0,3] [] [] t9438 = true := by
  decide +kernel
def t9437 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t9437_ok : checkTreeNode 11 72 7 [1,0,0,0,5,2,0,4,0,3] [6] [] t9437 = true := by
  decide +kernel
def t2892 : CertTree := (.dual 10001 [(833,p 0x1554839879a5922082),(834,p 0x1544739879a48e1882),(833,p 0x44739c59238a1082)] [])
theorem t2892_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,0,4,3] [5] [] t2892 = true := by
  decide +kernel
def t2891 : CertTree := (.branch false t9443 [(1,t9444),(2,t9445),(3,t9446),(4,t9447),(6,t9448)])
theorem t2891_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,4,5,3] [] [] t2891 = true := by
  dsimp only [t2891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9443_ok,t9444_ok,t9445_ok,t9446_ok,t9447_ok,t9448_ok]
  decide +kernel
def t2890 : CertTree := (.dual 10001 [(435,p 0x15292814938a4988a26922082),(652,p 0x15292814938a49889a4922082),(435,p 0x5494a069248e1882),(869,p 0x59238a1082)] [])
theorem t2890_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,5,4,0,3] [] [] t2890 = true := by
  decide +kernel
def t2889 : CertTree := (.branch false t9437 [(1,t9438),(2,t9439),(3,t9440),(6,t9441),(8,t9442)])
theorem t2889_ok : checkTreeNode 11 72 6 [1,0,0,0,5,2,0,4,0,3] [] [] t2889 = true := by
  dsimp only [t2889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9437_ok,t9438_ok,t9439_ok,t9440_ok,t9441_ok,t9442_ok]
  decide +kernel
end Pure11L72
