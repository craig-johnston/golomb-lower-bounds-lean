import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226204 : CertTree := (.conflictDup 2 5 6 10)
theorem t226204_ok : checkTreeNode 11 72 16 [1,10,7,6,14,2,15,3,5,4] [] [] t226204 = true := by
  decide +kernel
def t226203 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t226203_ok : checkTreeNode 11 72 16 [1,10,7,6,14,2,0,3,5,4] [15] [] t226203 = true := by
  decide +kernel
def t226202 : CertTree := (.conflictDup 0 3 6 9)
theorem t226202_ok : checkTreeNode 11 72 16 [1,6,15,10,11,2,14,3,5,4] [] [] t226202 = true := by
  decide +kernel
def t226201 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226201_ok : checkTreeNode 11 72 16 [1,6,0,10,11,2,14,3,5,4] [15] [] t226201 = true := by
  decide +kernel
def t221196 : CertTree := (.conflictDup 1 3 6 8)
theorem t221196_ok : checkTreeNode 11 72 15 [1,10,7,6,0,2,14,3,5,4] [] [] t221196 = true := by
  decide +kernel
def t221195 : CertTree := (.branch false t226203 [(6,t226204)])
theorem t221195_ok : checkTreeNode 11 72 15 [1,10,7,6,14,2,0,3,5,4] [] [] t221195 = true := by
  dsimp only [t221195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226203_ok,t226204_ok]
  decide +kernel
def t221194 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t221194_ok : checkTreeNode 11 72 15 [1,10,7,6,0,2,0,3,5,4] [14] [] t221194 = true := by
  decide +kernel
def t221193 : CertTree := (.conflictDup 0 3 6 8)
theorem t221193_ok : checkTreeNode 11 72 15 [1,10,6,7,0,2,14,3,5,4] [] [] t221193 = true := by
  decide +kernel
def t221192 : CertTree := (.conflictDup 1 3 4 6)
theorem t221192_ok : checkTreeNode 11 72 15 [1,10,6,7,14,2,0,3,5,4] [] [] t221192 = true := by
  decide +kernel
def t221191 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t221191_ok : checkTreeNode 11 72 15 [1,10,6,7,0,2,0,3,5,4] [14] [] t221191 = true := by
  decide +kernel
def t221190 : CertTree := (.branch false t226201 [(2,t226202)])
theorem t221190_ok : checkTreeNode 11 72 15 [1,6,0,10,11,2,14,3,5,4] [] [] t221190 = true := by
  dsimp only [t221190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226201_ok,t226202_ok]
  decide +kernel
def t221189 : CertTree := (.conflictDup 0 3 3 5)
theorem t221189_ok : checkTreeNode 11 72 15 [1,6,14,10,11,2,0,3,5,4] [] [] t221189 = true := by
  decide +kernel
def t221188 : CertTree := (.dual 1 [] [])
theorem t221188_ok : checkTreeNode 11 72 15 [1,6,0,10,11,2,0,3,5,4] [14] [] t221188 = true := by
  decide +kernel
def t221187 : CertTree := (.conflictDup 1 3 6 8)
theorem t221187_ok : checkTreeNode 11 72 15 [1,6,11,10,13,2,14,3,5,4] [] [] t221187 = true := by
  decide +kernel
def t221186 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221186_ok : checkTreeNode 11 72 15 [1,6,11,10,13,2,0,3,5,4] [14] [] t221186 = true := by
  decide +kernel
def t221185 : CertTree := (.conflictDup 3 6 6 10)
theorem t221185_ok : checkTreeNode 11 72 15 [1,6,10,11,13,2,14,3,5,4] [] [] t221185 = true := by
  decide +kernel
def t221184 : CertTree := (.dual 6 [(1,p 0x2a41cc)] [])
theorem t221184_ok : checkTreeNode 11 72 15 [1,6,10,11,13,2,0,3,5,4] [14] [] t221184 = true := by
  decide +kernel
def t221183 : CertTree := (.conflictDup 1 3 5 8)
theorem t221183_ok : checkTreeNode 11 72 15 [1,11,8,0,5,2,14,3,6,4] [] [] t221183 = true := by
  decide +kernel
def t221182 : CertTree := (.conflictDup 1 3 3 5)
theorem t221182_ok : checkTreeNode 11 72 15 [1,11,8,14,5,2,0,3,6,4] [] [] t221182 = true := by
  decide +kernel
def t221181 : CertTree := (.dual 7 [(1,p 0x2641cc20e51a2906)] [])
theorem t221181_ok : checkTreeNode 11 72 15 [1,11,8,0,5,2,0,3,6,4] [14] [] t221181 = true := by
  decide +kernel
def t209670 : CertTree := (.branch false t221194 [(4,t221195),(6,t221196)])
theorem t209670_ok : checkTreeNode 11 72 14 [1,10,7,6,0,2,0,3,5,4] [] [] t209670 = true := by
  dsimp only [t209670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221194_ok,t221195_ok,t221196_ok]
  decide +kernel
def t209669 : CertTree := (.branch false t221191 [(4,t221192),(6,t221193)])
theorem t209669_ok : checkTreeNode 11 72 14 [1,10,6,7,0,2,0,3,5,4] [] [] t209669 = true := by
  dsimp only [t209669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221191_ok,t221192_ok,t221193_ok]
  decide +kernel
def t209668 : CertTree := (.branch false t221188 [(2,t221189),(6,t221190)])
theorem t209668_ok : checkTreeNode 11 72 14 [1,6,0,10,11,2,0,3,5,4] [] [] t209668 = true := by
  dsimp only [t209668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221188_ok,t221189_ok,t221190_ok]
  decide +kernel
def t209667 : CertTree := (.conflictDup 2 4 6 9)
theorem t209667_ok : checkTreeNode 11 72 14 [1,6,11,10,0,2,13,3,5,4] [] [] t209667 = true := by
  decide +kernel
def t209666 : CertTree := (.branch false t221186 [(6,t221187)])
theorem t209666_ok : checkTreeNode 11 72 14 [1,6,11,10,13,2,0,3,5,4] [] [] t209666 = true := by
  dsimp only [t209666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221186_ok,t221187_ok]
  decide +kernel
def t209665 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209665_ok : checkTreeNode 11 72 14 [1,6,11,10,0,2,0,3,5,4] [13] [] t209665 = true := by
  decide +kernel
def t209664 : CertTree := (.conflictDup 2 4 6 9)
theorem t209664_ok : checkTreeNode 11 72 14 [1,6,10,11,0,2,13,3,5,4] [] [] t209664 = true := by
  decide +kernel
def t209663 : CertTree := (.branch false t221184 [(6,t221185)])
theorem t209663_ok : checkTreeNode 11 72 14 [1,6,10,11,13,2,0,3,5,4] [] [] t209663 = true := by
  dsimp only [t209663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221184_ok,t221185_ok]
  decide +kernel
def t209662 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t209662_ok : checkTreeNode 11 72 14 [1,6,10,11,0,2,0,3,5,4] [13] [] t209662 = true := by
  decide +kernel
def t209661 : CertTree := (.branch false t221181 [(3,t221182),(6,t221183)])
theorem t209661_ok : checkTreeNode 11 72 14 [1,11,8,0,5,2,0,3,6,4] [] [] t209661 = true := by
  dsimp only [t209661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221181_ok,t221182_ok,t221183_ok]
  decide +kernel
def t187374 : CertTree := (.advance 2 4 t209670)
theorem t187374_ok : checkTreeNode 11 72 13 [1,10,7,6,0,2,0,3,5,4] [] [] t187374 = true := by
  dsimp only [t187374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209670_ok]
  decide +kernel
def t187373 : CertTree := (.advance 2 4 t209669)
theorem t187373_ok : checkTreeNode 11 72 13 [1,10,6,7,0,2,0,3,5,4] [] [] t187373 = true := by
  dsimp only [t187373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209669_ok]
  decide +kernel
def t187372 : CertTree := (.advance 4 6 t209668)
theorem t187372_ok : checkTreeNode 11 72 13 [1,6,0,10,11,2,0,3,5,4] [] [] t187372 = true := by
  dsimp only [t187372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209668_ok]
  decide +kernel
def t187371 : CertTree := (.branch false t209665 [(4,t209666),(6,t209667)])
theorem t187371_ok : checkTreeNode 11 72 13 [1,6,11,10,0,2,0,3,5,4] [] [] t187371 = true := by
  dsimp only [t187371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209665_ok,t209666_ok,t209667_ok]
  decide +kernel
def t187370 : CertTree := (.branch false t209662 [(4,t209663),(6,t209664)])
theorem t187370_ok : checkTreeNode 11 72 13 [1,6,10,11,0,2,0,3,5,4] [] [] t187370 = true := by
  dsimp only [t187370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209662_ok,t209663_ok,t209664_ok]
  decide +kernel
def t187369 : CertTree := (.conflictDup 2 4 4 7)
theorem t187369_ok : checkTreeNode 11 72 13 [1,0,8,11,5,2,12,3,6,4] [] [] t187369 = true := by
  decide +kernel
def t187368 : CertTree := (.conflictDup 0 2 7 10)
theorem t187368_ok : checkTreeNode 11 72 13 [1,12,8,11,5,2,0,3,6,4] [] [] t187368 = true := by
  decide +kernel
def t187367 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t187367_ok : checkTreeNode 11 72 13 [1,0,8,11,5,2,0,3,6,4] [12] [] t187367 = true := by
  decide +kernel
def t187366 : CertTree := (.advance 7 10 t209661)
theorem t187366_ok : checkTreeNode 11 72 13 [1,11,8,0,5,2,0,3,6,4] [] [] t187366 = true := by
  dsimp only [t187366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209661_ok]
  decide +kernel
def t156454 : CertTree := (.advance 7 10 t187374)
theorem t156454_ok : checkTreeNode 11 72 12 [1,10,7,6,0,2,0,3,5,4] [] [] t156454 = true := by
  dsimp only [t156454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187374_ok]
  decide +kernel
def t156453 : CertTree := (.advance 7 10 t187373)
theorem t156453_ok : checkTreeNode 11 72 12 [1,10,6,7,0,2,0,3,5,4] [] [] t156453 = true := by
  dsimp only [t156453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187373_ok]
  decide +kernel
def t156452 : CertTree := (.dual 10000 [(682,p 0x1a314824418820c2),(454,p 0x1a314824418818c2),(1591,p 0xd14a40e18c4),(228,p 0x18a50e18c4),(227,p 0x294a)] [])
theorem t156452_ok : checkTreeNode 11 72 12 [1,6,0,10,0,2,11,3,5,4] [] [] t156452 = true := by
  decide +kernel
def t156451 : CertTree := (.advance 7 10 t187372)
theorem t156451_ok : checkTreeNode 11 72 12 [1,6,0,10,11,2,0,3,5,4] [] [] t156451 = true := by
  dsimp only [t156451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187372_ok]
  decide +kernel
def t156450 : CertTree := (.advance 7 10 t187371)
theorem t156450_ok : checkTreeNode 11 72 12 [1,6,11,10,0,2,0,3,5,4] [] [] t156450 = true := by
  dsimp only [t156450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187371_ok]
  decide +kernel
def t156449 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t156449_ok : checkTreeNode 11 72 12 [1,6,0,10,0,2,0,3,5,4] [11] [] t156449 = true := by
  decide +kernel
def t156448 : CertTree := (.conflictDup 1 3 5 8)
theorem t156448_ok : checkTreeNode 11 72 12 [1,6,10,0,0,2,11,3,5,4] [] [] t156448 = true := by
  decide +kernel
def t156447 : CertTree := (.dual 10000 [(3333,p 0x4473982108),(6667,p 0x2108)] [])
theorem t156447_ok : checkTreeNode 11 72 12 [1,6,10,0,11,2,0,3,5,4] [] [] t156447 = true := by
  decide +kernel
def t156446 : CertTree := (.advance 7 10 t187370)
theorem t156446_ok : checkTreeNode 11 72 12 [1,6,10,11,0,2,0,3,5,4] [] [] t156446 = true := by
  dsimp only [t156446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187370_ok]
  decide +kernel
def t156445 : CertTree := (.dual 10000 [(455,p 0x1524e61a68841842082102),(227,p 0x1320e61a68841842082102),(454,p 0x990730d34420c2104),(1591,p 0x20e71a2908),(228,p 0x1ce71a2108),(227,p 0x162108)] [])
theorem t156445_ok : checkTreeNode 11 72 12 [1,6,10,0,0,2,0,3,5,4] [11] [] t156445 = true := by
  decide +kernel
def t156444 : CertTree := (.conflictDup 5 7 7 10)
theorem t156444_ok : checkTreeNode 11 72 12 [1,0,8,0,5,2,11,3,6,4] [] [] t156444 = true := by
  decide +kernel
def t156443 : CertTree := (.branch false t187367 [(1,t187368),(6,t187369)])
theorem t156443_ok : checkTreeNode 11 72 12 [1,0,8,11,5,2,0,3,6,4] [] [] t156443 = true := by
  dsimp only [t156443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187367_ok,t187368_ok,t187369_ok]
  decide +kernel
def t156442 : CertTree := (.advance 0 2 t187366)
theorem t156442_ok : checkTreeNode 11 72 12 [1,11,8,0,5,2,0,3,6,4] [] [] t156442 = true := by
  dsimp only [t156442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187366_ok]
  decide +kernel
def t156441 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t156441_ok : checkTreeNode 11 72 12 [1,0,8,0,5,2,0,3,6,4] [11] [] t156441 = true := by
  decide +kernel
def t119313 : CertTree := (.conflictDup 5 7 7 10)
theorem t119313_ok : checkTreeNode 11 72 11 [1,0,7,6,0,2,10,3,5,4] [] [] t119313 = true := by
  decide +kernel
def t119312 : CertTree := (.conflictDup 4 6 7 10)
theorem t119312_ok : checkTreeNode 11 72 11 [1,0,7,6,10,2,0,3,5,4] [] [] t119312 = true := by
  decide +kernel
def t119311 : CertTree := (.advance 0 2 t156454)
theorem t119311_ok : checkTreeNode 11 72 11 [1,10,7,6,0,2,0,3,5,4] [] [] t119311 = true := by
  dsimp only [t119311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156454_ok]
  decide +kernel
def t119310 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119310_ok : checkTreeNode 11 72 11 [1,0,7,6,0,2,0,3,5,4] [10] [] t119310 = true := by
  decide +kernel
def t119309 : CertTree := (.conflictDup 5 7 7 10)
theorem t119309_ok : checkTreeNode 11 72 11 [1,0,6,7,0,2,10,3,5,4] [] [] t119309 = true := by
  decide +kernel
def t119308 : CertTree := (.conflictDup 4 6 7 10)
theorem t119308_ok : checkTreeNode 11 72 11 [1,0,6,7,10,2,0,3,5,4] [] [] t119308 = true := by
  decide +kernel
def t119307 : CertTree := (.advance 0 2 t156453)
theorem t119307_ok : checkTreeNode 11 72 11 [1,10,6,7,0,2,0,3,5,4] [] [] t119307 = true := by
  dsimp only [t119307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156453_ok]
  decide +kernel
def t119306 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t119306_ok : checkTreeNode 11 72 11 [1,0,6,7,0,2,0,3,5,4] [10] [] t119306 = true := by
  decide +kernel
def t119305 : CertTree := (.conflictDup 5 7 7 10)
theorem t119305_ok : checkTreeNode 11 72 11 [1,6,0,0,0,2,10,3,5,4] [] [] t119305 = true := by
  decide +kernel
def t119304 : CertTree := (.conflictDup 4 6 7 10)
theorem t119304_ok : checkTreeNode 11 72 11 [1,6,0,0,10,2,0,3,5,4] [] [] t119304 = true := by
  decide +kernel
def t119303 : CertTree := (.branch false t156449 [(2,t156450),(4,t156451),(6,t156452)])
theorem t119303_ok : checkTreeNode 11 72 11 [1,6,0,10,0,2,0,3,5,4] [] [] t119303 = true := by
  dsimp only [t119303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156449_ok,t156450_ok,t156451_ok,t156452_ok]
  decide +kernel
def t119302 : CertTree := (.branch false t156445 [(3,t156446),(4,t156447),(6,t156448)])
theorem t119302_ok : checkTreeNode 11 72 11 [1,6,10,0,0,2,0,3,5,4] [] [] t119302 = true := by
  dsimp only [t119302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156445_ok,t156446_ok,t156447_ok,t156448_ok]
  decide +kernel
def t119301 : CertTree := (.dual 10000 [(455,p 0x2a49cc34d24418820c2),(227,p 0x2641cc34d24418820c2),(454,p 0x2641cc34d24418818c2),(1591,p 0x20e71a58e18c4),(228,p 0x1ce71a48e18c4),(227,p 0x162108)] [])
theorem t119301_ok : checkTreeNode 11 72 11 [1,6,0,0,0,2,0,3,5,4] [10] [] t119301 = true := by
  decide +kernel
def t119300 : CertTree := (.branch false t156441 [(1,t156442),(3,t156443),(6,t156444)])
theorem t119300_ok : checkTreeNode 11 72 11 [1,0,8,0,5,2,0,3,6,4] [] [] t119300 = true := by
  dsimp only [t119300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156441_ok,t156442_ok,t156443_ok,t156444_ok]
  decide +kernel
def t119299 : CertTree := (.conflictDup 3 6 7 9)
theorem t119299_ok : checkTreeNode 11 72 11 [1,8,0,6,5,2,0,3,10,4] [] [] t119299 = true := by
  decide +kernel
def t119298 : CertTree := (.conflictDup 3 6 6 8)
theorem t119298_ok : checkTreeNode 11 72 11 [1,8,0,6,5,2,10,3,0,4] [] [] t119298 = true := by
  decide +kernel
def t119297 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t119297_ok : checkTreeNode 11 72 11 [1,8,10,6,5,2,0,3,0,4] [] [] t119297 = true := by
  decide +kernel
def t119296 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t119296_ok : checkTreeNode 11 72 11 [1,8,0,6,5,2,0,3,0,4] [10] [] t119296 = true := by
  decide +kernel
def t119295 : CertTree := (.conflictDup 1 3 8 10)
theorem t119295_ok : checkTreeNode 11 72 11 [1,8,6,0,5,2,0,3,10,4] [] [] t119295 = true := by
  decide +kernel
def t119294 : CertTree := (.conflictDup 0 3 5 8)
theorem t119294_ok : checkTreeNode 11 72 11 [1,8,6,0,5,2,10,3,0,4] [] [] t119294 = true := by
  decide +kernel
def t119293 : CertTree := (.conflictDup 0 3 3 5)
theorem t119293_ok : checkTreeNode 11 72 11 [1,8,6,10,5,2,0,3,0,4] [] [] t119293 = true := by
  decide +kernel
def t119292 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t119292_ok : checkTreeNode 11 72 11 [1,8,6,0,5,2,0,3,0,4] [10] [] t119292 = true := by
  decide +kernel
def t80891 : CertTree := (.branch false t119310 [(1,t119311),(4,t119312),(6,t119313)])
theorem t80891_ok : checkTreeNode 11 72 10 [1,0,7,6,0,2,0,3,5,4] [] [] t80891 = true := by
  dsimp only [t80891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119310_ok,t119311_ok,t119312_ok,t119313_ok]
  decide +kernel
def t80890 : CertTree := (.branch false t119306 [(1,t119307),(4,t119308),(6,t119309)])
theorem t80890_ok : checkTreeNode 11 72 10 [1,0,6,7,0,2,0,3,5,4] [] [] t80890 = true := by
  dsimp only [t80890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119306_ok,t119307_ok,t119308_ok,t119309_ok]
  decide +kernel
def t80889 : CertTree := (.branch false t119301 [(2,t119302),(3,t119303),(4,t119304),(6,t119305)])
theorem t80889_ok : checkTreeNode 11 72 10 [1,6,0,0,0,2,0,3,5,4] [] [] t80889 = true := by
  dsimp only [t80889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119301_ok,t119302_ok,t119303_ok,t119304_ok,t119305_ok]
  decide +kernel
def t80888 : CertTree := (.advance 8 10 t119300)
theorem t80888_ok : checkTreeNode 11 72 10 [1,0,8,0,5,2,0,3,6,4] [] [] t80888 = true := by
  dsimp only [t80888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119300_ok]
  decide +kernel
def t80887 : CertTree := (.branch false t119296 [(2,t119297),(6,t119298),(8,t119299)])
theorem t80887_ok : checkTreeNode 11 72 10 [1,8,0,6,5,2,0,3,0,4] [] [] t80887 = true := by
  dsimp only [t80887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119296_ok,t119297_ok,t119298_ok,t119299_ok]
  decide +kernel
def t80886 : CertTree := (.conflictDup 6 8 8 10)
theorem t80886_ok : checkTreeNode 11 72 10 [1,0,6,0,5,2,9,3,8,4] [] [] t80886 = true := by
  decide +kernel
def t80885 : CertTree := (.conflictDup 2 4 7 10)
theorem t80885_ok : checkTreeNode 11 72 10 [1,0,6,9,5,2,0,3,8,4] [] [] t80885 = true := by
  decide +kernel
def t80884 : CertTree := (.conflictDup 1 3 7 10)
theorem t80884_ok : checkTreeNode 11 72 10 [1,9,6,0,5,2,0,3,8,4] [] [] t80884 = true := by
  decide +kernel
def t80883 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80883_ok : checkTreeNode 11 72 10 [1,0,6,0,5,2,0,3,8,4] [9] [] t80883 = true := by
  decide +kernel
def t80882 : CertTree := (.branch false t119292 [(3,t119293),(6,t119294),(8,t119295)])
theorem t80882_ok : checkTreeNode 11 72 10 [1,8,6,0,5,2,0,3,0,4] [] [] t80882 = true := by
  dsimp only [t80882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119292_ok,t119293_ok,t119294_ok,t119295_ok]
  decide +kernel
def t47197 : CertTree := (.advance 8 10 t80891)
theorem t47197_ok : checkTreeNode 11 72 9 [1,0,7,6,0,2,0,3,5,4] [] [] t47197 = true := by
  dsimp only [t47197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80891_ok]
  decide +kernel
def t47196 : CertTree := (.advance 8 10 t80890)
theorem t47196_ok : checkTreeNode 11 72 9 [1,0,6,7,0,2,0,3,5,4] [] [] t47196 = true := by
  dsimp only [t47196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80890_ok]
  decide +kernel
def t47195 : CertTree := (.advance 8 10 t80889)
theorem t47195_ok : checkTreeNode 11 72 9 [1,6,0,0,0,2,0,3,5,4] [] [] t47195 = true := by
  dsimp only [t47195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80889_ok]
  decide +kernel
def t47194 : CertTree := (.conflictDup 5 7 8 10)
theorem t47194_ok : checkTreeNode 11 72 9 [1,0,0,0,5,2,8,3,6,4] [] [] t47194 = true := by
  decide +kernel
def t47193 : CertTree := (.conflictDup 3 5 7 10)
theorem t47193_ok : checkTreeNode 11 72 9 [1,0,0,8,5,2,0,3,6,4] [] [] t47193 = true := by
  decide +kernel
def t47192 : CertTree := (.advance 7 9 t80888)
theorem t47192_ok : checkTreeNode 11 72 9 [1,0,8,0,5,2,0,3,6,4] [] [] t47192 = true := by
  dsimp only [t47192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80888_ok]
  decide +kernel
def t47191 : CertTree := (.conflictDup 0 2 7 9)
theorem t47191_ok : checkTreeNode 11 72 9 [1,8,0,0,5,2,0,3,6,4] [] [] t47191 = true := by
  decide +kernel
def t47190 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t47190_ok : checkTreeNode 11 72 9 [1,0,0,0,5,2,0,3,6,4] [8] [] t47190 = true := by
  decide +kernel
def t47189 : CertTree := (.conflictDup 3 5 7 9)
theorem t47189_ok : checkTreeNode 11 72 9 [1,0,0,6,5,2,0,3,8,4] [] [] t47189 = true := by
  decide +kernel
def t47188 : CertTree := (.conflictDup 3 5 6 8)
theorem t47188_ok : checkTreeNode 11 72 9 [1,0,0,6,5,2,8,3,0,4] [] [] t47188 = true := by
  decide +kernel
def t47187 : CertTree := (.dual 16 [(1,p 0x1529282241cc20e5122082),(2,p 0x1529282241cc1ce50e1882),(1,p 0x1529280a1082)] [])
theorem t47187_ok : checkTreeNode 11 72 9 [1,0,8,6,5,2,0,3,0,4] [] [] t47187 = true := by
  decide +kernel
def t47186 : CertTree := (.advance 0 2 t80887)
theorem t47186_ok : checkTreeNode 11 72 9 [1,8,0,6,5,2,0,3,0,4] [] [] t47186 = true := by
  dsimp only [t47186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80887_ok]
  decide +kernel
def t47185 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t47185_ok : checkTreeNode 11 72 9 [1,0,0,6,5,2,0,3,0,4] [8] [] t47185 = true := by
  decide +kernel
def t47184 : CertTree := (.branch false t80883 [(1,t80884),(3,t80885),(6,t80886)])
theorem t47184_ok : checkTreeNode 11 72 9 [1,0,6,0,5,2,0,3,8,4] [] [] t47184 = true := by
  dsimp only [t47184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80883_ok,t80884_ok,t80885_ok,t80886_ok]
  decide +kernel
def t47183 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t47183_ok : checkTreeNode 11 72 9 [1,0,6,0,5,2,8,3,0,4] [] [] t47183 = true := by
  decide +kernel
def t47182 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t47182_ok : checkTreeNode 11 72 9 [1,0,6,8,5,2,0,3,0,4] [] [] t47182 = true := by
  decide +kernel
def t47181 : CertTree := (.advance 0 2 t80882)
theorem t47181_ok : checkTreeNode 11 72 9 [1,8,6,0,5,2,0,3,0,4] [] [] t47181 = true := by
  dsimp only [t47181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80882_ok]
  decide +kernel
def t47180 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t47180_ok : checkTreeNode 11 72 9 [1,0,6,0,5,2,0,3,0,4] [8] [] t47180 = true := by
  decide +kernel
def t23638 : CertTree := (.conflictDup 5 7 8 10)
theorem t23638_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,7,3,5,4] [] [] t23638 = true := by
  decide +kernel
def t23637 : CertTree := (.conflictDup 4 6 8 10)
theorem t23637_ok : checkTreeNode 11 72 8 [1,0,0,6,7,2,0,3,5,4] [] [] t23637 = true := by
  decide +kernel
def t23636 : CertTree := (.advance 7 9 t47197)
theorem t23636_ok : checkTreeNode 11 72 8 [1,0,7,6,0,2,0,3,5,4] [] [] t23636 = true := by
  dsimp only [t23636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47197_ok]
  decide +kernel
def t23635 : CertTree := (.conflictDup 0 2 7 9)
theorem t23635_ok : checkTreeNode 11 72 8 [1,7,0,6,0,2,0,3,5,4] [] [] t23635 = true := by
  decide +kernel
def t23634 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23634_ok : checkTreeNode 11 72 8 [1,0,0,6,0,2,0,3,5,4] [7] [] t23634 = true := by
  decide +kernel
def t23633 : CertTree := (.conflictDup 5 7 8 10)
theorem t23633_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,7,3,5,4] [] [] t23633 = true := by
  decide +kernel
def t23632 : CertTree := (.conflictDup 4 6 8 10)
theorem t23632_ok : checkTreeNode 11 72 8 [1,0,6,0,7,2,0,3,5,4] [] [] t23632 = true := by
  decide +kernel
def t23631 : CertTree := (.advance 7 9 t47196)
theorem t23631_ok : checkTreeNode 11 72 8 [1,0,6,7,0,2,0,3,5,4] [] [] t23631 = true := by
  dsimp only [t23631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47196_ok]
  decide +kernel
def t23630 : CertTree := (.conflictDup 0 2 7 9)
theorem t23630_ok : checkTreeNode 11 72 8 [1,7,6,0,0,2,0,3,5,4] [] [] t23630 = true := by
  decide +kernel
def t23629 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23629_ok : checkTreeNode 11 72 8 [1,0,6,0,0,2,0,3,5,4] [7] [] t23629 = true := by
  decide +kernel
def t23628 : CertTree := (.advance 7 9 t47195)
theorem t23628_ok : checkTreeNode 11 72 8 [1,6,0,0,0,2,0,3,5,4] [] [] t23628 = true := by
  dsimp only [t23628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47195_ok]
  decide +kernel
def t23627 : CertTree := (.branch false t47190 [(1,t47191),(2,t47192),(3,t47193),(6,t47194)])
theorem t23627_ok : checkTreeNode 11 72 8 [1,0,0,0,5,2,0,3,6,4] [] [] t23627 = true := by
  dsimp only [t23627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47190_ok,t47191_ok,t47192_ok,t47193_ok,t47194_ok]
  decide +kernel
def t23626 : CertTree := (.branch false t47185 [(1,t47186),(2,t47187),(6,t47188),(8,t47189)])
theorem t23626_ok : checkTreeNode 11 72 8 [1,0,0,6,5,2,0,3,0,4] [] [] t23626 = true := by
  dsimp only [t23626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47185_ok,t47186_ok,t47187_ok,t47188_ok,t47189_ok]
  decide +kernel
def t23625 : CertTree := (.branch false t47180 [(1,t47181),(3,t47182),(6,t47183),(8,t47184)])
theorem t23625_ok : checkTreeNode 11 72 8 [1,0,6,0,5,2,0,3,0,4] [] [] t23625 = true := by
  dsimp only [t23625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47180_ok,t47181_ok,t47182_ok,t47183_ok,t47184_ok]
  decide +kernel
def t9242 : CertTree := (.conflictDup 6 8 8 10)
theorem t9242_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,6,3,5,4] [] [] t9242 = true := by
  decide +kernel
def t9241 : CertTree := (.conflictDup 4 6 7 9)
theorem t9241_ok : checkTreeNode 11 72 7 [1,0,0,0,6,2,0,3,5,4] [] [] t9241 = true := by
  decide +kernel
def t9240 : CertTree := (.branch false t23634 [(1,t23635),(2,t23636),(4,t23637),(6,t23638)])
theorem t9240_ok : checkTreeNode 11 72 7 [1,0,0,6,0,2,0,3,5,4] [] [] t9240 = true := by
  dsimp only [t9240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23634_ok,t23635_ok,t23636_ok,t23637_ok,t23638_ok]
  decide +kernel
def t9239 : CertTree := (.branch false t23629 [(1,t23630),(3,t23631),(4,t23632),(6,t23633)])
theorem t9239_ok : checkTreeNode 11 72 7 [1,0,6,0,0,2,0,3,5,4] [] [] t9239 = true := by
  dsimp only [t9239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23629_ok,t23630_ok,t23631_ok,t23632_ok,t23633_ok]
  decide +kernel
def t9238 : CertTree := (.advance 0 2 t23628)
theorem t9238_ok : checkTreeNode 11 72 7 [1,6,0,0,0,2,0,3,5,4] [] [] t9238 = true := by
  dsimp only [t9238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23628_ok]
  decide +kernel
def t9237 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t9237_ok : checkTreeNode 11 72 7 [1,0,0,0,0,2,0,3,5,4] [6] [] t9237 = true := by
  decide +kernel
def t9236 : CertTree := (.advance 4 6 t23627)
theorem t9236_ok : checkTreeNode 11 72 7 [1,0,0,0,5,2,0,3,6,4] [] [] t9236 = true := by
  dsimp only [t9236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23627_ok]
  decide +kernel
def t9235 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t9235_ok : checkTreeNode 11 72 7 [1,0,0,0,5,2,6,3,0,4] [] [] t9235 = true := by
  decide +kernel
def t9234 : CertTree := (.advance 4 6 t23626)
theorem t9234_ok : checkTreeNode 11 72 7 [1,0,0,6,5,2,0,3,0,4] [] [] t9234 = true := by
  dsimp only [t9234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23626_ok]
  decide +kernel
def t9233 : CertTree := (.advance 4 6 t23625)
theorem t9233_ok : checkTreeNode 11 72 7 [1,0,6,0,5,2,0,3,0,4] [] [] t9233 = true := by
  dsimp only [t9233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23625_ok]
  decide +kernel
def t9232 : CertTree := (.conflictDup 0 2 4 6)
theorem t9232_ok : checkTreeNode 11 72 7 [1,6,0,0,5,2,0,3,0,4] [] [] t9232 = true := by
  decide +kernel
def t9231 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t9231_ok : checkTreeNode 11 72 7 [1,0,0,0,5,2,0,3,0,4] [6] [] t9231 = true := by
  decide +kernel
def t2849 : CertTree := (.dual 30 [(1,p 0x1554a39889e6962882),(2,p 0x1554839879a5922082),(2,p 0x153c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t2849_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,0,3,4] [5] [] t2849 = true := by
  decide +kernel
def t2812 : CertTree := (.branch false t9237 [(1,t9238),(2,t9239),(3,t9240),(4,t9241),(6,t9242)])
theorem t2812_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,3,5,4] [] [] t2812 = true := by
  dsimp only [t2812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9237_ok,t9238_ok,t9239_ok,t9240_ok,t9241_ok,t9242_ok]
  decide +kernel
def t2811 : CertTree := (.dual 10000 [(227,p 0x15292814938a4988a26962882),(455,p 0x15292814938a4988a24922082),(227,p 0x15292814938a49889e4922082),(341,p 0x15292814938a49889a48e1882),(682,p 0x1238e1882)] [])
theorem t2811_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,5,3,0,4] [] [] t2811 = true := by
  decide +kernel
def t2810 : CertTree := (.branch false t9231 [(1,t9232),(2,t9233),(3,t9234),(6,t9235),(8,t9236)])
theorem t2810_ok : checkTreeNode 11 72 6 [1,0,0,0,5,2,0,3,0,4] [] [] t2810 = true := by
  dsimp only [t2810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9231_ok,t9232_ok,t9233_ok,t9234_ok,t9235_ok,t9236_ok]
  decide +kernel
end Pure11L72
