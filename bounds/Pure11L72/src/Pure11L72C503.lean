import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227139 : CertTree := (.conflictDup 2 4 7 9)
theorem t227139_ok : checkTreeNode 11 72 16 [1,5,4,15,8,3,13,7,12,2] [] [] t227139 = true := by
  decide +kernel
def t227138 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t227138_ok : checkTreeNode 11 72 16 [1,5,4,0,8,3,13,7,12,2] [15] [] t227138 = true := by
  decide +kernel
def t223214 : CertTree := (.conflictDup 4 7 7 9)
theorem t223214_ok : checkTreeNode 11 72 15 [1,7,4,0,6,3,10,5,14,2] [] [] t223214 = true := by
  decide +kernel
def t223213 : CertTree := (.conflictDup 2 4 5 8)
theorem t223213_ok : checkTreeNode 11 72 15 [1,7,4,14,6,3,10,5,0,2] [] [] t223213 = true := by
  decide +kernel
def t223212 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t223212_ok : checkTreeNode 11 72 15 [1,7,4,0,6,3,10,5,0,2] [14] [] t223212 = true := by
  decide +kernel
def t223211 : CertTree := (.branch false t227138 [(3,t227139)])
theorem t223211_ok : checkTreeNode 11 72 15 [1,5,4,0,8,3,13,7,12,2] [] [] t223211 = true := by
  dsimp only [t223211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227138_ok,t227139_ok]
  decide +kernel
def t213933 : CertTree := (.branch false t223212 [(3,t223213),(8,t223214)])
theorem t213933_ok : checkTreeNode 11 72 14 [1,7,4,0,6,3,10,5,0,2] [] [] t213933 = true := by
  dsimp only [t213933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223212_ok,t223213_ok,t223214_ok]
  decide +kernel
def t213932 : CertTree := (.conflictDup 0 4 7 10)
theorem t213932_ok : checkTreeNode 11 72 14 [1,11,4,6,0,3,5,13,7,2] [] [] t213932 = true := by
  decide +kernel
def t213931 : CertTree := (.conflictDup 1 4 4 7)
theorem t213931_ok : checkTreeNode 11 72 14 [1,11,4,6,13,3,5,0,7,2] [] [] t213931 = true := by
  decide +kernel
def t213930 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213930_ok : checkTreeNode 11 72 14 [1,11,4,6,0,3,5,0,7,2] [13] [] t213930 = true := by
  decide +kernel
def t213929 : CertTree := (.conflictDup 4 7 7 9)
theorem t213929_ok : checkTreeNode 11 72 14 [1,6,4,0,5,3,13,9,12,2] [] [] t213929 = true := by
  decide +kernel
def t213928 : CertTree := (.conflictDup 1 4 7 10)
theorem t213928_ok : checkTreeNode 11 72 14 [1,6,4,13,5,3,0,9,12,2] [] [] t213928 = true := by
  decide +kernel
def t213927 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t213927_ok : checkTreeNode 11 72 14 [1,6,4,0,5,3,0,9,12,2] [13] [] t213927 = true := by
  decide +kernel
def t213926 : CertTree := (.conflictDup 5 7 8 10)
theorem t213926_ok : checkTreeNode 11 72 14 [1,6,4,0,5,3,12,9,13,2] [] [] t213926 = true := by
  decide +kernel
def t213925 : CertTree := (.conflictDup 3 6 6 8)
theorem t213925_ok : checkTreeNode 11 72 14 [1,6,4,13,5,3,12,9,0,2] [] [] t213925 = true := by
  decide +kernel
def t213924 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t213924_ok : checkTreeNode 11 72 14 [1,6,4,0,5,3,12,9,0,2] [13] [] t213924 = true := by
  decide +kernel
def t213923 : CertTree := (.conflictDup 0 4 7 10)
theorem t213923_ok : checkTreeNode 11 72 14 [1,11,4,5,0,3,7,13,6,2] [] [] t213923 = true := by
  decide +kernel
def t213922 : CertTree := (.conflictDup 0 3 4 6)
theorem t213922_ok : checkTreeNode 11 72 14 [1,11,4,5,13,3,7,0,6,2] [] [] t213922 = true := by
  decide +kernel
def t213921 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213921_ok : checkTreeNode 11 72 14 [1,11,4,5,0,3,7,0,6,2] [13] [] t213921 = true := by
  decide +kernel
def t213920 : CertTree := (.conflictDup 6 8 8 10)
theorem t213920_ok : checkTreeNode 11 72 14 [1,5,4,12,0,3,8,7,13,2] [] [] t213920 = true := by
  decide +kernel
def t213919 : CertTree := (.conflictDup 2 4 4 6)
theorem t213919_ok : checkTreeNode 11 72 14 [1,5,4,12,13,3,8,7,0,2] [] [] t213919 = true := by
  decide +kernel
def t213918 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t213918_ok : checkTreeNode 11 72 14 [1,5,4,12,0,3,8,7,0,2] [13] [] t213918 = true := by
  decide +kernel
def t213917 : CertTree := (.advance 8 10 t223211)
theorem t213917_ok : checkTreeNode 11 72 14 [1,5,4,0,8,3,13,7,12,2] [] [] t213917 = true := by
  dsimp only [t213917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223211_ok]
  decide +kernel
def t213916 : CertTree := (.conflictDup 3 5 7 10)
theorem t213916_ok : checkTreeNode 11 72 14 [1,5,4,13,8,3,0,7,12,2] [] [] t213916 = true := by
  decide +kernel
def t213915 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t213915_ok : checkTreeNode 11 72 14 [1,5,4,0,8,3,0,7,12,2] [13] [] t213915 = true := by
  decide +kernel
def t213914 : CertTree := (.conflictDup 5 7 8 10)
theorem t213914_ok : checkTreeNode 11 72 14 [1,5,4,0,8,3,12,7,13,2] [] [] t213914 = true := by
  decide +kernel
def t213913 : CertTree := (.conflictDup 1 4 5 8)
theorem t213913_ok : checkTreeNode 11 72 14 [1,5,4,13,8,3,12,7,0,2] [] [] t213913 = true := by
  decide +kernel
def t213912 : CertTree := (.dual 2 [(1,p 0x2929122106)] [])
theorem t213912_ok : checkTreeNode 11 72 14 [1,5,4,0,8,3,12,7,0,2] [13] [] t213912 = true := by
  decide +kernel
def t213911 : CertTree := (.conflictDup 0 4 7 10)
theorem t213911_ok : checkTreeNode 11 72 14 [1,5,4,12,8,3,0,7,13,2] [] [] t213911 = true := by
  decide +kernel
def t213910 : CertTree := (.conflictDup 3 5 6 8)
theorem t213910_ok : checkTreeNode 11 72 14 [1,5,4,12,8,3,13,7,0,2] [] [] t213910 = true := by
  decide +kernel
def t213909 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t213909_ok : checkTreeNode 11 72 14 [1,5,4,12,8,3,0,7,0,2] [13] [] t213909 = true := by
  decide +kernel
def t195346 : CertTree := (.advance 5 7 t213933)
theorem t195346_ok : checkTreeNode 11 72 13 [1,7,4,0,6,3,10,5,0,2] [] [] t195346 = true := by
  dsimp only [t195346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213933_ok]
  decide +kernel
def t195345 : CertTree := (.conflictDup 4 7 7 10)
theorem t195345_ok : checkTreeNode 11 72 13 [1,0,4,6,12,3,5,11,7,2] [] [] t195345 = true := by
  decide +kernel
def t195344 : CertTree := (.conflictDup 0 4 6 9)
theorem t195344_ok : checkTreeNode 11 72 13 [1,12,4,6,0,3,5,11,7,2] [] [] t195344 = true := by
  decide +kernel
def t195343 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195343_ok : checkTreeNode 11 72 13 [1,0,4,6,0,3,5,11,7,2] [12] [] t195343 = true := by
  decide +kernel
def t195342 : CertTree := (.conflictDup 2 5 7 10)
theorem t195342_ok : checkTreeNode 11 72 13 [1,0,4,6,11,3,5,12,7,2] [] [] t195342 = true := by
  decide +kernel
def t195341 : CertTree := (.conflictDup 0 3 3 5)
theorem t195341_ok : checkTreeNode 11 72 13 [1,12,4,6,11,3,5,0,7,2] [] [] t195341 = true := by
  decide +kernel
def t195340 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195340_ok : checkTreeNode 11 72 13 [1,0,4,6,11,3,5,0,7,2] [12] [] t195340 = true := by
  decide +kernel
def t195339 : CertTree := (.branch false t213930 [(4,t213931),(7,t213932)])
theorem t195339_ok : checkTreeNode 11 72 13 [1,11,4,6,0,3,5,0,7,2] [] [] t195339 = true := by
  dsimp only [t195339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213930_ok,t213931_ok,t213932_ok]
  decide +kernel
def t195338 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t195338_ok : checkTreeNode 11 72 13 [1,6,4,9,0,3,5,0,12,2] [] [] t195338 = true := by
  decide +kernel
def t195337 : CertTree := (.conflictDup 0 4 5 8)
theorem t195337_ok : checkTreeNode 11 72 13 [1,6,4,9,0,3,5,12,0,2] [] [] t195337 = true := by
  decide +kernel
def t195336 : CertTree := (.conflictDup 0 4 4 7)
theorem t195336_ok : checkTreeNode 11 72 13 [1,6,4,9,12,3,5,0,0,2] [] [] t195336 = true := by
  decide +kernel
def t195335 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t195335_ok : checkTreeNode 11 72 13 [1,6,4,9,0,3,5,0,0,2] [12] [] t195335 = true := by
  decide +kernel
def t195334 : CertTree := (.branch false t213927 [(3,t213928),(6,t213929)])
theorem t195334_ok : checkTreeNode 11 72 13 [1,6,4,0,5,3,0,9,12,2] [] [] t195334 = true := by
  dsimp only [t195334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213927_ok,t213928_ok,t213929_ok]
  decide +kernel
def t195333 : CertTree := (.branch false t213924 [(3,t213925),(8,t213926)])
theorem t195333_ok : checkTreeNode 11 72 13 [1,6,4,0,5,3,12,9,0,2] [] [] t195333 = true := by
  dsimp only [t195333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213924_ok,t213925_ok,t213926_ok]
  decide +kernel
def t195332 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(1666,p 0xa4a439ce)] [])
theorem t195332_ok : checkTreeNode 11 72 13 [1,6,4,12,5,3,0,9,0,2] [] [] t195332 = true := by
  decide +kernel
def t195331 : CertTree := (.dual 2 [(1,p 0x14948f1ce6122106)] [])
theorem t195331_ok : checkTreeNode 11 72 13 [1,6,4,0,5,3,0,9,0,2] [12] [] t195331 = true := by
  decide +kernel
def t195330 : CertTree := (.conflictDup 3 5 7 9)
theorem t195330_ok : checkTreeNode 11 72 13 [1,0,4,5,12,3,7,11,6,2] [] [] t195330 = true := by
  decide +kernel
def t195329 : CertTree := (.conflictDup 0 3 7 9)
theorem t195329_ok : checkTreeNode 11 72 13 [1,12,4,5,0,3,7,11,6,2] [] [] t195329 = true := by
  decide +kernel
def t195328 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195328_ok : checkTreeNode 11 72 13 [1,0,4,5,0,3,7,11,6,2] [12] [] t195328 = true := by
  decide +kernel
def t195327 : CertTree := (.conflictDup 2 5 7 10)
theorem t195327_ok : checkTreeNode 11 72 13 [1,0,4,5,11,3,7,12,6,2] [] [] t195327 = true := by
  decide +kernel
def t195326 : CertTree := (.conflictDup 1 4 4 7)
theorem t195326_ok : checkTreeNode 11 72 13 [1,12,4,5,11,3,7,0,6,2] [] [] t195326 = true := by
  decide +kernel
def t195325 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195325_ok : checkTreeNode 11 72 13 [1,0,4,5,11,3,7,0,6,2] [12] [] t195325 = true := by
  decide +kernel
def t195324 : CertTree := (.branch false t213921 [(4,t213922),(7,t213923)])
theorem t195324_ok : checkTreeNode 11 72 13 [1,11,4,5,0,3,7,0,6,2] [] [] t195324 = true := by
  dsimp only [t195324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213921_ok,t213922_ok,t213923_ok]
  decide +kernel
def t195323 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t195323_ok : checkTreeNode 11 72 13 [1,5,4,0,0,3,8,7,12,2] [] [] t195323 = true := by
  decide +kernel
def t195322 : CertTree := (.conflictDup 4 6 6 8)
theorem t195322_ok : checkTreeNode 11 72 13 [1,5,4,0,12,3,8,7,0,2] [] [] t195322 = true := by
  decide +kernel
def t195321 : CertTree := (.branch false t213918 [(4,t213919),(8,t213920)])
theorem t195321_ok : checkTreeNode 11 72 13 [1,5,4,12,0,3,8,7,0,2] [] [] t195321 = true := by
  dsimp only [t195321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213918_ok,t213919_ok,t213920_ok]
  decide +kernel
def t195320 : CertTree := (.dual 16 [(1,p 0x54a4a04a4e25261e68c41862082102),(1,p 0xa94940f24420c2104),(1,p 0xa94940d24420c2104),(1,p 0xa4a4314a)] [])
theorem t195320_ok : checkTreeNode 11 72 13 [1,5,4,0,0,3,8,7,0,2] [12] [] t195320 = true := by
  decide +kernel
def t195319 : CertTree := (.branch false t213915 [(3,t213916),(6,t213917)])
theorem t195319_ok : checkTreeNode 11 72 13 [1,5,4,0,8,3,0,7,12,2] [] [] t195319 = true := by
  dsimp only [t195319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213915_ok,t213916_ok,t213917_ok]
  decide +kernel
def t195318 : CertTree := (.branch false t213912 [(3,t213913),(8,t213914)])
theorem t195318_ok : checkTreeNode 11 72 13 [1,5,4,0,8,3,12,7,0,2] [] [] t195318 = true := by
  dsimp only [t195318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213912_ok,t213913_ok,t213914_ok]
  decide +kernel
def t195317 : CertTree := (.branch false t213909 [(6,t213910),(8,t213911)])
theorem t195317_ok : checkTreeNode 11 72 13 [1,5,4,12,8,3,0,7,0,2] [] [] t195317 = true := by
  dsimp only [t195317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213909_ok,t213910_ok,t213911_ok]
  decide +kernel
def t195316 : CertTree := (.dual 2 [(1,p 0x14948f1ce6122106)] [])
theorem t195316_ok : checkTreeNode 11 72 13 [1,5,4,0,8,3,0,7,0,2] [12] [] t195316 = true := by
  decide +kernel
def t166556 : CertTree := (.advance 0 3 t195346)
theorem t166556_ok : checkTreeNode 11 72 12 [1,7,4,0,6,3,10,5,0,2] [] [] t166556 = true := by
  dsimp only [t166556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195346_ok]
  decide +kernel
def t166555 : CertTree := (.branch false t195343 [(1,t195344),(4,t195345)])
theorem t166555_ok : checkTreeNode 11 72 12 [1,0,4,6,0,3,5,11,7,2] [] [] t166555 = true := by
  dsimp only [t166555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195343_ok,t195344_ok,t195345_ok]
  decide +kernel
def t166554 : CertTree := (.branch false t195340 [(1,t195341),(7,t195342)])
theorem t166554_ok : checkTreeNode 11 72 12 [1,0,4,6,11,3,5,0,7,2] [] [] t166554 = true := by
  dsimp only [t166554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195340_ok,t195341_ok,t195342_ok]
  decide +kernel
def t166553 : CertTree := (.advance 0 2 t195339)
theorem t166553_ok : checkTreeNode 11 72 12 [1,11,4,6,0,3,5,0,7,2] [] [] t166553 = true := by
  dsimp only [t166553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195339_ok]
  decide +kernel
def t166552 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t166552_ok : checkTreeNode 11 72 12 [1,0,4,6,0,3,5,0,7,2] [11] [] t166552 = true := by
  decide +kernel
def t166551 : CertTree := (.branch false t195335 [(4,t195336),(7,t195337),(8,t195338)])
theorem t166551_ok : checkTreeNode 11 72 12 [1,6,4,9,0,3,5,0,0,2] [] [] t166551 = true := by
  dsimp only [t166551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195335_ok,t195336_ok,t195337_ok,t195338_ok]
  decide +kernel
def t166550 : CertTree := (.branch false t195331 [(3,t195332),(6,t195333),(8,t195334)])
theorem t166550_ok : checkTreeNode 11 72 12 [1,6,4,0,5,3,0,9,0,2] [] [] t166550 = true := by
  dsimp only [t166550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195331_ok,t195332_ok,t195333_ok,t195334_ok]
  decide +kernel
def t166549 : CertTree := (.branch false t195328 [(1,t195329),(4,t195330)])
theorem t166549_ok : checkTreeNode 11 72 12 [1,0,4,5,0,3,7,11,6,2] [] [] t166549 = true := by
  dsimp only [t166549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195328_ok,t195329_ok,t195330_ok]
  decide +kernel
def t166548 : CertTree := (.branch false t195325 [(1,t195326),(7,t195327)])
theorem t166548_ok : checkTreeNode 11 72 12 [1,0,4,5,11,3,7,0,6,2] [] [] t166548 = true := by
  dsimp only [t166548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195325_ok,t195326_ok,t195327_ok]
  decide +kernel
def t166547 : CertTree := (.advance 0 2 t195324)
theorem t166547_ok : checkTreeNode 11 72 12 [1,11,4,5,0,3,7,0,6,2] [] [] t166547 = true := by
  dsimp only [t166547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195324_ok]
  decide +kernel
def t166546 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t166546_ok : checkTreeNode 11 72 12 [1,0,4,5,0,3,7,0,6,2] [11] [] t166546 = true := by
  decide +kernel
def t166545 : CertTree := (.conflictDup 2 6 7 10)
theorem t166545_ok : checkTreeNode 11 72 12 [1,0,4,5,7,3,0,11,6,2] [] [] t166545 = true := by
  decide +kernel
def t166544 : CertTree := (.dual 10 [(1,p 0x54a41c520c21051a3082)] [])
theorem t166544_ok : checkTreeNode 11 72 12 [1,0,4,5,7,3,11,0,6,2] [] [] t166544 = true := by
  decide +kernel
def t166543 : CertTree := (.conflictDup 1 3 3 6)
theorem t166543_ok : checkTreeNode 11 72 12 [1,11,4,5,7,3,0,0,6,2] [] [] t166543 = true := by
  decide +kernel
def t166542 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t166542_ok : checkTreeNode 11 72 12 [1,0,4,5,7,3,0,0,6,2] [11] [] t166542 = true := by
  decide +kernel
def t166541 : CertTree := (.branch false t195320 [(3,t195321),(4,t195322),(8,t195323)])
theorem t166541_ok : checkTreeNode 11 72 12 [1,5,4,0,0,3,8,7,0,2] [] [] t166541 = true := by
  dsimp only [t166541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195320_ok,t195321_ok,t195322_ok,t195323_ok]
  decide +kernel
def t166540 : CertTree := (.branch false t195316 [(3,t195317),(6,t195318),(8,t195319)])
theorem t166540_ok : checkTreeNode 11 72 12 [1,5,4,0,8,3,0,7,0,2] [] [] t166540 = true := by
  dsimp only [t166540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195316_ok,t195317_ok,t195318_ok,t195319_ok]
  decide +kernel
def t166539 : CertTree := (.conflictDup 0 4 7 9)
theorem t166539_ok : checkTreeNode 11 72 12 [1,5,4,8,0,3,0,7,11,2] [] [] t166539 = true := by
  decide +kernel
def t166538 : CertTree := (.conflictDup 0 4 6 8)
theorem t166538_ok : checkTreeNode 11 72 12 [1,5,4,8,0,3,11,7,0,2] [] [] t166538 = true := by
  decide +kernel
def t166537 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t166537_ok : checkTreeNode 11 72 12 [1,5,4,8,11,3,0,7,0,2] [] [] t166537 = true := by
  decide +kernel
def t166536 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t166536_ok : checkTreeNode 11 72 12 [1,5,4,8,0,3,0,7,0,2] [11] [] t166536 = true := by
  decide +kernel
def t129997 : CertTree := (.conflictDup 0 3 8 10)
theorem t129997_ok : checkTreeNode 11 72 11 [1,7,4,0,6,3,0,5,10,2] [] [] t129997 = true := by
  decide +kernel
def t129996 : CertTree := (.advance 1 3 t166556)
theorem t129996_ok : checkTreeNode 11 72 11 [1,7,4,0,6,3,10,5,0,2] [] [] t129996 = true := by
  dsimp only [t129996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166556_ok]
  decide +kernel
def t129995 : CertTree := (.dual 10 [(2,p 0x2a525044839839ca),(1,p 0x5252)] [])
theorem t129995_ok : checkTreeNode 11 72 11 [1,7,4,10,6,3,0,5,0,2] [] [] t129995 = true := by
  decide +kernel
def t129994 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t129994_ok : checkTreeNode 11 72 11 [1,7,4,0,6,3,0,5,0,2] [10] [] t129994 = true := by
  decide +kernel
def t129993 : CertTree := (.conflictDup 6 8 8 10)
theorem t129993_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,5,7,10,2] [] [] t129993 = true := by
  decide +kernel
def t129992 : CertTree := (.conflictDup 2 4 4 7)
theorem t129992_ok : checkTreeNode 11 72 11 [1,0,4,10,6,3,5,7,0,2] [] [] t129992 = true := by
  decide +kernel
def t129991 : CertTree := (.conflictDup 0 3 5 8)
theorem t129991_ok : checkTreeNode 11 72 11 [1,10,4,0,6,3,5,7,0,2] [] [] t129991 = true := by
  decide +kernel
def t129990 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t129990_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,5,7,0,2] [10] [] t129990 = true := by
  decide +kernel
def t129989 : CertTree := (.branch false t166552 [(1,t166553),(4,t166554),(7,t166555)])
theorem t129989_ok : checkTreeNode 11 72 11 [1,0,4,6,0,3,5,0,7,2] [] [] t129989 = true := by
  dsimp only [t129989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166552_ok,t166553_ok,t166554_ok,t166555_ok]
  decide +kernel
def t129988 : CertTree := (.advance 0 3 t166551)
theorem t129988_ok : checkTreeNode 11 72 11 [1,6,4,9,0,3,5,0,0,2] [] [] t129988 = true := by
  dsimp only [t129988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166551_ok]
  decide +kernel
def t129987 : CertTree := (.conflictDup 5 7 7 9)
theorem t129987_ok : checkTreeNode 11 72 11 [1,0,4,0,5,3,10,6,7,2] [] [] t129987 = true := by
  decide +kernel
def t129986 : CertTree := (.conflictDup 3 5 7 10)
theorem t129986_ok : checkTreeNode 11 72 11 [1,0,4,10,5,3,0,6,7,2] [] [] t129986 = true := by
  decide +kernel
def t129985 : CertTree := (.conflictDup 0 3 7 10)
theorem t129985_ok : checkTreeNode 11 72 11 [1,10,4,0,5,3,0,6,7,2] [] [] t129985 = true := by
  decide +kernel
def t129984 : CertTree := (.dual 5000 [(156,p 0x1528e610728d18830e1882),(625,p 0x111ce60e728d14830e1882),(469,p 0x1e39cc14840e1882)] [])
theorem t129984_ok : checkTreeNode 11 72 11 [1,0,4,0,5,3,0,6,7,2] [10] [] t129984 = true := by
  decide +kernel
def t129983 : CertTree := (.dual 10000 [(714,p 0xf1c83122082),(1429,p 0x910830e1882)] [])
theorem t129983_ok : checkTreeNode 11 72 11 [1,0,4,0,5,3,6,7,10,2] [] [] t129983 = true := by
  decide +kernel
def t129982 : CertTree := (.conflictDup 2 4 4 7)
theorem t129982_ok : checkTreeNode 11 72 11 [1,0,4,10,5,3,6,7,0,2] [] [] t129982 = true := by
  decide +kernel
def t129981 : CertTree := (.conflictDup 1 3 4 7)
theorem t129981_ok : checkTreeNode 11 72 11 [1,10,4,0,5,3,6,7,0,2] [] [] t129981 = true := by
  decide +kernel
def t129980 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t129980_ok : checkTreeNode 11 72 11 [1,0,4,0,5,3,6,7,0,2] [10] [] t129980 = true := by
  decide +kernel
def t129979 : CertTree := (.advance 0 3 t166550)
theorem t129979_ok : checkTreeNode 11 72 11 [1,6,4,0,5,3,0,9,0,2] [] [] t129979 = true := by
  dsimp only [t129979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166550_ok]
  decide +kernel
def t129978 : CertTree := (.conflictDup 5 7 7 9)
theorem t129978_ok : checkTreeNode 11 72 11 [1,0,4,5,0,3,10,7,6,2] [] [] t129978 = true := by
  decide +kernel
def t129977 : CertTree := (.conflictDup 3 5 7 10)
theorem t129977_ok : checkTreeNode 11 72 11 [1,0,4,5,10,3,0,7,6,2] [] [] t129977 = true := by
  decide +kernel
def t129976 : CertTree := (.conflictDup 0 3 7 10)
theorem t129976_ok : checkTreeNode 11 72 11 [1,10,4,5,0,3,0,7,6,2] [] [] t129976 = true := by
  decide +kernel
def t129975 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t129975_ok : checkTreeNode 11 72 11 [1,0,4,5,0,3,0,7,6,2] [10] [] t129975 = true := by
  decide +kernel
def t129974 : CertTree := (.branch false t166546 [(1,t166547),(4,t166548),(7,t166549)])
theorem t129974_ok : checkTreeNode 11 72 11 [1,0,4,5,0,3,7,0,6,2] [] [] t129974 = true := by
  dsimp only [t129974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166546_ok,t166547_ok,t166548_ok,t166549_ok]
  decide +kernel
def t129973 : CertTree := (.branch false t166542 [(1,t166543),(6,t166544),(7,t166545)])
theorem t129973_ok : checkTreeNode 11 72 11 [1,0,4,5,7,3,0,0,6,2] [] [] t129973 = true := by
  dsimp only [t129973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166542_ok,t166543_ok,t166544_ok,t166545_ok]
  decide +kernel
def t129972 : CertTree := (.advance 5 7 t166541)
theorem t129972_ok : checkTreeNode 11 72 11 [1,5,4,0,0,3,8,7,0,2] [] [] t129972 = true := by
  dsimp only [t129972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166541_ok]
  decide +kernel
def t129971 : CertTree := (.advance 4 6 t166540)
theorem t129971_ok : checkTreeNode 11 72 11 [1,5,4,0,8,3,0,7,0,2] [] [] t129971 = true := by
  dsimp only [t129971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166540_ok]
  decide +kernel
def t129970 : CertTree := (.branch false t166536 [(4,t166537),(6,t166538),(8,t166539)])
theorem t129970_ok : checkTreeNode 11 72 11 [1,5,4,8,0,3,0,7,0,2] [] [] t129970 = true := by
  dsimp only [t129970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166536_ok,t166537_ok,t166538_ok,t166539_ok]
  decide +kernel
def t90393 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t90393_ok : checkTreeNode 11 72 10 [1,0,4,0,7,3,9,5,6,2] [] [] t90393 = true := by
  decide +kernel
def t90392 : CertTree := (.conflictDup 2 4 7 10)
theorem t90392_ok : checkTreeNode 11 72 10 [1,0,4,9,7,3,0,5,6,2] [] [] t90392 = true := by
  decide +kernel
def t90391 : CertTree := (.conflictDup 1 3 7 10)
theorem t90391_ok : checkTreeNode 11 72 10 [1,9,4,0,7,3,0,5,6,2] [] [] t90391 = true := by
  decide +kernel
def t90390 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t90390_ok : checkTreeNode 11 72 10 [1,0,4,0,7,3,0,5,6,2] [9] [] t90390 = true := by
  decide +kernel
def t90389 : CertTree := (.branch false t129994 [(3,t129995),(6,t129996),(8,t129997)])
theorem t90389_ok : checkTreeNode 11 72 10 [1,7,4,0,6,3,0,5,0,2] [] [] t90389 = true := by
  dsimp only [t90389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129994_ok,t129995_ok,t129996_ok,t129997_ok]
  decide +kernel
def t90388 : CertTree := (.conflictDup 0 3 8 10)
theorem t90388_ok : checkTreeNode 11 72 10 [1,6,4,8,0,3,0,5,9,2] [] [] t90388 = true := by
  decide +kernel
def t90387 : CertTree := (.conflictDup 2 4 5 7)
theorem t90387_ok : checkTreeNode 11 72 10 [1,6,4,8,0,3,9,5,0,2] [] [] t90387 = true := by
  decide +kernel
def t90386 : CertTree := (.conflictDup 2 4 4 6)
theorem t90386_ok : checkTreeNode 11 72 10 [1,6,4,8,9,3,0,5,0,2] [] [] t90386 = true := by
  decide +kernel
def t90385 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90385_ok : checkTreeNode 11 72 10 [1,6,4,8,0,3,0,5,0,2] [9] [] t90385 = true := by
  decide +kernel
def t90384 : CertTree := (.branch false t129990 [(1,t129991),(3,t129992),(8,t129993)])
theorem t90384_ok : checkTreeNode 11 72 10 [1,0,4,0,6,3,5,7,0,2] [] [] t90384 = true := by
  dsimp only [t90384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129990_ok,t129991_ok,t129992_ok,t129993_ok]
  decide +kernel
def t90383 : CertTree := (.advance 2 4 t129989)
theorem t90383_ok : checkTreeNode 11 72 10 [1,0,4,6,0,3,5,0,7,2] [] [] t90383 = true := by
  dsimp only [t90383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129989_ok]
  decide +kernel
def t90382 : CertTree := (.dual 9218 [(196,p 0x26314814a3122082),(1177,p 0x1e314814a3122082),(196,p 0x1ca50e1882)] [])
theorem t90382_ok : checkTreeNode 11 72 10 [1,0,4,6,0,3,5,7,9,2] [] [] t90382 = true := by
  decide +kernel
def t90381 : CertTree := (.conflictDup 4 6 6 8)
theorem t90381_ok : checkTreeNode 11 72 10 [1,0,4,6,9,3,5,7,0,2] [] [] t90381 = true := by
  decide +kernel
def t90380 : CertTree := (.conflictDup 0 2 2 4)
theorem t90380_ok : checkTreeNode 11 72 10 [1,9,4,6,0,3,5,7,0,2] [] [] t90380 = true := by
  decide +kernel
def t90379 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t90379_ok : checkTreeNode 11 72 10 [1,0,4,6,0,3,5,7,0,2] [9] [] t90379 = true := by
  decide +kernel
def t90378 : CertTree := (.conflictDup 0 3 8 10)
theorem t90378_ok : checkTreeNode 11 72 10 [1,6,4,0,0,3,5,0,9,2] [] [] t90378 = true := by
  decide +kernel
def t90377 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t90377_ok : checkTreeNode 11 72 10 [1,6,4,0,0,3,5,9,0,2] [] [] t90377 = true := by
  decide +kernel
def t90376 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t90376_ok : checkTreeNode 11 72 10 [1,6,4,0,9,3,5,0,0,2] [] [] t90376 = true := by
  decide +kernel
def t90375 : CertTree := (.advance 1 3 t129988)
theorem t90375_ok : checkTreeNode 11 72 10 [1,6,4,9,0,3,5,0,0,2] [] [] t90375 = true := by
  dsimp only [t90375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129988_ok]
  decide +kernel
def t90374 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t90374_ok : checkTreeNode 11 72 10 [1,6,4,0,0,3,5,0,0,2] [9] [] t90374 = true := by
  decide +kernel
def t90373 : CertTree := (.branch false t129984 [(1,t129985),(3,t129986),(6,t129987)])
theorem t90373_ok : checkTreeNode 11 72 10 [1,0,4,0,5,3,0,6,7,2] [] [] t90373 = true := by
  dsimp only [t90373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129984_ok,t129985_ok,t129986_ok,t129987_ok]
  decide +kernel
def t90372 : CertTree := (.conflictDup 4 7 7 9)
theorem t90372_ok : checkTreeNode 11 72 10 [1,0,4,0,5,3,7,6,9,2] [] [] t90372 = true := by
  decide +kernel
def t90371 : CertTree := (.conflictDup 2 4 6 8)
theorem t90371_ok : checkTreeNode 11 72 10 [1,0,4,9,5,3,7,6,0,2] [] [] t90371 = true := by
  decide +kernel
def t90370 : CertTree := (.conflictDup 1 3 6 8)
theorem t90370_ok : checkTreeNode 11 72 10 [1,9,4,0,5,3,7,6,0,2] [] [] t90370 = true := by
  decide +kernel
def t90369 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t90369_ok : checkTreeNode 11 72 10 [1,0,4,0,5,3,7,6,0,2] [9] [] t90369 = true := by
  decide +kernel
def t90368 : CertTree := (.branch false t129980 [(1,t129981),(3,t129982),(8,t129983)])
theorem t90368_ok : checkTreeNode 11 72 10 [1,0,4,0,5,3,6,7,0,2] [] [] t90368 = true := by
  dsimp only [t90368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129980_ok,t129981_ok,t129982_ok,t129983_ok]
  decide +kernel
def t90367 : CertTree := (.conflictDup 0 3 8 10)
theorem t90367_ok : checkTreeNode 11 72 10 [1,6,4,0,5,3,0,0,9,2] [] [] t90367 = true := by
  decide +kernel
def t90366 : CertTree := (.advance 1 3 t129979)
theorem t90366_ok : checkTreeNode 11 72 10 [1,6,4,0,5,3,0,9,0,2] [] [] t90366 = true := by
  dsimp only [t90366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129979_ok]
  decide +kernel
def t90365 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t90365_ok : checkTreeNode 11 72 10 [1,6,4,0,5,3,9,0,0,2] [] [] t90365 = true := by
  decide +kernel
def t90364 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t90364_ok : checkTreeNode 11 72 10 [1,6,4,9,5,3,0,0,0,2] [] [] t90364 = true := by
  decide +kernel
def t90363 : CertTree := (.dual 9998 [(571,p 0xaaaa94730a39478c41862083102),(858,p 0xaaa78e73073943108),(285,p 0x2a4210),(286,p 0x264210)] [])
theorem t90363_ok : checkTreeNode 11 72 10 [1,6,4,0,5,3,0,0,0,2] [9] [] t90363 = true := by
  decide +kernel
def t90362 : CertTree := (.branch false t129975 [(1,t129976),(4,t129977),(6,t129978)])
theorem t90362_ok : checkTreeNode 11 72 10 [1,0,4,5,0,3,0,7,6,2] [] [] t90362 = true := by
  dsimp only [t90362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129975_ok,t129976_ok,t129977_ok,t129978_ok]
  decide +kernel
def t90361 : CertTree := (.advance 5 7 t129974)
theorem t90361_ok : checkTreeNode 11 72 10 [1,0,4,5,0,3,7,0,6,2] [] [] t90361 = true := by
  dsimp only [t90361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129974_ok]
  decide +kernel
def t90360 : CertTree := (.advance 4 6 t129973)
theorem t90360_ok : checkTreeNode 11 72 10 [1,0,4,5,7,3,0,0,6,2] [] [] t90360 = true := by
  dsimp only [t90360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129973_ok]
  decide +kernel
def t90359 : CertTree := (.advance 0 3 t129972)
theorem t90359_ok : checkTreeNode 11 72 10 [1,5,4,0,0,3,8,7,0,2] [] [] t90359 = true := by
  dsimp only [t90359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129972_ok]
  decide +kernel
def t90358 : CertTree := (.advance 0 3 t129971)
theorem t90358_ok : checkTreeNode 11 72 10 [1,5,4,0,8,3,0,7,0,2] [] [] t90358 = true := by
  dsimp only [t90358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129971_ok]
  decide +kernel
def t90357 : CertTree := (.advance 0 3 t129970)
theorem t90357_ok : checkTreeNode 11 72 10 [1,5,4,8,0,3,0,7,0,2] [] [] t90357 = true := by
  dsimp only [t90357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129970_ok]
  decide +kernel
def t54493 : CertTree := (.branch false t90390 [(1,t90391),(3,t90392),(6,t90393)])
theorem t54493_ok : checkTreeNode 11 72 9 [1,0,4,0,7,3,0,5,6,2] [] [] t54493 = true := by
  dsimp only [t54493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90390_ok,t90391_ok,t90392_ok,t90393_ok]
  decide +kernel
def t54492 : CertTree := (.conflictDup 4 6 8 10)
theorem t54492_ok : checkTreeNode 11 72 9 [1,0,4,0,7,3,6,5,8,2] [] [] t54492 = true := by
  decide +kernel
def t54491 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t54491_ok : checkTreeNode 11 72 9 [1,0,4,8,7,3,6,5,0,2] [] [] t54491 = true := by
  decide +kernel
def t54490 : CertTree := (.conflictDup 0 2 5 7)
theorem t54490_ok : checkTreeNode 11 72 9 [1,8,4,0,7,3,6,5,0,2] [] [] t54490 = true := by
  decide +kernel
def t54489 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t54489_ok : checkTreeNode 11 72 9 [1,0,4,0,7,3,6,5,0,2] [8] [] t54489 = true := by
  decide +kernel
def t54488 : CertTree := (.conflictDup 5 7 8 10)
theorem t54488_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,7,5,8,2] [] [] t54488 = true := by
  decide +kernel
def t54487 : CertTree := (.conflictDup 2 4 6 8)
theorem t54487_ok : checkTreeNode 11 72 9 [1,0,4,8,6,3,7,5,0,2] [] [] t54487 = true := by
  decide +kernel
def t54486 : CertTree := (.conflictDup 1 3 6 8)
theorem t54486_ok : checkTreeNode 11 72 9 [1,8,4,0,6,3,7,5,0,2] [] [] t54486 = true := by
  decide +kernel
def t54485 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t54485_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,7,5,0,2] [8] [] t54485 = true := by
  decide +kernel
def t54484 : CertTree := (.conflictDup 3 5 7 9)
theorem t54484_ok : checkTreeNode 11 72 9 [1,0,4,7,6,3,0,5,8,2] [] [] t54484 = true := by
  decide +kernel
def t54483 : CertTree := (.conflictDup 3 5 6 8)
theorem t54483_ok : checkTreeNode 11 72 9 [1,0,4,7,6,3,8,5,0,2] [] [] t54483 = true := by
  decide +kernel
def t54482 : CertTree := (.conflictDup 0 2 4 6)
theorem t54482_ok : checkTreeNode 11 72 9 [1,8,4,7,6,3,0,5,0,2] [] [] t54482 = true := by
  decide +kernel
def t54481 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t54481_ok : checkTreeNode 11 72 9 [1,0,4,7,6,3,0,5,0,2] [8] [] t54481 = true := by
  decide +kernel
def t54480 : CertTree := (.advance 4 6 t90389)
theorem t54480_ok : checkTreeNode 11 72 9 [1,7,4,0,6,3,0,5,0,2] [] [] t54480 = true := by
  dsimp only [t54480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90389_ok]
  decide +kernel
def t54479 : CertTree := (.dual 10000 [(806,p 0x22314818a3122082),(968,p 0xd14a40e1882),(323,p 0x18a50e1882)] [])
theorem t54479_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,8,5,7,2] [] [] t54479 = true := by
  decide +kernel
def t54478 : CertTree := (.conflictDup 3 5 7 10)
theorem t54478_ok : checkTreeNode 11 72 9 [1,0,4,6,8,3,0,5,7,2] [] [] t54478 = true := by
  decide +kernel
def t54477 : CertTree := (.conflictDup 0 2 8 10)
theorem t54477_ok : checkTreeNode 11 72 9 [1,8,4,6,0,3,0,5,7,2] [] [] t54477 = true := by
  decide +kernel
def t54476 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t54476_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,0,5,7,2] [8] [] t54476 = true := by
  decide +kernel
def t54475 : CertTree := (.conflictDup 1 3 8 10)
theorem t54475_ok : checkTreeNode 11 72 9 [1,6,4,0,0,3,0,5,8,2] [] [] t54475 = true := by
  decide +kernel
def t54474 : CertTree := (.conflictDup 0 3 5 7)
theorem t54474_ok : checkTreeNode 11 72 9 [1,6,4,0,0,3,8,5,0,2] [] [] t54474 = true := by
  decide +kernel
def t54473 : CertTree := (.conflictDup 0 3 4 6)
theorem t54473_ok : checkTreeNode 11 72 9 [1,6,4,0,8,3,0,5,0,2] [] [] t54473 = true := by
  decide +kernel
def t54472 : CertTree := (.branch false t90385 [(4,t90386),(6,t90387),(8,t90388)])
theorem t54472_ok : checkTreeNode 11 72 9 [1,6,4,8,0,3,0,5,0,2] [] [] t54472 = true := by
  dsimp only [t54472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90385_ok,t90386_ok,t90387_ok,t90388_ok]
  decide +kernel
def t54471 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t54471_ok : checkTreeNode 11 72 9 [1,6,4,0,0,3,0,5,0,2] [8] [] t54471 = true := by
  decide +kernel
def t54470 : CertTree := (.advance 4 6 t90384)
theorem t54470_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,5,7,0,2] [] [] t54470 = true := by
  dsimp only [t54470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90384_ok]
  decide +kernel
def t54469 : CertTree := (.advance 8 10 t90383)
theorem t54469_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,5,0,7,2] [] [] t54469 = true := by
  dsimp only [t54469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90383_ok]
  decide +kernel
def t54468 : CertTree := (.branch false t90379 [(1,t90380),(4,t90381),(8,t90382)])
theorem t54468_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,5,7,0,2] [] [] t54468 = true := by
  dsimp only [t54468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90379_ok,t90380_ok,t90381_ok,t90382_ok]
  decide +kernel
def t54467 : CertTree := (.branch false t90374 [(3,t90375),(4,t90376),(7,t90377),(8,t90378)])
theorem t54467_ok : checkTreeNode 11 72 9 [1,6,4,0,0,3,5,0,0,2] [] [] t54467 = true := by
  dsimp only [t54467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90374_ok,t90375_ok,t90376_ok,t90377_ok,t90378_ok]
  decide +kernel
def t54466 : CertTree := (.advance 8 10 t90373)
theorem t54466_ok : checkTreeNode 11 72 9 [1,0,4,0,5,3,0,6,7,2] [] [] t54466 = true := by
  dsimp only [t54466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90373_ok]
  decide +kernel
def t54465 : CertTree := (.branch false t90369 [(1,t90370),(3,t90371),(8,t90372)])
theorem t54465_ok : checkTreeNode 11 72 9 [1,0,4,0,5,3,7,6,0,2] [] [] t54465 = true := by
  dsimp only [t54465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90369_ok,t90370_ok,t90371_ok,t90372_ok]
  decide +kernel
def t54464 : CertTree := (.advance 5 7 t90368)
theorem t54464_ok : checkTreeNode 11 72 9 [1,0,4,0,5,3,6,7,0,2] [] [] t54464 = true := by
  dsimp only [t54464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90368_ok]
  decide +kernel
def t54463 : CertTree := (.branch false t90363 [(3,t90364),(6,t90365),(7,t90366),(8,t90367)])
theorem t54463_ok : checkTreeNode 11 72 9 [1,6,4,0,5,3,0,0,0,2] [] [] t54463 = true := by
  dsimp only [t54463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90363_ok,t90364_ok,t90365_ok,t90366_ok,t90367_ok]
  decide +kernel
def t54462 : CertTree := (.advance 2 4 t90362)
theorem t54462_ok : checkTreeNode 11 72 9 [1,0,4,5,0,3,0,7,6,2] [] [] t54462 = true := by
  dsimp only [t54462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90362_ok]
  decide +kernel
def t54461 : CertTree := (.advance 2 4 t90361)
theorem t54461_ok : checkTreeNode 11 72 9 [1,0,4,5,0,3,7,0,6,2] [] [] t54461 = true := by
  dsimp only [t54461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90361_ok]
  decide +kernel
def t54460 : CertTree := (.advance 2 4 t90360)
theorem t54460_ok : checkTreeNode 11 72 9 [1,0,4,5,7,3,0,0,6,2] [] [] t54460 = true := by
  dsimp only [t54460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90360_ok]
  decide +kernel
def t54459 : CertTree := (.conflictDup 5 7 8 10)
theorem t54459_ok : checkTreeNode 11 72 9 [1,0,4,5,0,3,7,6,8,2] [] [] t54459 = true := by
  decide +kernel
def t54458 : CertTree := (.conflictDup 3 5 6 8)
theorem t54458_ok : checkTreeNode 11 72 9 [1,0,4,5,8,3,7,6,0,2] [] [] t54458 = true := by
  decide +kernel
def t54457 : CertTree := (.conflictDup 0 3 6 8)
theorem t54457_ok : checkTreeNode 11 72 9 [1,8,4,5,0,3,7,6,0,2] [] [] t54457 = true := by
  decide +kernel
def t54456 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t54456_ok : checkTreeNode 11 72 9 [1,0,4,5,0,3,7,6,0,2] [8] [] t54456 = true := by
  decide +kernel
def t54455 : CertTree := (.conflictDup 0 3 8 10)
theorem t54455_ok : checkTreeNode 11 72 9 [1,5,4,0,0,3,0,7,8,2] [] [] t54455 = true := by
  decide +kernel
def t54454 : CertTree := (.advance 1 3 t90359)
theorem t54454_ok : checkTreeNode 11 72 9 [1,5,4,0,0,3,8,7,0,2] [] [] t54454 = true := by
  dsimp only [t54454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90359_ok]
  decide +kernel
def t54453 : CertTree := (.advance 1 3 t90358)
theorem t54453_ok : checkTreeNode 11 72 9 [1,5,4,0,8,3,0,7,0,2] [] [] t54453 = true := by
  dsimp only [t54453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90358_ok]
  decide +kernel
def t54452 : CertTree := (.advance 1 3 t90357)
theorem t54452_ok : checkTreeNode 11 72 9 [1,5,4,8,0,3,0,7,0,2] [] [] t54452 = true := by
  dsimp only [t54452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90357_ok]
  decide +kernel
def t54451 : CertTree := (.dual 16 [(2,p 0xa94941120e61e68841842082102),(1,p 0x2a52504483986922106),(1,p 0x14948f1ce61a2108),(1,p 0x29291a2108)] [])
theorem t54451_ok : checkTreeNode 11 72 9 [1,5,4,0,0,3,0,7,0,2] [8] [] t54451 = true := by
  decide +kernel
def t28036 : CertTree := (.dual 8 [(2,p 0x34b14830e1882)] [])
theorem t28036_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,7,5,6,2] [] [] t28036 = true := by
  decide +kernel
def t28035 : CertTree := (.advance 8 10 t54493)
theorem t28035_ok : checkTreeNode 11 72 8 [1,0,4,0,7,3,0,5,6,2] [] [] t28035 = true := by
  dsimp only [t28035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54493_ok]
  decide +kernel
def t28034 : CertTree := (.conflictDup 2 4 7 9)
theorem t28034_ok : checkTreeNode 11 72 8 [1,0,4,7,0,3,0,5,6,2] [] [] t28034 = true := by
  decide +kernel
def t28033 : CertTree := (.conflictDup 0 2 8 10)
theorem t28033_ok : checkTreeNode 11 72 8 [1,7,4,0,0,3,0,5,6,2] [] [] t28033 = true := by
  decide +kernel
def t28032 : CertTree := (.dual 10 [(1,p 0x2a49cc3cd1883122082),(1,p 0x1e39cc34910830e1882)] [])
theorem t28032_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,0,5,6,2] [7] [] t28032 = true := by
  decide +kernel
def t28031 : CertTree := (.conflictDup 5 7 8 10)
theorem t28031_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,6,5,7,2] [] [] t28031 = true := by
  decide +kernel
def t28030 : CertTree := (.branch false t54489 [(1,t54490),(3,t54491),(8,t54492)])
theorem t28030_ok : checkTreeNode 11 72 8 [1,0,4,0,7,3,6,5,0,2] [] [] t28030 = true := by
  dsimp only [t28030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54489_ok,t54490_ok,t54491_ok,t54492_ok]
  decide +kernel
def t28029 : CertTree := (.conflictDup 2 4 6 8)
theorem t28029_ok : checkTreeNode 11 72 8 [1,0,4,7,0,3,6,5,0,2] [] [] t28029 = true := by
  decide +kernel
def t28028 : CertTree := (.conflictDup 1 3 6 8)
theorem t28028_ok : checkTreeNode 11 72 8 [1,7,4,0,0,3,6,5,0,2] [] [] t28028 = true := by
  decide +kernel
def t28027 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28027_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,6,5,0,2] [7] [] t28027 = true := by
  decide +kernel
def t28026 : CertTree := (.conflictDup 4 6 8 10)
theorem t28026_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,0,5,7,2] [] [] t28026 = true := by
  decide +kernel
def t28025 : CertTree := (.branch false t54485 [(1,t54486),(3,t54487),(8,t54488)])
theorem t28025_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,7,5,0,2] [] [] t28025 = true := by
  dsimp only [t28025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54485_ok,t54486_ok,t54487_ok,t54488_ok]
  decide +kernel
def t28024 : CertTree := (.branch false t54481 [(1,t54482),(6,t54483),(8,t54484)])
theorem t28024_ok : checkTreeNode 11 72 8 [1,0,4,7,6,3,0,5,0,2] [] [] t28024 = true := by
  dsimp only [t28024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54481_ok,t54482_ok,t54483_ok,t54484_ok]
  decide +kernel
def t28023 : CertTree := (.advance 0 2 t54480)
theorem t28023_ok : checkTreeNode 11 72 8 [1,7,4,0,6,3,0,5,0,2] [] [] t28023 = true := by
  dsimp only [t28023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54480_ok]
  decide +kernel
def t28022 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t28022_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,0,5,0,2] [7] [] t28022 = true := by
  decide +kernel
def t28021 : CertTree := (.branch false t54476 [(1,t54477),(4,t54478),(6,t54479)])
theorem t28021_ok : checkTreeNode 11 72 8 [1,0,4,6,0,3,0,5,7,2] [] [] t28021 = true := by
  dsimp only [t28021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54476_ok,t54477_ok,t54478_ok,t54479_ok]
  decide +kernel
def t28020 : CertTree := (.conflictDup 2 4 5 7)
theorem t28020_ok : checkTreeNode 11 72 8 [1,0,4,6,0,3,7,5,0,2] [] [] t28020 = true := by
  decide +kernel
def t28019 : CertTree := (.conflictDup 2 4 4 6)
theorem t28019_ok : checkTreeNode 11 72 8 [1,0,4,6,7,3,0,5,0,2] [] [] t28019 = true := by
  decide +kernel
def t28018 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t28018_ok : checkTreeNode 11 72 8 [1,7,4,6,0,3,0,5,0,2] [] [] t28018 = true := by
  decide +kernel
def t28017 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t28017_ok : checkTreeNode 11 72 8 [1,0,4,6,0,3,0,5,0,2] [7] [] t28017 = true := by
  decide +kernel
def t28016 : CertTree := (.branch false t54471 [(3,t54472),(4,t54473),(6,t54474),(8,t54475)])
theorem t28016_ok : checkTreeNode 11 72 8 [1,6,4,0,0,3,0,5,0,2] [] [] t28016 = true := by
  dsimp only [t28016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54471_ok,t54472_ok,t54473_ok,t54474_ok,t54475_ok]
  decide +kernel
def t28015 : CertTree := (.dual 8 [(2,p 0x34b14830e1882)] [])
theorem t28015_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,5,6,7,2] [] [] t28015 = true := by
  decide +kernel
def t28014 : CertTree := (.dual 10000 [(294,p 0x54a4a0524e292614929120831a3082),(1765,p 0xa94940b10830e1882)] [])
theorem t28014_ok : checkTreeNode 11 72 8 [1,0,4,0,7,3,5,6,0,2] [] [] t28014 = true := by
  decide +kernel
def t28013 : CertTree := (.conflictDup 2 4 6 8)
theorem t28013_ok : checkTreeNode 11 72 8 [1,0,4,7,0,3,5,6,0,2] [] [] t28013 = true := by
  decide +kernel
def t28012 : CertTree := (.conflictDup 1 3 6 8)
theorem t28012_ok : checkTreeNode 11 72 8 [1,7,4,0,0,3,5,6,0,2] [] [] t28012 = true := by
  decide +kernel
def t28011 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t28011_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,5,6,0,2] [7] [] t28011 = true := by
  decide +kernel
def t28010 : CertTree := (.conflictDup 4 6 8 10)
theorem t28010_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,5,0,7,2] [] [] t28010 = true := by
  decide +kernel
def t28009 : CertTree := (.advance 5 7 t54470)
theorem t28009_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,5,7,0,2] [] [] t28009 = true := by
  dsimp only [t28009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54470_ok]
  decide +kernel
def t28008 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t28008_ok : checkTreeNode 11 72 8 [1,0,4,7,6,3,5,0,0,2] [] [] t28008 = true := by
  decide +kernel
def t28007 : CertTree := (.conflictDup 0 2 5 7)
theorem t28007_ok : checkTreeNode 11 72 8 [1,7,4,0,6,3,5,0,0,2] [] [] t28007 = true := by
  decide +kernel
def t28006 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t28006_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,5,0,0,2] [7] [] t28006 = true := by
  decide +kernel
def t28005 : CertTree := (.advance 5 7 t54469)
theorem t28005_ok : checkTreeNode 11 72 8 [1,0,4,6,0,3,5,0,7,2] [] [] t28005 = true := by
  dsimp only [t28005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54469_ok]
  decide +kernel
def t28004 : CertTree := (.advance 5 7 t54468)
theorem t28004_ok : checkTreeNode 11 72 8 [1,0,4,6,0,3,5,7,0,2] [] [] t28004 = true := by
  dsimp only [t28004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54468_ok]
  decide +kernel
def t28003 : CertTree := (.conflictDup 2 4 4 6)
theorem t28003_ok : checkTreeNode 11 72 8 [1,0,4,6,7,3,5,0,0,2] [] [] t28003 = true := by
  decide +kernel
def t28002 : CertTree := (.conflictDup 0 2 5 7)
theorem t28002_ok : checkTreeNode 11 72 8 [1,7,4,6,0,3,5,0,0,2] [] [] t28002 = true := by
  decide +kernel
def t28001 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t28001_ok : checkTreeNode 11 72 8 [1,0,4,6,0,3,5,0,0,2] [7] [] t28001 = true := by
  decide +kernel
def t28000 : CertTree := (.advance 5 7 t54467)
theorem t28000_ok : checkTreeNode 11 72 8 [1,6,4,0,0,3,5,0,0,2] [] [] t28000 = true := by
  dsimp only [t28000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54467_ok]
  decide +kernel
def t27999 : CertTree := (.advance 4 6 t54466)
theorem t27999_ok : checkTreeNode 11 72 8 [1,0,4,0,5,3,0,6,7,2] [] [] t27999 = true := by
  dsimp only [t27999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54466_ok]
  decide +kernel
def t27998 : CertTree := (.advance 4 6 t54465)
theorem t27998_ok : checkTreeNode 11 72 8 [1,0,4,0,5,3,7,6,0,2] [] [] t27998 = true := by
  dsimp only [t27998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54465_ok]
  decide +kernel
def t27997 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27997_ok : checkTreeNode 11 72 8 [1,0,4,7,5,3,0,6,0,2] [] [] t27997 = true := by
  decide +kernel
def t27996 : CertTree := (.conflictDup 0 2 4 6)
theorem t27996_ok : checkTreeNode 11 72 8 [1,7,4,0,5,3,0,6,0,2] [] [] t27996 = true := by
  decide +kernel
def t27995 : CertTree := (.dual 5000 [(357,p 0xa94941528e610728f1883162882),(536,p 0x1529281e39cc14840e1882)] [])
theorem t27995_ok : checkTreeNode 11 72 8 [1,0,4,0,5,3,0,6,0,2] [7] [] t27995 = true := by
  decide +kernel
def t27994 : CertTree := (.conflictDup 5 7 8 10)
theorem t27994_ok : checkTreeNode 11 72 8 [1,0,4,0,5,3,6,0,7,2] [] [] t27994 = true := by
  decide +kernel
def t27993 : CertTree := (.advance 4 6 t54464)
theorem t27993_ok : checkTreeNode 11 72 8 [1,0,4,0,5,3,6,7,0,2] [] [] t27993 = true := by
  dsimp only [t27993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54464_ok]
  decide +kernel
def t27992 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t27992_ok : checkTreeNode 11 72 8 [1,0,4,7,5,3,6,0,0,2] [] [] t27992 = true := by
  decide +kernel
def t27991 : CertTree := (.conflictDup 0 2 4 6)
theorem t27991_ok : checkTreeNode 11 72 8 [1,7,4,0,5,3,6,0,0,2] [] [] t27991 = true := by
  decide +kernel
def t27990 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t27990_ok : checkTreeNode 11 72 8 [1,0,4,0,5,3,6,0,0,2] [7] [] t27990 = true := by
  decide +kernel
def t27989 : CertTree := (.advance 4 6 t54463)
theorem t27989_ok : checkTreeNode 11 72 8 [1,6,4,0,5,3,0,0,0,2] [] [] t27989 = true := by
  dsimp only [t27989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54463_ok]
  decide +kernel
def t27988 : CertTree := (.advance 8 10 t54462)
theorem t27988_ok : checkTreeNode 11 72 8 [1,0,4,5,0,3,0,7,6,2] [] [] t27988 = true := by
  dsimp only [t27988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54462_ok]
  decide +kernel
def t27987 : CertTree := (.advance 8 10 t54461)
theorem t27987_ok : checkTreeNode 11 72 8 [1,0,4,5,0,3,7,0,6,2] [] [] t27987 = true := by
  dsimp only [t27987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54461_ok]
  decide +kernel
def t27986 : CertTree := (.advance 8 10 t54460)
theorem t27986_ok : checkTreeNode 11 72 8 [1,0,4,5,7,3,0,0,6,2] [] [] t27986 = true := by
  dsimp only [t27986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54460_ok]
  decide +kernel
def t27985 : CertTree := (.conflictDup 0 2 8 10)
theorem t27985_ok : checkTreeNode 11 72 8 [1,7,4,5,0,3,0,0,6,2] [] [] t27985 = true := by
  decide +kernel
def t27984 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t27984_ok : checkTreeNode 11 72 8 [1,0,4,5,0,3,0,0,6,2] [7] [] t27984 = true := by
  decide +kernel
def t27983 : CertTree := (.conflictDup 2 4 8 10)
theorem t27983_ok : checkTreeNode 11 72 8 [1,0,4,5,0,3,0,6,7,2] [] [] t27983 = true := by
  decide +kernel
def t27982 : CertTree := (.branch false t54456 [(1,t54457),(4,t54458),(8,t54459)])
theorem t27982_ok : checkTreeNode 11 72 8 [1,0,4,5,0,3,7,6,0,2] [] [] t27982 = true := by
  dsimp only [t27982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54456_ok,t54457_ok,t54458_ok,t54459_ok]
  decide +kernel
def t27981 : CertTree := (.dual 10000 [(294,p 0x54a4a0a94730a39441c820e31a3082),(1765,p 0xa9494111ce60e1882)] [])
theorem t27981_ok : checkTreeNode 11 72 8 [1,0,4,5,7,3,0,6,0,2] [] [] t27981 = true := by
  decide +kernel
def t27980 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t27980_ok : checkTreeNode 11 72 8 [1,7,4,5,0,3,0,6,0,2] [] [] t27980 = true := by
  decide +kernel
def t27979 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t27979_ok : checkTreeNode 11 72 8 [1,0,4,5,0,3,0,6,0,2] [7] [] t27979 = true := by
  decide +kernel
def t27978 : CertTree := (.conflictDup 1 3 8 10)
theorem t27978_ok : checkTreeNode 11 72 8 [1,5,4,0,0,3,0,0,7,2] [] [] t27978 = true := by
  decide +kernel
def t27977 : CertTree := (.branch false t54451 [(3,t54452),(4,t54453),(6,t54454),(8,t54455)])
theorem t27977_ok : checkTreeNode 11 72 8 [1,5,4,0,0,3,0,7,0,2] [] [] t27977 = true := by
  dsimp only [t27977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54451_ok,t54452_ok,t54453_ok,t54454_ok,t54455_ok]
  decide +kernel
def t27976 : CertTree := (.conflictDup 0 3 5 7)
theorem t27976_ok : checkTreeNode 11 72 8 [1,5,4,0,0,3,7,0,0,2] [] [] t27976 = true := by
  decide +kernel
def t27975 : CertTree := (.conflictDup 0 3 4 6)
theorem t27975_ok : checkTreeNode 11 72 8 [1,5,4,0,7,3,0,0,0,2] [] [] t27975 = true := by
  decide +kernel
def t27974 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t27974_ok : checkTreeNode 11 72 8 [1,5,4,7,0,3,0,0,0,2] [] [] t27974 = true := by
  decide +kernel
def t27973 : CertTree := (.dual 16 [(1,p 0x1555324e61e68c41862082102),(1,p 0xaaa890730f24420c2104),(1,p 0xaaa78e730d24420c2104),(1,p 0x5513c7398314a)] [])
theorem t27973_ok : checkTreeNode 11 72 8 [1,5,4,0,0,3,0,0,0,2] [7] [] t27973 = true := by
  decide +kernel
def t11608 : CertTree := (.branch false t28032 [(1,t28033),(3,t28034),(4,t28035),(6,t28036)])
theorem t11608_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,5,6,2] [] [] t11608 = true := by
  dsimp only [t11608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28032_ok,t28033_ok,t28034_ok,t28035_ok,t28036_ok]
  decide +kernel
def t11607 : CertTree := (.branch false t28027 [(1,t28028),(3,t28029),(4,t28030),(8,t28031)])
theorem t11607_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,6,5,0,2] [] [] t11607 = true := by
  dsimp only [t11607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28027_ok,t28028_ok,t28029_ok,t28030_ok,t28031_ok]
  decide +kernel
def t11606 : CertTree := (.branch false t28022 [(1,t28023),(3,t28024),(6,t28025),(8,t28026)])
theorem t11606_ok : checkTreeNode 11 72 7 [1,0,4,0,6,3,0,5,0,2] [] [] t11606 = true := by
  dsimp only [t11606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28022_ok,t28023_ok,t28024_ok,t28025_ok,t28026_ok]
  decide +kernel
def t11605 : CertTree := (.branch false t28017 [(1,t28018),(4,t28019),(6,t28020),(8,t28021)])
theorem t11605_ok : checkTreeNode 11 72 7 [1,0,4,6,0,3,0,5,0,2] [] [] t11605 = true := by
  dsimp only [t11605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28017_ok,t28018_ok,t28019_ok,t28020_ok,t28021_ok]
  decide +kernel
def t11604 : CertTree := (.advance 0 2 t28016)
theorem t11604_ok : checkTreeNode 11 72 7 [1,6,4,0,0,3,0,5,0,2] [] [] t11604 = true := by
  dsimp only [t11604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28016_ok]
  decide +kernel
def t11603 : CertTree := (.dual 16 [(2,p 0x1529282a41cc3cd1483122082),(1,p 0x54a4a078e730d14840e1882)] [])
theorem t11603_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,5,0,2] [6] [] t11603 = true := by
  decide +kernel
def t11602 : CertTree := (.conflictDup 5 7 8 10)
theorem t11602_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,5,0,6,2] [] [] t11602 = true := by
  decide +kernel
def t11601 : CertTree := (.branch false t28011 [(1,t28012),(3,t28013),(4,t28014),(8,t28015)])
theorem t11601_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,5,6,0,2] [] [] t11601 = true := by
  dsimp only [t11601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28011_ok,t28012_ok,t28013_ok,t28014_ok,t28015_ok]
  decide +kernel
def t11600 : CertTree := (.branch false t28006 [(1,t28007),(3,t28008),(7,t28009),(8,t28010)])
theorem t11600_ok : checkTreeNode 11 72 7 [1,0,4,0,6,3,5,0,0,2] [] [] t11600 = true := by
  dsimp only [t11600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28006_ok,t28007_ok,t28008_ok,t28009_ok,t28010_ok]
  decide +kernel
def t11599 : CertTree := (.branch false t28001 [(1,t28002),(4,t28003),(7,t28004),(8,t28005)])
theorem t11599_ok : checkTreeNode 11 72 7 [1,0,4,6,0,3,5,0,0,2] [] [] t11599 = true := by
  dsimp only [t11599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28001_ok,t28002_ok,t28003_ok,t28004_ok,t28005_ok]
  decide +kernel
def t11598 : CertTree := (.advance 0 2 t28000)
theorem t11598_ok : checkTreeNode 11 72 7 [1,6,4,0,0,3,5,0,0,2] [] [] t11598 = true := by
  dsimp only [t11598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28000_ok]
  decide +kernel
def t11597 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c44f1c831a2082),(1111,p 0x154c841c420c3c91083121882)] [])
theorem t11597_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,5,0,0,2] [6] [] t11597 = true := by
  decide +kernel
def t11596 : CertTree := (.conflictDup 4 6 8 10)
theorem t11596_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,0,0,6,2] [] [] t11596 = true := by
  decide +kernel
def t11595 : CertTree := (.branch false t27995 [(1,t27996),(3,t27997),(6,t27998),(8,t27999)])
theorem t11595_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,0,6,0,2] [] [] t11595 = true := by
  dsimp only [t11595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27995_ok,t27996_ok,t27997_ok,t27998_ok,t27999_ok]
  decide +kernel
def t11594 : CertTree := (.branch false t27990 [(1,t27991),(3,t27992),(7,t27993),(8,t27994)])
theorem t11594_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,6,0,0,2] [] [] t11594 = true := by
  dsimp only [t11594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27990_ok,t27991_ok,t27992_ok,t27993_ok,t27994_ok]
  decide +kernel
def t11593 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11593_ok : checkTreeNode 11 72 7 [1,0,4,6,5,3,0,0,0,2] [] [] t11593 = true := by
  decide +kernel
def t11592 : CertTree := (.advance 0 2 t27989)
theorem t11592_ok : checkTreeNode 11 72 7 [1,6,4,0,5,3,0,0,0,2] [] [] t11592 = true := by
  dsimp only [t11592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27989_ok]
  decide +kernel
def t11591 : CertTree := (.dual 10000 [(714,p 0x1555528e614728f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t11591_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,0,0,0,2] [6] [] t11591 = true := by
  decide +kernel
def t11590 : CertTree := (.branch false t27984 [(1,t27985),(4,t27986),(6,t27987),(7,t27988)])
theorem t11590_ok : checkTreeNode 11 72 7 [1,0,4,5,0,3,0,0,6,2] [] [] t11590 = true := by
  dsimp only [t11590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27984_ok,t27985_ok,t27986_ok,t27987_ok,t27988_ok]
  decide +kernel
def t11589 : CertTree := (.branch false t27979 [(1,t27980),(4,t27981),(6,t27982),(8,t27983)])
theorem t11589_ok : checkTreeNode 11 72 7 [1,0,4,5,0,3,0,6,0,2] [] [] t11589 = true := by
  dsimp only [t11589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27979_ok,t27980_ok,t27981_ok,t27982_ok,t27983_ok]
  decide +kernel
def t11588 : CertTree := (.conflictDup 2 4 5 7)
theorem t11588_ok : checkTreeNode 11 72 7 [1,0,4,5,0,3,6,0,0,2] [] [] t11588 = true := by
  decide +kernel
def t11587 : CertTree := (.conflictDup 2 4 4 6)
theorem t11587_ok : checkTreeNode 11 72 7 [1,0,4,5,6,3,0,0,0,2] [] [] t11587 = true := by
  decide +kernel
def t11586 : CertTree := (.dual 10000 [(833,p 0x1555120e61a3148),(834,p 0x154d120e61a3148),(833,p 0x154cf1ce61a2948),(833,p 0x5513c7398294a)] [])
theorem t11586_ok : checkTreeNode 11 72 7 [1,6,4,5,0,3,0,0,0,2] [] [] t11586 = true := by
  decide +kernel
def t11585 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t11585_ok : checkTreeNode 11 72 7 [1,0,4,5,0,3,0,0,0,2] [6] [] t11585 = true := by
  decide +kernel
def t11584 : CertTree := (.branch false t27973 [(3,t27974),(4,t27975),(6,t27976),(7,t27977),(8,t27978)])
theorem t11584_ok : checkTreeNode 11 72 7 [1,5,4,0,0,3,0,0,0,2] [] [] t11584 = true := by
  dsimp only [t11584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27973_ok,t27974_ok,t27975_ok,t27976_ok,t27977_ok,t27978_ok]
  decide +kernel
def t3673 : CertTree := (.branch false t11603 [(1,t11604),(3,t11605),(4,t11606),(6,t11607),(8,t11608)])
theorem t3673_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,0,5,0,2] [] [] t3673 = true := by
  dsimp only [t3673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11603_ok,t11604_ok,t11605_ok,t11606_ok,t11607_ok,t11608_ok]
  decide +kernel
def t3672 : CertTree := (.branch false t11597 [(1,t11598),(3,t11599),(4,t11600),(7,t11601),(8,t11602)])
theorem t3672_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,5,0,0,2] [] [] t3672 = true := by
  dsimp only [t3672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11597_ok,t11598_ok,t11599_ok,t11600_ok,t11601_ok,t11602_ok]
  decide +kernel
def t3671 : CertTree := (.branch false t11591 [(1,t11592),(3,t11593),(6,t11594),(7,t11595),(8,t11596)])
theorem t3671_ok : checkTreeNode 11 72 6 [1,0,4,0,5,3,0,0,0,2] [] [] t3671 = true := by
  dsimp only [t3671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11591_ok,t11592_ok,t11593_ok,t11594_ok,t11595_ok,t11596_ok]
  decide +kernel
def t3670 : CertTree := (.branch false t11585 [(1,t11586),(4,t11587),(6,t11588),(7,t11589),(8,t11590)])
theorem t3670_ok : checkTreeNode 11 72 6 [1,0,4,5,0,3,0,0,0,2] [] [] t3670 = true := by
  dsimp only [t3670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11585_ok,t11586_ok,t11587_ok,t11588_ok,t11589_ok,t11590_ok]
  decide +kernel
def t3669 : CertTree := (.advance 0 2 t11584)
theorem t3669_ok : checkTreeNode 11 72 6 [1,5,4,0,0,3,0,0,0,2] [] [] t3669 = true := by
  dsimp only [t3669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11584_ok]
  decide +kernel
end Pure11L72
