import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t181022 : CertTree := (.conflictDup 5 7 8 11)
theorem t181022_ok : checkTreeNode 12 85 13 [5,1,0,0,2,9,10,8,12,3,4] [] [] t181022 = true := by
  decide +kernel
def t181021 : CertTree := (.dual 34 [(2,p 0x172d2816938a498524a34618830c2),(1,p 0x5cb4a0524e34518828c2)] [])
theorem t181021_ok : checkTreeNode 12 85 13 [5,1,0,12,2,9,10,8,0,3,4] [] [] t181021 = true := by
  decide +kernel
def t181020 : CertTree := (.conflictDup 0 3 6 8)
theorem t181020_ok : checkTreeNode 12 85 13 [5,1,12,0,2,9,10,8,0,3,4] [] [] t181020 = true := by
  decide +kernel
def t181019 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t181019_ok : checkTreeNode 12 85 13 [5,1,0,0,2,9,10,8,0,3,4] [12] [] t181019 = true := by
  decide +kernel
def t181018 : CertTree := (.conflictDup 5 7 8 11)
theorem t181018_ok : checkTreeNode 12 85 13 [5,1,0,0,2,8,11,9,12,3,4] [] [] t181018 = true := by
  decide +kernel
def t181017 : CertTree := (.dual 34 [(2,p 0x172d2816938a498524a34618830c2),(1,p 0x5cb4a0524e34518828c2)] [])
theorem t181017_ok : checkTreeNode 12 85 13 [5,1,0,12,2,8,11,9,0,3,4] [] [] t181017 = true := by
  decide +kernel
def t181016 : CertTree := (.dual 20 [(1,p 0xb96940a49c78c41862082902),(4,p 0xb4a42908)] [])
theorem t181016_ok : checkTreeNode 12 85 13 [5,1,12,0,2,8,11,9,0,3,4] [] [] t181016 = true := by
  decide +kernel
def t181015 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t181015_ok : checkTreeNode 12 85 13 [5,1,0,0,2,8,11,9,0,3,4] [12] [] t181015 = true := by
  decide +kernel
def t150017 : CertTree := (.branch false t181019 [(2,t181020),(3,t181021),(8,t181022)])
theorem t150017_ok : checkTreeNode 12 85 12 [5,1,0,0,2,9,10,8,0,3,4] [] [] t150017 = true := by
  dsimp only [t150017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181019_ok,t181020_ok,t181021_ok,t181022_ok]
  decide +kernel
def t150016 : CertTree := (.dual 5 [(1,p 0x111ce60e728d1c318818c2),(1,p 0x739c58e18c4)] [])
theorem t150016_ok : checkTreeNode 12 85 12 [5,1,0,0,2,8,0,9,11,3,4] [] [] t150016 = true := by
  decide +kernel
def t150015 : CertTree := (.branch false t181015 [(2,t181016),(3,t181017),(8,t181018)])
theorem t150015_ok : checkTreeNode 12 85 12 [5,1,0,0,2,8,11,9,0,3,4] [] [] t150015 = true := by
  dsimp only [t150015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181015_ok,t181016_ok,t181017_ok,t181018_ok]
  decide +kernel
def t150014 : CertTree := (.dual 9998 [(769,p 0x5cb4a0a90730839439c834618828c2),(769,p 0x52521ce70e18c4),(2308,p 0x94a439ce)] [])
theorem t150014_ok : checkTreeNode 12 85 12 [5,1,0,11,2,8,0,9,0,3,4] [] [] t150014 = true := by
  decide +kernel
def t150013 : CertTree := (.dual 2 [(1,p 0x14948739c2908)] [])
theorem t150013_ok : checkTreeNode 12 85 12 [5,1,11,0,2,8,0,9,0,3,4] [] [] t150013 = true := by
  decide +kernel
def t150012 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t150012_ok : checkTreeNode 12 85 12 [5,1,0,0,2,8,0,9,0,3,4] [11] [] t150012 = true := by
  decide +kernel
def t110598 : CertTree := (.dual 5 [(1,p 0x111ce60e728d1c318818c2),(1,p 0x739c58e18c4)] [])
theorem t110598_ok : checkTreeNode 12 85 11 [5,1,0,0,2,9,0,8,10,3,4] [] [] t110598 = true := by
  decide +kernel
def t110597 : CertTree := (.advance 4 6 t150017)
theorem t110597_ok : checkTreeNode 12 85 11 [5,1,0,0,2,9,10,8,0,3,4] [] [] t110597 = true := by
  dsimp only [t110597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150017_ok]
  decide +kernel
def t110596 : CertTree := (.dual 11 [(1,p 0x5cb4a0a90730839439c834618828c2),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t110596_ok : checkTreeNode 12 85 11 [5,1,0,10,2,9,0,8,0,3,4] [] [] t110596 = true := by
  decide +kernel
def t110595 : CertTree := (.conflictDup 1 3 4 6)
theorem t110595_ok : checkTreeNode 12 85 11 [5,1,10,0,2,9,0,8,0,3,4] [] [] t110595 = true := by
  decide +kernel
def t110594 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110594_ok : checkTreeNode 12 85 11 [5,1,0,0,2,9,0,8,0,3,4] [10] [] t110594 = true := by
  decide +kernel
def t110593 : CertTree := (.branch false t150012 [(2,t150013),(3,t150014),(6,t150015),(8,t150016)])
theorem t110593_ok : checkTreeNode 12 85 11 [5,1,0,0,2,8,0,9,0,3,4] [] [] t110593 = true := by
  dsimp only [t110593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150012_ok,t150013_ok,t150014_ok,t150015_ok,t150016_ok]
  decide +kernel
def t72519 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t72519_ok : checkTreeNode 12 85 10 [5,1,0,0,2,0,0,8,9,3,4] [] [] t72519 = true := by
  decide +kernel
def t72518 : CertTree := (.dual 10000 [(476,p 0xb96940b49c890628f2c518828c2),(476,p 0xb96940a49c890628d2c518828c2),(477,p 0x5c94a078e628b1c318818c2)] [])
theorem t72518_ok : checkTreeNode 12 85 10 [5,1,0,0,2,0,9,8,0,3,4] [] [] t72518 = true := by
  decide +kernel
def t72517 : CertTree := (.branch false t110594 [(2,t110595),(3,t110596),(6,t110597),(8,t110598)])
theorem t72517_ok : checkTreeNode 12 85 10 [5,1,0,0,2,9,0,8,0,3,4] [] [] t72517 = true := by
  dsimp only [t72517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110594_ok,t110595_ok,t110596_ok,t110597_ok,t110598_ok]
  decide +kernel
def t72516 : CertTree := (.dual 10000 [(233,p 0xb9694174c8314398834618828c2),(465,p 0xb9694174c8314398834518828c2),(232,p 0xb969415448314398834518828c2),(233,p 0x2e4a503cd18c50e18c4),(116,p 0x29291a318a)] [])
theorem t72516_ok : checkTreeNode 12 85 10 [5,1,0,9,2,0,0,8,0,3,4] [] [] t72516 = true := by
  decide +kernel
def t72515 : CertTree := (.dual 10000 [(769,p 0xb96941344831468a41852082902),(1539,p 0x1694913c63142908)] [])
theorem t72515_ok : checkTreeNode 12 85 10 [5,1,9,0,2,0,0,8,0,3,4] [] [] t72515 = true := by
  decide +kernel
def t72514 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t72514_ok : checkTreeNode 12 85 10 [5,1,0,0,2,0,0,8,0,3,4] [9] [] t72514 = true := by
  decide +kernel
def t72513 : CertTree := (.dual 5 [(1,p 0x2288e730b1c318818c2),(1,p 0x44739c58e18c4),(1,p 0x44739c2108)] [])
theorem t72513_ok : checkTreeNode 12 85 10 [5,1,0,0,2,8,0,0,9,3,4] [] [] t72513 = true := by
  decide +kernel
def t72512 : CertTree := (.advance 4 6 t110593)
theorem t72512_ok : checkTreeNode 12 85 10 [5,1,0,0,2,8,0,9,0,3,4] [] [] t72512 = true := by
  dsimp only [t72512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110593_ok]
  decide +kernel
def t72511 : CertTree := (.dual 10000 [(3333,p 0x2e890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t72511_ok : checkTreeNode 12 85 10 [5,1,0,0,2,8,9,0,0,3,4] [] [] t72511 = true := by
  decide +kernel
def t72510 : CertTree := (.dual 5000 [(263,p 0xbae990730839439c834618828c2),(1053,p 0x5d11ce70e18c4),(1842,p 0x2239ce)] [])
theorem t72510_ok : checkTreeNode 12 85 10 [5,1,0,9,2,8,0,0,0,3,4] [] [] t72510 = true := by
  decide +kernel
def t72509 : CertTree := (.conflictDup 1 3 4 6)
theorem t72509_ok : checkTreeNode 12 85 10 [5,1,9,0,2,8,0,0,0,3,4] [] [] t72509 = true := by
  decide +kernel
def t72508 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t72508_ok : checkTreeNode 12 85 10 [5,1,0,0,2,8,0,0,0,3,4] [9] [] t72508 = true := by
  decide +kernel
def t72507 : CertTree := (.dual 10002 [(667,p 0x1320e610728d2c518828c2),(1333,p 0x111ce60e728d1c318818c2)] [])
theorem t72507_ok : checkTreeNode 12 85 10 [3,1,0,0,2,8,0,7,9,6,5] [] [] t72507 = true := by
  decide +kernel
def t72506 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(2,p 0xa92940b1c318818c2),(1,p 0x1294891c318818c2)] [])
theorem t72506_ok : checkTreeNode 12 85 10 [3,1,0,0,2,8,9,7,0,6,5] [] [] t72506 = true := by
  decide +kernel
def t72505 : CertTree := (.conflictDup 3 5 9 11)
theorem t72505_ok : checkTreeNode 12 85 10 [3,1,0,9,2,8,0,7,0,6,5] [] [] t72505 = true := by
  decide +kernel
def t72504 : CertTree := (.conflictDup 1 3 4 6)
theorem t72504_ok : checkTreeNode 12 85 10 [3,1,9,0,2,8,0,7,0,6,5] [] [] t72504 = true := by
  decide +kernel
def t72503 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72503_ok : checkTreeNode 12 85 10 [3,1,0,0,2,8,0,7,0,6,5] [9] [] t72503 = true := by
  decide +kernel
def t39064 : CertTree := (.dual 10001 [(1429,p 0xaa268c628b1c318818c2),(2857,p 0x44f34631458e18c4),(1428,p 0x113c63182108)] [])
theorem t39064_ok : checkTreeNode 12 85 9 [5,1,0,0,2,0,0,0,8,3,4] [] [] t39064 = true := by
  decide +kernel
def t39063 : CertTree := (.branch false t72514 [(2,t72515),(3,t72516),(5,t72517),(6,t72518),(8,t72519)])
theorem t39063_ok : checkTreeNode 12 85 9 [5,1,0,0,2,0,0,8,0,3,4] [] [] t39063 = true := by
  dsimp only [t39063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72514_ok,t72515_ok,t72516_ok,t72517_ok,t72518_ok,t72519_ok]
  decide +kernel
def t39062 : CertTree := (.dual 9998 [(263,p 0x175cb41c890628f34618828c2),(263,p 0x175cb41c890628f2c518828c2),(263,p 0x175ca41c890628f2c518828c2),(790,p 0x174c841c78e628b1c318818c2)] [])
theorem t39062_ok : checkTreeNode 12 85 9 [5,1,0,0,2,0,8,0,0,3,4] [] [] t39062 = true := by
  decide +kernel
def t39061 : CertTree := (.branch false t72508 [(2,t72509),(3,t72510),(6,t72511),(7,t72512),(8,t72513)])
theorem t39061_ok : checkTreeNode 12 85 9 [5,1,0,0,2,8,0,0,0,3,4] [] [] t39061 = true := by
  dsimp only [t39061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72508_ok,t72509_ok,t72510_ok,t72511_ok,t72512_ok,t72513_ok]
  decide +kernel
def t39060 : CertTree := (.dual 101 [(1,p 0x175d74c8314398834618828c2),(7,p 0x175d74c8314398834518828c2),(1,p 0x175d13c7314398834518828c2),(5,p 0x5d13cd18c50e18c4),(3,p 0x89e318c)] [])
theorem t39060_ok : checkTreeNode 12 85 9 [5,1,0,8,2,0,0,0,0,3,4] [] [] t39060 = true := by
  decide +kernel
def t39059 : CertTree := (.dual 2 [(1,p 0x1544f3463142908),(1,p 0x4210)] [])
theorem t39059_ok : checkTreeNode 12 85 9 [5,1,8,0,2,0,0,0,0,3,4] [] [] t39059 = true := by
  decide +kernel
def t39058 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t39058_ok : checkTreeNode 12 85 9 [5,1,0,0,2,0,0,0,0,3,4] [8] [] t39058 = true := by
  decide +kernel
def t39057 : CertTree := (.dual 10000 [(385,p 0x2e992628f34618828c2),(384,p 0x2a890628d2c518828c2),(385,p 0x2278c628d1c318818c2),(384,p 0x2278c628b1c318818c2)] [])
theorem t39057_ok : checkTreeNode 12 85 9 [3,1,0,0,2,0,0,8,7,6,5] [] [] t39057 = true := by
  decide +kernel
def t39056 : CertTree := (.dual 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] [])
theorem t39056_ok : checkTreeNode 12 85 9 [3,1,0,0,2,0,8,0,7,6,5] [] [] t39056 = true := by
  decide +kernel
def t39055 : CertTree := (.dual 10001 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x98e738b1c318818c2),(1667,p 0x44739c2108)] [])
theorem t39055_ok : checkTreeNode 12 85 9 [3,1,0,0,2,8,0,0,7,6,5] [] [] t39055 = true := by
  decide +kernel
def t39054 : CertTree := (.dual 10003 [(323,p 0x5d74c8314398834618828c2),(322,p 0x5d74c8314398834518828c2),(323,p 0x5d3448314398834518828c2),(322,p 0x89e318c)] [])
theorem t39054_ok : checkTreeNode 12 85 9 [3,1,0,8,2,0,0,0,7,6,5] [] [] t39054 = true := by
  decide +kernel
def t39053 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t39053_ok : checkTreeNode 12 85 9 [3,1,8,0,2,0,0,0,7,6,5] [] [] t39053 = true := by
  decide +kernel
def t39052 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t39052_ok : checkTreeNode 12 85 9 [3,1,0,0,2,0,0,0,7,6,5] [8] [] t39052 = true := by
  decide +kernel
def t39051 : CertTree := (.dual 10000 [(385,p 0x2e992628f34618828c2),(384,p 0x2a890628d2c518828c2),(385,p 0x2278c628d1c318818c2),(384,p 0x2278c628b1c318818c2)] [])
theorem t39051_ok : checkTreeNode 12 85 9 [3,1,0,0,2,0,0,7,8,6,5] [] [] t39051 = true := by
  decide +kernel
def t39050 : CertTree := (.dual 250 [(11,p 0xb96940b49c992628f34618828c2),(12,p 0xb96940a49c890628d2c518828c2),(3,p 0xb96940949c890628b1c318818c2),(4,p 0x5494a078e62891c318818c2)] [])
theorem t39050_ok : checkTreeNode 12 85 9 [3,1,0,0,2,0,8,7,0,6,5] [] [] t39050 = true := by
  decide +kernel
def t39049 : CertTree := (.branch false t72503 [(2,t72504),(3,t72505),(6,t72506),(8,t72507)])
theorem t39049_ok : checkTreeNode 12 85 9 [3,1,0,0,2,8,0,7,0,6,5] [] [] t39049 = true := by
  dsimp only [t39049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72503_ok,t72504_ok,t72505_ok,t72506_ok,t72507_ok]
  decide +kernel
def t39048 : CertTree := (.dual 10000 [(741,p 0xb9694154c831439882c518828c2),(370,p 0xb96941344831431882c518828c2),(741,p 0x94a4318c)] [])
theorem t39048_ok : checkTreeNode 12 85 9 [3,1,0,8,2,0,0,7,0,6,5] [] [] t39048 = true := by
  decide +kernel
def t39047 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x25291e318c)] [])
theorem t39047_ok : checkTreeNode 12 85 9 [3,1,8,0,2,0,0,7,0,6,5] [] [] t39047 = true := by
  decide +kernel
def t39046 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t39046_ok : checkTreeNode 12 85 9 [3,1,0,0,2,0,0,7,0,6,5] [8] [] t39046 = true := by
  decide +kernel
def t19372 : CertTree := (.branch false t39058 [(2,t39059),(3,t39060),(5,t39061),(6,t39062),(7,t39063),(8,t39064)])
theorem t19372_ok : checkTreeNode 12 85 8 [5,1,0,0,2,0,0,0,0,3,4] [] [] t19372 = true := by
  dsimp only [t19372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39058_ok,t39059_ok,t39060_ok,t39061_ok,t39062_ok,t39063_ok,t39064_ok]
  decide +kernel
def t19371 : CertTree := (.branch false t39052 [(2,t39053),(3,t39054),(5,t39055),(6,t39056),(7,t39057)])
theorem t19371_ok : checkTreeNode 12 85 8 [3,1,0,0,2,0,0,0,7,6,5] [] [] t19371 = true := by
  dsimp only [t19371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39052_ok,t39053_ok,t39054_ok,t39055_ok,t39056_ok,t39057_ok]
  decide +kernel
def t19370 : CertTree := (.branch false t39046 [(2,t39047),(3,t39048),(5,t39049),(6,t39050),(8,t39051)])
theorem t19370_ok : checkTreeNode 12 85 8 [3,1,0,0,2,0,0,7,0,6,5] [] [] t19370 = true := by
  dsimp only [t19370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39046_ok,t39047_ok,t39048_ok,t39049_ok,t39050_ok,t39051_ok]
  decide +kernel
def t19369 : CertTree := (.dual 10000 [(833,p 0x175ca41c890628f2c518828c2),(834,p 0x174c841c78e628b1c318818c2)] [])
theorem t19369_ok : checkTreeNode 12 85 8 [3,1,0,0,2,0,7,0,0,6,5] [] [] t19369 = true := by
  decide +kernel
def t19368 : CertTree := (.dual 10000 [(641,p 0x175d724e612728f34618830c2),(128,p 0x175511ce60e728d1c318818c2),(385,p 0x174d11ce60e728b1c318818c2),(256,p 0x2a98e738b1c318818c2)] [])
theorem t19368_ok : checkTreeNode 12 85 8 [3,1,0,0,2,7,0,0,0,6,5] [] [] t19368 = true := by
  decide +kernel
def t19367 : CertTree := (.dual 10000 [(741,p 0x175d544831439882c518828c2),(370,p 0x175d344731439882c518828c2),(741,p 0xaa279a318a)] [])
theorem t19367_ok : checkTreeNode 12 85 8 [3,1,0,7,2,0,0,0,0,6,5] [] [] t19367 = true := by
  decide +kernel
def t19366 : CertTree := (.conflictDup 0 3 9 11)
theorem t19366_ok : checkTreeNode 12 85 8 [3,1,7,0,2,0,0,0,0,6,5] [] [] t19366 = true := by
  decide +kernel
def t19365 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t19365_ok : checkTreeNode 12 85 8 [3,1,0,0,2,0,0,0,0,6,5] [7] [] t19365 = true := by
  decide +kernel
def t8916 : CertTree := (.advance 9 11 t19372)
theorem t8916_ok : checkTreeNode 12 85 7 [5,1,0,0,2,0,0,0,0,3,4] [] [] t8916 = true := by
  dsimp only [t8916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19372_ok]
  decide +kernel
def t8915 : CertTree := (.branch false t19365 [(2,t19366),(3,t19367),(5,t19368),(6,t19369),(7,t19370),(8,t19371)])
theorem t8915_ok : checkTreeNode 12 85 7 [3,1,0,0,2,0,0,0,0,6,5] [] [] t8915 = true := by
  dsimp only [t8915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19365_ok,t19366_ok,t19367_ok,t19368_ok,t19369_ok,t19370_ok,t19371_ok]
  decide +kernel
def t8914 : CertTree := (.dual 10000 [(385,p 0x5cb524bae992628f34618828c2),(384,p 0x5cb524baa890628f2c518828c2),(385,p 0x5cb5249a278e628b1c318818c2),(384,p 0x5cb52499e68c628b1c318818c2)] [])
theorem t8914_ok : checkTreeNode 12 85 7 [3,1,0,0,2,0,0,0,6,0,5] [] [] t8914 = true := by
  decide +kernel
def t8913 : CertTree := (.dual 33 [(1,p 0x5d72d282e992628f34618830c2),(1,p 0x5d72d282a992628d2c518828c2),(1,p 0x5d72d2826890628d2c518828c2),(1,p 0x5d729282278e628b1c318818c2)] [])
theorem t8913_ok : checkTreeNode 12 85 7 [3,1,0,0,2,0,0,6,0,0,5] [] [] t8913 = true := by
  decide +kernel
def t8912 : CertTree := (.dual 10000 [(833,p 0x5d75ca41c890628f2c518828c2),(834,p 0x5d74c841c78e628b1c318818c2)] [])
theorem t8912_ok : checkTreeNode 12 85 7 [3,1,0,0,2,0,6,0,0,0,5] [] [] t8912 = true := by
  decide +kernel
def t8911 : CertTree := (.dual 9998 [(294,p 0x5d75d728e61472913c618830c2),(294,p 0x5d75d524e612728f34618830c2),(294,p 0x5d74d11ce60e728d1c318818c2),(294,p 0x5d74cf1ce60e728d1c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t8911_ok : checkTreeNode 12 85 7 [3,1,0,0,2,6,0,0,0,0,5] [] [] t8911 = true := by
  decide +kernel
def t8910 : CertTree := (.dual 40 [(1,p 0x5d75d74c8314418834618830c2),(1,p 0x5d75d74c8314398834518828c2),(2,p 0x5d75d344731439882c518828c2),(3,p 0xbaa89e318c)] [])
theorem t8910_ok : checkTreeNode 12 85 7 [3,1,0,6,2,0,0,0,0,0,5] [] [] t8910 = true := by
  decide +kernel
def t8909 : CertTree := (.dual 10000 [(385,p 0x5d75d344731468a41852082902),(384,p 0x5d74d344731468a41852082902),(3077,p 0x174d13c63182108),(2308,p 0x2689e318c)] [])
theorem t8909_ok : checkTreeNode 12 85 7 [3,1,6,0,2,0,0,0,0,0,5] [] [] t8909 = true := by
  decide +kernel
def t8908 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t8908_ok : checkTreeNode 12 85 7 [3,1,0,0,2,0,0,0,0,0,5] [6] [] t8908 = true := by
  decide +kernel
def t3334 : CertTree := (.dual 10003 [(93,p 0x175d324c51e68a310b),(561,p 0x175d320c51e68a310b),(94,p 0x175d320c51e58a310b),(327,p 0x133cf1cc5163863107),(514,p 0x133cd18c5163863107),(93,p 0xf3463145863185),(94,p 0xe7385),(3271,p 0x3)] [])
theorem t3334_ok : checkTreeNode 12 85 6 [0,1,0,0,2,0,0,0,5,3,4] [] [] t3334 = true := by
  decide +kernel
def t3333 : CertTree := (.dual 10003 [(455,p 0x2e5a5055120c51a58a3109),(454,p 0x2e5a504d120c51a58a3109),(455,p 0x2e5a504d120c51a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3333_ok : checkTreeNode 12 85 6 [0,1,0,0,2,0,0,5,0,3,4] [] [] t3333 = true := by
  decide +kernel
def t3332 : CertTree := (.dual 10000 [(106,p 0x2eb9683972cc52288e310f),(639,p 0x2eb96839120c51e58a310b),(851,p 0x2e890838f18c5163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t3332_ok : checkTreeNode 12 85 6 [0,1,0,0,2,0,5,0,0,3,4] [] [] t3332 = true := by
  decide +kernel
def t3331 : CertTree := (.conflictDup 4 6 9 11)
theorem t3331_ok : checkTreeNode 12 85 6 [0,1,0,0,2,5,0,0,0,3,4] [] [] t3331 = true := by
  decide +kernel
def t3330 : CertTree := (.conflictDup 3 5 9 11)
theorem t3330_ok : checkTreeNode 12 85 6 [0,1,0,5,2,0,0,0,0,3,4] [] [] t3330 = true := by
  decide +kernel
def t3329 : CertTree := (.dual 48 [(2,p 0x2ebae990628f18830a410b),(1,p 0x2eba688e628d1483084109),(2,p 0x2eba288e628d1083084109),(3,p 0x5d144f18c50a4207),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t3329_ok : checkTreeNode 12 85 6 [0,1,5,0,2,0,0,0,0,3,4] [] [] t3329 = true := by
  decide +kernel
def t3328 : CertTree := (.advance 0 2 t8916)
theorem t3328_ok : checkTreeNode 12 85 6 [5,1,0,0,2,0,0,0,0,3,4] [] [] t3328 = true := by
  dsimp only [t3328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8916_ok]
  decide +kernel
def t3327 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e68a310b),(1,p 0x5d74d11cc51a5883109),(2,p 0x5d74511cc51a4883109),(3,p 0x5d144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t3327_ok : checkTreeNode 12 85 6 [0,1,0,0,2,0,0,0,0,3,4] [5] [] t3327 = true := by
  decide +kernel
def t3326 : CertTree := (.branch false t8908 [(2,t8909),(3,t8910),(5,t8911),(6,t8912),(7,t8913),(8,t8914),(9,t8915)])
theorem t3326_ok : checkTreeNode 12 85 6 [3,1,0,0,2,0,0,0,0,0,5] [] [] t3326 = true := by
  dsimp only [t3326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8908_ok,t8909_ok,t8910_ok,t8911_ok,t8912_ok,t8913_ok,t8914_ok,t8915_ok]
  decide +kernel
def t3325 : CertTree := (.dual 10002 [(222,p 0x172d6a2ebaa990628f34618828c2),(222,p 0x172d6a2ebaa890628f2c518828c2),(371,p 0x172d6a2ebaa890628d2c518828c2),(296,p 0x172d6a2eaa278e628d1c318818c2),(370,p 0x172d6a2e9a278e628b1c318818c2),(75,p 0x172d6a2e99e78c628b1c318818c2)] [])
theorem t3325_ok : checkTreeNode 12 85 6 [3,1,0,0,2,0,0,0,0,5,0] [] [] t3325 = true := by
  decide +kernel
def t3324 : CertTree := (.dual 10003 [(93,p 0x175cb524bae992628f34518828c2),(561,p 0x175cb524bae990628f34518828c2),(94,p 0x175cb524bae990628f2c518828c2),(327,p 0x175cb52499e78e628b1c318818c2),(514,p 0x175cb52499e68c628b1c318818c2),(93,p 0xbae5a923cd18c51618c6),(94,p 0x175ca52439ce),(3271,p 0x5ad6)] [])
theorem t3324_ok : checkTreeNode 12 85 6 [3,1,0,0,2,0,0,0,5,0,0] [] [] t3324 = true := by
  decide +kernel
def t3323 : CertTree := (.dual 10000 [(833,p 0x175d72d282a890628d2c518828c2),(417,p 0x175d72d282a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3323_ok : checkTreeNode 12 85 6 [3,1,0,0,2,0,0,5,0,0,0] [] [] t3323 = true := by
  decide +kernel
def t3322 : CertTree := (.dual 25 [(1,p 0x175d75cb41c990628f2c518828c2),(1,p 0x175d75ca41c890628f2c518828c2),(1,p 0x175d74c841c78e628b24318818c2),(1,p 0x175d744841c78e628b1c318818c2),(2,p 0x2e5294)] [])
theorem t3322_ok : checkTreeNode 12 85 6 [3,1,0,0,2,0,5,0,0,0,0] [] [] t3322 = true := by
  decide +kernel
def t3321 : CertTree := (.dual 10003 [(667,p 0x175d75d728e612728f34618830c2),(666,p 0xbaeaa678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t3321_ok : checkTreeNode 12 85 6 [3,1,0,0,2,5,0,0,0,0,0] [] [] t3321 = true := by
  decide +kernel
def t3320 : CertTree := (.dual 8 [(1,p 0x175d75d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t3320_ok : checkTreeNode 12 85 6 [3,1,0,5,2,0,0,0,0,0,0] [] [] t3320 = true := by
  decide +kernel
def t3319 : CertTree := (.dual 10004 [(435,p 0x175d75d74c831478c41852082902),(435,p 0x175d75d544731458a41852082902),(1739,p 0x175d344f3463142108)] [])
theorem t3319_ok : checkTreeNode 12 85 6 [3,1,5,0,2,0,0,0,0,0,0] [] [] t3319 = true := by
  decide +kernel
def t3318 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f34518828c2),(1,p 0x2ebaeba688e628d2c418820c2),(2,p 0x2ebaeba288e628d24418820c2),(3,p 0x2ebae8a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t3318_ok : checkTreeNode 12 85 6 [3,1,0,0,2,0,0,0,0,0,0] [5] [] t3318 = true := by
  decide +kernel
def t957 : CertTree := (.branch false t3327 [(0,t3328),(2,t3329),(3,t3330),(5,t3331),(6,t3332),(7,t3333),(8,t3334)])
theorem t957_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,0,0,0,3,4] [] [] t957 = true := by
  dsimp only [t957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3327_ok,t3328_ok,t3329_ok,t3330_ok,t3331_ok,t3332_ok,t3333_ok,t3334_ok]
  decide +kernel
def t956 : CertTree := (.dual 48 [(2,p 0x172d6a16b4975d320c51e68a310b),(1,p 0x172d6a16b4974d11cc51a5883109),(2,p 0x172d6a16b4974511cc51a4883109),(3,p 0x172d6a16b49144f18c5163863107),(1,p 0x2e5ad444f18c6084205),(15,p 0x16b583)] [])
theorem t956_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,0,0,4,3,0] [] [] t956 = true := by
  decide +kernel
def t955 : CertTree := (.dual 10001 [(714,p 0x172d6a2e5a505d120c51e68c310b),(715,p 0x172d6a2e525044f1cc5163863107),(4285,p 0x16b583)] [])
theorem t955_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,0,4,0,3,0] [] [] t955 = true := by
  decide +kernel
def t954 : CertTree := (.dual 10001 [(714,p 0x172d6a2eb96839120c51e68c310b),(715,p 0x172d6a2ea90838f1cc5163863107),(4285,p 0x16b583)] [])
theorem t954_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,4,0,0,3,0] [] [] t954 = true := by
  decide +kernel
def t953 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc20e51e68a310b),(1,p 0x172d6a2eba641cc1ce51a5883109),(2,p 0x172d6a2eba241cc1ce51a4883109),(3,p 0xb96b5174511ce6163863107),(1,p 0xb96b5111ce7084205),(15,p 0x16b583)] [])
theorem t953_ok : checkTreeNode 12 85 5 [0,1,0,0,2,4,0,0,0,3,0] [] [] t953 = true := by
  decide +kernel
def t952 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628731068a310b),(1,p 0x172d6a2eba688e62863105883109),(2,p 0x172d6a2eba288e62863104883109),(3,p 0xb96b5174513c63143863107),(1,p 0x172d6a2278c6305),(15,p 0x16b583)] [])
theorem t952_ok : checkTreeNode 12 85 5 [0,1,0,4,2,0,0,0,0,3,0] [] [] t952 = true := by
  decide +kernel
def t951 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f18830a410b),(1,p 0x172d6a2eba688e628d1483084109),(2,p 0x172d6a2eba288e628d1083084109),(3,p 0x2e5ad45d144f18c50a4207),(1,p 0x2e5ad444f18c6084205),(15,p 0x16b583)] [])
theorem t951_ok : checkTreeNode 12 85 5 [0,1,4,0,2,0,0,0,0,3,0] [] [] t951 = true := by
  decide +kernel
def t950 : CertTree := (.dual 10001 [(714,p 0x172d6a2ebae890628f34618828c2),(715,p 0x172d6a2eaa278e628b1c318818c2),(4285,p 0x5ad6)] [])
theorem t950_ok : checkTreeNode 12 85 5 [4,1,0,0,2,0,0,0,0,3,0] [] [] t950 = true := by
  decide +kernel
def t949 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d320c51e68a310b),(1,p 0x2e5ad45d74d11cc51a5883109),(2,p 0x2e5ad45d74511cc51a4883109),(3,p 0x2e5ad45d144f18c5163863107),(1,p 0x2e5ad444f18c6084205),(15,p 0x16b583)] [])
theorem t949_ok : checkTreeNode 12 85 5 [0,1,0,0,2,0,0,0,0,3,0] [4] [] t949 = true := by
  decide +kernel
def t948 : CertTree := (.branch false t3318 [(2,t3319),(3,t3320),(5,t3321),(6,t3322),(7,t3323),(8,t3324),(9,t3325),(10,t3326)])
theorem t948_ok : checkTreeNode 12 85 5 [3,1,0,0,2,0,0,0,0,0,0] [] [] t948 = true := by
  dsimp only [t948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3318_ok,t3319_ok,t3320_ok,t3321_ok,t3322_ok,t3323_ok,t3324_ok,t3325_ok,t3326_ok]
  decide +kernel
def t181 : CertTree := (.dual 48 [(2,p 0x5d75d75c939889e68a310b),(1,p 0x5d75d74c839879a5883109),(2,p 0x5d75d744839879a4883109),(3,p 0x5d75d14473986963863107),(1,p 0x2e5a9444739c5884205),(15,p 0x16b583)] [])
theorem t181_ok : checkTreeNode 12 85 4 [0,1,0,0,0,2,0,0,0,0,0] [3] [] t181 = true := by
  decide +kernel
def t179 : CertTree := (.branch false t949 [(0,t950),(2,t951),(3,t952),(5,t953),(6,t954),(7,t955),(8,t956),(10,t957)])
theorem t179_ok : checkTreeNode 12 85 4 [0,1,0,0,2,0,0,0,0,3,0] [] [] t179 = true := by
  dsimp only [t179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t949_ok,t950_ok,t951_ok,t952_ok,t953_ok,t954_ok,t955_ok,t956_ok,t957_ok]
  decide +kernel
def t178 : CertTree := (.dual 10003 [(93,p 0x2eb96a4975d324c51e68a310b),(561,p 0x2eb96a4975d320c51e68a310b),(94,p 0x2eb96a4975d320c51e58a310b),(327,p 0x2eb96a4933cf1cc5163863107),(514,p 0x2eb96a4933cd18c5163863107),(93,p 0x2eb96a48f3463145863185),(94,p 0x5d729490e7385),(3271,p 0x16b583)] [])
theorem t178_ok : checkTreeNode 12 85 4 [0,1,0,0,2,0,0,0,3,0,0] [] [] t178 = true := by
  decide +kernel
def t177 : CertTree := (.dual 10000 [(345,p 0x2ebae5a505d120c51a68a310b),(345,p 0x2ebae5a5055120c51a58a310b),(689,p 0x2ebae5a5045120c51a5863107),(690,p 0xb94a503),(3448,p 0x16b583)] [])
theorem t177_ok : checkTreeNode 12 85 4 [0,1,0,0,2,0,0,3,0,0,0] [] [] t177 = true := by
  decide +kernel
def t176 : CertTree := (.dual 10000 [(106,p 0x2ebaeb9683972cc52288e310f),(639,p 0x2ebaeb96839120c51e58a310b),(851,p 0x2ebae890838f18c5163863107),(106,p 0x2eb929485),(3298,p 0x16b583)] [])
theorem t176_ok : checkTreeNode 12 85 4 [0,1,0,0,2,0,3,0,0,0,0] [] [] t176 = true := by
  decide +kernel
def t175 : CertTree := (.dual 10003 [(349,p 0x2ebaebae59cc2ce52268c310d),(297,p 0x2ebaeba241cc20e51a68c310d),(78,p 0x2ebaeba239cc1ce51a3863107),(658,p 0x175d74511ce6163863107),(13,p 0x5d75484203863107),(259,p 0xbaea908405),(13,p 0x172d4a108405),(3333,p 0x16b583)] [])
theorem t175_ok : checkTreeNode 12 85 4 [0,1,0,0,2,3,0,0,0,0,0] [] [] t175 = true := by
  decide +kernel
def t174 : CertTree := (.dual 10003 [(81,p 0x2ebaebae990628731068c310d),(651,p 0x2ebaebae990628731068a310b),(81,p 0x2ebaeba688e628731068a310b),(163,p 0x2ebaeba688e62863105883109),(81,p 0x2ebaea9e78e62863105883109),(163,p 0xbae5a523cd18c50c6205),(4552,p 0x16b583)] [])
theorem t174_ok : checkTreeNode 12 85 4 [0,1,0,3,2,0,0,0,0,0,0] [] [] t174 = true := by
  decide +kernel
def t173 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f18830a410b),(1,p 0x2ebaeba688e628d1483084109),(2,p 0x2ebaeba288e628d1083084109),(3,p 0x5d75d144f18c50a4207),(1,p 0x2e5a9444f18c6084205),(15,p 0x16b583)] [])
theorem t173_ok : checkTreeNode 12 85 4 [0,1,3,0,2,0,0,0,0,0,0] [] [] t173 = true := by
  decide +kernel
def t172 : CertTree := (.advance 0 2 t948)
theorem t172_ok : checkTreeNode 12 85 4 [3,1,0,0,2,0,0,0,0,0,0] [] [] t172 = true := by
  dsimp only [t172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t948_ok]
  decide +kernel
end Pure12L85
