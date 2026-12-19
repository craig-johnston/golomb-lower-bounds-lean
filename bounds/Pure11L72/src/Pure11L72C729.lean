import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228983 : CertTree := (.conflictDup 2 4 7 10)
theorem t228983_ok : checkTreeNode 11 72 17 [1,3,16,5,9,6,7,11,8,2] [12] [] t228983 = true := by
  decide +kernel
def t228982 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228982_ok : checkTreeNode 11 72 17 [1,3,0,5,9,6,7,11,8,2] [16,12] [] t228982 = true := by
  decide +kernel
def t228981 : CertTree := (.conflictDup 2 4 7 10)
theorem t228981_ok : checkTreeNode 11 72 17 [1,3,16,5,7,6,9,11,8,2] [14] [] t228981 = true := by
  decide +kernel
def t228980 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228980_ok : checkTreeNode 11 72 17 [1,3,0,5,7,6,9,11,8,2] [16,14] [] t228980 = true := by
  decide +kernel
def t226757 : CertTree := (.conflictDup 2 4 7 10)
theorem t226757_ok : checkTreeNode 11 72 16 [1,3,15,5,8,6,10,11,7,2] [12] [] t226757 = true := by
  decide +kernel
def t226756 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226756_ok : checkTreeNode 11 72 16 [1,3,0,5,8,6,10,11,7,2] [15,12] [] t226756 = true := by
  decide +kernel
def t226755 : CertTree := (.branch false t228982 [(2,t228983)])
theorem t226755_ok : checkTreeNode 11 72 16 [1,3,0,5,9,6,7,11,8,2] [12] [] t226755 = true := by
  dsimp only [t226755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228982_ok,t228983_ok]
  decide +kernel
def t226754 : CertTree := (.conflictDup 0 3 7 10)
theorem t226754_ok : checkTreeNode 11 72 16 [1,3,15,5,7,6,14,9,8,2] [11] [] t226754 = true := by
  decide +kernel
def t226753 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226753_ok : checkTreeNode 11 72 16 [1,3,0,5,7,6,14,9,8,2] [15,11] [] t226753 = true := by
  decide +kernel
def t226752 : CertTree := (.branch false t228980 [(2,t228981)])
theorem t226752_ok : checkTreeNode 11 72 16 [1,3,0,5,7,6,9,11,8,2] [14] [] t226752 = true := by
  dsimp only [t226752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228980_ok,t228981_ok]
  decide +kernel
def t226751 : CertTree := (.conflictDup 0 3 7 10)
theorem t226751_ok : checkTreeNode 11 72 16 [1,3,15,5,7,6,14,8,9,2] [10] [] t226751 = true := by
  decide +kernel
def t226750 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226750_ok : checkTreeNode 11 72 16 [1,3,0,5,7,6,14,8,9,2] [15,10] [] t226750 = true := by
  decide +kernel
def t222401 : CertTree := (.branch false t226756 [(2,t226757)])
theorem t222401_ok : checkTreeNode 11 72 15 [1,3,0,5,8,6,10,11,7,2] [12] [] t222401 = true := by
  dsimp only [t222401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226756_ok,t226757_ok]
  decide +kernel
def t222400 : CertTree := (.advance 4 6 t226755)
theorem t222400_ok : checkTreeNode 11 72 15 [1,3,0,5,9,6,7,11,8,2] [12] [] t222400 = true := by
  dsimp only [t222400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226755_ok]
  decide +kernel
def t222399 : CertTree := (.branch false t226753 [(2,t226754)])
theorem t222399_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,14,9,8,2] [11] [] t222399 = true := by
  dsimp only [t222399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226753_ok,t226754_ok]
  decide +kernel
def t222398 : CertTree := (.conflictDup 2 4 7 10)
theorem t222398_ok : checkTreeNode 11 72 15 [1,3,14,5,7,6,0,9,8,2] [11] [] t222398 = true := by
  decide +kernel
def t222397 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222397_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,0,9,8,2] [14,11] [] t222397 = true := by
  decide +kernel
def t222396 : CertTree := (.conflictDup 2 4 7 9)
theorem t222396_ok : checkTreeNode 11 72 15 [1,3,14,5,7,6,9,11,8,2] [] [] t222396 = true := by
  decide +kernel
def t222395 : CertTree := (.advance 5 7 t226752)
theorem t222395_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,9,11,8,2] [14] [] t222395 = true := by
  dsimp only [t222395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226752_ok]
  decide +kernel
def t222394 : CertTree := (.conflictDup 4 7 7 9)
theorem t222394_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,9,14,8,2] [11] [] t222394 = true := by
  decide +kernel
def t222393 : CertTree := (.conflictDup 1 4 4 7)
theorem t222393_ok : checkTreeNode 11 72 15 [1,3,14,5,7,6,9,0,8,2] [11] [] t222393 = true := by
  decide +kernel
def t222392 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222392_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,9,0,8,2] [14,11] [] t222392 = true := by
  decide +kernel
def t222391 : CertTree := (.branch false t226750 [(2,t226751)])
theorem t222391_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,14,8,9,2] [10] [] t222391 = true := by
  dsimp only [t222391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226750_ok,t226751_ok]
  decide +kernel
def t222390 : CertTree := (.conflictDup 2 4 7 10)
theorem t222390_ok : checkTreeNode 11 72 15 [1,3,14,5,7,6,0,8,9,2] [10] [] t222390 = true := by
  decide +kernel
def t222389 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222389_ok : checkTreeNode 11 72 15 [1,3,0,5,7,6,0,8,9,2] [14,10] [] t222389 = true := by
  decide +kernel
def t212241 : CertTree := (.conflictDup 2 4 7 9)
theorem t212241_ok : checkTreeNode 11 72 14 [1,3,13,5,10,6,8,11,7,2] [12] [] t212241 = true := by
  decide +kernel
def t212240 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212240_ok : checkTreeNode 11 72 14 [1,3,0,5,10,6,8,11,7,2] [13,12] [] t212240 = true := by
  decide +kernel
def t212239 : CertTree := (.conflictDup 1 4 7 10)
theorem t212239_ok : checkTreeNode 11 72 14 [1,3,13,5,11,6,8,12,7,2] [10] [] t212239 = true := by
  decide +kernel
def t212238 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212238_ok : checkTreeNode 11 72 14 [1,3,0,5,11,6,8,12,7,2] [13,10] [] t212238 = true := by
  decide +kernel
def t212237 : CertTree := (.advance 4 6 t222401)
theorem t212237_ok : checkTreeNode 11 72 14 [1,3,0,5,8,6,10,11,7,2] [12] [] t212237 = true := by
  dsimp only [t212237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222401_ok]
  decide +kernel
def t212236 : CertTree := (.advance 3 5 t222400)
theorem t212236_ok : checkTreeNode 11 72 14 [1,3,0,5,9,6,7,11,8,2] [12] [] t212236 = true := by
  dsimp only [t212236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222400_ok]
  decide +kernel
def t212235 : CertTree := (.branch false t222397 [(2,t222398),(6,t222399)])
theorem t212235_ok : checkTreeNode 11 72 14 [1,3,0,5,7,6,0,9,8,2] [11] [] t212235 = true := by
  dsimp only [t212235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222397_ok,t222398_ok,t222399_ok]
  decide +kernel
def t212234 : CertTree := (.branch false t222395 [(2,t222396)])
theorem t212234_ok : checkTreeNode 11 72 14 [1,3,0,5,7,6,9,11,8,2] [] [] t212234 = true := by
  dsimp only [t212234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222395_ok,t222396_ok]
  decide +kernel
def t212233 : CertTree := (.branch false t222392 [(2,t222393),(7,t222394)])
theorem t212233_ok : checkTreeNode 11 72 14 [1,3,0,5,7,6,9,0,8,2] [11] [] t212233 = true := by
  dsimp only [t212233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222392_ok,t222393_ok,t222394_ok]
  decide +kernel
def t212232 : CertTree := (.branch false t222389 [(2,t222390),(6,t222391)])
theorem t212232_ok : checkTreeNode 11 72 14 [1,3,0,5,7,6,0,8,9,2] [10] [] t212232 = true := by
  dsimp only [t212232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222389_ok,t222390_ok,t222391_ok]
  decide +kernel
def t192339 : CertTree := (.conflictDup 3 5 7 10)
theorem t192339_ok : checkTreeNode 11 72 13 [1,3,0,5,12,6,10,8,7,2] [11] [] t192339 = true := by
  decide +kernel
def t192338 : CertTree := (.conflictDup 2 4 7 10)
theorem t192338_ok : checkTreeNode 11 72 13 [1,3,12,5,0,6,10,8,7,2] [11] [] t192338 = true := by
  decide +kernel
def t192337 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192337_ok : checkTreeNode 11 72 13 [1,3,0,5,0,6,10,8,7,2] [12,11] [] t192337 = true := by
  decide +kernel
def t192336 : CertTree := (.conflictDup 3 5 7 9)
theorem t192336_ok : checkTreeNode 11 72 13 [1,3,0,5,12,6,8,10,7,2] [11] [] t192336 = true := by
  decide +kernel
def t192335 : CertTree := (.conflictDup 2 4 7 9)
theorem t192335_ok : checkTreeNode 11 72 13 [1,3,12,5,0,6,8,10,7,2] [11] [] t192335 = true := by
  decide +kernel
def t192334 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192334_ok : checkTreeNode 11 72 13 [1,3,0,5,0,6,8,10,7,2] [12,11] [] t192334 = true := by
  decide +kernel
def t192333 : CertTree := (.conflictDup 1 4 7 10)
theorem t192333_ok : checkTreeNode 11 72 13 [1,3,12,5,10,6,8,11,7,2] [] [] t192333 = true := by
  decide +kernel
def t192332 : CertTree := (.branch false t212240 [(2,t212241)])
theorem t192332_ok : checkTreeNode 11 72 13 [1,3,0,5,10,6,8,11,7,2] [12] [] t192332 = true := by
  dsimp only [t192332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212240_ok,t212241_ok]
  decide +kernel
def t192331 : CertTree := (.conflictDup 3 6 7 10)
theorem t192331_ok : checkTreeNode 11 72 13 [1,3,0,5,10,6,8,12,7,2] [11] [] t192331 = true := by
  decide +kernel
def t192330 : CertTree := (.conflictDup 0 3 4 6)
theorem t192330_ok : checkTreeNode 11 72 13 [1,3,12,5,10,6,8,0,7,2] [11] [] t192330 = true := by
  decide +kernel
def t192329 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192329_ok : checkTreeNode 11 72 13 [1,3,0,5,10,6,8,0,7,2] [12,11] [] t192329 = true := by
  decide +kernel
def t192328 : CertTree := (.conflictDup 4 6 7 9)
theorem t192328_ok : checkTreeNode 11 72 13 [1,3,0,5,12,6,8,11,7,2] [10] [] t192328 = true := by
  decide +kernel
def t192327 : CertTree := (.conflictDup 1 4 7 10)
theorem t192327_ok : checkTreeNode 11 72 13 [1,3,12,5,0,6,8,11,7,2] [10] [] t192327 = true := by
  decide +kernel
def t192326 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192326_ok : checkTreeNode 11 72 13 [1,3,0,5,0,6,8,11,7,2] [12,10] [] t192326 = true := by
  decide +kernel
def t192325 : CertTree := (.branch false t212238 [(2,t212239)])
theorem t192325_ok : checkTreeNode 11 72 13 [1,3,0,5,11,6,8,12,7,2] [10] [] t192325 = true := by
  dsimp only [t192325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212238_ok,t212239_ok]
  decide +kernel
def t192324 : CertTree := (.conflictDup 2 4 4 6)
theorem t192324_ok : checkTreeNode 11 72 13 [1,3,12,5,11,6,8,0,7,2] [10] [] t192324 = true := by
  decide +kernel
def t192323 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192323_ok : checkTreeNode 11 72 13 [1,3,0,5,11,6,8,0,7,2] [12,10] [] t192323 = true := by
  decide +kernel
def t192322 : CertTree := (.conflictDup 1 4 7 10)
theorem t192322_ok : checkTreeNode 11 72 13 [1,3,12,5,8,6,10,11,7,2] [] [] t192322 = true := by
  decide +kernel
def t192321 : CertTree := (.advance 3 5 t212237)
theorem t192321_ok : checkTreeNode 11 72 13 [1,3,0,5,8,6,10,11,7,2] [12] [] t192321 = true := by
  dsimp only [t192321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212237_ok]
  decide +kernel
def t192320 : CertTree := (.conflictDup 3 6 7 9)
theorem t192320_ok : checkTreeNode 11 72 13 [1,3,0,5,8,6,10,12,7,2] [11] [] t192320 = true := by
  decide +kernel
def t192319 : CertTree := (.conflictDup 0 3 5 7)
theorem t192319_ok : checkTreeNode 11 72 13 [1,3,12,5,8,6,10,0,7,2] [11] [] t192319 = true := by
  decide +kernel
def t192318 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192318_ok : checkTreeNode 11 72 13 [1,3,0,5,8,6,10,0,7,2] [12,11] [] t192318 = true := by
  decide +kernel
def t192317 : CertTree := (.conflictDup 5 7 7 9)
theorem t192317_ok : checkTreeNode 11 72 13 [1,3,0,5,8,6,12,11,7,2] [10] [] t192317 = true := by
  decide +kernel
def t192316 : CertTree := (.conflictDup 1 4 7 10)
theorem t192316_ok : checkTreeNode 11 72 13 [1,3,12,5,8,6,0,11,7,2] [10] [] t192316 = true := by
  decide +kernel
def t192315 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192315_ok : checkTreeNode 11 72 13 [1,3,0,5,8,6,0,11,7,2] [12,10] [] t192315 = true := by
  decide +kernel
def t192314 : CertTree := (.conflictDup 3 6 7 9)
theorem t192314_ok : checkTreeNode 11 72 13 [1,3,0,5,8,6,11,12,7,2] [10] [] t192314 = true := by
  decide +kernel
def t192313 : CertTree := (.conflictDup 2 4 5 7)
theorem t192313_ok : checkTreeNode 11 72 13 [1,3,12,5,8,6,11,0,7,2] [10] [] t192313 = true := by
  decide +kernel
def t192312 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192312_ok : checkTreeNode 11 72 13 [1,3,0,5,8,6,11,0,7,2] [12,10] [] t192312 = true := by
  decide +kernel
def t192311 : CertTree := (.conflictDup 5 7 7 10)
theorem t192311_ok : checkTreeNode 11 72 13 [1,3,0,5,8,6,12,7,9,2] [10] [] t192311 = true := by
  decide +kernel
def t192310 : CertTree := (.conflictDup 0 3 7 9)
theorem t192310_ok : checkTreeNode 11 72 13 [1,3,12,5,8,6,0,7,9,2] [10] [] t192310 = true := by
  decide +kernel
def t192309 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t192309_ok : checkTreeNode 11 72 13 [1,3,0,5,8,6,0,7,9,2] [12,10] [] t192309 = true := by
  decide +kernel
def t192308 : CertTree := (.conflictDup 0 4 7 10)
theorem t192308_ok : checkTreeNode 11 72 13 [1,3,12,5,9,6,7,11,8,2] [] [] t192308 = true := by
  decide +kernel
def t192307 : CertTree := (.advance 5 7 t212236)
theorem t192307_ok : checkTreeNode 11 72 13 [1,3,0,5,9,6,7,11,8,2] [12] [] t192307 = true := by
  dsimp only [t192307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212236_ok]
  decide +kernel
def t192306 : CertTree := (.conflictDup 4 7 7 10)
theorem t192306_ok : checkTreeNode 11 72 13 [1,3,0,5,9,6,7,12,8,2] [11] [] t192306 = true := by
  decide +kernel
def t192305 : CertTree := (.conflictDup 1 3 4 6)
theorem t192305_ok : checkTreeNode 11 72 13 [1,3,12,5,9,6,7,0,8,2] [11] [] t192305 = true := by
  decide +kernel
def t192304 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192304_ok : checkTreeNode 11 72 13 [1,3,0,5,9,6,7,0,8,2] [12,11] [] t192304 = true := by
  decide +kernel
def t192303 : CertTree := (.conflictDup 4 6 6 8)
theorem t192303_ok : checkTreeNode 11 72 13 [1,3,0,5,12,6,7,11,8,2] [9] [] t192303 = true := by
  decide +kernel
def t192302 : CertTree := (.conflictDup 0 4 7 10)
theorem t192302_ok : checkTreeNode 11 72 13 [1,3,12,5,0,6,7,11,8,2] [9] [] t192302 = true := by
  decide +kernel
def t192301 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192301_ok : checkTreeNode 11 72 13 [1,3,0,5,0,6,7,11,8,2] [12,9] [] t192301 = true := by
  decide +kernel
def t192300 : CertTree := (.conflictDup 3 6 7 10)
theorem t192300_ok : checkTreeNode 11 72 13 [1,3,0,5,11,6,7,12,8,2] [9] [] t192300 = true := by
  decide +kernel
def t192299 : CertTree := (.conflictDup 2 4 4 6)
theorem t192299_ok : checkTreeNode 11 72 13 [1,3,12,5,11,6,7,0,8,2] [9] [] t192299 = true := by
  decide +kernel
def t192298 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192298_ok : checkTreeNode 11 72 13 [1,3,0,5,11,6,7,0,8,2] [12,9] [] t192298 = true := by
  decide +kernel
def t192297 : CertTree := (.conflictDup 4 7 7 10)
theorem t192297_ok : checkTreeNode 11 72 13 [1,3,0,5,10,6,7,12,9,2] [8] [] t192297 = true := by
  decide +kernel
def t192296 : CertTree := (.conflictDup 0 3 4 6)
theorem t192296_ok : checkTreeNode 11 72 13 [1,3,12,5,10,6,7,0,9,2] [8] [] t192296 = true := by
  decide +kernel
def t192295 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t192295_ok : checkTreeNode 11 72 13 [1,3,0,5,10,6,7,0,9,2] [12,8] [] t192295 = true := by
  decide +kernel
def t192294 : CertTree := (.advance 4 6 t212235)
theorem t192294_ok : checkTreeNode 11 72 13 [1,3,0,5,7,6,0,9,8,2] [11] [] t192294 = true := by
  dsimp only [t192294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212235_ok]
  decide +kernel
def t192293 : CertTree := (.advance 4 6 t212234)
theorem t192293_ok : checkTreeNode 11 72 13 [1,3,0,5,7,6,9,11,8,2] [] [] t192293 = true := by
  dsimp only [t192293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212234_ok]
  decide +kernel
def t192292 : CertTree := (.advance 4 6 t212233)
theorem t192292_ok : checkTreeNode 11 72 13 [1,3,0,5,7,6,9,0,8,2] [11] [] t192292 = true := by
  dsimp only [t192292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212233_ok]
  decide +kernel
def t192291 : CertTree := (.advance 4 6 t212232)
theorem t192291_ok : checkTreeNode 11 72 13 [1,3,0,5,7,6,0,8,9,2] [10] [] t192291 = true := by
  dsimp only [t192291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212232_ok]
  decide +kernel
def t163065 : CertTree := (.conflictDup 4 6 7 10)
theorem t163065_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,10,8,7,2] [] [] t163065 = true := by
  decide +kernel
def t163064 : CertTree := (.conflictDup 0 3 7 9)
theorem t163064_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,10,8,7,2] [] [] t163064 = true := by
  decide +kernel
def t163063 : CertTree := (.branch false t192337 [(2,t192338),(4,t192339)])
theorem t163063_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,10,8,7,2] [11] [] t163063 = true := by
  dsimp only [t163063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192337_ok,t192338_ok,t192339_ok]
  decide +kernel
def t163062 : CertTree := (.conflictDup 5 7 7 10)
theorem t163062_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,11,8,7,2] [10] [] t163062 = true := by
  decide +kernel
def t163061 : CertTree := (.conflictDup 4 6 7 10)
theorem t163061_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,0,8,7,2] [10] [] t163061 = true := by
  decide +kernel
def t163060 : CertTree := (.conflictDup 0 3 7 9)
theorem t163060_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,0,8,7,2] [10] [] t163060 = true := by
  decide +kernel
def t163059 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163059_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,0,8,7,2] [11,10] [] t163059 = true := by
  decide +kernel
def t163058 : CertTree := (.conflictDup 4 6 7 9)
theorem t163058_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,8,10,7,2] [] [] t163058 = true := by
  decide +kernel
def t163057 : CertTree := (.conflictDup 1 4 7 10)
theorem t163057_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,8,10,7,2] [] [] t163057 = true := by
  decide +kernel
def t163056 : CertTree := (.branch false t192334 [(2,t192335),(4,t192336)])
theorem t163056_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,8,10,7,2] [11] [] t163056 = true := by
  dsimp only [t163056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192334_ok,t192335_ok,t192336_ok]
  decide +kernel
def t163055 : CertTree := (.branch false t192332 [(2,t192333)])
theorem t163055_ok : checkTreeNode 11 72 12 [1,3,0,5,10,6,8,11,7,2] [] [] t163055 = true := by
  dsimp only [t163055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192332_ok,t192333_ok]
  decide +kernel
def t163054 : CertTree := (.conflictDup 1 3 5 7)
theorem t163054_ok : checkTreeNode 11 72 12 [1,3,11,5,10,6,8,0,7,2] [] [] t163054 = true := by
  decide +kernel
def t163053 : CertTree := (.branch false t192329 [(2,t192330),(7,t192331)])
theorem t163053_ok : checkTreeNode 11 72 12 [1,3,0,5,10,6,8,0,7,2] [11] [] t163053 = true := by
  dsimp only [t163053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192329_ok,t192330_ok,t192331_ok]
  decide +kernel
def t163052 : CertTree := (.branch false t192326 [(2,t192327),(4,t192328)])
theorem t163052_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,8,11,7,2] [10] [] t163052 = true := by
  dsimp only [t163052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192326_ok,t192327_ok,t192328_ok]
  decide +kernel
def t163051 : CertTree := (.branch false t192323 [(2,t192324),(7,t192325)])
theorem t163051_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,8,0,7,2] [10] [] t163051 = true := by
  dsimp only [t163051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192323_ok,t192324_ok,t192325_ok]
  decide +kernel
def t163050 : CertTree := (.conflictDup 1 3 5 7)
theorem t163050_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,8,0,7,2] [10] [] t163050 = true := by
  decide +kernel
def t163049 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163049_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,8,0,7,2] [11,10] [] t163049 = true := by
  decide +kernel
def t163048 : CertTree := (.branch false t192321 [(2,t192322)])
theorem t163048_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,10,11,7,2] [] [] t163048 = true := by
  dsimp only [t163048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192321_ok,t192322_ok]
  decide +kernel
def t163047 : CertTree := (.conflictDup 2 4 5 7)
theorem t163047_ok : checkTreeNode 11 72 12 [1,3,11,5,8,6,10,0,7,2] [] [] t163047 = true := by
  decide +kernel
def t163046 : CertTree := (.branch false t192318 [(2,t192319),(7,t192320)])
theorem t163046_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,10,0,7,2] [11] [] t163046 = true := by
  dsimp only [t163046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192318_ok,t192319_ok,t192320_ok]
  decide +kernel
def t163045 : CertTree := (.branch false t192315 [(2,t192316),(6,t192317)])
theorem t163045_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,0,11,7,2] [10] [] t163045 = true := by
  dsimp only [t163045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192315_ok,t192316_ok,t192317_ok]
  decide +kernel
def t163044 : CertTree := (.branch false t192312 [(2,t192313),(7,t192314)])
theorem t163044_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,11,0,7,2] [10] [] t163044 = true := by
  dsimp only [t163044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192312_ok,t192313_ok,t192314_ok]
  decide +kernel
def t163043 : CertTree := (.conflictDup 1 3 4 6)
theorem t163043_ok : checkTreeNode 11 72 12 [1,3,11,5,8,6,0,0,7,2] [10] [] t163043 = true := by
  decide +kernel
def t163042 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163042_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,0,0,7,2] [11,10] [] t163042 = true := by
  decide +kernel
def t163041 : CertTree := (.conflictDup 5 7 7 10)
theorem t163041_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,11,7,8,2] [9] [] t163041 = true := by
  decide +kernel
def t163040 : CertTree := (.conflictDup 4 6 7 10)
theorem t163040_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,0,7,8,2] [9] [] t163040 = true := by
  decide +kernel
def t163039 : CertTree := (.conflictDup 0 3 7 9)
theorem t163039_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,0,7,8,2] [9] [] t163039 = true := by
  decide +kernel
def t163038 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t163038_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,0,7,8,2] [11,9] [] t163038 = true := by
  decide +kernel
def t163037 : CertTree := (.branch false t192309 [(2,t192310),(6,t192311)])
theorem t163037_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,0,7,9,2] [10] [] t163037 = true := by
  dsimp only [t163037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192309_ok,t192310_ok,t192311_ok]
  decide +kernel
def t163036 : CertTree := (.conflictDup 3 5 8 10)
theorem t163036_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,10,7,11,2] [9] [] t163036 = true := by
  decide +kernel
def t163035 : CertTree := (.conflictDup 2 4 5 7)
theorem t163035_ok : checkTreeNode 11 72 12 [1,3,11,5,8,6,10,7,0,2] [9] [] t163035 = true := by
  decide +kernel
def t163034 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t163034_ok : checkTreeNode 11 72 12 [1,3,0,5,8,6,10,7,0,2] [11,9] [] t163034 = true := by
  decide +kernel
def t163033 : CertTree := (.conflictDup 5 7 7 9)
theorem t163033_ok : checkTreeNode 11 72 12 [1,3,0,5,9,6,11,7,10,2] [8] [] t163033 = true := by
  decide +kernel
def t163032 : CertTree := (.conflictDup 1 4 7 10)
theorem t163032_ok : checkTreeNode 11 72 12 [1,3,11,5,9,6,0,7,10,2] [8] [] t163032 = true := by
  decide +kernel
def t163031 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t163031_ok : checkTreeNode 11 72 12 [1,3,0,5,9,6,0,7,10,2] [11,8] [] t163031 = true := by
  decide +kernel
def t163030 : CertTree := (.conflictDup 3 6 7 10)
theorem t163030_ok : checkTreeNode 11 72 12 [1,3,0,5,9,6,10,7,11,2] [8] [] t163030 = true := by
  decide +kernel
def t163029 : CertTree := (.conflictDup 2 4 5 7)
theorem t163029_ok : checkTreeNode 11 72 12 [1,3,11,5,9,6,10,7,0,2] [8] [] t163029 = true := by
  decide +kernel
def t163028 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t163028_ok : checkTreeNode 11 72 12 [1,3,0,5,9,6,10,7,0,2] [11,8] [] t163028 = true := by
  decide +kernel
def t163027 : CertTree := (.conflictDup 4 6 7 9)
theorem t163027_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,7,9,8,2] [] [] t163027 = true := by
  decide +kernel
def t163026 : CertTree := (.conflictDup 1 4 7 10)
theorem t163026_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,7,9,8,2] [] [] t163026 = true := by
  decide +kernel
def t163025 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t163025_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,7,9,8,2] [11] [] t163025 = true := by
  decide +kernel
def t163024 : CertTree := (.branch false t192307 [(2,t192308)])
theorem t163024_ok : checkTreeNode 11 72 12 [1,3,0,5,9,6,7,11,8,2] [] [] t163024 = true := by
  dsimp only [t163024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192307_ok,t192308_ok]
  decide +kernel
def t163023 : CertTree := (.conflictDup 0 3 4 6)
theorem t163023_ok : checkTreeNode 11 72 12 [1,3,11,5,9,6,7,0,8,2] [] [] t163023 = true := by
  decide +kernel
def t163022 : CertTree := (.branch false t192304 [(2,t192305),(7,t192306)])
theorem t163022_ok : checkTreeNode 11 72 12 [1,3,0,5,9,6,7,0,8,2] [11] [] t163022 = true := by
  dsimp only [t163022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192304_ok,t192305_ok,t192306_ok]
  decide +kernel
def t163021 : CertTree := (.branch false t192301 [(2,t192302),(4,t192303)])
theorem t163021_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,7,11,8,2] [9] [] t163021 = true := by
  dsimp only [t163021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192301_ok,t192302_ok,t192303_ok]
  decide +kernel
def t163020 : CertTree := (.branch false t192298 [(2,t192299),(7,t192300)])
theorem t163020_ok : checkTreeNode 11 72 12 [1,3,0,5,11,6,7,0,8,2] [9] [] t163020 = true := by
  dsimp only [t163020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192298_ok,t192299_ok,t192300_ok]
  decide +kernel
def t163019 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t163019_ok : checkTreeNode 11 72 12 [1,3,11,5,0,6,7,0,8,2] [9] [] t163019 = true := by
  decide +kernel
def t163018 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t163018_ok : checkTreeNode 11 72 12 [1,3,0,5,0,6,7,0,8,2] [11,9] [] t163018 = true := by
  decide +kernel
def t163017 : CertTree := (.branch false t192295 [(2,t192296),(7,t192297)])
theorem t163017_ok : checkTreeNode 11 72 12 [1,3,0,5,10,6,7,0,9,2] [8] [] t163017 = true := by
  dsimp only [t163017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192295_ok,t192296_ok,t192297_ok]
  decide +kernel
def t163016 : CertTree := (.conflictDup 5 7 7 9)
theorem t163016_ok : checkTreeNode 11 72 12 [1,3,0,5,7,6,11,9,8,2] [] [] t163016 = true := by
  decide +kernel
def t163015 : CertTree := (.conflictDup 1 4 7 10)
theorem t163015_ok : checkTreeNode 11 72 12 [1,3,11,5,7,6,0,9,8,2] [] [] t163015 = true := by
  decide +kernel
def t163014 : CertTree := (.advance 3 5 t192294)
theorem t163014_ok : checkTreeNode 11 72 12 [1,3,0,5,7,6,0,9,8,2] [11] [] t163014 = true := by
  dsimp only [t163014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192294_ok]
  decide +kernel
def t163013 : CertTree := (.advance 3 5 t192293)
theorem t163013_ok : checkTreeNode 11 72 12 [1,3,0,5,7,6,9,11,8,2] [] [] t163013 = true := by
  dsimp only [t163013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192293_ok]
  decide +kernel
def t163012 : CertTree := (.conflictDup 0 3 5 7)
theorem t163012_ok : checkTreeNode 11 72 12 [1,3,11,5,7,6,9,0,8,2] [] [] t163012 = true := by
  decide +kernel
def t163011 : CertTree := (.advance 3 5 t192292)
theorem t163011_ok : checkTreeNode 11 72 12 [1,3,0,5,7,6,9,0,8,2] [11] [] t163011 = true := by
  dsimp only [t163011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192292_ok]
  decide +kernel
def t163010 : CertTree := (.advance 3 5 t192291)
theorem t163010_ok : checkTreeNode 11 72 12 [1,3,0,5,7,6,0,8,9,2] [10] [] t163010 = true := by
  dsimp only [t163010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192291_ok]
  decide +kernel
def t126509 : CertTree := (.branch false t163063 [(2,t163064),(4,t163065)])
theorem t126509_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,10,8,7,2] [] [] t126509 = true := by
  dsimp only [t126509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163063_ok,t163064_ok,t163065_ok]
  decide +kernel
def t126508 : CertTree := (.conflictDup 3 5 7 9)
theorem t126508_ok : checkTreeNode 11 72 11 [1,3,0,5,10,6,0,8,7,2] [] [] t126508 = true := by
  decide +kernel
def t126507 : CertTree := (.conflictDup 2 4 7 9)
theorem t126507_ok : checkTreeNode 11 72 11 [1,3,10,5,0,6,0,8,7,2] [] [] t126507 = true := by
  decide +kernel
def t126506 : CertTree := (.branch false t163059 [(2,t163060),(4,t163061),(6,t163062)])
theorem t126506_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,0,8,7,2] [10] [] t126506 = true := by
  dsimp only [t126506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163059_ok,t163060_ok,t163061_ok,t163062_ok]
  decide +kernel
def t126505 : CertTree := (.branch false t163056 [(2,t163057),(4,t163058)])
theorem t126505_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,8,10,7,2] [] [] t126505 = true := by
  dsimp only [t126505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163056_ok,t163057_ok,t163058_ok]
  decide +kernel
def t126504 : CertTree := (.branch false t163053 [(2,t163054),(7,t163055)])
theorem t126504_ok : checkTreeNode 11 72 11 [1,3,0,5,10,6,8,0,7,2] [] [] t126504 = true := by
  dsimp only [t126504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163053_ok,t163054_ok,t163055_ok]
  decide +kernel
def t126503 : CertTree := (.conflictDup 0 3 5 7)
theorem t126503_ok : checkTreeNode 11 72 11 [1,3,10,5,0,6,8,0,7,2] [] [] t126503 = true := by
  decide +kernel
def t126502 : CertTree := (.branch false t163049 [(2,t163050),(4,t163051),(7,t163052)])
theorem t126502_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,8,0,7,2] [10] [] t126502 = true := by
  dsimp only [t126502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163049_ok,t163050_ok,t163051_ok,t163052_ok]
  decide +kernel
def t126501 : CertTree := (.conflictDup 3 6 7 10)
theorem t126501_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,10,7,2] [] [] t126501 = true := by
  decide +kernel
def t126500 : CertTree := (.branch false t163046 [(2,t163047),(7,t163048)])
theorem t126500_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,10,0,7,2] [] [] t126500 = true := by
  dsimp only [t126500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163046_ok,t163047_ok,t163048_ok]
  decide +kernel
def t126499 : CertTree := (.conflictDup 0 3 4 6)
theorem t126499_ok : checkTreeNode 11 72 11 [1,3,10,5,8,6,0,0,7,2] [] [] t126499 = true := by
  decide +kernel
def t126498 : CertTree := (.branch false t163042 [(2,t163043),(6,t163044),(7,t163045)])
theorem t126498_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,0,7,2] [10] [] t126498 = true := by
  dsimp only [t126498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163042_ok,t163043_ok,t163044_ok,t163045_ok]
  decide +kernel
def t126497 : CertTree := (.branch false t163038 [(2,t163039),(4,t163040),(6,t163041)])
theorem t126497_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,0,7,8,2] [9] [] t126497 = true := by
  dsimp only [t126497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163038_ok,t163039_ok,t163040_ok,t163041_ok]
  decide +kernel
def t126496 : CertTree := (.conflictDup 4 6 7 9)
theorem t126496_ok : checkTreeNode 11 72 11 [1,3,0,5,10,6,8,7,9,2] [] [] t126496 = true := by
  decide +kernel
def t126495 : CertTree := (.conflictDup 1 4 7 10)
theorem t126495_ok : checkTreeNode 11 72 11 [1,3,10,5,0,6,8,7,9,2] [] [] t126495 = true := by
  decide +kernel
def t126494 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t126494_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,8,7,9,2] [10] [] t126494 = true := by
  decide +kernel
def t126493 : CertTree := (.conflictDup 5 7 7 9)
theorem t126493_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,10,7,9,2] [] [] t126493 = true := by
  decide +kernel
def t126492 : CertTree := (.conflictDup 1 4 7 10)
theorem t126492_ok : checkTreeNode 11 72 11 [1,3,10,5,8,6,0,7,9,2] [] [] t126492 = true := by
  decide +kernel
def t126491 : CertTree := (.advance 8 10 t163037)
theorem t126491_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,7,9,2] [10] [] t126491 = true := by
  dsimp only [t126491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163037_ok]
  decide +kernel
def t126490 : CertTree := (.conflictDup 3 6 7 10)
theorem t126490_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,9,7,10,2] [] [] t126490 = true := by
  decide +kernel
def t126489 : CertTree := (.conflictDup 2 4 5 7)
theorem t126489_ok : checkTreeNode 11 72 11 [1,3,10,5,8,6,9,7,0,2] [] [] t126489 = true := by
  decide +kernel
def t126488 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t126488_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,9,7,0,2] [10] [] t126488 = true := by
  decide +kernel
def t126487 : CertTree := (.conflictDup 3 6 7 10)
theorem t126487_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,7,10,2] [9] [] t126487 = true := by
  decide +kernel
def t126486 : CertTree := (.branch false t163034 [(2,t163035),(8,t163036)])
theorem t126486_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,10,7,0,2] [9] [] t126486 = true := by
  dsimp only [t126486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163034_ok,t163035_ok,t163036_ok]
  decide +kernel
def t126485 : CertTree := (.conflictDup 0 3 4 6)
theorem t126485_ok : checkTreeNode 11 72 11 [1,3,10,5,8,6,0,7,0,2] [9] [] t126485 = true := by
  decide +kernel
def t126484 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126484_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,7,0,2] [10,9] [] t126484 = true := by
  decide +kernel
def t126483 : CertTree := (.conflictDup 5 7 7 9)
theorem t126483_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,10,7,9,2] [8] [] t126483 = true := by
  decide +kernel
def t126482 : CertTree := (.conflictDup 4 6 7 9)
theorem t126482_ok : checkTreeNode 11 72 11 [1,3,0,5,10,6,0,7,9,2] [8] [] t126482 = true := by
  decide +kernel
def t126481 : CertTree := (.conflictDup 1 4 7 10)
theorem t126481_ok : checkTreeNode 11 72 11 [1,3,10,5,0,6,0,7,9,2] [8] [] t126481 = true := by
  decide +kernel
def t126480 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t126480_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,0,7,9,2] [10,8] [] t126480 = true := by
  decide +kernel
def t126479 : CertTree := (.branch false t163031 [(2,t163032),(6,t163033)])
theorem t126479_ok : checkTreeNode 11 72 11 [1,3,0,5,9,6,0,7,10,2] [8] [] t126479 = true := by
  dsimp only [t126479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163031_ok,t163032_ok,t163033_ok]
  decide +kernel
def t126478 : CertTree := (.branch false t163028 [(2,t163029),(8,t163030)])
theorem t126478_ok : checkTreeNode 11 72 11 [1,3,0,5,9,6,10,7,0,2] [8] [] t126478 = true := by
  dsimp only [t126478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163028_ok,t163029_ok,t163030_ok]
  decide +kernel
def t126477 : CertTree := (.conflictDup 2 4 4 6)
theorem t126477_ok : checkTreeNode 11 72 11 [1,3,10,5,9,6,0,7,0,2] [8] [] t126477 = true := by
  decide +kernel
def t126476 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126476_ok : checkTreeNode 11 72 11 [1,3,0,5,9,6,0,7,0,2] [10,8] [] t126476 = true := by
  decide +kernel
def t126475 : CertTree := (.branch false t163025 [(2,t163026),(4,t163027)])
theorem t126475_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,7,9,8,2] [] [] t126475 = true := by
  dsimp only [t126475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163025_ok,t163026_ok,t163027_ok]
  decide +kernel
def t126474 : CertTree := (.branch false t163022 [(2,t163023),(7,t163024)])
theorem t126474_ok : checkTreeNode 11 72 11 [1,3,0,5,9,6,7,0,8,2] [] [] t126474 = true := by
  dsimp only [t126474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163022_ok,t163023_ok,t163024_ok]
  decide +kernel
def t126473 : CertTree := (.branch false t163018 [(2,t163019),(4,t163020),(7,t163021)])
theorem t126473_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,7,0,8,2] [9] [] t126473 = true := by
  dsimp only [t126473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163018_ok,t163019_ok,t163020_ok,t163021_ok]
  decide +kernel
def t126472 : CertTree := (.conflictDup 3 5 6 8)
theorem t126472_ok : checkTreeNode 11 72 11 [1,3,0,5,10,6,7,8,9,2] [] [] t126472 = true := by
  decide +kernel
def t126471 : CertTree := (.conflictDup 0 4 7 10)
theorem t126471_ok : checkTreeNode 11 72 11 [1,3,10,5,0,6,7,8,9,2] [] [] t126471 = true := by
  decide +kernel
def t126470 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t126470_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,7,8,9,2] [10] [] t126470 = true := by
  decide +kernel
def t126469 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t126469_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,7,10,9,2] [8] [] t126469 = true := by
  decide +kernel
def t126468 : CertTree := (.advance 8 10 t163017)
theorem t126468_ok : checkTreeNode 11 72 11 [1,3,0,5,10,6,7,0,9,2] [8] [] t126468 = true := by
  dsimp only [t126468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163017_ok]
  decide +kernel
def t126467 : CertTree := (.conflictDup 1 3 5 7)
theorem t126467_ok : checkTreeNode 11 72 11 [1,3,10,5,0,6,7,0,9,2] [8] [] t126467 = true := by
  decide +kernel
def t126466 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t126466_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,7,0,9,2] [10,8] [] t126466 = true := by
  decide +kernel
def t126465 : CertTree := (.branch false t163014 [(2,t163015),(6,t163016)])
theorem t126465_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,0,9,8,2] [] [] t126465 = true := by
  dsimp only [t126465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163014_ok,t163015_ok,t163016_ok]
  decide +kernel
def t126464 : CertTree := (.branch false t163011 [(2,t163012),(7,t163013)])
theorem t126464_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,9,0,8,2] [] [] t126464 = true := by
  dsimp only [t126464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163011_ok,t163012_ok,t163013_ok]
  decide +kernel
def t126463 : CertTree := (.conflictDup 3 6 6 8)
theorem t126463_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,10,8,9,2] [] [] t126463 = true := by
  decide +kernel
def t126462 : CertTree := (.conflictDup 0 4 7 10)
theorem t126462_ok : checkTreeNode 11 72 11 [1,3,10,5,7,6,0,8,9,2] [] [] t126462 = true := by
  decide +kernel
def t126461 : CertTree := (.advance 8 10 t163010)
theorem t126461_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,0,8,9,2] [10] [] t126461 = true := by
  dsimp only [t126461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163010_ok]
  decide +kernel
def t126460 : CertTree := (.conflictDup 3 5 8 10)
theorem t126460_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,9,8,10,2] [] [] t126460 = true := by
  decide +kernel
def t126459 : CertTree := (.conflictDup 2 4 5 7)
theorem t126459_ok : checkTreeNode 11 72 11 [1,3,10,5,7,6,9,8,0,2] [] [] t126459 = true := by
  decide +kernel
def t126458 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t126458_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,9,8,0,2] [10] [] t126458 = true := by
  decide +kernel
def t126457 : CertTree := (.conflictDup 3 5 8 10)
theorem t126457_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,0,8,10,2] [9] [] t126457 = true := by
  decide +kernel
def t126456 : CertTree := (.conflictDup 3 6 6 8)
theorem t126456_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,10,8,0,2] [9] [] t126456 = true := by
  decide +kernel
def t126455 : CertTree := (.conflictDup 1 3 4 6)
theorem t126455_ok : checkTreeNode 11 72 11 [1,3,10,5,7,6,0,8,0,2] [9] [] t126455 = true := by
  decide +kernel
def t126454 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t126454_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,0,8,0,2] [10,9] [] t126454 = true := by
  decide +kernel
def t126453 : CertTree := (.conflictDup 4 7 7 10)
theorem t126453_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,8,10,9,2] [] [] t126453 = true := by
  decide +kernel
def t126452 : CertTree := (.conflictDup 0 3 5 7)
theorem t126452_ok : checkTreeNode 11 72 11 [1,3,10,5,7,6,8,0,9,2] [] [] t126452 = true := by
  decide +kernel
def t126451 : CertTree := (.dual 10003 [(1429,p 0x2a420e2c418820c2),(4285,p 0x4210)] [])
theorem t126451_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,8,0,9,2] [10] [] t126451 = true := by
  decide +kernel
def t126450 : CertTree := (.conflictDup 3 5 8 10)
theorem t126450_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,8,9,10,2] [] [] t126450 = true := by
  decide +kernel
def t126449 : CertTree := (.conflictDup 0 3 5 7)
theorem t126449_ok : checkTreeNode 11 72 11 [1,3,10,5,7,6,8,9,0,2] [] [] t126449 = true := by
  decide +kernel
def t126448 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t126448_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,8,9,0,2] [10] [] t126448 = true := by
  decide +kernel
def t87358 : CertTree := (.branch false t126506 [(2,t126507),(4,t126508),(6,t126509)])
theorem t87358_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,0,8,7,2] [] [] t87358 = true := by
  dsimp only [t87358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126506_ok,t126507_ok,t126508_ok,t126509_ok]
  decide +kernel
def t87357 : CertTree := (.branch false t126502 [(2,t126503),(4,t126504),(7,t126505)])
theorem t87357_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,8,0,7,2] [] [] t87357 = true := by
  dsimp only [t87357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126502_ok,t126503_ok,t126504_ok,t126505_ok]
  decide +kernel
def t87356 : CertTree := (.branch false t126498 [(2,t126499),(6,t126500),(7,t126501)])
theorem t87356_ok : checkTreeNode 11 72 10 [1,3,0,5,8,6,0,0,7,2] [] [] t87356 = true := by
  dsimp only [t87356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126498_ok,t126499_ok,t126500_ok,t126501_ok]
  decide +kernel
def t87355 : CertTree := (.conflictDup 5 7 7 9)
theorem t87355_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,9,7,8,2] [] [] t87355 = true := by
  decide +kernel
def t87354 : CertTree := (.conflictDup 4 6 7 9)
theorem t87354_ok : checkTreeNode 11 72 10 [1,3,0,5,9,6,0,7,8,2] [] [] t87354 = true := by
  decide +kernel
def t87353 : CertTree := (.conflictDup 1 4 7 10)
theorem t87353_ok : checkTreeNode 11 72 10 [1,3,9,5,0,6,0,7,8,2] [] [] t87353 = true := by
  decide +kernel
def t87352 : CertTree := (.advance 8 10 t126497)
theorem t87352_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,0,7,8,2] [9] [] t87352 = true := by
  dsimp only [t87352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126497_ok]
  decide +kernel
def t87351 : CertTree := (.branch false t126494 [(2,t126495),(4,t126496)])
theorem t87351_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,8,7,9,2] [] [] t87351 = true := by
  dsimp only [t87351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126494_ok,t126495_ok,t126496_ok]
  decide +kernel
def t87350 : CertTree := (.conflictDup 4 6 6 8)
theorem t87350_ok : checkTreeNode 11 72 10 [1,3,0,5,9,6,8,7,0,2] [] [] t87350 = true := by
  decide +kernel
def t87349 : CertTree := (.conflictDup 2 4 5 7)
theorem t87349_ok : checkTreeNode 11 72 10 [1,3,9,5,0,6,8,7,0,2] [] [] t87349 = true := by
  decide +kernel
def t87348 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87348_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,8,7,0,2] [9] [] t87348 = true := by
  decide +kernel
def t87347 : CertTree := (.branch false t126491 [(2,t126492),(6,t126493)])
theorem t87347_ok : checkTreeNode 11 72 10 [1,3,0,5,8,6,0,7,9,2] [] [] t87347 = true := by
  dsimp only [t87347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126491_ok,t126492_ok,t126493_ok]
  decide +kernel
def t87346 : CertTree := (.branch false t126488 [(2,t126489),(8,t126490)])
theorem t87346_ok : checkTreeNode 11 72 10 [1,3,0,5,8,6,9,7,0,2] [] [] t87346 = true := by
  dsimp only [t87346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126488_ok,t126489_ok,t126490_ok]
  decide +kernel
def t87345 : CertTree := (.conflictDup 2 4 4 6)
theorem t87345_ok : checkTreeNode 11 72 10 [1,3,9,5,8,6,0,7,0,2] [] [] t87345 = true := by
  decide +kernel
def t87344 : CertTree := (.branch false t126484 [(2,t126485),(6,t126486),(8,t126487)])
theorem t87344_ok : checkTreeNode 11 72 10 [1,3,0,5,8,6,0,7,0,2] [9] [] t87344 = true := by
  dsimp only [t87344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126484_ok,t126485_ok,t126486_ok,t126487_ok]
  decide +kernel
def t87343 : CertTree := (.conflictDup 1 3 8 10)
theorem t87343_ok : checkTreeNode 11 72 10 [1,3,8,5,0,6,0,7,9,2] [] [] t87343 = true := by
  decide +kernel
def t87342 : CertTree := (.conflictDup 1 4 6 8)
theorem t87342_ok : checkTreeNode 11 72 10 [1,3,8,5,0,6,9,7,0,2] [] [] t87342 = true := by
  decide +kernel
def t87341 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t87341_ok : checkTreeNode 11 72 10 [1,3,8,5,9,6,0,7,0,2] [] [] t87341 = true := by
  decide +kernel
def t87340 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87340_ok : checkTreeNode 11 72 10 [1,3,8,5,0,6,0,7,0,2] [9] [] t87340 = true := by
  decide +kernel
def t87339 : CertTree := (.branch false t126480 [(2,t126481),(4,t126482),(6,t126483)])
theorem t87339_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,0,7,9,2] [8] [] t87339 = true := by
  dsimp only [t87339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126480_ok,t126481_ok,t126482_ok,t126483_ok]
  decide +kernel
def t87338 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87338_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,9,7,0,2] [8] [] t87338 = true := by
  decide +kernel
def t87337 : CertTree := (.branch false t126476 [(2,t126477),(6,t126478),(8,t126479)])
theorem t87337_ok : checkTreeNode 11 72 10 [1,3,0,5,9,6,0,7,0,2] [8] [] t87337 = true := by
  dsimp only [t87337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126476_ok,t126477_ok,t126478_ok,t126479_ok]
  decide +kernel
def t87336 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t87336_ok : checkTreeNode 11 72 10 [1,3,9,5,0,6,0,7,0,2] [8] [] t87336 = true := by
  decide +kernel
def t87335 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t87335_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,0,7,0,2] [9,8] [] t87335 = true := by
  decide +kernel
def t87334 : CertTree := (.advance 8 10 t126475)
theorem t87334_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,7,9,8,2] [] [] t87334 = true := by
  dsimp only [t87334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126475_ok]
  decide +kernel
def t87333 : CertTree := (.advance 8 10 t126474)
theorem t87333_ok : checkTreeNode 11 72 10 [1,3,0,5,9,6,7,0,8,2] [] [] t87333 = true := by
  dsimp only [t87333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126474_ok]
  decide +kernel
def t87332 : CertTree := (.conflictDup 0 3 5 7)
theorem t87332_ok : checkTreeNode 11 72 10 [1,3,9,5,0,6,7,0,8,2] [] [] t87332 = true := by
  decide +kernel
def t87331 : CertTree := (.advance 8 10 t126473)
theorem t87331_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,7,0,8,2] [9] [] t87331 = true := by
  dsimp only [t87331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126473_ok]
  decide +kernel
def t87330 : CertTree := (.branch false t126470 [(2,t126471),(4,t126472)])
theorem t87330_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,7,8,9,2] [] [] t87330 = true := by
  dsimp only [t87330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126470_ok,t126471_ok,t126472_ok]
  decide +kernel
def t87329 : CertTree := (.conflictDup 4 6 6 8)
theorem t87329_ok : checkTreeNode 11 72 10 [1,3,0,5,9,6,7,8,0,2] [] [] t87329 = true := by
  decide +kernel
def t87328 : CertTree := (.conflictDup 0 3 5 7)
theorem t87328_ok : checkTreeNode 11 72 10 [1,3,9,5,0,6,7,8,0,2] [] [] t87328 = true := by
  decide +kernel
def t87327 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87327_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,7,8,0,2] [9] [] t87327 = true := by
  decide +kernel
def t87326 : CertTree := (.branch false t126466 [(2,t126467),(4,t126468),(7,t126469)])
theorem t87326_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,7,0,9,2] [8] [] t87326 = true := by
  dsimp only [t87326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126466_ok,t126467_ok,t126468_ok,t126469_ok]
  decide +kernel
def t87325 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t87325_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,7,9,0,2] [8] [] t87325 = true := by
  decide +kernel
def t87324 : CertTree := (.dual 7 [(1,p 0x1554a41c420c2c418820c2)] [])
theorem t87324_ok : checkTreeNode 11 72 10 [1,3,0,5,9,6,7,0,0,2] [8] [] t87324 = true := by
  decide +kernel
def t87323 : CertTree := (.conflictDup 0 3 5 7)
theorem t87323_ok : checkTreeNode 11 72 10 [1,3,9,5,0,6,7,0,0,2] [8] [] t87323 = true := by
  decide +kernel
def t87322 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t87322_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,7,0,0,2] [9,8] [] t87322 = true := by
  decide +kernel
def t87321 : CertTree := (.advance 8 10 t126465)
theorem t87321_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,9,8,2] [] [] t87321 = true := by
  dsimp only [t87321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126465_ok]
  decide +kernel
def t87320 : CertTree := (.advance 8 10 t126464)
theorem t87320_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,9,0,8,2] [] [] t87320 = true := by
  dsimp only [t87320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126464_ok]
  decide +kernel
def t87319 : CertTree := (.conflictDup 0 3 4 6)
theorem t87319_ok : checkTreeNode 11 72 10 [1,3,9,5,7,6,0,0,8,2] [] [] t87319 = true := by
  decide +kernel
def t87318 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t87318_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,0,8,2] [9] [] t87318 = true := by
  decide +kernel
def t87317 : CertTree := (.branch false t126461 [(2,t126462),(6,t126463)])
theorem t87317_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,8,9,2] [] [] t87317 = true := by
  dsimp only [t87317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126461_ok,t126462_ok,t126463_ok]
  decide +kernel
def t87316 : CertTree := (.branch false t126458 [(2,t126459),(8,t126460)])
theorem t87316_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,9,8,0,2] [] [] t87316 = true := by
  dsimp only [t87316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126458_ok,t126459_ok,t126460_ok]
  decide +kernel
def t87315 : CertTree := (.conflictDup 0 3 4 6)
theorem t87315_ok : checkTreeNode 11 72 10 [1,3,9,5,7,6,0,8,0,2] [] [] t87315 = true := by
  decide +kernel
def t87314 : CertTree := (.branch false t126454 [(2,t126455),(6,t126456),(8,t126457)])
theorem t87314_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,8,0,2] [9] [] t87314 = true := by
  dsimp only [t87314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126454_ok,t126455_ok,t126456_ok,t126457_ok]
  decide +kernel
def t87313 : CertTree := (.branch false t126451 [(2,t126452),(7,t126453)])
theorem t87313_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,8,0,9,2] [] [] t87313 = true := by
  dsimp only [t87313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126451_ok,t126452_ok,t126453_ok]
  decide +kernel
def t87312 : CertTree := (.branch false t126448 [(2,t126449),(8,t126450)])
theorem t87312_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,8,9,0,2] [] [] t87312 = true := by
  dsimp only [t87312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126448_ok,t126449_ok,t126450_ok]
  decide +kernel
def t87311 : CertTree := (.conflictDup 2 4 5 7)
theorem t87311_ok : checkTreeNode 11 72 10 [1,3,9,5,7,6,8,0,0,2] [] [] t87311 = true := by
  decide +kernel
def t87310 : CertTree := (.dual 10000 [(556,p 0x2aa948388418420a2c518828c2),(555,p 0x1554a41c420c2c518828c2),(1667,p 0x2a4210)] [])
theorem t87310_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,8,0,0,2] [9] [] t87310 = true := by
  decide +kernel
def t52441 : CertTree := (.advance 8 10 t87358)
theorem t52441_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,8,7,2] [] [] t52441 = true := by
  dsimp only [t52441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87358_ok]
  decide +kernel
def t52440 : CertTree := (.advance 8 10 t87357)
theorem t52440_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,8,0,7,2] [] [] t52440 = true := by
  dsimp only [t52440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87357_ok]
  decide +kernel
def t52439 : CertTree := (.advance 8 10 t87356)
theorem t52439_ok : checkTreeNode 11 72 9 [1,3,0,5,8,6,0,0,7,2] [] [] t52439 = true := by
  dsimp only [t52439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87356_ok]
  decide +kernel
def t52438 : CertTree := (.dual 4 [(1,p 0x54f1ce61a2948),(1,p 0x113c7398294a)] [])
theorem t52438_ok : checkTreeNode 11 72 9 [1,3,8,5,0,6,0,0,7,2] [] [] t52438 = true := by
  decide +kernel
def t52437 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a),(1667,p 0x39ce)] [])
theorem t52437_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,0,7,2] [8] [] t52437 = true := by
  decide +kernel
def t52436 : CertTree := (.branch false t87352 [(2,t87353),(4,t87354),(6,t87355)])
theorem t52436_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,7,8,2] [] [] t52436 = true := by
  dsimp only [t52436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87352_ok,t87353_ok,t87354_ok,t87355_ok]
  decide +kernel
def t52435 : CertTree := (.branch false t87348 [(2,t87349),(4,t87350),(8,t87351)])
theorem t52435_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,8,7,0,2] [] [] t52435 = true := by
  dsimp only [t52435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87348_ok,t87349_ok,t87350_ok,t87351_ok]
  decide +kernel
def t52434 : CertTree := (.branch false t87344 [(2,t87345),(6,t87346),(8,t87347)])
theorem t52434_ok : checkTreeNode 11 72 9 [1,3,0,5,8,6,0,7,0,2] [] [] t52434 = true := by
  dsimp only [t52434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87344_ok,t87345_ok,t87346_ok,t87347_ok]
  decide +kernel
def t52433 : CertTree := (.branch false t87340 [(4,t87341),(6,t87342),(8,t87343)])
theorem t52433_ok : checkTreeNode 11 72 9 [1,3,8,5,0,6,0,7,0,2] [] [] t52433 = true := by
  dsimp only [t52433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87340_ok,t87341_ok,t87342_ok,t87343_ok]
  decide +kernel
def t52432 : CertTree := (.branch false t87335 [(2,t87336),(4,t87337),(6,t87338),(8,t87339)])
theorem t52432_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,7,0,2] [8] [] t52432 = true := by
  dsimp only [t52432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87335_ok,t87336_ok,t87337_ok,t87338_ok,t87339_ok]
  decide +kernel
def t52431 : CertTree := (.branch false t87331 [(2,t87332),(4,t87333),(7,t87334)])
theorem t52431_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,7,0,8,2] [] [] t52431 = true := by
  dsimp only [t52431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87331_ok,t87332_ok,t87333_ok,t87334_ok]
  decide +kernel
def t52430 : CertTree := (.branch false t87327 [(2,t87328),(4,t87329),(8,t87330)])
theorem t52430_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,7,8,0,2] [] [] t52430 = true := by
  dsimp only [t52430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87327_ok,t87328_ok,t87329_ok,t87330_ok]
  decide +kernel
def t52429 : CertTree := (.conflictDup 3 5 5 7)
theorem t52429_ok : checkTreeNode 11 72 9 [1,3,0,5,8,6,7,0,0,2] [] [] t52429 = true := by
  decide +kernel
def t52428 : CertTree := (.conflictDup 2 4 5 7)
theorem t52428_ok : checkTreeNode 11 72 9 [1,3,8,5,0,6,7,0,0,2] [] [] t52428 = true := by
  decide +kernel
def t52427 : CertTree := (.branch false t87322 [(2,t87323),(4,t87324),(7,t87325),(8,t87326)])
theorem t52427_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,7,0,0,2] [8] [] t52427 = true := by
  dsimp only [t52427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87322_ok,t87323_ok,t87324_ok,t87325_ok,t87326_ok]
  decide +kernel
def t52426 : CertTree := (.branch false t87318 [(2,t87319),(6,t87320),(7,t87321)])
theorem t52426_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,0,0,8,2] [] [] t52426 = true := by
  dsimp only [t52426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87318_ok,t87319_ok,t87320_ok,t87321_ok]
  decide +kernel
def t52425 : CertTree := (.branch false t87314 [(2,t87315),(6,t87316),(8,t87317)])
theorem t52425_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,0,8,0,2] [] [] t52425 = true := by
  dsimp only [t52425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87314_ok,t87315_ok,t87316_ok,t87317_ok]
  decide +kernel
def t52424 : CertTree := (.branch false t87310 [(2,t87311),(7,t87312),(8,t87313)])
theorem t52424_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,8,0,0,2] [] [] t52424 = true := by
  dsimp only [t52424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87310_ok,t87311_ok,t87312_ok,t87313_ok]
  decide +kernel
def t52423 : CertTree := (.conflictDup 2 4 4 6)
theorem t52423_ok : checkTreeNode 11 72 9 [1,3,8,5,7,6,0,0,0,2] [] [] t52423 = true := by
  decide +kernel
def t52422 : CertTree := (.dual 5000 [(341,p 0xaaaa90730839439c834518828c2),(227,p 0x55544739839ca2c418820c2),(1023,p 0xaa239ce)] [])
theorem t52422_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,0,0,0,2] [8] [] t52422 = true := by
  decide +kernel
def t26877 : CertTree := (.branch false t52437 [(2,t52438),(4,t52439),(6,t52440),(7,t52441)])
theorem t26877_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,0,0,7,2] [] [] t26877 = true := by
  dsimp only [t26877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52437_ok,t52438_ok,t52439_ok,t52440_ok,t52441_ok]
  decide +kernel
def t26876 : CertTree := (.branch false t52432 [(2,t52433),(4,t52434),(6,t52435),(8,t52436)])
theorem t26876_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,0,7,0,2] [] [] t26876 = true := by
  dsimp only [t26876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52432_ok,t52433_ok,t52434_ok,t52435_ok,t52436_ok]
  decide +kernel
def t26875 : CertTree := (.branch false t52427 [(2,t52428),(4,t52429),(7,t52430),(8,t52431)])
theorem t26875_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,7,0,0,2] [] [] t26875 = true := by
  dsimp only [t26875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52427_ok,t52428_ok,t52429_ok,t52430_ok,t52431_ok]
  decide +kernel
def t26874 : CertTree := (.branch false t52422 [(2,t52423),(6,t52424),(7,t52425),(8,t52426)])
theorem t26874_ok : checkTreeNode 11 72 8 [1,3,0,5,7,6,0,0,0,2] [] [] t26874 = true := by
  dsimp only [t26874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52422_ok,t52423_ok,t52424_ok,t52425_ok,t52426_ok]
  decide +kernel
def t26873 : CertTree := (.dual 10000 [(1667,p 0x155511ce61a2948),(1666,p 0x154511ce61a2948)] [])
theorem t26873_ok : checkTreeNode 11 72 8 [1,3,7,5,0,6,0,0,0,2] [] [] t26873 = true := by
  decide +kernel
def t26872 : CertTree := (.dual 10002 [(1667,p 0x1555120e61e314824418820c2),(1666,p 0x1544739c294a)] [])
theorem t26872_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,0,0,0,2] [7] [] t26872 = true := by
  decide +kernel
def t11069 : CertTree := (.branch false t26872 [(2,t26873),(4,t26874),(6,t26875),(7,t26876),(8,t26877)])
theorem t11069_ok : checkTreeNode 11 72 7 [1,3,0,5,0,6,0,0,0,2] [] [] t11069 = true := by
  dsimp only [t11069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26872_ok,t26873_ok,t26874_ok,t26875_ok,t26876_ok,t26877_ok]
  decide +kernel
end Pure11L72
