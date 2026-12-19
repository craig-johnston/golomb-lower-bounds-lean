import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201756 : CertTree := (.conflictDup 5 7 8 11)
theorem t201756_ok : checkTreeNode 12 85 15 [1,2,0,5,6,7,14,10,9,8,4] [] [] t201756 = true := by
  decide +kernel
def t201755 : CertTree := (.conflictDup 1 4 8 11)
theorem t201755_ok : checkTreeNode 12 85 15 [1,2,14,5,6,7,0,10,9,8,4] [] [] t201755 = true := by
  decide +kernel
def t201754 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201754_ok : checkTreeNode 12 85 15 [1,2,0,5,6,7,0,10,9,8,4] [14] [] t201754 = true := by
  decide +kernel
def t186923 : CertTree := (.conflictDup 5 7 8 11)
theorem t186923_ok : checkTreeNode 12 85 14 [1,2,0,5,6,9,13,7,10,8,4] [] [] t186923 = true := by
  decide +kernel
def t186922 : CertTree := (.conflictDup 2 4 8 10)
theorem t186922_ok : checkTreeNode 12 85 14 [1,2,13,5,6,9,0,7,10,8,4] [] [] t186922 = true := by
  decide +kernel
def t186921 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186921_ok : checkTreeNode 12 85 14 [1,2,0,5,6,9,0,7,10,8,4] [13] [] t186921 = true := by
  decide +kernel
def t186920 : CertTree := (.branch false t201754 [(2,t201755),(6,t201756)])
theorem t186920_ok : checkTreeNode 12 85 14 [1,2,0,5,6,7,0,10,9,8,4] [] [] t186920 = true := by
  dsimp only [t186920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201754_ok,t201755_ok,t201756_ok]
  decide +kernel
def t158602 : CertTree := (.conflictDup 5 7 8 11)
theorem t158602_ok : checkTreeNode 12 85 13 [1,2,0,5,6,8,12,10,7,9,4] [] [] t158602 = true := by
  decide +kernel
def t158601 : CertTree := (.conflictDup 0 4 8 11)
theorem t158601_ok : checkTreeNode 12 85 13 [1,2,12,5,6,8,0,10,7,9,4] [] [] t158601 = true := by
  decide +kernel
def t158600 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158600_ok : checkTreeNode 12 85 13 [1,2,0,5,6,8,0,10,7,9,4] [12] [] t158600 = true := by
  decide +kernel
def t158599 : CertTree := (.conflictDup 3 6 7 9)
theorem t158599_ok : checkTreeNode 12 85 13 [1,2,0,5,6,8,10,12,7,9,4] [] [] t158599 = true := by
  decide +kernel
def t158598 : CertTree := (.conflictDup 0 4 8 11)
theorem t158598_ok : checkTreeNode 12 85 13 [1,2,12,5,6,8,10,0,7,9,4] [] [] t158598 = true := by
  decide +kernel
def t158597 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158597_ok : checkTreeNode 12 85 13 [1,2,0,5,6,8,10,0,7,9,4] [12] [] t158597 = true := by
  decide +kernel
def t158596 : CertTree := (.branch false t186921 [(2,t186922),(6,t186923)])
theorem t158596_ok : checkTreeNode 12 85 13 [1,2,0,5,6,9,0,7,10,8,4] [] [] t158596 = true := by
  dsimp only [t158596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186921_ok,t186922_ok,t186923_ok]
  decide +kernel
def t158595 : CertTree := (.advance 4 6 t186920)
theorem t158595_ok : checkTreeNode 12 85 13 [1,2,0,5,6,7,0,10,9,8,4] [] [] t158595 = true := by
  dsimp only [t158595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186920_ok]
  decide +kernel
def t119324 : CertTree := (.branch false t158600 [(2,t158601),(6,t158602)])
theorem t119324_ok : checkTreeNode 12 85 12 [1,2,0,5,6,8,0,10,7,9,4] [] [] t119324 = true := by
  dsimp only [t119324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158600_ok,t158601_ok,t158602_ok]
  decide +kernel
def t119323 : CertTree := (.branch false t158597 [(2,t158598),(7,t158599)])
theorem t119323_ok : checkTreeNode 12 85 12 [1,2,0,5,6,8,10,0,7,9,4] [] [] t119323 = true := by
  dsimp only [t119323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158597_ok,t158598_ok,t158599_ok]
  decide +kernel
def t119322 : CertTree := (.advance 9 11 t158596)
theorem t119322_ok : checkTreeNode 12 85 12 [1,2,0,5,6,9,0,7,10,8,4] [] [] t119322 = true := by
  dsimp only [t119322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158596_ok]
  decide +kernel
def t119321 : CertTree := (.advance 9 11 t158595)
theorem t119321_ok : checkTreeNode 12 85 12 [1,2,0,5,6,7,0,10,9,8,4] [] [] t119321 = true := by
  dsimp only [t119321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158595_ok]
  decide +kernel
def t81340 : CertTree := (.conflictDup 6 8 8 11)
theorem t81340_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,10,9,7,8,4] [] [] t81340 = true := by
  decide +kernel
def t81339 : CertTree := (.conflictDup 4 6 7 9)
theorem t81339_ok : checkTreeNode 12 85 11 [1,2,0,5,6,10,0,9,7,8,4] [] [] t81339 = true := by
  decide +kernel
def t81338 : CertTree := (.conflictDup 1 3 9 11)
theorem t81338_ok : checkTreeNode 12 85 11 [1,2,10,5,6,0,0,9,7,8,4] [] [] t81338 = true := by
  decide +kernel
def t81337 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81337_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,0,9,7,8,4] [10] [] t81337 = true := by
  decide +kernel
def t81336 : CertTree := (.conflictDup 6 8 8 11)
theorem t81336_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,9,10,7,8,4] [] [] t81336 = true := by
  decide +kernel
def t81335 : CertTree := (.conflictDup 5 7 8 11)
theorem t81335_ok : checkTreeNode 12 85 11 [1,2,0,5,6,10,9,0,7,8,4] [] [] t81335 = true := by
  decide +kernel
def t81334 : CertTree := (.conflictDup 1 3 9 11)
theorem t81334_ok : checkTreeNode 12 85 11 [1,2,10,5,6,0,9,0,7,8,4] [] [] t81334 = true := by
  decide +kernel
def t81333 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81333_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,9,0,7,8,4] [10] [] t81333 = true := by
  decide +kernel
def t81332 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81332_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,10,8,7,9,4] [] [] t81332 = true := by
  decide +kernel
def t81331 : CertTree := (.conflictDup 4 6 8 10)
theorem t81331_ok : checkTreeNode 12 85 11 [1,2,0,5,6,10,0,8,7,9,4] [] [] t81331 = true := by
  decide +kernel
def t81330 : CertTree := (.conflictDup 0 3 9 11)
theorem t81330_ok : checkTreeNode 12 85 11 [1,2,10,5,6,0,0,8,7,9,4] [] [] t81330 = true := by
  decide +kernel
def t81329 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81329_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,0,8,7,9,4] [10] [] t81329 = true := by
  decide +kernel
def t81328 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81328_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,8,10,7,9,4] [] [] t81328 = true := by
  decide +kernel
def t81327 : CertTree := (.conflictDup 4 6 8 10)
theorem t81327_ok : checkTreeNode 12 85 11 [1,2,0,5,6,10,8,0,7,9,4] [] [] t81327 = true := by
  decide +kernel
def t81326 : CertTree := (.conflictDup 0 3 9 11)
theorem t81326_ok : checkTreeNode 12 85 11 [1,2,10,5,6,0,8,0,7,9,4] [] [] t81326 = true := by
  decide +kernel
def t81325 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81325_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,8,0,7,9,4] [10] [] t81325 = true := by
  decide +kernel
def t81324 : CertTree := (.conflictDup 5 7 8 10)
theorem t81324_ok : checkTreeNode 12 85 11 [1,2,0,5,6,9,8,0,7,10,4] [] [] t81324 = true := by
  decide +kernel
def t81323 : CertTree := (.conflictDup 5 7 7 9)
theorem t81323_ok : checkTreeNode 12 85 11 [1,2,0,5,6,9,8,10,7,0,4] [] [] t81323 = true := by
  decide +kernel
def t81322 : CertTree := (.conflictDup 1 4 5 7)
theorem t81322_ok : checkTreeNode 12 85 11 [1,2,10,5,6,9,8,0,7,0,4] [] [] t81322 = true := by
  decide +kernel
def t81321 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81321_ok : checkTreeNode 12 85 11 [1,2,0,5,6,9,8,0,7,0,4] [10] [] t81321 = true := by
  decide +kernel
def t81320 : CertTree := (.advance 3 5 t119324)
theorem t81320_ok : checkTreeNode 12 85 11 [1,2,0,5,6,8,0,10,7,9,4] [] [] t81320 = true := by
  dsimp only [t81320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119324_ok]
  decide +kernel
def t81319 : CertTree := (.advance 3 5 t119323)
theorem t81319_ok : checkTreeNode 12 85 11 [1,2,0,5,6,8,10,0,7,9,4] [] [] t81319 = true := by
  dsimp only [t81319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119323_ok]
  decide +kernel
def t81318 : CertTree := (.conflictDup 0 3 9 11)
theorem t81318_ok : checkTreeNode 12 85 11 [1,2,10,5,6,8,0,0,7,9,4] [] [] t81318 = true := by
  decide +kernel
def t81317 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t81317_ok : checkTreeNode 12 85 11 [1,2,0,5,6,8,0,0,7,9,4] [10] [] t81317 = true := by
  decide +kernel
def t81316 : CertTree := (.conflictDup 6 8 8 10)
theorem t81316_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,10,7,9,8,4] [] [] t81316 = true := by
  decide +kernel
def t81315 : CertTree := (.conflictDup 3 6 8 11)
theorem t81315_ok : checkTreeNode 12 85 11 [1,2,0,5,6,10,0,7,9,8,4] [] [] t81315 = true := by
  decide +kernel
def t81314 : CertTree := (.conflictDup 1 3 9 11)
theorem t81314_ok : checkTreeNode 12 85 11 [1,2,10,5,6,0,0,7,9,8,4] [] [] t81314 = true := by
  decide +kernel
def t81313 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81313_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,0,7,9,8,4] [10] [] t81313 = true := by
  decide +kernel
def t81312 : CertTree := (.advance 3 5 t119322)
theorem t81312_ok : checkTreeNode 12 85 11 [1,2,0,5,6,9,0,7,10,8,4] [] [] t81312 = true := by
  dsimp only [t81312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119322_ok]
  decide +kernel
def t81311 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t81311_ok : checkTreeNode 12 85 11 [1,2,0,5,6,9,10,7,0,8,4] [] [] t81311 = true := by
  decide +kernel
def t81310 : CertTree := (.conflictDup 1 3 9 11)
theorem t81310_ok : checkTreeNode 12 85 11 [1,2,10,5,6,9,0,7,0,8,4] [] [] t81310 = true := by
  decide +kernel
def t81309 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81309_ok : checkTreeNode 12 85 11 [1,2,0,5,6,9,0,7,0,8,4] [10] [] t81309 = true := by
  decide +kernel
def t81308 : CertTree := (.conflictDup 6 8 8 10)
theorem t81308_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,10,7,8,9,4] [] [] t81308 = true := by
  decide +kernel
def t81307 : CertTree := (.conflictDup 3 6 8 11)
theorem t81307_ok : checkTreeNode 12 85 11 [1,2,0,5,6,10,0,7,8,9,4] [] [] t81307 = true := by
  decide +kernel
def t81306 : CertTree := (.conflictDup 0 3 9 11)
theorem t81306_ok : checkTreeNode 12 85 11 [1,2,10,5,6,0,0,7,8,9,4] [] [] t81306 = true := by
  decide +kernel
def t81305 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81305_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,0,7,8,9,4] [10] [] t81305 = true := by
  decide +kernel
def t81304 : CertTree := (.conflictDup 6 8 8 10)
theorem t81304_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,7,10,9,8,4] [] [] t81304 = true := by
  decide +kernel
def t81303 : CertTree := (.conflictDup 3 6 8 11)
theorem t81303_ok : checkTreeNode 12 85 11 [1,2,0,5,6,10,7,0,9,8,4] [] [] t81303 = true := by
  decide +kernel
def t81302 : CertTree := (.conflictDup 1 3 9 11)
theorem t81302_ok : checkTreeNode 12 85 11 [1,2,10,5,6,0,7,0,9,8,4] [] [] t81302 = true := by
  decide +kernel
def t81301 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81301_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,7,0,9,8,4] [10] [] t81301 = true := by
  decide +kernel
def t81300 : CertTree := (.conflictDup 4 7 8 11)
theorem t81300_ok : checkTreeNode 12 85 11 [1,2,0,5,6,9,7,0,10,8,4] [] [] t81300 = true := by
  decide +kernel
def t81299 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t81299_ok : checkTreeNode 12 85 11 [1,2,0,5,6,9,7,10,0,8,4] [] [] t81299 = true := by
  decide +kernel
def t81298 : CertTree := (.conflictDup 1 3 9 11)
theorem t81298_ok : checkTreeNode 12 85 11 [1,2,10,5,6,9,7,0,0,8,4] [] [] t81298 = true := by
  decide +kernel
def t81297 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t81297_ok : checkTreeNode 12 85 11 [1,2,0,5,6,9,7,0,0,8,4] [10] [] t81297 = true := by
  decide +kernel
def t81296 : CertTree := (.conflictDup 6 8 8 10)
theorem t81296_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,7,10,8,9,4] [] [] t81296 = true := by
  decide +kernel
def t81295 : CertTree := (.conflictDup 3 6 8 11)
theorem t81295_ok : checkTreeNode 12 85 11 [1,2,0,5,6,10,7,0,8,9,4] [] [] t81295 = true := by
  decide +kernel
def t81294 : CertTree := (.conflictDup 0 3 9 11)
theorem t81294_ok : checkTreeNode 12 85 11 [1,2,10,5,6,0,7,0,8,9,4] [] [] t81294 = true := by
  decide +kernel
def t81293 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81293_ok : checkTreeNode 12 85 11 [1,2,0,5,6,0,7,0,8,9,4] [10] [] t81293 = true := by
  decide +kernel
def t81292 : CertTree := (.advance 3 5 t119321)
theorem t81292_ok : checkTreeNode 12 85 11 [1,2,0,5,6,7,0,10,9,8,4] [] [] t81292 = true := by
  dsimp only [t81292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119321_ok]
  decide +kernel
def t81291 : CertTree := (.conflictDup 5 7 8 10)
theorem t81291_ok : checkTreeNode 12 85 11 [1,2,0,5,6,7,10,0,9,8,4] [] [] t81291 = true := by
  decide +kernel
def t81290 : CertTree := (.conflictDup 1 3 9 11)
theorem t81290_ok : checkTreeNode 12 85 11 [1,2,10,5,6,7,0,0,9,8,4] [] [] t81290 = true := by
  decide +kernel
def t81289 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t81289_ok : checkTreeNode 12 85 11 [1,2,0,5,6,7,0,0,9,8,4] [10] [] t81289 = true := by
  decide +kernel
def t45508 : CertTree := (.branch false t81337 [(2,t81338),(5,t81339),(6,t81340)])
theorem t45508_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,0,9,7,8,4] [] [] t45508 = true := by
  dsimp only [t45508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81337_ok,t81338_ok,t81339_ok,t81340_ok]
  decide +kernel
def t45507 : CertTree := (.branch false t81333 [(2,t81334),(5,t81335),(7,t81336)])
theorem t45507_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,9,0,7,8,4] [] [] t45507 = true := by
  dsimp only [t45507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81333_ok,t81334_ok,t81335_ok,t81336_ok]
  decide +kernel
def t45506 : CertTree := (.conflictDup 4 6 8 10)
theorem t45506_ok : checkTreeNode 12 85 10 [1,2,0,5,6,9,0,0,7,8,4] [] [] t45506 = true := by
  decide +kernel
def t45505 : CertTree := (.conflictDup 0 3 9 11)
theorem t45505_ok : checkTreeNode 12 85 10 [1,2,9,5,6,0,0,0,7,8,4] [] [] t45505 = true := by
  decide +kernel
def t45504 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t45504_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,0,0,7,8,4] [9] [] t45504 = true := by
  decide +kernel
def t45503 : CertTree := (.branch false t81329 [(2,t81330),(5,t81331),(6,t81332)])
theorem t45503_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,0,8,7,9,4] [] [] t45503 = true := by
  dsimp only [t45503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81329_ok,t81330_ok,t81331_ok,t81332_ok]
  decide +kernel
def t45502 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t45502_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,9,8,7,0,4] [] [] t45502 = true := by
  decide +kernel
def t45501 : CertTree := (.conflictDup 4 6 7 9)
theorem t45501_ok : checkTreeNode 12 85 10 [1,2,0,5,6,9,0,8,7,0,4] [] [] t45501 = true := by
  decide +kernel
def t45500 : CertTree := (.conflictDup 1 3 3 5)
theorem t45500_ok : checkTreeNode 12 85 10 [1,2,9,5,6,0,0,8,7,0,4] [] [] t45500 = true := by
  decide +kernel
def t45499 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t45499_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,0,8,7,0,4] [9] [] t45499 = true := by
  decide +kernel
def t45498 : CertTree := (.branch false t81325 [(2,t81326),(5,t81327),(7,t81328)])
theorem t45498_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,8,0,7,9,4] [] [] t45498 = true := by
  dsimp only [t45498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81325_ok,t81326_ok,t81327_ok,t81328_ok]
  decide +kernel
def t45497 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t45497_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,8,9,7,0,4] [] [] t45497 = true := by
  decide +kernel
def t45496 : CertTree := (.branch false t81321 [(2,t81322),(7,t81323),(9,t81324)])
theorem t45496_ok : checkTreeNode 12 85 10 [1,2,0,5,6,9,8,0,7,0,4] [] [] t45496 = true := by
  dsimp only [t45496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81321_ok,t81322_ok,t81323_ok,t81324_ok]
  decide +kernel
def t45495 : CertTree := (.conflictDup 1 3 3 5)
theorem t45495_ok : checkTreeNode 12 85 10 [1,2,9,5,6,0,8,0,7,0,4] [] [] t45495 = true := by
  decide +kernel
def t45494 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t45494_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,8,0,7,0,4] [9] [] t45494 = true := by
  decide +kernel
def t45493 : CertTree := (.branch false t81317 [(2,t81318),(6,t81319),(7,t81320)])
theorem t45493_ok : checkTreeNode 12 85 10 [1,2,0,5,6,8,0,0,7,9,4] [] [] t45493 = true := by
  dsimp only [t45493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81317_ok,t81318_ok,t81319_ok,t81320_ok]
  decide +kernel
def t45492 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t45492_ok : checkTreeNode 12 85 10 [1,2,0,5,6,8,0,9,7,0,4] [] [] t45492 = true := by
  decide +kernel
def t45491 : CertTree := (.dual 9997 [(417,p 0xb96a4972d07128309414420834618830c2),(416,p 0xb96a4972907128308414420834618830c2)] [])
theorem t45491_ok : checkTreeNode 12 85 10 [1,2,0,5,6,8,9,0,7,0,4] [] [] t45491 = true := by
  decide +kernel
def t45490 : CertTree := (.conflictDup 2 4 4 6)
theorem t45490_ok : checkTreeNode 12 85 10 [1,2,9,5,6,8,0,0,7,0,4] [] [] t45490 = true := by
  decide +kernel
def t45489 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t45489_ok : checkTreeNode 12 85 10 [1,2,0,5,6,8,0,0,7,0,4] [9] [] t45489 = true := by
  decide +kernel
def t45488 : CertTree := (.branch false t81313 [(2,t81314),(5,t81315),(6,t81316)])
theorem t45488_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,0,7,9,8,4] [] [] t45488 = true := by
  dsimp only [t45488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81313_ok,t81314_ok,t81315_ok,t81316_ok]
  decide +kernel
def t45487 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45487_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,9,7,0,8,4] [] [] t45487 = true := by
  decide +kernel
def t45486 : CertTree := (.branch false t81309 [(2,t81310),(6,t81311),(8,t81312)])
theorem t45486_ok : checkTreeNode 12 85 10 [1,2,0,5,6,9,0,7,0,8,4] [] [] t45486 = true := by
  dsimp only [t45486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81309_ok,t81310_ok,t81311_ok,t81312_ok]
  decide +kernel
def t45485 : CertTree := (.conflictDup 0 3 9 11)
theorem t45485_ok : checkTreeNode 12 85 10 [1,2,9,5,6,0,0,7,0,8,4] [] [] t45485 = true := by
  decide +kernel
def t45484 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t45484_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,0,7,0,8,4] [9] [] t45484 = true := by
  decide +kernel
def t45483 : CertTree := (.branch false t81305 [(2,t81306),(5,t81307),(6,t81308)])
theorem t45483_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,0,7,8,9,4] [] [] t45483 = true := by
  dsimp only [t45483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81305_ok,t81306_ok,t81307_ok,t81308_ok]
  decide +kernel
def t45482 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t45482_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,9,7,8,0,4] [] [] t45482 = true := by
  decide +kernel
def t45481 : CertTree := (.conflictDup 4 6 7 9)
theorem t45481_ok : checkTreeNode 12 85 10 [1,2,0,5,6,9,0,7,8,0,4] [] [] t45481 = true := by
  decide +kernel
def t45480 : CertTree := (.conflictDup 1 3 3 5)
theorem t45480_ok : checkTreeNode 12 85 10 [1,2,9,5,6,0,0,7,8,0,4] [] [] t45480 = true := by
  decide +kernel
def t45479 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t45479_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,0,7,8,0,4] [9] [] t45479 = true := by
  decide +kernel
def t45478 : CertTree := (.branch false t81301 [(2,t81302),(5,t81303),(7,t81304)])
theorem t45478_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,7,0,9,8,4] [] [] t45478 = true := by
  dsimp only [t45478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81301_ok,t81302_ok,t81303_ok,t81304_ok]
  decide +kernel
def t45477 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45477_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,7,9,0,8,4] [] [] t45477 = true := by
  decide +kernel
def t45476 : CertTree := (.branch false t81297 [(2,t81298),(7,t81299),(8,t81300)])
theorem t45476_ok : checkTreeNode 12 85 10 [1,2,0,5,6,9,7,0,0,8,4] [] [] t45476 = true := by
  dsimp only [t45476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81297_ok,t81298_ok,t81299_ok,t81300_ok]
  decide +kernel
def t45475 : CertTree := (.conflictDup 0 3 9 11)
theorem t45475_ok : checkTreeNode 12 85 10 [1,2,9,5,6,0,7,0,0,8,4] [] [] t45475 = true := by
  decide +kernel
def t45474 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t45474_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,7,0,0,8,4] [9] [] t45474 = true := by
  decide +kernel
def t45473 : CertTree := (.branch false t81293 [(2,t81294),(5,t81295),(7,t81296)])
theorem t45473_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,7,0,8,9,4] [] [] t45473 = true := by
  dsimp only [t45473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81293_ok,t81294_ok,t81295_ok,t81296_ok]
  decide +kernel
def t45472 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t45472_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,7,9,8,0,4] [] [] t45472 = true := by
  decide +kernel
def t45471 : CertTree := (.dual 13 [(1,p 0xb96a4972d0712830941442083c618830c2)] [])
theorem t45471_ok : checkTreeNode 12 85 10 [1,2,0,5,6,9,7,0,8,0,4] [] [] t45471 = true := by
  decide +kernel
def t45470 : CertTree := (.conflictDup 1 3 3 5)
theorem t45470_ok : checkTreeNode 12 85 10 [1,2,9,5,6,0,7,0,8,0,4] [] [] t45470 = true := by
  decide +kernel
def t45469 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t45469_ok : checkTreeNode 12 85 10 [1,2,0,5,6,0,7,0,8,0,4] [9] [] t45469 = true := by
  decide +kernel
def t45468 : CertTree := (.branch false t81289 [(2,t81290),(6,t81291),(7,t81292)])
theorem t45468_ok : checkTreeNode 12 85 10 [1,2,0,5,6,7,0,0,9,8,4] [] [] t45468 = true := by
  dsimp only [t45468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81289_ok,t81290_ok,t81291_ok,t81292_ok]
  decide +kernel
def t45467 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t45467_ok : checkTreeNode 12 85 10 [1,2,0,5,6,7,0,9,0,8,4] [] [] t45467 = true := by
  decide +kernel
def t45466 : CertTree := (.dual 9997 [(833,p 0x5d72907128308414420834618830c2),(834,p 0x264210)] [])
theorem t45466_ok : checkTreeNode 12 85 10 [1,2,0,5,6,7,9,0,0,8,4] [] [] t45466 = true := by
  decide +kernel
def t45465 : CertTree := (.conflictDup 0 3 9 11)
theorem t45465_ok : checkTreeNode 12 85 10 [1,2,9,5,6,7,0,0,0,8,4] [] [] t45465 = true := by
  decide +kernel
def t45464 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t45464_ok : checkTreeNode 12 85 10 [1,2,0,5,6,7,0,0,0,8,4] [9] [] t45464 = true := by
  decide +kernel
def t45463 : CertTree := (.conflictDup 4 6 9 11)
theorem t45463_ok : checkTreeNode 12 85 10 [1,2,0,5,6,7,0,0,8,9,4] [] [] t45463 = true := by
  decide +kernel
def t45462 : CertTree := (.dual 9998 [(417,p 0xb96a48b520b94730939441c834618830c2),(416,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t45462_ok : checkTreeNode 12 85 10 [1,2,0,5,6,7,0,9,8,0,4] [] [] t45462 = true := by
  decide +kernel
def t45461 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t45461_ok : checkTreeNode 12 85 10 [1,2,0,5,6,7,9,0,8,0,4] [] [] t45461 = true := by
  decide +kernel
def t45460 : CertTree := (.conflictDup 1 3 3 5)
theorem t45460_ok : checkTreeNode 12 85 10 [1,2,9,5,6,7,0,0,8,0,4] [] [] t45460 = true := by
  decide +kernel
def t45459 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t45459_ok : checkTreeNode 12 85 10 [1,2,0,5,6,7,0,0,8,0,4] [9] [] t45459 = true := by
  decide +kernel
def t23192 : CertTree := (.branch false t45504 [(2,t45505),(5,t45506),(6,t45507),(7,t45508)])
theorem t23192_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,0,0,7,8,4] [] [] t23192 = true := by
  dsimp only [t23192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45504_ok,t45505_ok,t45506_ok,t45507_ok,t45508_ok]
  decide +kernel
def t23191 : CertTree := (.branch false t45499 [(2,t45500),(5,t45501),(6,t45502),(9,t45503)])
theorem t23191_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,0,8,7,0,4] [] [] t23191 = true := by
  dsimp only [t23191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45499_ok,t45500_ok,t45501_ok,t45502_ok,t45503_ok]
  decide +kernel
def t23190 : CertTree := (.branch false t45494 [(2,t45495),(5,t45496),(7,t45497),(9,t45498)])
theorem t23190_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,8,0,7,0,4] [] [] t23190 = true := by
  dsimp only [t23190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45494_ok,t45495_ok,t45496_ok,t45497_ok,t45498_ok]
  decide +kernel
def t23189 : CertTree := (.branch false t45489 [(2,t45490),(6,t45491),(7,t45492),(9,t45493)])
theorem t23189_ok : checkTreeNode 12 85 9 [1,2,0,5,6,8,0,0,7,0,4] [] [] t23189 = true := by
  dsimp only [t23189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45489_ok,t45490_ok,t45491_ok,t45492_ok,t45493_ok]
  decide +kernel
def t23188 : CertTree := (.conflictDup 0 3 3 5)
theorem t23188_ok : checkTreeNode 12 85 9 [1,2,8,5,6,0,0,0,7,0,4] [] [] t23188 = true := by
  decide +kernel
def t23187 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t23187_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,0,0,7,0,4] [8] [] t23187 = true := by
  decide +kernel
def t23186 : CertTree := (.branch false t45484 [(2,t45485),(5,t45486),(6,t45487),(8,t45488)])
theorem t23186_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,0,7,0,8,4] [] [] t23186 = true := by
  dsimp only [t23186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45484_ok,t45485_ok,t45486_ok,t45487_ok,t45488_ok]
  decide +kernel
def t23185 : CertTree := (.branch false t45479 [(2,t45480),(5,t45481),(6,t45482),(9,t45483)])
theorem t23185_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,0,7,8,0,4] [] [] t23185 = true := by
  dsimp only [t23185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45479_ok,t45480_ok,t45481_ok,t45482_ok,t45483_ok]
  decide +kernel
def t23184 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23184_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,8,7,0,0,4] [] [] t23184 = true := by
  decide +kernel
def t23183 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1666,p 0x2a4a52)] [])
theorem t23183_ok : checkTreeNode 12 85 9 [1,2,0,5,6,8,0,7,0,0,4] [] [] t23183 = true := by
  decide +kernel
def t23182 : CertTree := (.conflictDup 0 3 3 5)
theorem t23182_ok : checkTreeNode 12 85 9 [1,2,8,5,6,0,0,7,0,0,4] [] [] t23182 = true := by
  decide +kernel
def t23181 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t23181_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,0,7,0,0,4] [8] [] t23181 = true := by
  decide +kernel
def t23180 : CertTree := (.branch false t45474 [(2,t45475),(5,t45476),(7,t45477),(8,t45478)])
theorem t23180_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,7,0,0,8,4] [] [] t23180 = true := by
  dsimp only [t23180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45474_ok,t45475_ok,t45476_ok,t45477_ok,t45478_ok]
  decide +kernel
def t23179 : CertTree := (.branch false t45469 [(2,t45470),(5,t45471),(7,t45472),(9,t45473)])
theorem t23179_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,7,0,8,0,4] [] [] t23179 = true := by
  dsimp only [t23179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45469_ok,t45470_ok,t45471_ok,t45472_ok,t45473_ok]
  decide +kernel
def t23178 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23178_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,7,8,0,0,4] [] [] t23178 = true := by
  decide +kernel
def t23177 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23177_ok : checkTreeNode 12 85 9 [1,2,0,5,6,8,7,0,0,0,4] [] [] t23177 = true := by
  decide +kernel
def t23176 : CertTree := (.conflictDup 0 3 3 5)
theorem t23176_ok : checkTreeNode 12 85 9 [1,2,8,5,6,0,7,0,0,0,4] [] [] t23176 = true := by
  decide +kernel
def t23175 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t23175_ok : checkTreeNode 12 85 9 [1,2,0,5,6,0,7,0,0,0,4] [8] [] t23175 = true := by
  decide +kernel
def t23174 : CertTree := (.branch false t45464 [(2,t45465),(6,t45466),(7,t45467),(8,t45468)])
theorem t23174_ok : checkTreeNode 12 85 9 [1,2,0,5,6,7,0,0,0,8,4] [] [] t23174 = true := by
  dsimp only [t23174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45464_ok,t45465_ok,t45466_ok,t45467_ok,t45468_ok]
  decide +kernel
def t23173 : CertTree := (.branch false t45459 [(2,t45460),(6,t45461),(7,t45462),(9,t45463)])
theorem t23173_ok : checkTreeNode 12 85 9 [1,2,0,5,6,7,0,0,8,0,4] [] [] t23173 = true := by
  dsimp only [t23173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45459_ok,t45460_ok,t45461_ok,t45462_ok,t45463_ok]
  decide +kernel
def t23172 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1666,p 0x2a4a52)] [])
theorem t23172_ok : checkTreeNode 12 85 9 [1,2,0,5,6,7,0,8,0,0,4] [] [] t23172 = true := by
  decide +kernel
def t23171 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23171_ok : checkTreeNode 12 85 9 [1,2,0,5,6,7,8,0,0,0,4] [] [] t23171 = true := by
  decide +kernel
def t23170 : CertTree := (.conflictDup 2 4 4 6)
theorem t23170_ok : checkTreeNode 12 85 9 [1,2,8,5,6,7,0,0,0,0,4] [] [] t23170 = true := by
  decide +kernel
def t23169 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t23169_ok : checkTreeNode 12 85 9 [1,2,0,5,6,7,0,0,0,0,4] [8] [] t23169 = true := by
  decide +kernel
def t11217 : CertTree := (.conflictDup 3 5 9 11)
theorem t11217_ok : checkTreeNode 12 85 8 [1,2,0,5,6,0,0,0,0,7,4] [] [] t11217 = true := by
  decide +kernel
def t11216 : CertTree := (.branch false t23187 [(2,t23188),(5,t23189),(6,t23190),(7,t23191),(9,t23192)])
theorem t11216_ok : checkTreeNode 12 85 8 [1,2,0,5,6,0,0,0,7,0,4] [] [] t11216 = true := by
  dsimp only [t11216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23187_ok,t23188_ok,t23189_ok,t23190_ok,t23191_ok,t23192_ok]
  decide +kernel
def t11215 : CertTree := (.branch false t23181 [(2,t23182),(5,t23183),(6,t23184),(8,t23185),(9,t23186)])
theorem t11215_ok : checkTreeNode 12 85 8 [1,2,0,5,6,0,0,7,0,0,4] [] [] t11215 = true := by
  dsimp only [t11215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23181_ok,t23182_ok,t23183_ok,t23184_ok,t23185_ok,t23186_ok]
  decide +kernel
def t11214 : CertTree := (.branch false t23175 [(2,t23176),(5,t23177),(7,t23178),(8,t23179),(9,t23180)])
theorem t11214_ok : checkTreeNode 12 85 8 [1,2,0,5,6,0,7,0,0,0,4] [] [] t11214 = true := by
  dsimp only [t11214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23175_ok,t23176_ok,t23177_ok,t23178_ok,t23179_ok,t23180_ok]
  decide +kernel
def t11213 : CertTree := (.branch false t23169 [(2,t23170),(6,t23171),(7,t23172),(8,t23173),(9,t23174)])
theorem t11213_ok : checkTreeNode 12 85 8 [1,2,0,5,6,7,0,0,0,0,4] [] [] t11213 = true := by
  dsimp only [t11213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23169_ok,t23170_ok,t23171_ok,t23172_ok,t23173_ok,t23174_ok]
  decide +kernel
def t11212 : CertTree := (.dual 48 [(2,p 0xbaebae99062873103186),(1,p 0x5d75d34473143188),(2,p 0x5d75d14473143188),(3,p 0x2eba289e318a),(1,p 0xb52889e318c)] [])
theorem t11212_ok : checkTreeNode 12 85 8 [1,2,7,5,6,0,0,0,0,0,4] [] [] t11212 = true := by
  decide +kernel
def t11211 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t11211_ok : checkTreeNode 12 85 8 [1,2,0,5,6,0,0,0,0,0,4] [7] [] t11211 = true := by
  decide +kernel
def t4550 : CertTree := (.branch false t11211 [(2,t11212),(5,t11213),(6,t11214),(7,t11215),(8,t11216),(9,t11217)])
theorem t4550_ok : checkTreeNode 12 85 7 [1,2,0,5,6,0,0,0,0,0,4] [] [] t4550 = true := by
  dsimp only [t4550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11211_ok,t11212_ok,t11213_ok,t11214_ok,t11215_ok,t11216_ok,t11217_ok]
  decide +kernel
end Pure12L85
