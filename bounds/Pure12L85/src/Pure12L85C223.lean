import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t163909 : CertTree := (.conflictDup 3 6 8 11)
theorem t163909_ok : checkTreeNode 12 85 13 [1,9,0,8,6,5,0,2,12,4,3] [] [] t163909 = true := by
  decide +kernel
def t163908 : CertTree := (.conflictDup 3 5 6 8)
theorem t163908_ok : checkTreeNode 12 85 13 [1,9,0,8,6,5,12,2,0,4,3] [] [] t163908 = true := by
  decide +kernel
def t163907 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t163907_ok : checkTreeNode 12 85 13 [1,9,12,8,6,5,0,2,0,4,3] [] [] t163907 = true := by
  decide +kernel
def t163906 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163906_ok : checkTreeNode 12 85 13 [1,9,0,8,6,5,0,2,0,4,3] [12] [] t163906 = true := by
  decide +kernel
def t163905 : CertTree := (.conflictDup 0 3 7 10)
theorem t163905_ok : checkTreeNode 12 85 13 [1,9,8,0,6,5,0,2,12,4,3] [] [] t163905 = true := by
  decide +kernel
def t163904 : CertTree := (.conflictDup 1 3 5 7)
theorem t163904_ok : checkTreeNode 12 85 13 [1,9,8,0,6,5,12,2,0,4,3] [] [] t163904 = true := by
  decide +kernel
def t163903 : CertTree := (.conflictDup 0 3 3 5)
theorem t163903_ok : checkTreeNode 12 85 13 [1,9,8,12,6,5,0,2,0,4,3] [] [] t163903 = true := by
  decide +kernel
def t163902 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163902_ok : checkTreeNode 12 85 13 [1,9,8,0,6,5,0,2,0,4,3] [12] [] t163902 = true := by
  decide +kernel
def t163901 : CertTree := (.conflictDup 3 5 8 10)
theorem t163901_ok : checkTreeNode 12 85 13 [1,8,0,10,6,5,0,2,12,4,3] [] [] t163901 = true := by
  decide +kernel
def t163900 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t163900_ok : checkTreeNode 12 85 13 [1,8,0,10,6,5,12,2,0,4,3] [] [] t163900 = true := by
  decide +kernel
def t163899 : CertTree := (.conflictDup 0 3 3 6)
theorem t163899_ok : checkTreeNode 12 85 13 [1,8,12,10,6,5,0,2,0,4,3] [] [] t163899 = true := by
  decide +kernel
def t163898 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163898_ok : checkTreeNode 12 85 13 [1,8,0,10,6,5,0,2,0,4,3] [12] [] t163898 = true := by
  decide +kernel
def t163897 : CertTree := (.conflictDup 0 3 8 11)
theorem t163897_ok : checkTreeNode 12 85 13 [1,8,10,0,6,5,0,2,12,4,3] [] [] t163897 = true := by
  decide +kernel
def t163896 : CertTree := (.conflictDup 0 3 5 8)
theorem t163896_ok : checkTreeNode 12 85 13 [1,8,10,0,6,5,12,2,0,4,3] [] [] t163896 = true := by
  decide +kernel
def t163895 : CertTree := (.conflictDup 1 3 3 5)
theorem t163895_ok : checkTreeNode 12 85 13 [1,8,10,12,6,5,0,2,0,4,3] [] [] t163895 = true := by
  decide +kernel
def t163894 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163894_ok : checkTreeNode 12 85 13 [1,8,10,0,6,5,0,2,0,4,3] [12] [] t163894 = true := by
  decide +kernel
def t163893 : CertTree := (.conflictDup 1 3 8 11)
theorem t163893_ok : checkTreeNode 12 85 13 [1,8,11,6,10,5,0,2,12,4,3] [] [] t163893 = true := by
  decide +kernel
def t163892 : CertTree := (.conflictDup 1 3 5 8)
theorem t163892_ok : checkTreeNode 12 85 13 [1,8,11,6,10,5,12,2,0,4,3] [] [] t163892 = true := by
  decide +kernel
def t163891 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t163891_ok : checkTreeNode 12 85 13 [1,8,11,6,10,5,0,2,0,4,3] [12] [] t163891 = true := by
  decide +kernel
def t126420 : CertTree := (.branch false t163906 [(2,t163907),(6,t163908),(8,t163909)])
theorem t126420_ok : checkTreeNode 12 85 12 [1,9,0,8,6,5,0,2,0,4,3] [] [] t126420 = true := by
  dsimp only [t126420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163906_ok,t163907_ok,t163908_ok,t163909_ok]
  decide +kernel
def t126419 : CertTree := (.branch false t163902 [(3,t163903),(6,t163904),(8,t163905)])
theorem t126419_ok : checkTreeNode 12 85 12 [1,9,8,0,6,5,0,2,0,4,3] [] [] t126419 = true := by
  dsimp only [t126419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163902_ok,t163903_ok,t163904_ok,t163905_ok]
  decide +kernel
def t126418 : CertTree := (.branch false t163898 [(2,t163899),(6,t163900),(8,t163901)])
theorem t126418_ok : checkTreeNode 12 85 12 [1,8,0,10,6,5,0,2,0,4,3] [] [] t126418 = true := by
  dsimp only [t126418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163898_ok,t163899_ok,t163900_ok,t163901_ok]
  decide +kernel
def t126417 : CertTree := (.branch false t163894 [(3,t163895),(6,t163896),(8,t163897)])
theorem t126417_ok : checkTreeNode 12 85 12 [1,8,10,0,6,5,0,2,0,4,3] [] [] t126417 = true := by
  dsimp only [t126417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163894_ok,t163895_ok,t163896_ok,t163897_ok]
  decide +kernel
def t126416 : CertTree := (.conflictDup 4 6 7 9)
theorem t126416_ok : checkTreeNode 12 85 12 [1,9,0,6,8,5,0,2,11,4,3] [] [] t126416 = true := by
  decide +kernel
def t126415 : CertTree := (.conflictDup 4 6 6 8)
theorem t126415_ok : checkTreeNode 12 85 12 [1,9,0,6,8,5,11,2,0,4,3] [] [] t126415 = true := by
  decide +kernel
def t126414 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126414_ok : checkTreeNode 12 85 12 [1,9,11,6,8,5,0,2,0,4,3] [] [] t126414 = true := by
  decide +kernel
def t126413 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126413_ok : checkTreeNode 12 85 12 [1,9,0,6,8,5,0,2,0,4,3] [11] [] t126413 = true := by
  decide +kernel
def t126412 : CertTree := (.conflictDup 0 3 8 11)
theorem t126412_ok : checkTreeNode 12 85 12 [1,9,8,6,0,5,0,2,11,4,3] [] [] t126412 = true := by
  decide +kernel
def t126411 : CertTree := (.conflictDup 0 3 5 8)
theorem t126411_ok : checkTreeNode 12 85 12 [1,9,8,6,0,5,11,2,0,4,3] [] [] t126411 = true := by
  decide +kernel
def t126410 : CertTree := (.conflictDup 1 3 3 5)
theorem t126410_ok : checkTreeNode 12 85 12 [1,9,8,6,11,5,0,2,0,4,3] [] [] t126410 = true := by
  decide +kernel
def t126409 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126409_ok : checkTreeNode 12 85 12 [1,9,8,6,0,5,0,2,0,4,3] [11] [] t126409 = true := by
  decide +kernel
def t126408 : CertTree := (.conflictDup 5 7 8 10)
theorem t126408_ok : checkTreeNode 12 85 12 [1,8,0,6,0,5,10,2,11,4,3] [] [] t126408 = true := by
  decide +kernel
def t126407 : CertTree := (.conflictDup 3 5 5 8)
theorem t126407_ok : checkTreeNode 12 85 12 [1,8,0,6,11,5,10,2,0,4,3] [] [] t126407 = true := by
  decide +kernel
def t126406 : CertTree := (.conflictDup 2 4 5 8)
theorem t126406_ok : checkTreeNode 12 85 12 [1,8,11,6,0,5,10,2,0,4,3] [] [] t126406 = true := by
  decide +kernel
def t126405 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126405_ok : checkTreeNode 12 85 12 [1,8,0,6,0,5,10,2,0,4,3] [11] [] t126405 = true := by
  decide +kernel
def t126404 : CertTree := (.conflictDup 4 6 8 10)
theorem t126404_ok : checkTreeNode 12 85 12 [1,8,0,6,10,5,0,2,11,4,3] [] [] t126404 = true := by
  decide +kernel
def t126403 : CertTree := (.conflictDup 3 5 5 7)
theorem t126403_ok : checkTreeNode 12 85 12 [1,8,0,6,10,5,11,2,0,4,3] [] [] t126403 = true := by
  decide +kernel
def t126402 : CertTree := (.branch false t163891 [(6,t163892),(8,t163893)])
theorem t126402_ok : checkTreeNode 12 85 12 [1,8,11,6,10,5,0,2,0,4,3] [] [] t126402 = true := by
  dsimp only [t126402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163891_ok,t163892_ok,t163893_ok]
  decide +kernel
def t126401 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126401_ok : checkTreeNode 12 85 12 [1,8,0,6,10,5,0,2,0,4,3] [11] [] t126401 = true := by
  decide +kernel
def t126400 : CertTree := (.conflictDup 1 3 8 11)
theorem t126400_ok : checkTreeNode 12 85 12 [1,8,10,6,0,5,0,2,11,4,3] [] [] t126400 = true := by
  decide +kernel
def t126399 : CertTree := (.conflictDup 1 3 5 8)
theorem t126399_ok : checkTreeNode 12 85 12 [1,8,10,6,0,5,11,2,0,4,3] [] [] t126399 = true := by
  decide +kernel
def t126398 : CertTree := (.conflictDup 2 4 4 6)
theorem t126398_ok : checkTreeNode 12 85 12 [1,8,10,6,11,5,0,2,0,4,3] [] [] t126398 = true := by
  decide +kernel
def t126397 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126397_ok : checkTreeNode 12 85 12 [1,8,10,6,0,5,0,2,0,4,3] [11] [] t126397 = true := by
  decide +kernel
def t126396 : CertTree := (.conflictDup 1 3 8 10)
theorem t126396_ok : checkTreeNode 12 85 12 [1,9,6,0,8,5,0,2,11,4,3] [] [] t126396 = true := by
  decide +kernel
def t126395 : CertTree := (.conflictDup 4 6 6 8)
theorem t126395_ok : checkTreeNode 12 85 12 [1,9,6,0,8,5,11,2,0,4,3] [] [] t126395 = true := by
  decide +kernel
def t126394 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126394_ok : checkTreeNode 12 85 12 [1,9,6,11,8,5,0,2,0,4,3] [] [] t126394 = true := by
  decide +kernel
def t126393 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126393_ok : checkTreeNode 12 85 12 [1,9,6,0,8,5,0,2,0,4,3] [11] [] t126393 = true := by
  decide +kernel
def t126392 : CertTree := (.conflictDup 1 3 8 10)
theorem t126392_ok : checkTreeNode 12 85 12 [1,9,6,8,0,5,0,2,11,4,3] [] [] t126392 = true := by
  decide +kernel
def t126391 : CertTree := (.conflictDup 0 3 5 7)
theorem t126391_ok : checkTreeNode 12 85 12 [1,9,6,8,0,5,11,2,0,4,3] [] [] t126391 = true := by
  decide +kernel
def t126390 : CertTree := (.conflictDup 0 3 4 6)
theorem t126390_ok : checkTreeNode 12 85 12 [1,9,6,8,11,5,0,2,0,4,3] [] [] t126390 = true := by
  decide +kernel
def t126389 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126389_ok : checkTreeNode 12 85 12 [1,9,6,8,0,5,0,2,0,4,3] [11] [] t126389 = true := by
  decide +kernel
def t126388 : CertTree := (.conflictDup 0 3 8 10)
theorem t126388_ok : checkTreeNode 12 85 12 [1,8,6,10,0,5,0,2,11,4,3] [] [] t126388 = true := by
  decide +kernel
def t126387 : CertTree := (.conflictDup 2 4 5 7)
theorem t126387_ok : checkTreeNode 12 85 12 [1,8,6,10,0,5,11,2,0,4,3] [] [] t126387 = true := by
  decide +kernel
def t126386 : CertTree := (.conflictDup 2 4 4 6)
theorem t126386_ok : checkTreeNode 12 85 12 [1,8,6,10,11,5,0,2,0,4,3] [] [] t126386 = true := by
  decide +kernel
def t126385 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126385_ok : checkTreeNode 12 85 12 [1,8,6,10,0,5,0,2,0,4,3] [11] [] t126385 = true := by
  decide +kernel
def t89308 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t89308_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,8,10,2,7,6] [] [] t89308 = true := by
  decide +kernel
def t89307 : CertTree := (.conflictDup 4 6 8 11)
theorem t89307_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,8,0,2,7,6] [] [] t89307 = true := by
  decide +kernel
def t89306 : CertTree := (.conflictDup 3 5 8 11)
theorem t89306_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,8,0,2,7,6] [] [] t89306 = true := by
  decide +kernel
def t89305 : CertTree := (.conflictDup 1 3 9 11)
theorem t89305_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,8,0,2,7,6] [] [] t89305 = true := by
  decide +kernel
def t89304 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t89304_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,8,0,2,7,6] [10] [] t89304 = true := by
  decide +kernel
def t89303 : CertTree := (.advance 4 6 t126420)
theorem t89303_ok : checkTreeNode 12 85 11 [1,9,0,8,6,5,0,2,0,4,3] [] [] t89303 = true := by
  dsimp only [t89303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126420_ok]
  decide +kernel
def t89302 : CertTree := (.advance 4 6 t126419)
theorem t89302_ok : checkTreeNode 12 85 11 [1,9,8,0,6,5,0,2,0,4,3] [] [] t89302 = true := by
  dsimp only [t89302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126419_ok]
  decide +kernel
def t89301 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t89301_ok : checkTreeNode 12 85 11 [1,8,0,0,6,5,0,2,10,4,3] [] [] t89301 = true := by
  decide +kernel
def t89300 : CertTree := (.dual 10003 [(1429,p 0x172d2812938d24318818c2),(4285,p 0x1218c6)] [])
theorem t89300_ok : checkTreeNode 12 85 11 [1,8,0,0,6,5,10,2,0,4,3] [] [] t89300 = true := by
  decide +kernel
def t89299 : CertTree := (.advance 4 6 t126418)
theorem t89299_ok : checkTreeNode 12 85 11 [1,8,0,10,6,5,0,2,0,4,3] [] [] t89299 = true := by
  dsimp only [t89299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126418_ok]
  decide +kernel
def t89298 : CertTree := (.advance 4 6 t126417)
theorem t89298_ok : checkTreeNode 12 85 11 [1,8,10,0,6,5,0,2,0,4,3] [] [] t89298 = true := by
  dsimp only [t89298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126417_ok]
  decide +kernel
def t89297 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t89297_ok : checkTreeNode 12 85 11 [1,8,0,0,6,5,0,2,0,4,3] [10] [] t89297 = true := by
  decide +kernel
def t89296 : CertTree := (.branch false t126413 [(2,t126414),(6,t126415),(8,t126416)])
theorem t89296_ok : checkTreeNode 12 85 11 [1,9,0,6,8,5,0,2,0,4,3] [] [] t89296 = true := by
  dsimp only [t89296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126413_ok,t126414_ok,t126415_ok,t126416_ok]
  decide +kernel
def t89295 : CertTree := (.branch false t126409 [(4,t126410),(6,t126411),(8,t126412)])
theorem t89295_ok : checkTreeNode 12 85 11 [1,9,8,6,0,5,0,2,0,4,3] [] [] t89295 = true := by
  dsimp only [t89295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126409_ok,t126410_ok,t126411_ok,t126412_ok]
  decide +kernel
def t89294 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89294_ok : checkTreeNode 12 85 11 [1,8,0,6,0,5,0,2,10,4,3] [] [] t89294 = true := by
  decide +kernel
def t89293 : CertTree := (.branch false t126405 [(2,t126406),(4,t126407),(8,t126408)])
theorem t89293_ok : checkTreeNode 12 85 11 [1,8,0,6,0,5,10,2,0,4,3] [] [] t89293 = true := by
  dsimp only [t89293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126405_ok,t126406_ok,t126407_ok,t126408_ok]
  decide +kernel
def t89292 : CertTree := (.branch false t126401 [(2,t126402),(6,t126403),(8,t126404)])
theorem t89292_ok : checkTreeNode 12 85 11 [1,8,0,6,10,5,0,2,0,4,3] [] [] t89292 = true := by
  dsimp only [t89292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126401_ok,t126402_ok,t126403_ok,t126404_ok]
  decide +kernel
def t89291 : CertTree := (.branch false t126397 [(4,t126398),(6,t126399),(8,t126400)])
theorem t89291_ok : checkTreeNode 12 85 11 [1,8,10,6,0,5,0,2,0,4,3] [] [] t89291 = true := by
  dsimp only [t89291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126397_ok,t126398_ok,t126399_ok,t126400_ok]
  decide +kernel
def t89290 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t89290_ok : checkTreeNode 12 85 11 [1,8,0,6,0,5,0,2,0,4,3] [10] [] t89290 = true := by
  decide +kernel
def t89289 : CertTree := (.branch false t126393 [(3,t126394),(6,t126395),(8,t126396)])
theorem t89289_ok : checkTreeNode 12 85 11 [1,9,6,0,8,5,0,2,0,4,3] [] [] t89289 = true := by
  dsimp only [t89289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126393_ok,t126394_ok,t126395_ok,t126396_ok]
  decide +kernel
def t89288 : CertTree := (.branch false t126389 [(4,t126390),(6,t126391),(8,t126392)])
theorem t89288_ok : checkTreeNode 12 85 11 [1,9,6,8,0,5,0,2,0,4,3] [] [] t89288 = true := by
  dsimp only [t89288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126389_ok,t126390_ok,t126391_ok,t126392_ok]
  decide +kernel
def t89287 : CertTree := (.conflictDup 1 3 8 10)
theorem t89287_ok : checkTreeNode 12 85 11 [1,8,6,0,0,5,0,2,10,4,3] [] [] t89287 = true := by
  decide +kernel
def t89286 : CertTree := (.conflictDup 0 3 5 7)
theorem t89286_ok : checkTreeNode 12 85 11 [1,8,6,0,0,5,10,2,0,4,3] [] [] t89286 = true := by
  decide +kernel
def t89285 : CertTree := (.conflictDup 0 3 4 6)
theorem t89285_ok : checkTreeNode 12 85 11 [1,8,6,0,10,5,0,2,0,4,3] [] [] t89285 = true := by
  decide +kernel
def t89284 : CertTree := (.branch false t126385 [(4,t126386),(6,t126387),(8,t126388)])
theorem t89284_ok : checkTreeNode 12 85 11 [1,8,6,10,0,5,0,2,0,4,3] [] [] t89284 = true := by
  dsimp only [t89284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126385_ok,t126386_ok,t126387_ok,t126388_ok]
  decide +kernel
def t89283 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t89283_ok : checkTreeNode 12 85 11 [1,8,6,0,0,5,0,2,0,4,3] [10] [] t89283 = true := by
  decide +kernel
def t53258 : CertTree := (.branch false t89304 [(2,t89305),(3,t89306),(5,t89307),(7,t89308)])
theorem t53258_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,8,0,2,7,6] [] [] t53258 = true := by
  dsimp only [t53258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89304_ok,t89305_ok,t89306_ok,t89307_ok,t89308_ok]
  decide +kernel
def t53257 : CertTree := (.conflictDup 6 8 8 11)
theorem t53257_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,9,2,8,6] [] [] t53257 = true := by
  decide +kernel
def t53256 : CertTree := (.conflictDup 4 6 9 11)
theorem t53256_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,7,0,2,8,6] [] [] t53256 = true := by
  decide +kernel
def t53255 : CertTree := (.conflictDup 3 5 9 11)
theorem t53255_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,7,0,2,8,6] [] [] t53255 = true := by
  decide +kernel
def t53254 : CertTree := (.dual 10 [(1,p 0x2a4a0e3c731458a41842082102),(2,p 0x4a103c63142908)] [])
theorem t53254_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,7,0,2,8,6] [] [] t53254 = true := by
  decide +kernel
def t53253 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53253_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,7,0,2,8,6] [9] [] t53253 = true := by
  decide +kernel
def t53252 : CertTree := (.conflictDup 4 6 7 9)
theorem t53252_ok : checkTreeNode 12 85 10 [1,0,0,8,6,5,0,2,9,4,3] [] [] t53252 = true := by
  decide +kernel
def t53251 : CertTree := (.conflictDup 4 6 6 8)
theorem t53251_ok : checkTreeNode 12 85 10 [1,0,0,8,6,5,9,2,0,4,3] [] [] t53251 = true := by
  decide +kernel
def t53250 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t53250_ok : checkTreeNode 12 85 10 [1,0,9,8,6,5,0,2,0,4,3] [] [] t53250 = true := by
  decide +kernel
def t53249 : CertTree := (.advance 0 2 t89303)
theorem t53249_ok : checkTreeNode 12 85 10 [1,9,0,8,6,5,0,2,0,4,3] [] [] t53249 = true := by
  dsimp only [t53249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89303_ok]
  decide +kernel
def t53248 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t53248_ok : checkTreeNode 12 85 10 [1,0,0,8,6,5,0,2,0,4,3] [9] [] t53248 = true := by
  decide +kernel
def t53247 : CertTree := (.conflictDup 4 6 7 9)
theorem t53247_ok : checkTreeNode 12 85 10 [1,0,8,0,6,5,0,2,9,4,3] [] [] t53247 = true := by
  decide +kernel
def t53246 : CertTree := (.conflictDup 4 6 6 8)
theorem t53246_ok : checkTreeNode 12 85 10 [1,0,8,0,6,5,9,2,0,4,3] [] [] t53246 = true := by
  decide +kernel
def t53245 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t53245_ok : checkTreeNode 12 85 10 [1,0,8,9,6,5,0,2,0,4,3] [] [] t53245 = true := by
  decide +kernel
def t53244 : CertTree := (.advance 0 2 t89302)
theorem t53244_ok : checkTreeNode 12 85 10 [1,9,8,0,6,5,0,2,0,4,3] [] [] t53244 = true := by
  dsimp only [t53244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89302_ok]
  decide +kernel
def t53243 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53243_ok : checkTreeNode 12 85 10 [1,0,8,0,6,5,0,2,0,4,3] [9] [] t53243 = true := by
  decide +kernel
def t53242 : CertTree := (.branch false t89297 [(2,t89298),(3,t89299),(6,t89300),(8,t89301)])
theorem t53242_ok : checkTreeNode 12 85 10 [1,8,0,0,6,5,0,2,0,4,3] [] [] t53242 = true := by
  dsimp only [t53242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89297_ok,t89298_ok,t89299_ok,t89300_ok,t89301_ok]
  decide +kernel
def t53241 : CertTree := (.conflictDup 4 6 8 10)
theorem t53241_ok : checkTreeNode 12 85 10 [1,0,0,6,8,5,0,2,9,4,3] [] [] t53241 = true := by
  decide +kernel
def t53240 : CertTree := (.conflictDup 3 5 5 7)
theorem t53240_ok : checkTreeNode 12 85 10 [1,0,0,6,8,5,9,2,0,4,3] [] [] t53240 = true := by
  decide +kernel
def t53239 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t53239_ok : checkTreeNode 12 85 10 [1,0,9,6,8,5,0,2,0,4,3] [] [] t53239 = true := by
  decide +kernel
def t53238 : CertTree := (.advance 0 2 t89296)
theorem t53238_ok : checkTreeNode 12 85 10 [1,9,0,6,8,5,0,2,0,4,3] [] [] t53238 = true := by
  dsimp only [t53238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89296_ok]
  decide +kernel
def t53237 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t53237_ok : checkTreeNode 12 85 10 [1,0,0,6,8,5,0,2,0,4,3] [9] [] t53237 = true := by
  decide +kernel
def t53236 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53236_ok : checkTreeNode 12 85 10 [1,0,8,6,0,5,0,2,9,4,3] [] [] t53236 = true := by
  decide +kernel
def t53235 : CertTree := (.conflictDup 2 4 5 7)
theorem t53235_ok : checkTreeNode 12 85 10 [1,0,8,6,0,5,9,2,0,4,3] [] [] t53235 = true := by
  decide +kernel
def t53234 : CertTree := (.conflictDup 2 4 4 6)
theorem t53234_ok : checkTreeNode 12 85 10 [1,0,8,6,9,5,0,2,0,4,3] [] [] t53234 = true := by
  decide +kernel
def t53233 : CertTree := (.advance 0 2 t89295)
theorem t53233_ok : checkTreeNode 12 85 10 [1,9,8,6,0,5,0,2,0,4,3] [] [] t53233 = true := by
  dsimp only [t53233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89295_ok]
  decide +kernel
def t53232 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53232_ok : checkTreeNode 12 85 10 [1,0,8,6,0,5,0,2,0,4,3] [9] [] t53232 = true := by
  decide +kernel
def t53231 : CertTree := (.branch false t89290 [(2,t89291),(4,t89292),(6,t89293),(8,t89294)])
theorem t53231_ok : checkTreeNode 12 85 10 [1,8,0,6,0,5,0,2,0,4,3] [] [] t53231 = true := by
  dsimp only [t53231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89290_ok,t89291_ok,t89292_ok,t89293_ok,t89294_ok]
  decide +kernel
def t53230 : CertTree := (.conflictDup 5 7 8 10)
theorem t53230_ok : checkTreeNode 12 85 10 [1,0,6,0,0,5,8,2,9,4,3] [] [] t53230 = true := by
  decide +kernel
def t53229 : CertTree := (.dual 10000 [(417,p 0x5cb4a05a4e2d2614929120831a3082),(416,p 0x2e5a502d2712930d1883122082),(1667,p 0xa1082)] [])
theorem t53229_ok : checkTreeNode 12 85 10 [1,0,6,0,9,5,8,2,0,4,3] [] [] t53229 = true := by
  decide +kernel
def t53228 : CertTree := (.conflictDup 2 4 5 8)
theorem t53228_ok : checkTreeNode 12 85 10 [1,0,6,9,0,5,8,2,0,4,3] [] [] t53228 = true := by
  decide +kernel
def t53227 : CertTree := (.conflictDup 0 2 6 8)
theorem t53227_ok : checkTreeNode 12 85 10 [1,9,6,0,0,5,8,2,0,4,3] [] [] t53227 = true := by
  decide +kernel
def t53226 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t53226_ok : checkTreeNode 12 85 10 [1,0,6,0,0,5,8,2,0,4,3] [9] [] t53226 = true := by
  decide +kernel
def t53225 : CertTree := (.conflictDup 4 6 8 10)
theorem t53225_ok : checkTreeNode 12 85 10 [1,0,6,0,8,5,0,2,9,4,3] [] [] t53225 = true := by
  decide +kernel
def t53224 : CertTree := (.dual 10000 [(417,p 0x5cb4a05a4e2d2614929120831a3082),(416,p 0x2e5a502d2712930d1883122082),(1667,p 0xa1082)] [])
theorem t53224_ok : checkTreeNode 12 85 10 [1,0,6,0,8,5,9,2,0,4,3] [] [] t53224 = true := by
  decide +kernel
def t53223 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t53223_ok : checkTreeNode 12 85 10 [1,0,6,9,8,5,0,2,0,4,3] [] [] t53223 = true := by
  decide +kernel
def t53222 : CertTree := (.advance 0 2 t89289)
theorem t53222_ok : checkTreeNode 12 85 10 [1,9,6,0,8,5,0,2,0,4,3] [] [] t53222 = true := by
  dsimp only [t53222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89289_ok]
  decide +kernel
def t53221 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53221_ok : checkTreeNode 12 85 10 [1,0,6,0,8,5,0,2,0,4,3] [9] [] t53221 = true := by
  decide +kernel
def t53220 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53220_ok : checkTreeNode 12 85 10 [1,0,6,8,0,5,0,2,9,4,3] [] [] t53220 = true := by
  decide +kernel
def t53219 : CertTree := (.conflictDup 2 4 5 7)
theorem t53219_ok : checkTreeNode 12 85 10 [1,0,6,8,0,5,9,2,0,4,3] [] [] t53219 = true := by
  decide +kernel
def t53218 : CertTree := (.conflictDup 2 4 4 6)
theorem t53218_ok : checkTreeNode 12 85 10 [1,0,6,8,9,5,0,2,0,4,3] [] [] t53218 = true := by
  decide +kernel
def t53217 : CertTree := (.advance 0 2 t89288)
theorem t53217_ok : checkTreeNode 12 85 10 [1,9,6,8,0,5,0,2,0,4,3] [] [] t53217 = true := by
  dsimp only [t53217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89288_ok]
  decide +kernel
def t53216 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t53216_ok : checkTreeNode 12 85 10 [1,0,6,8,0,5,0,2,0,4,3] [9] [] t53216 = true := by
  decide +kernel
def t53215 : CertTree := (.branch false t89283 [(3,t89284),(4,t89285),(6,t89286),(8,t89287)])
theorem t53215_ok : checkTreeNode 12 85 10 [1,8,6,0,0,5,0,2,0,4,3] [] [] t53215 = true := by
  dsimp only [t53215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89283_ok,t89284_ok,t89285_ok,t89286_ok,t89287_ok]
  decide +kernel
def t28256 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t28256_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,8,2,7,6] [] [] t28256 = true := by
  decide +kernel
def t28255 : CertTree := (.advance 8 10 t53258)
theorem t28255_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,8,0,2,7,6] [] [] t28255 = true := by
  dsimp only [t28255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53258_ok]
  decide +kernel
def t28254 : CertTree := (.conflictDup 4 6 9 11)
theorem t28254_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,0,0,2,7,6] [] [] t28254 = true := by
  decide +kernel
def t28253 : CertTree := (.conflictDup 3 5 9 11)
theorem t28253_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,0,0,2,7,6] [] [] t28253 = true := by
  decide +kernel
def t28252 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t28252_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,0,0,2,7,6] [] [] t28252 = true := by
  decide +kernel
def t28251 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t28251_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,0,2,7,6] [8] [] t28251 = true := by
  decide +kernel
def t28250 : CertTree := (.branch false t53253 [(2,t53254),(3,t53255),(5,t53256),(7,t53257)])
theorem t28250_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,0,2,8,6] [] [] t28250 = true := by
  dsimp only [t28250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53253_ok,t53254_ok,t53255_ok,t53256_ok,t53257_ok]
  decide +kernel
def t28249 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t28249_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,8,2,0,6] [] [] t28249 = true := by
  decide +kernel
def t28248 : CertTree := (.dual 10003 [(93,p 0x172d492e5a0e250612828f34518828c2),(561,p 0x172d492e5a0e250610828f34518828c2),(94,p 0x172d492e5a0e250610828f2c518828c2),(841,p 0x172d4912840b1c318818c2),(93,p 0x172d491618c6),(94,p 0x2e5292)] [])
theorem t28248_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,7,0,2,0,6] [] [] t28248 = true := by
  decide +kernel
def t28247 : CertTree := (.dual 10001 [(811,p 0x172d492e5a0e4c8314398834518828c2),(270,p 0x172d49264a0e3c731439882c418820c2),(270,p 0xa528318c)] [])
theorem t28247_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,7,0,2,0,6] [] [] t28247 = true := by
  decide +kernel
def t28246 : CertTree := (.dual 10003 [(323,p 0x172d492e5a0e4c931478c41862083102),(645,p 0x172d492a4a0e3c731458a41842082102),(322,p 0x172d492a4a0e3c73142908),(645,p 0x5cb5244a103c63142908)] [])
theorem t28246_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,7,0,2,0,6] [] [] t28246 = true := by
  decide +kernel
def t28245 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28245_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,7,0,2,0,6] [8] [] t28245 = true := by
  decide +kernel
def t28244 : CertTree := (.dual 10001 [(234,p 0x2e59cc1ce51e6922082),(351,p 0x2a39cc1ce51a5922082),(351,p 0x2639cc1ce51a58e1882),(204,p 0x2639cc1ce51a48e1882),(410,p 0xf1ce61648e1882),(146,p 0xf1ce61648a1082),(29,p 0xf1ce61638a1082),(1140,p 0x1ce71238a1082)] [])
theorem t28244_ok : checkTreeNode 12 85 9 [1,0,0,0,6,5,0,2,8,4,3] [] [] t28244 = true := by
  decide +kernel
def t28243 : CertTree := (.dual 10005 [(429,p 0xb96940b49c5a4c2d252289a3082),(238,p 0xb96940b49c5a4c2d25226962882),(285,p 0x1238a1082),(1334,p 0x38a1082),(285,p 0xa1082)] [])
theorem t28243_ok : checkTreeNode 12 85 9 [1,0,0,0,6,5,8,2,0,4,3] [] [] t28243 = true := by
  decide +kernel
def t28242 : CertTree := (.branch false t53248 [(1,t53249),(2,t53250),(6,t53251),(8,t53252)])
theorem t28242_ok : checkTreeNode 12 85 9 [1,0,0,8,6,5,0,2,0,4,3] [] [] t28242 = true := by
  dsimp only [t28242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53248_ok,t53249_ok,t53250_ok,t53251_ok,t53252_ok]
  decide +kernel
def t28241 : CertTree := (.branch false t53243 [(1,t53244),(3,t53245),(6,t53246),(8,t53247)])
theorem t28241_ok : checkTreeNode 12 85 9 [1,0,8,0,6,5,0,2,0,4,3] [] [] t28241 = true := by
  dsimp only [t28241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53243_ok,t53244_ok,t53245_ok,t53246_ok,t53247_ok]
  decide +kernel
def t28240 : CertTree := (.advance 0 2 t53242)
theorem t28240_ok : checkTreeNode 12 85 9 [1,8,0,0,6,5,0,2,0,4,3] [] [] t28240 = true := by
  dsimp only [t28240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53242_ok]
  decide +kernel
def t28239 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t28239_ok : checkTreeNode 12 85 9 [1,0,0,0,6,5,0,2,0,4,3] [8] [] t28239 = true := by
  decide +kernel
def t28238 : CertTree := (.dual 10002 [(1429,p 0x2241cc3c62904922082),(714,p 0x2241cc34629048a1082)] [])
theorem t28238_ok : checkTreeNode 12 85 9 [1,0,0,6,0,5,0,2,8,4,3] [] [] t28238 = true := by
  decide +kernel
def t28237 : CertTree := (.dual 9996 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t28237_ok : checkTreeNode 12 85 9 [1,0,0,6,0,5,8,2,0,4,3] [] [] t28237 = true := by
  decide +kernel
def t28236 : CertTree := (.branch false t53237 [(1,t53238),(2,t53239),(6,t53240),(8,t53241)])
theorem t28236_ok : checkTreeNode 12 85 9 [1,0,0,6,8,5,0,2,0,4,3] [] [] t28236 = true := by
  dsimp only [t28236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53237_ok,t53238_ok,t53239_ok,t53240_ok,t53241_ok]
  decide +kernel
def t28235 : CertTree := (.branch false t53232 [(1,t53233),(4,t53234),(6,t53235),(8,t53236)])
theorem t28235_ok : checkTreeNode 12 85 9 [1,0,8,6,0,5,0,2,0,4,3] [] [] t28235 = true := by
  dsimp only [t28235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53232_ok,t53233_ok,t53234_ok,t53235_ok,t53236_ok]
  decide +kernel
def t28234 : CertTree := (.advance 0 2 t53231)
theorem t28234_ok : checkTreeNode 12 85 9 [1,8,0,6,0,5,0,2,0,4,3] [] [] t28234 = true := by
  dsimp only [t28234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53231_ok]
  decide +kernel
def t28233 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t28233_ok : checkTreeNode 12 85 9 [1,0,0,6,0,5,0,2,0,4,3] [8] [] t28233 = true := by
  decide +kernel
def t28232 : CertTree := (.dual 10000 [(122,p 0x2e51cc44d1883122082),(488,p 0x2241cc3cd1883122082),(488,p 0x2241cc3cd10830e1882),(487,p 0x2241cc34d10830e1882),(610,p 0x2239cc34910830e1882)] [])
theorem t28232_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,0,2,8,4,3] [] [] t28232 = true := by
  decide +kernel
def t28231 : CertTree := (.branch false t53226 [(1,t53227),(3,t53228),(4,t53229),(8,t53230)])
theorem t28231_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,8,2,0,4,3] [] [] t28231 = true := by
  dsimp only [t28231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53226_ok,t53227_ok,t53228_ok,t53229_ok,t53230_ok]
  decide +kernel
def t28230 : CertTree := (.branch false t53221 [(1,t53222),(3,t53223),(6,t53224),(8,t53225)])
theorem t28230_ok : checkTreeNode 12 85 9 [1,0,6,0,8,5,0,2,0,4,3] [] [] t28230 = true := by
  dsimp only [t28230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53221_ok,t53222_ok,t53223_ok,t53224_ok,t53225_ok]
  decide +kernel
def t28229 : CertTree := (.branch false t53216 [(1,t53217),(4,t53218),(6,t53219),(8,t53220)])
theorem t28229_ok : checkTreeNode 12 85 9 [1,0,6,8,0,5,0,2,0,4,3] [] [] t28229 = true := by
  dsimp only [t28229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53216_ok,t53217_ok,t53218_ok,t53219_ok,t53220_ok]
  decide +kernel
def t28228 : CertTree := (.advance 0 2 t53215)
theorem t28228_ok : checkTreeNode 12 85 9 [1,8,6,0,0,5,0,2,0,4,3] [] [] t28228 = true := by
  dsimp only [t28228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53215_ok]
  decide +kernel
def t28227 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t28227_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,0,2,0,4,3] [8] [] t28227 = true := by
  decide +kernel
def t14267 : CertTree := (.branch false t28251 [(2,t28252),(3,t28253),(5,t28254),(6,t28255),(7,t28256)])
theorem t14267_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,0,2,7,6] [] [] t14267 = true := by
  dsimp only [t14267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28251_ok,t28252_ok,t28253_ok,t28254_ok,t28255_ok,t28256_ok]
  decide +kernel
def t14266 : CertTree := (.dual 13 [(1,p 0x2e5a922d482e992628f34518828c2),(1,p 0x2e5a9229481e68c628b1c318818c2)] [])
theorem t14266_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,7,2,0,6] [] [] t14266 = true := by
  decide +kernel
def t14265 : CertTree := (.branch false t28245 [(2,t28246),(3,t28247),(5,t28248),(7,t28249),(9,t28250)])
theorem t14265_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,7,0,2,0,6] [] [] t14265 = true := by
  dsimp only [t14265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28245_ok,t28246_ok,t28247_ok,t28248_ok,t28249_ok,t28250_ok]
  decide +kernel
def t14264 : CertTree := (.dual 10003 [(667,p 0x2e5a925d728e612728f34618830c2),(666,p 0x172d492678e730b1c318818c2)] [])
theorem t14264_ok : checkTreeNode 12 85 8 [1,3,0,0,5,7,0,0,2,0,6] [] [] t14264 = true := by
  decide +kernel
def t14263 : CertTree := (.dual 9 [(1,p 0x2e5a925d54c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t14263_ok : checkTreeNode 12 85 8 [1,3,0,7,5,0,0,0,2,0,6] [] [] t14263 = true := by
  decide +kernel
def t14262 : CertTree := (.dual 10000 [(381,p 0x2e5a925d54c931468c41852082902),(476,p 0x2e5a925533c731468a41852082902),(381,p 0xb96a4954cf1cc5162106),(762,p 0x2e5a924cf3c63142108)] [])
theorem t14262_ok : checkTreeNode 12 85 8 [1,3,7,0,5,0,0,0,2,0,6] [] [] t14262 = true := by
  decide +kernel
def t14261 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t14261_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,0,2,0,6] [7] [] t14261 = true := by
  decide +kernel
def t14260 : CertTree := (.branch false t28239 [(1,t28240),(2,t28241),(3,t28242),(6,t28243),(8,t28244)])
theorem t14260_ok : checkTreeNode 12 85 8 [1,0,0,0,6,5,0,2,0,4,3] [] [] t14260 = true := by
  dsimp only [t14260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28239_ok,t28240_ok,t28241_ok,t28242_ok,t28243_ok,t28244_ok]
  decide +kernel
def t14259 : CertTree := (.branch false t28233 [(1,t28234),(2,t28235),(4,t28236),(6,t28237),(8,t28238)])
theorem t14259_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,0,2,0,4,3] [] [] t14259 = true := by
  dsimp only [t14259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28233_ok,t28234_ok,t28235_ok,t28236_ok,t28237_ok,t28238_ok]
  decide +kernel
def t14258 : CertTree := (.branch false t28227 [(1,t28228),(3,t28229),(4,t28230),(6,t28231),(8,t28232)])
theorem t14258_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,0,2,0,4,3] [] [] t14258 = true := by
  dsimp only [t14258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28227_ok,t28228_ok,t28229_ok,t28230_ok,t28231_ok,t28232_ok]
  decide +kernel
def t6570 : CertTree := (.branch false t14261 [(2,t14262),(3,t14263),(5,t14264),(6,t14265),(7,t14266),(9,t14267)])
theorem t6570_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,0,0,2,0,6] [] [] t6570 = true := by
  dsimp only [t6570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14261_ok,t14262_ok,t14263_ok,t14264_ok,t14265_ok,t14266_ok,t14267_ok]
  decide +kernel
def t6569 : CertTree := (.dual 13 [(1,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a499e78c628b1c318818c2)] [])
theorem t6569_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,0,0,2,6,0] [] [] t6569 = true := by
  decide +kernel
def t6568 : CertTree := (.dual 48 [(2,p 0xbae5a922d482e990628f34518828c2),(1,p 0xbae5a922d482688e628d2c418820c2),(2,p 0xbae5a922d482288e628d24418820c2),(3,p 0x5d72d492278c628b1c318818c2),(1,p 0x2e5a943c63182108),(15,p 0x5ad6)] [])
theorem t6568_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,0,6,2,0,0] [] [] t6568 = true := by
  decide +kernel
def t6567 : CertTree := (.dual 10000 [(833,p 0xbae5a925ca41c98e628f2c518828c2),(278,p 0xbae5a9254941c78e628b1c318818c2),(556,p 0x2eb96a48942078e628b1c318818c2),(555,p 0x2e5294)] [])
theorem t6567_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,6,0,2,0,0] [] [] t6567 = true := by
  decide +kernel
def t6566 : CertTree := (.dual 9998 [(769,p 0xbae5a925d724e610728f34518828c2),(769,p 0x5d72d492678e730b1c318818c2),(770,p 0x2e5294)] [])
theorem t6566_ok : checkTreeNode 12 85 7 [1,3,0,0,5,6,0,0,2,0,0] [] [] t6566 = true := by
  decide +kernel
def t6565 : CertTree := (.dual 8 [(1,p 0xbae5a925d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t6565_ok : checkTreeNode 12 85 7 [1,3,0,6,5,0,0,0,2,0,0] [] [] t6565 = true := by
  decide +kernel
def t6564 : CertTree := (.dual 10003 [(93,p 0xbae5a925d74c931478c41852082902),(561,p 0xbae5a925d74c831478c41852082902),(94,p 0xbae5a925d74c831478a41852082902),(327,p 0xbae5a924cf3c73142908),(514,p 0xbae5a924cf3463142908),(93,p 0x2eb96a48f3463142908),(94,p 0x175ca52439ce),(3271,p 0x5ad6)] [])
theorem t6564_ok : checkTreeNode 12 85 7 [1,3,6,0,5,0,0,0,2,0,0] [] [] t6564 = true := by
  decide +kernel
def t6563 : CertTree := (.dual 48 [(2,p 0x175cb524bae990628f34518828c2),(1,p 0x175cb524ba688e628d2c418820c2),(2,p 0x175cb524ba288e628d24418820c2),(3,p 0x175cb5248a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t6563_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,0,0,2,0,0] [6] [] t6563 = true := by
  decide +kernel
def t6562 : CertTree := (.dual 48 [(2,p 0x5c939889e6962882),(1,p 0x4c839879a5922082),(2,p 0x44839879a4922082),(3,p 0x44739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6562_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,0,2,6,4,3] [] [] t6562 = true := by
  decide +kernel
def t6561 : CertTree := (.dual 9998 [(833,p 0x172d2816938b49889e6922082),(2500,p 0x59238a1082)] [])
theorem t6561_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,6,2,0,4,3] [] [] t6561 = true := by
  decide +kernel
def t6560 : CertTree := (.advance 9 11 t14260)
theorem t6560_ok : checkTreeNode 12 85 7 [1,0,0,0,6,5,0,2,0,4,3] [] [] t6560 = true := by
  dsimp only [t6560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14260_ok]
  decide +kernel
def t6559 : CertTree := (.advance 9 11 t14259)
theorem t6559_ok : checkTreeNode 12 85 7 [1,0,0,6,0,5,0,2,0,4,3] [] [] t6559 = true := by
  dsimp only [t6559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14259_ok]
  decide +kernel
def t6558 : CertTree := (.advance 9 11 t14258)
theorem t6558_ok : checkTreeNode 12 85 7 [1,0,6,0,0,5,0,2,0,4,3] [] [] t6558 = true := by
  dsimp only [t6558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14258_ok]
  decide +kernel
def t6557 : CertTree := (.conflictDup 0 2 9 11)
theorem t6557_ok : checkTreeNode 12 85 7 [1,6,0,0,0,5,0,2,0,4,3] [] [] t6557 = true := by
  decide +kernel
def t6556 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6556_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,0,2,0,4,3] [6] [] t6556 = true := by
  decide +kernel
def t2467 : CertTree := (.branch false t6563 [(2,t6564),(3,t6565),(5,t6566),(6,t6567),(7,t6568),(9,t6569),(10,t6570)])
theorem t2467_ok : checkTreeNode 12 85 6 [1,3,0,0,5,0,0,0,2,0,0] [] [] t2467 = true := by
  dsimp only [t2467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6563_ok,t6564_ok,t6565_ok,t6566_ok,t6567_ok,t6568_ok,t6569_ok,t6570_ok]
  decide +kernel
def t2466 : CertTree := (.dual 9 [(1,p 0x175cb524baa99e39482c518828c2),(1,p 0x5ca528318c),(1,p 0x2e5294)] [])
theorem t2466_ok : checkTreeNode 12 85 6 [1,3,0,5,0,0,0,0,2,0,0] [] [] t2466 = true := by
  decide +kernel
def t2465 : CertTree := (.dual 10001 [(417,p 0x175cb524bae9a278c41852082902),(416,p 0x175cb524ba689e68a41842082102),(417,p 0x175cb5249a279e58841842082102),(417,p 0x175cb52499e79a2108),(416,p 0x5d529492279a294a)] [])
theorem t2465_ok : checkTreeNode 12 85 6 [1,3,5,0,0,0,0,0,2,0,0] [] [] t2465 = true := by
  decide +kernel
def t2464 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d344f34518828c2),(1,p 0x2eb96a4974d13cd2c418820c2),(2,p 0x2eb96a4974513cd24418820c2),(3,p 0x2eb96a49144f34b1c318818c2),(1,p 0x5cb52889e6962108),(15,p 0x5ad6)] [])
theorem t2464_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,0,0,2,0,0] [5] [] t2464 = true := by
  decide +kernel
def t2463 : CertTree := (.conflictDup 7 9 9 11)
theorem t2463_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,2,5,4,3] [] [] t2463 = true := by
  decide +kernel
def t2462 : CertTree := (.conflictDup 6 8 9 11)
theorem t2462_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,5,2,0,4,3] [] [] t2462 = true := by
  decide +kernel
def t2461 : CertTree := (.branch false t6556 [(1,t6557),(2,t6558),(3,t6559),(4,t6560),(6,t6561),(8,t6562)])
theorem t2461_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,0,2,0,4,3] [] [] t2461 = true := by
  dsimp only [t2461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6556_ok,t6557_ok,t6558_ok,t6559_ok,t6560_ok,t6561_ok,t6562_ok]
  decide +kernel
end Pure12L85
