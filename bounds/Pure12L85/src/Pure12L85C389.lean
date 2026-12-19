import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t179700 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t179700_ok : checkTreeNode 12 85 13 [2,1,0,9,5,0,8,12,7,4,6] [] [] t179700 = true := by
  decide +kernel
def t179699 : CertTree := (.conflictDup 4 6 8 11)
theorem t179699_ok : checkTreeNode 12 85 13 [2,1,0,9,5,12,8,0,7,4,6] [] [] t179699 = true := by
  decide +kernel
def t179698 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t179698_ok : checkTreeNode 12 85 13 [2,1,12,9,5,0,8,0,7,4,6] [] [] t179698 = true := by
  decide +kernel
def t179697 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t179697_ok : checkTreeNode 12 85 13 [2,1,0,9,5,0,8,0,7,4,6] [12] [] t179697 = true := by
  decide +kernel
def t147408 : CertTree := (.branch false t179697 [(2,t179698),(5,t179699),(7,t179700)])
theorem t147408_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,8,0,7,4,6] [] [] t147408 = true := by
  dsimp only [t147408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179697_ok,t179698_ok,t179699_ok,t179700_ok]
  decide +kernel
def t147407 : CertTree := (.conflictDup 6 8 8 10)
theorem t147407_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,8,7,11,4,6] [] [] t147407 = true := by
  decide +kernel
def t147406 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147406_ok : checkTreeNode 12 85 12 [2,1,0,11,5,9,8,7,0,4,6] [] [] t147406 = true := by
  decide +kernel
def t147405 : CertTree := (.conflictDup 0 3 4 6)
theorem t147405_ok : checkTreeNode 12 85 12 [2,1,11,0,5,9,8,7,0,4,6] [] [] t147405 = true := by
  decide +kernel
def t147404 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147404_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,8,7,0,4,6] [11] [] t147404 = true := by
  decide +kernel
def t147403 : CertTree := (.conflictDup 4 7 7 10)
theorem t147403_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,9,7,11,4,6] [] [] t147403 = true := by
  decide +kernel
def t147402 : CertTree := (.conflictDup 3 5 6 8)
theorem t147402_ok : checkTreeNode 12 85 12 [2,1,0,11,5,8,9,7,0,4,6] [] [] t147402 = true := by
  decide +kernel
def t147401 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t147401_ok : checkTreeNode 12 85 12 [2,1,11,0,5,8,9,7,0,4,6] [] [] t147401 = true := by
  decide +kernel
def t147400 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147400_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,9,7,0,4,6] [11] [] t147400 = true := by
  decide +kernel
def t147399 : CertTree := (.conflictDup 3 6 7 10)
theorem t147399_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,0,7,11,4,6] [] [] t147399 = true := by
  decide +kernel
def t147398 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t147398_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,11,7,0,4,6] [] [] t147398 = true := by
  decide +kernel
def t147397 : CertTree := (.conflictDup 0 3 3 5)
theorem t147397_ok : checkTreeNode 12 85 12 [2,1,11,9,5,8,0,7,0,4,6] [] [] t147397 = true := by
  decide +kernel
def t147396 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147396_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,0,7,0,4,6] [11] [] t147396 = true := by
  decide +kernel
def t147395 : CertTree := (.conflictDup 6 8 8 11)
theorem t147395_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,7,11,8,4,6] [] [] t147395 = true := by
  decide +kernel
def t147394 : CertTree := (.conflictDup 5 7 8 11)
theorem t147394_ok : checkTreeNode 12 85 12 [2,1,0,9,5,11,7,0,8,4,6] [] [] t147394 = true := by
  decide +kernel
def t147393 : CertTree := (.conflictDup 1 3 8 10)
theorem t147393_ok : checkTreeNode 12 85 12 [2,1,11,9,5,0,7,0,8,4,6] [] [] t147393 = true := by
  decide +kernel
def t147392 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147392_ok : checkTreeNode 12 85 12 [2,1,0,9,5,0,7,0,8,4,6] [11] [] t147392 = true := by
  decide +kernel
def t147391 : CertTree := (.conflictDup 4 7 8 11)
theorem t147391_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,7,8,11,4,6] [] [] t147391 = true := by
  decide +kernel
def t147390 : CertTree := (.conflictDup 3 5 5 7)
theorem t147390_ok : checkTreeNode 12 85 12 [2,1,0,11,5,9,7,8,0,4,6] [] [] t147390 = true := by
  decide +kernel
def t147389 : CertTree := (.conflictDup 0 3 4 6)
theorem t147389_ok : checkTreeNode 12 85 12 [2,1,11,0,5,9,7,8,0,4,6] [] [] t147389 = true := by
  decide +kernel
def t147388 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147388_ok : checkTreeNode 12 85 12 [2,1,0,0,5,9,7,8,0,4,6] [11] [] t147388 = true := by
  decide +kernel
def t147387 : CertTree := (.conflictDup 5 7 8 10)
theorem t147387_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,7,9,11,4,6] [] [] t147387 = true := by
  decide +kernel
def t147386 : CertTree := (.conflictDup 3 5 6 8)
theorem t147386_ok : checkTreeNode 12 85 12 [2,1,0,11,5,8,7,9,0,4,6] [] [] t147386 = true := by
  decide +kernel
def t147385 : CertTree := (.dual 10000 [(3333,p 0xb4a42908),(3334,p 0x2108)] [])
theorem t147385_ok : checkTreeNode 12 85 12 [2,1,11,0,5,8,7,9,0,4,6] [] [] t147385 = true := by
  decide +kernel
def t147384 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147384_ok : checkTreeNode 12 85 12 [2,1,0,0,5,8,7,9,0,4,6] [11] [] t147384 = true := by
  decide +kernel
def t147383 : CertTree := (.conflictDup 5 7 8 10)
theorem t147383_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,7,0,11,4,6] [] [] t147383 = true := by
  decide +kernel
def t147382 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t147382_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,7,11,0,4,6] [] [] t147382 = true := by
  decide +kernel
def t147381 : CertTree := (.conflictDup 2 4 4 7)
theorem t147381_ok : checkTreeNode 12 85 12 [2,1,11,9,5,8,7,0,0,4,6] [] [] t147381 = true := by
  decide +kernel
def t147380 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147380_ok : checkTreeNode 12 85 12 [2,1,0,9,5,8,7,0,0,4,6] [11] [] t147380 = true := by
  decide +kernel
def t147379 : CertTree := (.conflictDup 4 7 8 11)
theorem t147379_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,9,8,11,4,6] [] [] t147379 = true := by
  decide +kernel
def t147378 : CertTree := (.conflictDup 3 5 5 7)
theorem t147378_ok : checkTreeNode 12 85 12 [2,1,0,11,5,7,9,8,0,4,6] [] [] t147378 = true := by
  decide +kernel
def t147377 : CertTree := (.conflictDup 1 3 4 6)
theorem t147377_ok : checkTreeNode 12 85 12 [2,1,11,0,5,7,9,8,0,4,6] [] [] t147377 = true := by
  decide +kernel
def t147376 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147376_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,9,8,0,4,6] [11] [] t147376 = true := by
  decide +kernel
def t147375 : CertTree := (.conflictDup 3 6 8 11)
theorem t147375_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,0,8,11,4,6] [] [] t147375 = true := by
  decide +kernel
def t147374 : CertTree := (.dual 12 [(1,p 0xb96940b49c524c34618830c2)] [])
theorem t147374_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,11,8,0,4,6] [] [] t147374 = true := by
  decide +kernel
def t147373 : CertTree := (.conflictDup 1 3 4 6)
theorem t147373_ok : checkTreeNode 12 85 12 [2,1,11,9,5,7,0,8,0,4,6] [] [] t147373 = true := by
  decide +kernel
def t147372 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147372_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,0,8,0,4,6] [11] [] t147372 = true := by
  decide +kernel
def t147371 : CertTree := (.conflictDup 5 7 8 10)
theorem t147371_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,8,9,11,4,6] [] [] t147371 = true := by
  decide +kernel
def t147370 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t147370_ok : checkTreeNode 12 85 12 [2,1,0,11,5,7,8,9,0,4,6] [] [] t147370 = true := by
  decide +kernel
def t147369 : CertTree := (.conflictDup 1 3 4 6)
theorem t147369_ok : checkTreeNode 12 85 12 [2,1,11,0,5,7,8,9,0,4,6] [] [] t147369 = true := by
  decide +kernel
def t147368 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147368_ok : checkTreeNode 12 85 12 [2,1,0,0,5,7,8,9,0,4,6] [11] [] t147368 = true := by
  decide +kernel
def t147367 : CertTree := (.conflictDup 3 6 8 11)
theorem t147367_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,8,0,11,4,6] [] [] t147367 = true := by
  decide +kernel
def t147366 : CertTree := (.dual 12 [(1,p 0xb96940b49c524c34618830c2)] [])
theorem t147366_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,8,11,0,4,6] [] [] t147366 = true := by
  decide +kernel
def t147365 : CertTree := (.conflictDup 2 4 4 7)
theorem t147365_ok : checkTreeNode 12 85 12 [2,1,11,9,5,7,8,0,0,4,6] [] [] t147365 = true := by
  decide +kernel
def t147364 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147364_ok : checkTreeNode 12 85 12 [2,1,0,9,5,7,8,0,0,4,6] [11] [] t147364 = true := by
  decide +kernel
def t108112 : CertTree := (.advance 8 10 t147408)
theorem t108112_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,8,0,7,4,6] [] [] t108112 = true := by
  dsimp only [t108112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147408_ok]
  decide +kernel
def t108111 : CertTree := (.branch false t147404 [(2,t147405),(3,t147406),(8,t147407)])
theorem t108111_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,8,7,0,4,6] [] [] t108111 = true := by
  dsimp only [t108111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147404_ok,t147405_ok,t147406_ok,t147407_ok]
  decide +kernel
def t108110 : CertTree := (.branch false t147400 [(2,t147401),(3,t147402),(8,t147403)])
theorem t108110_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,9,7,0,4,6] [] [] t108110 = true := by
  dsimp only [t108110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147400_ok,t147401_ok,t147402_ok,t147403_ok]
  decide +kernel
def t108109 : CertTree := (.branch false t147396 [(2,t147397),(6,t147398),(8,t147399)])
theorem t108109_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,0,7,0,4,6] [] [] t108109 = true := by
  dsimp only [t108109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147396_ok,t147397_ok,t147398_ok,t147399_ok]
  decide +kernel
def t108108 : CertTree := (.branch false t147392 [(2,t147393),(5,t147394),(7,t147395)])
theorem t108108_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,7,0,8,4,6] [] [] t108108 = true := by
  dsimp only [t108108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147392_ok,t147393_ok,t147394_ok,t147395_ok]
  decide +kernel
def t108107 : CertTree := (.branch false t147388 [(2,t147389),(3,t147390),(8,t147391)])
theorem t108107_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,7,8,0,4,6] [] [] t108107 = true := by
  dsimp only [t108107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147388_ok,t147389_ok,t147390_ok,t147391_ok]
  decide +kernel
def t108106 : CertTree := (.branch false t147384 [(2,t147385),(3,t147386),(8,t147387)])
theorem t108106_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,7,9,0,4,6] [] [] t108106 = true := by
  dsimp only [t108106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147384_ok,t147385_ok,t147386_ok,t147387_ok]
  decide +kernel
def t108105 : CertTree := (.branch false t147380 [(2,t147381),(7,t147382),(8,t147383)])
theorem t108105_ok : checkTreeNode 12 85 11 [2,1,0,9,5,8,7,0,0,4,6] [] [] t108105 = true := by
  dsimp only [t108105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147380_ok,t147381_ok,t147382_ok,t147383_ok]
  decide +kernel
def t108104 : CertTree := (.branch false t147376 [(2,t147377),(3,t147378),(8,t147379)])
theorem t108104_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,9,8,0,4,6] [] [] t108104 = true := by
  dsimp only [t108104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147376_ok,t147377_ok,t147378_ok,t147379_ok]
  decide +kernel
def t108103 : CertTree := (.branch false t147372 [(2,t147373),(6,t147374),(8,t147375)])
theorem t108103_ok : checkTreeNode 12 85 11 [2,1,0,9,5,7,0,8,0,4,6] [] [] t108103 = true := by
  dsimp only [t108103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147372_ok,t147373_ok,t147374_ok,t147375_ok]
  decide +kernel
def t108102 : CertTree := (.branch false t147368 [(2,t147369),(3,t147370),(8,t147371)])
theorem t108102_ok : checkTreeNode 12 85 11 [2,1,0,0,5,7,8,9,0,4,6] [] [] t108102 = true := by
  dsimp only [t108102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147368_ok,t147369_ok,t147370_ok,t147371_ok]
  decide +kernel
def t108101 : CertTree := (.branch false t147364 [(2,t147365),(7,t147366),(8,t147367)])
theorem t108101_ok : checkTreeNode 12 85 11 [2,1,0,9,5,7,8,0,0,4,6] [] [] t108101 = true := by
  dsimp only [t108101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147364_ok,t147365_ok,t147366_ok,t147367_ok]
  decide +kernel
def t70215 : CertTree := (.conflictDup 6 8 8 11)
theorem t70215_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,9,7,4,6] [] [] t70215 = true := by
  decide +kernel
def t70214 : CertTree := (.conflictDup 5 7 8 11)
theorem t70214_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,8,0,7,4,6] [] [] t70214 = true := by
  decide +kernel
def t70213 : CertTree := (.advance 9 11 t108112)
theorem t70213_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,8,0,7,4,6] [] [] t70213 = true := by
  dsimp only [t70213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108112_ok]
  decide +kernel
def t70212 : CertTree := (.conflictDup 1 3 9 11)
theorem t70212_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,8,0,7,4,6] [] [] t70212 = true := by
  decide +kernel
def t70211 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t70211_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,0,7,4,6] [9] [] t70211 = true := by
  decide +kernel
def t70210 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70210_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,7,9,4,6] [] [] t70210 = true := by
  decide +kernel
def t70209 : CertTree := (.advance 9 11 t108111)
theorem t70209_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,8,7,0,4,6] [] [] t70209 = true := by
  dsimp only [t70209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108111_ok]
  decide +kernel
def t70208 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70208_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,8,7,0,4,6] [] [] t70208 = true := by
  decide +kernel
def t70207 : CertTree := (.conflictDup 1 3 9 11)
theorem t70207_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,8,7,0,4,6] [] [] t70207 = true := by
  decide +kernel
def t70206 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70206_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,7,0,4,6] [9] [] t70206 = true := by
  decide +kernel
def t70205 : CertTree := (.conflictDup 4 6 8 10)
theorem t70205_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,0,7,9,4,6] [] [] t70205 = true := by
  decide +kernel
def t70204 : CertTree := (.advance 9 11 t108110)
theorem t70204_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,9,7,0,4,6] [] [] t70204 = true := by
  dsimp only [t70204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108110_ok]
  decide +kernel
def t70203 : CertTree := (.advance 9 11 t108109)
theorem t70203_ok : checkTreeNode 12 85 10 [2,1,0,9,5,8,0,7,0,4,6] [] [] t70203 = true := by
  dsimp only [t70203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108109_ok]
  decide +kernel
def t70202 : CertTree := (.conflictDup 1 3 9 11)
theorem t70202_ok : checkTreeNode 12 85 10 [2,1,9,0,5,8,0,7,0,4,6] [] [] t70202 = true := by
  decide +kernel
def t70201 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t70201_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,0,7,0,4,6] [9] [] t70201 = true := by
  decide +kernel
def t70200 : CertTree := (.dual 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] [])
theorem t70200_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,9,8,4,6] [] [] t70200 = true := by
  decide +kernel
def t70199 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t70199_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,7,0,8,4,6] [] [] t70199 = true := by
  decide +kernel
def t70198 : CertTree := (.advance 9 11 t108108)
theorem t70198_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,7,0,8,4,6] [] [] t70198 = true := by
  dsimp only [t70198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108108_ok]
  decide +kernel
def t70197 : CertTree := (.conflictDup 1 3 9 11)
theorem t70197_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,7,0,8,4,6] [] [] t70197 = true := by
  decide +kernel
def t70196 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t70196_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,0,8,4,6] [9] [] t70196 = true := by
  decide +kernel
def t70195 : CertTree := (.dual 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] [])
theorem t70195_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,8,9,4,6] [] [] t70195 = true := by
  decide +kernel
def t70194 : CertTree := (.advance 9 11 t108107)
theorem t70194_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,7,8,0,4,6] [] [] t70194 = true := by
  dsimp only [t70194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108107_ok]
  decide +kernel
def t70193 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70193_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,7,8,0,4,6] [] [] t70193 = true := by
  decide +kernel
def t70192 : CertTree := (.conflictDup 1 3 9 11)
theorem t70192_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,7,8,0,4,6] [] [] t70192 = true := by
  decide +kernel
def t70191 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70191_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,7,8,0,4,6] [9] [] t70191 = true := by
  decide +kernel
def t70190 : CertTree := (.conflictDup 4 6 8 10)
theorem t70190_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,7,0,9,4,6] [] [] t70190 = true := by
  decide +kernel
def t70189 : CertTree := (.advance 9 11 t108106)
theorem t70189_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,7,9,0,4,6] [] [] t70189 = true := by
  dsimp only [t70189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108106_ok]
  decide +kernel
def t70188 : CertTree := (.advance 9 11 t108105)
theorem t70188_ok : checkTreeNode 12 85 10 [2,1,0,9,5,8,7,0,0,4,6] [] [] t70188 = true := by
  dsimp only [t70188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108105_ok]
  decide +kernel
def t70187 : CertTree := (.conflictDup 1 3 9 11)
theorem t70187_ok : checkTreeNode 12 85 10 [2,1,9,0,5,8,7,0,0,4,6] [] [] t70187 = true := by
  decide +kernel
def t70186 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t70186_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,7,0,0,4,6] [9] [] t70186 = true := by
  decide +kernel
def t70185 : CertTree := (.dual 3 [(1,p 0x88e730d1c318818c2)] [])
theorem t70185_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,8,9,4,6] [] [] t70185 = true := by
  decide +kernel
def t70184 : CertTree := (.advance 9 11 t108104)
theorem t70184_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,9,8,0,4,6] [] [] t70184 = true := by
  dsimp only [t70184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108104_ok]
  decide +kernel
def t70183 : CertTree := (.advance 9 11 t108103)
theorem t70183_ok : checkTreeNode 12 85 10 [2,1,0,9,5,7,0,8,0,4,6] [] [] t70183 = true := by
  dsimp only [t70183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108103_ok]
  decide +kernel
def t70182 : CertTree := (.conflictDup 1 3 9 11)
theorem t70182_ok : checkTreeNode 12 85 10 [2,1,9,0,5,7,0,8,0,4,6] [] [] t70182 = true := by
  decide +kernel
def t70181 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t70181_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,0,8,0,4,6] [9] [] t70181 = true := by
  decide +kernel
def t70180 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t70180_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,8,0,9,4,6] [] [] t70180 = true := by
  decide +kernel
def t70179 : CertTree := (.advance 9 11 t108102)
theorem t70179_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,8,9,0,4,6] [] [] t70179 = true := by
  dsimp only [t70179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108102_ok]
  decide +kernel
def t70178 : CertTree := (.advance 9 11 t108101)
theorem t70178_ok : checkTreeNode 12 85 10 [2,1,0,9,5,7,8,0,0,4,6] [] [] t70178 = true := by
  dsimp only [t70178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108101_ok]
  decide +kernel
def t70177 : CertTree := (.conflictDup 1 3 9 11)
theorem t70177_ok : checkTreeNode 12 85 10 [2,1,9,0,5,7,8,0,0,4,6] [] [] t70177 = true := by
  decide +kernel
def t70176 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t70176_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,8,0,0,4,6] [9] [] t70176 = true := by
  decide +kernel
def t37659 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37659_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,8,7,4,6] [] [] t37659 = true := by
  decide +kernel
def t37658 : CertTree := (.branch false t70211 [(2,t70212),(3,t70213),(5,t70214),(7,t70215)])
theorem t37658_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,0,7,4,6] [] [] t37658 = true := by
  dsimp only [t37658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70211_ok,t70212_ok,t70213_ok,t70214_ok,t70215_ok]
  decide +kernel
def t37657 : CertTree := (.dual 10000 [(1111,p 0x2a88e730d1c318818c2),(1111,p 0x2678e730b1c318818c2),(1111,p 0x2278e730b1c318818c2),(2223,p 0x44739c2108)] [])
theorem t37657_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,0,7,4,6] [] [] t37657 = true := by
  decide +kernel
def t37656 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t37656_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,0,7,4,6] [] [] t37656 = true := by
  decide +kernel
def t37655 : CertTree := (.conflictDup 0 3 8 10)
theorem t37655_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,0,7,4,6] [] [] t37655 = true := by
  decide +kernel
def t37654 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37654_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,0,7,4,6] [8] [] t37654 = true := by
  decide +kernel
def t37653 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37653_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,7,8,4,6] [] [] t37653 = true := by
  decide +kernel
def t37652 : CertTree := (.branch false t70206 [(2,t70207),(3,t70208),(5,t70209),(8,t70210)])
theorem t37652_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,7,0,4,6] [] [] t37652 = true := by
  dsimp only [t37652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70206_ok,t70207_ok,t70208_ok,t70209_ok,t70210_ok]
  decide +kernel
def t37651 : CertTree := (.branch false t70201 [(2,t70202),(3,t70203),(6,t70204),(8,t70205)])
theorem t37651_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,7,0,4,6] [] [] t37651 = true := by
  dsimp only [t37651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70201_ok,t70202_ok,t70203_ok,t70204_ok,t70205_ok]
  decide +kernel
def t37650 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t37650_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,7,0,4,6] [] [] t37650 = true := by
  decide +kernel
def t37649 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x25291e318c)] [])
theorem t37649_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,7,0,4,6] [] [] t37649 = true := by
  decide +kernel
def t37648 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37648_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,7,0,4,6] [8] [] t37648 = true := by
  decide +kernel
def t37647 : CertTree := (.branch false t70196 [(2,t70197),(3,t70198),(5,t70199),(7,t70200)])
theorem t37647_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,0,8,4,6] [] [] t37647 = true := by
  dsimp only [t37647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70196_ok,t70197_ok,t70198_ok,t70199_ok,t70200_ok]
  decide +kernel
def t37646 : CertTree := (.branch false t70191 [(2,t70192),(3,t70193),(5,t70194),(8,t70195)])
theorem t37646_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,8,0,4,6] [] [] t37646 = true := by
  dsimp only [t37646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70191_ok,t70192_ok,t70193_ok,t70194_ok,t70195_ok]
  decide +kernel
def t37645 : CertTree := (.branch false t70186 [(2,t70187),(3,t70188),(7,t70189),(8,t70190)])
theorem t37645_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,7,0,0,4,6] [] [] t37645 = true := by
  dsimp only [t37645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70186_ok,t70187_ok,t70188_ok,t70189_ok,t70190_ok]
  decide +kernel
def t37644 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t37644_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,7,0,0,4,6] [] [] t37644 = true := by
  decide +kernel
def t37643 : CertTree := (.dual 10003 [(455,p 0xbaa420e3c731468a41852082902),(1818,p 0xba2420e3c63142908),(2272,p 0x99084063182108),(2273,p 0x4210)] [])
theorem t37643_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,7,0,0,4,6] [] [] t37643 = true := by
  decide +kernel
def t37642 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37642_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,7,0,0,4,6] [8] [] t37642 = true := by
  decide +kernel
def t37641 : CertTree := (.conflictDup 4 6 8 10)
theorem t37641_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,0,8,4,6] [] [] t37641 = true := by
  decide +kernel
def t37640 : CertTree := (.branch false t70181 [(2,t70182),(3,t70183),(6,t70184),(8,t70185)])
theorem t37640_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,8,0,4,6] [] [] t37640 = true := by
  dsimp only [t37640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70181_ok,t70182_ok,t70183_ok,t70184_ok,t70185_ok]
  decide +kernel
def t37639 : CertTree := (.branch false t70176 [(2,t70177),(3,t70178),(7,t70179),(8,t70180)])
theorem t37639_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,8,0,0,4,6] [] [] t37639 = true := by
  dsimp only [t37639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70176_ok,t70177_ok,t70178_ok,t70179_ok,t70180_ok]
  decide +kernel
def t37638 : CertTree := (.dual 11 [(1,p 0xbaea90730839439c834618828c2),(1,p 0xaa239ce),(1,p 0x9a239ce)] [])
theorem t37638_ok : checkTreeNode 12 85 9 [2,1,0,8,5,7,0,0,0,4,6] [] [] t37638 = true := by
  decide +kernel
def t37637 : CertTree := (.dual 10000 [(526,p 0xbaa890730739468c41862083102),(3685,p 0x5513c73982108)] [])
theorem t37637_ok : checkTreeNode 12 85 9 [2,1,8,0,5,7,0,0,0,4,6] [] [] t37637 = true := by
  decide +kernel
def t37636 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t37636_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,0,0,0,4,6] [8] [] t37636 = true := by
  decide +kernel
def t37635 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37635_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,8,6,4,7] [] [] t37635 = true := by
  decide +kernel
def t37634 : CertTree := (.dual 10000 [(267,p 0x5cb41c990628f2c518828c2),(533,p 0x5ca41c88e628f2c518828c2),(933,p 0x4c841c78e628b1c318818c2),(134,p 0x63182108)] [])
theorem t37634_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,0,6,4,7] [] [] t37634 = true := by
  decide +kernel
def t37633 : CertTree := (.dual 10000 [(1111,p 0x2a88e730d1c318818c2),(1111,p 0x2678e730b1c318818c2),(1111,p 0x2278e730b1c318818c2),(2223,p 0x44739c2108)] [])
theorem t37633_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,0,6,4,7] [] [] t37633 = true := by
  decide +kernel
def t37632 : CertTree := (.dual 9 [(1,p 0x5d33c731439882c518828c2),(3,p 0x89e318c)] [])
theorem t37632_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,0,6,4,7] [] [] t37632 = true := by
  decide +kernel
def t37631 : CertTree := (.conflictDup 0 3 9 11)
theorem t37631_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,0,6,4,7] [] [] t37631 = true := by
  decide +kernel
def t37630 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37630_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,0,6,4,7] [8] [] t37630 = true := by
  decide +kernel
def t18937 : CertTree := (.branch false t37654 [(2,t37655),(3,t37656),(5,t37657),(6,t37658),(7,t37659)])
theorem t18937_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,7,4,6] [] [] t18937 = true := by
  dsimp only [t18937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37654_ok,t37655_ok,t37656_ok,t37657_ok,t37658_ok,t37659_ok]
  decide +kernel
def t18936 : CertTree := (.branch false t37648 [(2,t37649),(3,t37650),(5,t37651),(6,t37652),(8,t37653)])
theorem t18936_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,7,0,4,6] [] [] t18936 = true := by
  dsimp only [t18936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37648_ok,t37649_ok,t37650_ok,t37651_ok,t37652_ok,t37653_ok]
  decide +kernel
def t18935 : CertTree := (.branch false t37642 [(2,t37643),(3,t37644),(5,t37645),(7,t37646),(8,t37647)])
theorem t18935_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,7,0,0,4,6] [] [] t18935 = true := by
  dsimp only [t18935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37642_ok,t37643_ok,t37644_ok,t37645_ok,t37646_ok,t37647_ok]
  decide +kernel
def t18934 : CertTree := (.branch false t37636 [(2,t37637),(3,t37638),(6,t37639),(7,t37640),(8,t37641)])
theorem t18934_ok : checkTreeNode 12 85 8 [2,1,0,0,5,7,0,0,0,4,6] [] [] t18934 = true := by
  dsimp only [t18934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37636_ok,t37637_ok,t37638_ok,t37639_ok,t37640_ok,t37641_ok]
  decide +kernel
def t18933 : CertTree := (.dual 10000 [(741,p 0x175d544831439882c518828c2),(370,p 0x175d344731439882c518828c2),(741,p 0xaa279a318a)] [])
theorem t18933_ok : checkTreeNode 12 85 8 [2,1,0,7,5,0,0,0,0,4,6] [] [] t18933 = true := by
  decide +kernel
def t18932 : CertTree := (.conflictDup 0 3 9 11)
theorem t18932_ok : checkTreeNode 12 85 8 [2,1,7,0,5,0,0,0,0,4,6] [] [] t18932 = true := by
  decide +kernel
def t18931 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t18931_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,0,4,6] [7] [] t18931 = true := by
  decide +kernel
def t18930 : CertTree := (.branch false t37630 [(2,t37631),(3,t37632),(5,t37633),(6,t37634),(7,t37635)])
theorem t18930_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,6,4,7] [] [] t18930 = true := by
  dsimp only [t18930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37630_ok,t37631_ok,t37632_ok,t37633_ok,t37634_ok,t37635_ok]
  decide +kernel
def t18929 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t18929_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,7,6,4,0] [] [] t18929 = true := by
  decide +kernel
def t18928 : CertTree := (.dual 13 [(1,p 0x5cb5a85ad25cb41c990628f34518828c2),(1,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t18928_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,7,0,6,4,0] [] [] t18928 = true := by
  decide +kernel
def t18927 : CertTree := (.dual 3 [(1,p 0x5cb5a85ad254f1ce60e728d1c318818c2)] [])
theorem t18927_ok : checkTreeNode 12 85 8 [2,1,0,0,5,7,0,0,6,4,0] [] [] t18927 = true := by
  decide +kernel
def t18926 : CertTree := (.dual 10004 [(146,p 0x5cb5a85ad25d75c831441883c718830c2),(631,p 0x5cb5a85ad25d544731439882c518820c2),(485,p 0x5cb5a85ad25d1447314318824418820c2),(49,p 0x172d6a1e398c),(97,p 0x172d6a1e318c),(4369,p 0x5ad6)] [])
theorem t18926_ok : checkTreeNode 12 85 8 [2,1,0,7,5,0,0,0,6,4,0] [] [] t18926 = true := by
  decide +kernel
def t18925 : CertTree := (.conflictDup 0 3 8 10)
theorem t18925_ok : checkTreeNode 12 85 8 [2,1,7,0,5,0,0,0,6,4,0] [] [] t18925 = true := by
  decide +kernel
def t18924 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a4ba688e628d2c418820c2),(2,p 0xb96b50b5a4ba288e628d24418820c2),(3,p 0xb96b50b5a48a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t18924_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,6,4,0] [7] [] t18924 = true := by
  decide +kernel
def t18923 : CertTree := (.conflictDup 4 6 9 11)
theorem t18923_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,0,0,0,4,7] [] [] t18923 = true := by
  decide +kernel
def t18922 : CertTree := (.conflictDup 4 6 8 10)
theorem t18922_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,0,0,7,4,0] [] [] t18922 = true := by
  decide +kernel
def t18921 : CertTree := (.dual 10003 [(455,p 0x5cb5a8b96941520e610728d2c518820c2),(454,p 0x5cb5a8b96941320e610728d2c518820c2),(455,p 0x5cb5a8b96941320e610728d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t18921_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,0,7,0,4,0] [] [] t18921 = true := by
  decide +kernel
def t18920 : CertTree := (.dual 9997 [(294,p 0x5cb5a8bae5a0e29061482913c618830c2),(294,p 0x5cb5a8bae520e250612828f34618830c2),(294,p 0x172d6a2e990838d1c318818c2),(294,p 0x5cb5a8b92840d1c318818c2),(883,p 0x2e5ad44c842018c6),(882,p 0x5ad6)] [])
theorem t18920_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,7,0,0,4,0] [] [] t18920 = true := by
  decide +kernel
def t18919 : CertTree := (.dual 10004 [(146,p 0x5cb5a8baeb96730839441c83c718830c2),(631,p 0x5cb5a8baea90730739439c82c518820c2),(485,p 0x2e5ad45d744839839ca24418820c2),(49,p 0x2e5ad429291e39cc),(97,p 0xb96b50a4a439ce),(4369,p 0x5ad6)] [])
theorem t18919_ok : checkTreeNode 12 85 8 [2,1,0,7,5,6,0,0,0,4,0] [] [] t18919 = true := by
  decide +kernel
def t18918 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeb92730839478c41852082902),(1,p 0x5cb5a8bae990730739468a41842082102),(2,p 0x5cb5a8bae890730739468841842082102),(3,p 0x2e5ad45d14473982908),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t18918_ok : checkTreeNode 12 85 8 [2,1,7,0,5,6,0,0,0,4,0] [] [] t18918 = true := by
  decide +kernel
def t18917 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t18917_ok : checkTreeNode 12 85 8 [2,1,0,0,5,6,0,0,0,4,0] [7] [] t18917 = true := by
  decide +kernel
def t8811 : CertTree := (.branch false t18931 [(2,t18932),(3,t18933),(5,t18934),(6,t18935),(7,t18936),(8,t18937)])
theorem t8811_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,0,0,4,6] [] [] t8811 = true := by
  dsimp only [t8811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18931_ok,t18932_ok,t18933_ok,t18934_ok,t18935_ok,t18936_ok,t18937_ok]
  decide +kernel
def t8810 : CertTree := (.branch false t18924 [(2,t18925),(3,t18926),(5,t18927),(6,t18928),(7,t18929),(10,t18930)])
theorem t8810_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,0,6,4,0] [] [] t8810 = true := by
  dsimp only [t8810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18924_ok,t18925_ok,t18926_ok,t18927_ok,t18928_ok,t18929_ok,t18930_ok]
  decide +kernel
def t8809 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a890628d2c518828c2),(1,p 0xb96b5172d282a890628d2c418820c2),(2,p 0xb5ac318c)] [])
theorem t8809_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,6,0,4,0] [] [] t8809 = true := by
  decide +kernel
def t8808 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(834,p 0xb96b5174c841c78e628b1c318818c2)] [])
theorem t8808_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,6,0,0,4,0] [] [] t8808 = true := by
  decide +kernel
def t8807 : CertTree := (.branch false t18917 [(2,t18918),(3,t18919),(6,t18920),(7,t18921),(8,t18922),(10,t18923)])
theorem t8807_ok : checkTreeNode 12 85 7 [2,1,0,0,5,6,0,0,0,4,0] [] [] t8807 = true := by
  dsimp only [t8807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18917_ok,t18918_ok,t18919_ok,t18920_ok,t18921_ok,t18922_ok,t18923_ok]
  decide +kernel
def t8806 : CertTree := (.dual 9998 [(345,p 0xb96b5175d7448314398834518828c2),(345,p 0xb96b5175d5448314398834518828c2),(344,p 0xb96b5175d544731439882c518828c2),(690,p 0x5cb5a8aa279a318a)] [])
theorem t8806_ok : checkTreeNode 12 85 7 [2,1,0,6,5,0,0,0,0,4,0] [] [] t8806 = true := by
  decide +kernel
def t8805 : CertTree := (.dual 10003 [(213,p 0xb96b5175d74c831478c41852082902),(532,p 0xb96b5175d544731468a41852082902),(1808,p 0xb96b51544f3463142108),(1064,p 0xb96b5113c63182108),(532,p 0x172d6a2239ce)] [])
theorem t8805_ok : checkTreeNode 12 85 7 [2,1,6,0,5,0,0,0,0,4,0] [] [] t8805 = true := by
  decide +kernel
def t8804 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t8804_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,0,0,4,0] [6] [] t8804 = true := by
  decide +kernel
def t3302 : CertTree := (.branch false t8804 [(2,t8805),(3,t8806),(5,t8807),(6,t8808),(7,t8809),(8,t8810),(10,t8811)])
theorem t3302_ok : checkTreeNode 12 85 6 [2,1,0,0,5,0,0,0,0,4,0] [] [] t3302 = true := by
  dsimp only [t3302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8804_ok,t8805_ok,t8806_ok,t8807_ok,t8808_ok,t8809_ok,t8810_ok,t8811_ok]
  decide +kernel
end Pure12L85
