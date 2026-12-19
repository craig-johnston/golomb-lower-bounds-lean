import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230396 : CertTree := (.conflictDup 1 3 6 10)
theorem t230396_ok : checkTreeNode 11 72 19 [1,4,18,8,7,10,2,11,3,6] [] [] t230396 = true := by
  decide +kernel
def t230395 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230395_ok : checkTreeNode 11 72 19 [1,4,0,8,7,10,2,11,3,6] [18] [] t230395 = true := by
  decide +kernel
def t229932 : CertTree := (.branch false t230395 [(2,t230396)])
theorem t229932_ok : checkTreeNode 11 72 18 [1,4,0,8,7,10,2,11,3,6] [] [] t229932 = true := by
  dsimp only [t229932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230395_ok,t230396_ok]
  decide +kernel
def t228771 : CertTree := (.advance 4 6 t229932)
theorem t228771_ok : checkTreeNode 11 72 17 [1,4,0,8,7,10,2,11,3,6] [] [] t228771 = true := by
  dsimp only [t228771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229932_ok]
  decide +kernel
def t228770 : CertTree := (.conflictDup 1 4 7 10)
theorem t228770_ok : checkTreeNode 11 72 17 [1,4,8,14,6,9,2,16,3,7] [] [] t228770 = true := by
  decide +kernel
def t228769 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t228769_ok : checkTreeNode 11 72 17 [1,4,8,14,6,9,2,0,3,7] [16] [] t228769 = true := by
  decide +kernel
def t226338 : CertTree := (.advance 6 9 t228771)
theorem t226338_ok : checkTreeNode 11 72 16 [1,4,0,8,7,10,2,11,3,6] [] [] t226338 = true := by
  dsimp only [t226338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228771_ok]
  decide +kernel
def t226337 : CertTree := (.conflictDup 1 4 7 10)
theorem t226337_ok : checkTreeNode 11 72 16 [1,4,9,12,11,6,2,15,3,7] [] [] t226337 = true := by
  decide +kernel
def t226336 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t226336_ok : checkTreeNode 11 72 16 [1,4,9,12,11,6,2,0,3,7] [15] [] t226336 = true := by
  decide +kernel
def t226335 : CertTree := (.branch false t228769 [(7,t228770)])
theorem t226335_ok : checkTreeNode 11 72 16 [1,4,8,14,6,9,2,0,3,7] [] [] t226335 = true := by
  dsimp only [t226335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228769_ok,t228770_ok]
  decide +kernel
def t221472 : CertTree := (.advance 3 5 t226338)
theorem t221472_ok : checkTreeNode 11 72 15 [1,4,0,8,7,10,2,11,3,6] [] [] t221472 = true := by
  dsimp only [t221472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226338_ok]
  decide +kernel
def t221471 : CertTree := (.branch false t226336 [(7,t226337)])
theorem t221471_ok : checkTreeNode 11 72 15 [1,4,9,12,11,6,2,0,3,7] [] [] t221471 = true := by
  dsimp only [t221471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226336_ok,t226337_ok]
  decide +kernel
def t221470 : CertTree := (.conflictDup 4 7 7 9)
theorem t221470_ok : checkTreeNode 11 72 15 [1,4,8,0,6,9,2,14,3,7] [] [] t221470 = true := by
  decide +kernel
def t221469 : CertTree := (.advance 4 6 t226335)
theorem t221469_ok : checkTreeNode 11 72 15 [1,4,8,14,6,9,2,0,3,7] [] [] t221469 = true := by
  dsimp only [t221469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226335_ok]
  decide +kernel
def t221468 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t221468_ok : checkTreeNode 11 72 15 [1,4,8,0,6,9,2,0,3,7] [14] [] t221468 = true := by
  decide +kernel
def t210313 : CertTree := (.conflictDup 5 7 8 10)
theorem t210313_ok : checkTreeNode 11 72 14 [1,4,6,0,8,13,2,7,12,3] [] [] t210313 = true := by
  decide +kernel
def t210312 : CertTree := (.conflictDup 2 4 7 9)
theorem t210312_ok : checkTreeNode 11 72 14 [1,4,6,13,8,0,2,7,12,3] [] [] t210312 = true := by
  decide +kernel
def t210311 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t210311_ok : checkTreeNode 11 72 14 [1,4,6,0,8,0,2,7,12,3] [13] [] t210311 = true := by
  decide +kernel
def t210310 : CertTree := (.conflictDup 4 6 7 9)
theorem t210310_ok : checkTreeNode 11 72 14 [1,4,6,0,8,12,2,7,13,3] [] [] t210310 = true := by
  decide +kernel
def t210309 : CertTree := (.conflictDup 3 5 5 8)
theorem t210309_ok : checkTreeNode 11 72 14 [1,4,6,13,8,12,2,7,0,3] [] [] t210309 = true := by
  decide +kernel
def t210308 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t210308_ok : checkTreeNode 11 72 14 [1,4,6,0,8,12,2,7,0,3] [13] [] t210308 = true := by
  decide +kernel
def t210307 : CertTree := (.conflictDup 0 4 7 10)
theorem t210307_ok : checkTreeNode 11 72 14 [1,4,6,12,8,0,2,7,13,3] [] [] t210307 = true := by
  decide +kernel
def t210306 : CertTree := (.conflictDup 1 4 5 8)
theorem t210306_ok : checkTreeNode 11 72 14 [1,4,6,12,8,13,2,7,0,3] [] [] t210306 = true := by
  decide +kernel
def t210305 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t210305_ok : checkTreeNode 11 72 14 [1,4,6,12,8,0,2,7,0,3] [13] [] t210305 = true := by
  decide +kernel
def t210304 : CertTree := (.conflictDup 3 5 7 9)
theorem t210304_ok : checkTreeNode 11 72 14 [1,4,6,8,12,0,2,7,13,3] [] [] t210304 = true := by
  decide +kernel
def t210303 : CertTree := (.dual 10000 [(1111,p 0x54a4a04a4e),(4445,p 0x4a52)] [])
theorem t210303_ok : checkTreeNode 11 72 14 [1,4,6,8,12,13,2,7,0,3] [] [] t210303 = true := by
  decide +kernel
def t210302 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t210302_ok : checkTreeNode 11 72 14 [1,4,6,8,12,0,2,7,0,3] [13] [] t210302 = true := by
  decide +kernel
def t210301 : CertTree := (.conflictDup 1 5 7 10)
theorem t210301_ok : checkTreeNode 11 72 14 [1,4,6,8,7,0,2,13,9,3] [] [] t210301 = true := by
  decide +kernel
def t210300 : CertTree := (.conflictDup 3 5 5 7)
theorem t210300_ok : checkTreeNode 11 72 14 [1,4,6,8,7,13,2,0,9,3] [] [] t210300 = true := by
  decide +kernel
def t210299 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210299_ok : checkTreeNode 11 72 14 [1,4,6,8,7,0,2,0,9,3] [13] [] t210299 = true := by
  decide +kernel
def t210241 : CertTree := (.advance 7 9 t221472)
theorem t210241_ok : checkTreeNode 11 72 14 [1,4,0,8,7,10,2,11,3,6] [] [] t210241 = true := by
  dsimp only [t210241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221472_ok]
  decide +kernel
def t210240 : CertTree := (.conflictDup 0 4 7 10)
theorem t210240_ok : checkTreeNode 11 72 14 [1,4,7,10,8,0,2,13,3,6] [] [] t210240 = true := by
  decide +kernel
def t210239 : CertTree := (.conflictDup 1 4 4 6)
theorem t210239_ok : checkTreeNode 11 72 14 [1,4,7,10,8,13,2,0,3,6] [] [] t210239 = true := by
  decide +kernel
def t210238 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210238_ok : checkTreeNode 11 72 14 [1,4,7,10,8,0,2,0,3,6] [13] [] t210238 = true := by
  decide +kernel
def t210237 : CertTree := (.conflictDup 3 5 6 9)
theorem t210237_ok : checkTreeNode 11 72 14 [1,4,7,8,10,0,2,13,3,6] [] [] t210237 = true := by
  decide +kernel
def t210236 : CertTree := (.conflictDup 2 4 5 7)
theorem t210236_ok : checkTreeNode 11 72 14 [1,4,7,8,10,13,2,0,3,6] [] [] t210236 = true := by
  decide +kernel
def t210235 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210235_ok : checkTreeNode 11 72 14 [1,4,7,8,10,0,2,0,3,6] [13] [] t210235 = true := by
  decide +kernel
def t210234 : CertTree := (.advance 0 3 t221471)
theorem t210234_ok : checkTreeNode 11 72 14 [1,4,9,12,11,6,2,0,3,7] [] [] t210234 = true := by
  dsimp only [t210234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221471_ok]
  decide +kernel
def t210233 : CertTree := (.branch false t221468 [(3,t221469),(7,t221470)])
theorem t210233_ok : checkTreeNode 11 72 14 [1,4,8,0,6,9,2,0,3,7] [] [] t210233 = true := by
  dsimp only [t210233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221468_ok,t221469_ok,t221470_ok]
  decide +kernel
def t188553 : CertTree := (.branch false t210311 [(3,t210312),(5,t210313)])
theorem t188553_ok : checkTreeNode 11 72 13 [1,4,6,0,8,0,2,7,12,3] [] [] t188553 = true := by
  dsimp only [t188553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210311_ok,t210312_ok,t210313_ok]
  decide +kernel
def t188552 : CertTree := (.branch false t210308 [(3,t210309),(8,t210310)])
theorem t188552_ok : checkTreeNode 11 72 13 [1,4,6,0,8,12,2,7,0,3] [] [] t188552 = true := by
  dsimp only [t188552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210308_ok,t210309_ok,t210310_ok]
  decide +kernel
def t188551 : CertTree := (.branch false t210305 [(5,t210306),(8,t210307)])
theorem t188551_ok : checkTreeNode 11 72 13 [1,4,6,12,8,0,2,7,0,3] [] [] t188551 = true := by
  dsimp only [t188551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210305_ok,t210306_ok,t210307_ok]
  decide +kernel
def t188550 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t188550_ok : checkTreeNode 11 72 13 [1,4,6,0,8,0,2,7,0,3] [12] [] t188550 = true := by
  decide +kernel
def t188549 : CertTree := (.conflictDup 0 4 7 9)
theorem t188549_ok : checkTreeNode 11 72 13 [1,4,6,8,0,0,2,7,12,3] [] [] t188549 = true := by
  decide +kernel
def t188548 : CertTree := (.conflictDup 2 4 5 7)
theorem t188548_ok : checkTreeNode 11 72 13 [1,4,6,8,0,12,2,7,0,3] [] [] t188548 = true := by
  decide +kernel
def t188547 : CertTree := (.branch false t210302 [(5,t210303),(8,t210304)])
theorem t188547_ok : checkTreeNode 11 72 13 [1,4,6,8,12,0,2,7,0,3] [] [] t188547 = true := by
  dsimp only [t188547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210302_ok,t210303_ok,t210304_ok]
  decide +kernel
def t188546 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t188546_ok : checkTreeNode 11 72 13 [1,4,6,8,0,0,2,7,0,3] [12] [] t188546 = true := by
  decide +kernel
def t188545 : CertTree := (.branch false t210299 [(5,t210300),(7,t210301)])
theorem t188545_ok : checkTreeNode 11 72 13 [1,4,6,8,7,0,2,0,9,3] [] [] t188545 = true := by
  dsimp only [t188545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210299_ok,t210300_ok,t210301_ok]
  decide +kernel
def t188380 : CertTree := (.conflictDup 4 6 7 9)
theorem t188380_ok : checkTreeNode 11 72 13 [1,4,0,11,7,8,2,12,3,6] [] [] t188380 = true := by
  decide +kernel
def t188379 : CertTree := (.conflictDup 0 3 4 7)
theorem t188379_ok : checkTreeNode 11 72 13 [1,4,12,11,7,8,2,0,3,6] [] [] t188379 = true := by
  decide +kernel
def t188378 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t188378_ok : checkTreeNode 11 72 13 [1,4,0,11,7,8,2,0,3,6] [12] [] t188378 = true := by
  decide +kernel
def t188377 : CertTree := (.advance 6 8 t210241)
theorem t188377_ok : checkTreeNode 11 72 13 [1,4,0,8,7,10,2,11,3,6] [] [] t188377 = true := by
  dsimp only [t188377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210241_ok]
  decide +kernel
def t188376 : CertTree := (.conflictDup 4 6 7 10)
theorem t188376_ok : checkTreeNode 11 72 13 [1,4,0,7,12,8,2,11,3,6] [] [] t188376 = true := by
  decide +kernel
def t188375 : CertTree := (.conflictDup 1 3 6 9)
theorem t188375_ok : checkTreeNode 11 72 13 [1,4,12,7,0,8,2,11,3,6] [] [] t188375 = true := by
  decide +kernel
def t188374 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188374_ok : checkTreeNode 11 72 13 [1,4,0,7,0,8,2,11,3,6] [12] [] t188374 = true := by
  decide +kernel
def t188373 : CertTree := (.conflictDup 4 7 7 10)
theorem t188373_ok : checkTreeNode 11 72 13 [1,4,0,7,11,8,2,12,3,6] [] [] t188373 = true := by
  decide +kernel
def t188372 : CertTree := (.conflictDup 2 4 4 6)
theorem t188372_ok : checkTreeNode 11 72 13 [1,4,12,7,11,8,2,0,3,6] [] [] t188372 = true := by
  decide +kernel
def t188371 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t188371_ok : checkTreeNode 11 72 13 [1,4,0,7,11,8,2,0,3,6] [12] [] t188371 = true := by
  decide +kernel
def t188370 : CertTree := (.conflictDup 1 3 7 9)
theorem t188370_ok : checkTreeNode 11 72 13 [1,4,11,7,0,8,2,12,3,6] [] [] t188370 = true := by
  decide +kernel
def t188369 : CertTree := (.conflictDup 1 4 4 7)
theorem t188369_ok : checkTreeNode 11 72 13 [1,4,11,7,12,8,2,0,3,6] [] [] t188369 = true := by
  decide +kernel
def t188368 : CertTree := (.dual 8 [(1,p 0x2a520e25061e3948),(2,p 0x294a)] [])
theorem t188368_ok : checkTreeNode 11 72 13 [1,4,11,7,0,8,2,0,3,6] [12] [] t188368 = true := by
  decide +kernel
def t188367 : CertTree := (.branch false t210238 [(5,t210239),(7,t210240)])
theorem t188367_ok : checkTreeNode 11 72 13 [1,4,7,10,8,0,2,0,3,6] [] [] t188367 = true := by
  dsimp only [t188367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210238_ok,t210239_ok,t210240_ok]
  decide +kernel
def t188366 : CertTree := (.branch false t210235 [(5,t210236),(7,t210237)])
theorem t188366_ok : checkTreeNode 11 72 13 [1,4,7,8,10,0,2,0,3,6] [] [] t188366 = true := by
  dsimp only [t188366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210235_ok,t210236_ok,t210237_ok]
  decide +kernel
def t188365 : CertTree := (.conflictDup 4 6 7 9)
theorem t188365_ok : checkTreeNode 11 72 13 [1,4,0,11,9,6,2,12,3,7] [] [] t188365 = true := by
  decide +kernel
def t188364 : CertTree := (.conflictDup 0 3 4 7)
theorem t188364_ok : checkTreeNode 11 72 13 [1,4,12,11,9,6,2,0,3,7] [] [] t188364 = true := by
  decide +kernel
def t188363 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188363_ok : checkTreeNode 11 72 13 [1,4,0,11,9,6,2,0,3,7] [12] [] t188363 = true := by
  decide +kernel
def t188362 : CertTree := (.conflictDup 4 6 6 9)
theorem t188362_ok : checkTreeNode 11 72 13 [1,4,0,9,11,6,2,12,3,7] [] [] t188362 = true := by
  decide +kernel
def t188361 : CertTree := (.conflictDup 0 3 4 6)
theorem t188361_ok : checkTreeNode 11 72 13 [1,4,12,9,11,6,2,0,3,7] [] [] t188361 = true := by
  decide +kernel
def t188360 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188360_ok : checkTreeNode 11 72 13 [1,4,0,9,11,6,2,0,3,7] [12] [] t188360 = true := by
  decide +kernel
def t188359 : CertTree := (.conflictDup 1 3 7 9)
theorem t188359_ok : checkTreeNode 11 72 13 [1,4,11,9,0,6,2,12,3,7] [] [] t188359 = true := by
  decide +kernel
def t188358 : CertTree := (.conflictDup 2 4 4 7)
theorem t188358_ok : checkTreeNode 11 72 13 [1,4,11,9,12,6,2,0,3,7] [] [] t188358 = true := by
  decide +kernel
def t188357 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t188357_ok : checkTreeNode 11 72 13 [1,4,11,9,0,6,2,0,3,7] [12] [] t188357 = true := by
  decide +kernel
def t188356 : CertTree := (.conflictDup 4 6 6 9)
theorem t188356_ok : checkTreeNode 11 72 13 [1,4,9,0,11,6,2,12,3,7] [] [] t188356 = true := by
  decide +kernel
def t188355 : CertTree := (.advance 1 3 t210234)
theorem t188355_ok : checkTreeNode 11 72 13 [1,4,9,12,11,6,2,0,3,7] [] [] t188355 = true := by
  dsimp only [t188355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210234_ok]
  decide +kernel
def t188354 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t188354_ok : checkTreeNode 11 72 13 [1,4,9,0,11,6,2,0,3,7] [12] [] t188354 = true := by
  decide +kernel
def t188353 : CertTree := (.conflictDup 1 4 6 10)
theorem t188353_ok : checkTreeNode 11 72 13 [1,4,9,11,0,6,2,12,3,7] [] [] t188353 = true := by
  decide +kernel
def t188352 : CertTree := (.conflictDup 2 4 4 7)
theorem t188352_ok : checkTreeNode 11 72 13 [1,4,9,11,12,6,2,0,3,7] [] [] t188352 = true := by
  decide +kernel
def t188351 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t188351_ok : checkTreeNode 11 72 13 [1,4,9,11,0,6,2,0,3,7] [12] [] t188351 = true := by
  decide +kernel
def t188350 : CertTree := (.conflictDup 4 6 7 9)
theorem t188350_ok : checkTreeNode 11 72 13 [1,4,0,8,6,9,2,12,3,7] [] [] t188350 = true := by
  decide +kernel
def t188349 : CertTree := (.conflictDup 0 3 4 7)
theorem t188349_ok : checkTreeNode 11 72 13 [1,4,12,8,6,9,2,0,3,7] [] [] t188349 = true := by
  decide +kernel
def t188348 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188348_ok : checkTreeNode 11 72 13 [1,4,0,8,6,9,2,0,3,7] [12] [] t188348 = true := by
  decide +kernel
def t188347 : CertTree := (.advance 0 3 t210233)
theorem t188347_ok : checkTreeNode 11 72 13 [1,4,8,0,6,9,2,0,3,7] [] [] t188347 = true := by
  dsimp only [t188347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210233_ok]
  decide +kernel
def t188346 : CertTree := (.conflictDup 3 6 7 10)
theorem t188346_ok : checkTreeNode 11 72 13 [1,4,0,10,6,7,2,12,3,8] [] [] t188346 = true := by
  decide +kernel
def t188345 : CertTree := (.conflictDup 1 3 3 5)
theorem t188345_ok : checkTreeNode 11 72 13 [1,4,12,10,6,7,2,0,3,8] [] [] t188345 = true := by
  decide +kernel
def t188344 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188344_ok : checkTreeNode 11 72 13 [1,4,0,10,6,7,2,0,3,8] [12] [] t188344 = true := by
  decide +kernel
def t158071 : CertTree := (.branch false t188550 [(3,t188551),(5,t188552),(8,t188553)])
theorem t158071_ok : checkTreeNode 11 72 12 [1,4,6,0,8,0,2,7,0,3] [] [] t158071 = true := by
  dsimp only [t158071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188550_ok,t188551_ok,t188552_ok,t188553_ok]
  decide +kernel
def t158070 : CertTree := (.branch false t188546 [(4,t188547),(5,t188548),(8,t188549)])
theorem t158070_ok : checkTreeNode 11 72 12 [1,4,6,8,0,0,2,7,0,3] [] [] t158070 = true := by
  dsimp only [t158070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188546_ok,t188547_ok,t188548_ok,t188549_ok]
  decide +kernel
def t158069 : CertTree := (.advance 8 10 t188545)
theorem t158069_ok : checkTreeNode 11 72 12 [1,4,6,8,7,0,2,0,9,3] [] [] t158069 = true := by
  dsimp only [t158069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188545_ok]
  decide +kernel
def t157898 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t157898_ok : checkTreeNode 11 72 12 [1,4,0,0,7,8,2,11,3,6] [] [] t157898 = true := by
  decide +kernel
def t157897 : CertTree := (.branch false t188378 [(2,t188379),(7,t188380)])
theorem t157897_ok : checkTreeNode 11 72 12 [1,4,0,11,7,8,2,0,3,6] [] [] t157897 = true := by
  dsimp only [t157897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188378_ok,t188379_ok,t188380_ok]
  decide +kernel
def t157896 : CertTree := (.conflictDup 1 3 4 6)
theorem t157896_ok : checkTreeNode 11 72 12 [1,4,11,0,7,8,2,0,3,6] [] [] t157896 = true := by
  decide +kernel
def t157895 : CertTree := (.dual 4 [(1,p 0x992838b1c318818c2)] [])
theorem t157895_ok : checkTreeNode 11 72 12 [1,4,0,0,7,8,2,0,3,6] [11] [] t157895 = true := by
  decide +kernel
def t157894 : CertTree := (.advance 5 7 t188377)
theorem t157894_ok : checkTreeNode 11 72 12 [1,4,0,8,7,10,2,11,3,6] [] [] t157894 = true := by
  dsimp only [t157894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188377_ok]
  decide +kernel
def t157893 : CertTree := (.conflictDup 2 4 4 7)
theorem t157893_ok : checkTreeNode 11 72 12 [1,4,11,8,7,10,2,0,3,6] [] [] t157893 = true := by
  decide +kernel
def t157892 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t157892_ok : checkTreeNode 11 72 12 [1,4,0,8,7,10,2,0,3,6] [11] [] t157892 = true := by
  decide +kernel
def t157891 : CertTree := (.conflictDup 1 4 6 10)
theorem t157891_ok : checkTreeNode 11 72 12 [1,4,8,10,7,0,2,11,3,6] [] [] t157891 = true := by
  decide +kernel
def t157890 : CertTree := (.conflictDup 0 3 5 7)
theorem t157890_ok : checkTreeNode 11 72 12 [1,4,8,10,7,11,2,0,3,6] [] [] t157890 = true := by
  decide +kernel
def t157889 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t157889_ok : checkTreeNode 11 72 12 [1,4,8,10,7,0,2,0,3,6] [11] [] t157889 = true := by
  decide +kernel
def t157888 : CertTree := (.branch false t188374 [(2,t188375),(4,t188376)])
theorem t157888_ok : checkTreeNode 11 72 12 [1,4,0,7,0,8,2,11,3,6] [] [] t157888 = true := by
  dsimp only [t157888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188374_ok,t188375_ok,t188376_ok]
  decide +kernel
def t157887 : CertTree := (.branch false t188371 [(2,t188372),(7,t188373)])
theorem t157887_ok : checkTreeNode 11 72 12 [1,4,0,7,11,8,2,0,3,6] [] [] t157887 = true := by
  dsimp only [t157887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188371_ok,t188372_ok,t188373_ok]
  decide +kernel
def t157886 : CertTree := (.branch false t188368 [(4,t188369),(7,t188370)])
theorem t157886_ok : checkTreeNode 11 72 12 [1,4,11,7,0,8,2,0,3,6] [] [] t157886 = true := by
  dsimp only [t157886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188368_ok,t188369_ok,t188370_ok]
  decide +kernel
def t157885 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t157885_ok : checkTreeNode 11 72 12 [1,4,0,7,0,8,2,0,3,6] [11] [] t157885 = true := by
  decide +kernel
def t157884 : CertTree := (.conflictDup 4 7 7 10)
theorem t157884_ok : checkTreeNode 11 72 12 [1,4,0,7,8,10,2,11,3,6] [] [] t157884 = true := by
  decide +kernel
def t157883 : CertTree := (.conflictDup 2 4 4 6)
theorem t157883_ok : checkTreeNode 11 72 12 [1,4,11,7,8,10,2,0,3,6] [] [] t157883 = true := by
  decide +kernel
def t157882 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t157882_ok : checkTreeNode 11 72 12 [1,4,0,7,8,10,2,0,3,6] [11] [] t157882 = true := by
  decide +kernel
def t157881 : CertTree := (.conflictDup 0 4 7 10)
theorem t157881_ok : checkTreeNode 11 72 12 [1,4,8,7,10,0,2,11,3,6] [] [] t157881 = true := by
  decide +kernel
def t157880 : CertTree := (.conflictDup 0 3 5 7)
theorem t157880_ok : checkTreeNode 11 72 12 [1,4,8,7,10,11,2,0,3,6] [] [] t157880 = true := by
  decide +kernel
def t157879 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t157879_ok : checkTreeNode 11 72 12 [1,4,8,7,10,0,2,0,3,6] [11] [] t157879 = true := by
  decide +kernel
def t157878 : CertTree := (.advance 0 3 t188367)
theorem t157878_ok : checkTreeNode 11 72 12 [1,4,7,10,8,0,2,0,3,6] [] [] t157878 = true := by
  dsimp only [t157878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188367_ok]
  decide +kernel
def t157877 : CertTree := (.advance 0 3 t188366)
theorem t157877_ok : checkTreeNode 11 72 12 [1,4,7,8,10,0,2,0,3,6] [] [] t157877 = true := by
  dsimp only [t157877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188366_ok]
  decide +kernel
def t157876 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t157876_ok : checkTreeNode 11 72 12 [1,4,0,0,9,6,2,11,3,7] [] [] t157876 = true := by
  decide +kernel
def t157875 : CertTree := (.branch false t188363 [(2,t188364),(7,t188365)])
theorem t157875_ok : checkTreeNode 11 72 12 [1,4,0,11,9,6,2,0,3,7] [] [] t157875 = true := by
  dsimp only [t157875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188363_ok,t188364_ok,t188365_ok]
  decide +kernel
def t157874 : CertTree := (.conflictDup 1 3 4 6)
theorem t157874_ok : checkTreeNode 11 72 12 [1,4,11,0,9,6,2,0,3,7] [] [] t157874 = true := by
  decide +kernel
def t157873 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t157873_ok : checkTreeNode 11 72 12 [1,4,0,0,9,6,2,0,3,7] [11] [] t157873 = true := by
  decide +kernel
def t157872 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t157872_ok : checkTreeNode 11 72 12 [1,4,0,9,0,6,2,11,3,7] [] [] t157872 = true := by
  decide +kernel
def t157871 : CertTree := (.branch false t188360 [(2,t188361),(7,t188362)])
theorem t157871_ok : checkTreeNode 11 72 12 [1,4,0,9,11,6,2,0,3,7] [] [] t157871 = true := by
  dsimp only [t157871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188360_ok,t188361_ok,t188362_ok]
  decide +kernel
def t157870 : CertTree := (.branch false t188357 [(4,t188358),(7,t188359)])
theorem t157870_ok : checkTreeNode 11 72 12 [1,4,11,9,0,6,2,0,3,7] [] [] t157870 = true := by
  dsimp only [t157870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188357_ok,t188358_ok,t188359_ok]
  decide +kernel
def t157869 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t157869_ok : checkTreeNode 11 72 12 [1,4,0,9,0,6,2,0,3,7] [11] [] t157869 = true := by
  decide +kernel
def t157868 : CertTree := (.conflictDup 0 3 7 9)
theorem t157868_ok : checkTreeNode 11 72 12 [1,4,9,0,0,6,2,11,3,7] [] [] t157868 = true := by
  decide +kernel
def t157867 : CertTree := (.branch false t188354 [(3,t188355),(7,t188356)])
theorem t157867_ok : checkTreeNode 11 72 12 [1,4,9,0,11,6,2,0,3,7] [] [] t157867 = true := by
  dsimp only [t157867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188354_ok,t188355_ok,t188356_ok]
  decide +kernel
def t157866 : CertTree := (.branch false t188351 [(4,t188352),(7,t188353)])
theorem t157866_ok : checkTreeNode 11 72 12 [1,4,9,11,0,6,2,0,3,7] [] [] t157866 = true := by
  dsimp only [t157866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188351_ok,t188352_ok,t188353_ok]
  decide +kernel
def t157865 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t157865_ok : checkTreeNode 11 72 12 [1,4,9,0,0,6,2,0,3,7] [11] [] t157865 = true := by
  decide +kernel
def t157864 : CertTree := (.conflictDup 3 6 7 10)
theorem t157864_ok : checkTreeNode 11 72 12 [1,4,0,10,7,6,2,11,3,9] [] [] t157864 = true := by
  decide +kernel
def t157863 : CertTree := (.conflictDup 1 3 4 7)
theorem t157863_ok : checkTreeNode 11 72 12 [1,4,11,10,7,6,2,0,3,9] [] [] t157863 = true := by
  decide +kernel
def t157862 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157862_ok : checkTreeNode 11 72 12 [1,4,0,10,7,6,2,0,3,9] [11] [] t157862 = true := by
  decide +kernel
def t157861 : CertTree := (.conflictDup 3 6 7 10)
theorem t157861_ok : checkTreeNode 11 72 12 [1,4,0,7,10,6,2,11,3,9] [] [] t157861 = true := by
  decide +kernel
def t157860 : CertTree := (.conflictDup 2 4 4 7)
theorem t157860_ok : checkTreeNode 11 72 12 [1,4,11,7,10,6,2,0,3,9] [] [] t157860 = true := by
  decide +kernel
def t157859 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157859_ok : checkTreeNode 11 72 12 [1,4,0,7,10,6,2,0,3,9] [11] [] t157859 = true := by
  decide +kernel
def t157858 : CertTree := (.conflictDup 1 3 7 9)
theorem t157858_ok : checkTreeNode 11 72 12 [1,4,10,7,0,6,2,11,3,9] [] [] t157858 = true := by
  decide +kernel
def t157857 : CertTree := (.conflictDup 2 4 4 6)
theorem t157857_ok : checkTreeNode 11 72 12 [1,4,10,7,11,6,2,0,3,9] [] [] t157857 = true := by
  decide +kernel
def t157856 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157856_ok : checkTreeNode 11 72 12 [1,4,10,7,0,6,2,0,3,9] [11] [] t157856 = true := by
  decide +kernel
def t157855 : CertTree := (.branch false t188348 [(2,t188349),(7,t188350)])
theorem t157855_ok : checkTreeNode 11 72 12 [1,4,0,8,6,9,2,0,3,7] [] [] t157855 = true := by
  dsimp only [t157855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188348_ok,t188349_ok,t188350_ok]
  decide +kernel
def t157854 : CertTree := (.advance 1 3 t188347)
theorem t157854_ok : checkTreeNode 11 72 12 [1,4,8,0,6,9,2,0,3,7] [] [] t157854 = true := by
  dsimp only [t157854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188347_ok]
  decide +kernel
def t157853 : CertTree := (.conflictDup 1 4 7 10)
theorem t157853_ok : checkTreeNode 11 72 12 [1,4,8,9,6,0,2,11,3,7] [] [] t157853 = true := by
  decide +kernel
def t157852 : CertTree := (.conflictDup 0 3 5 7)
theorem t157852_ok : checkTreeNode 11 72 12 [1,4,8,9,6,11,2,0,3,7] [] [] t157852 = true := by
  decide +kernel
def t157851 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t157851_ok : checkTreeNode 11 72 12 [1,4,8,9,6,0,2,0,3,7] [11] [] t157851 = true := by
  decide +kernel
def t157850 : CertTree := (.branch false t188344 [(2,t188345),(7,t188346)])
theorem t157850_ok : checkTreeNode 11 72 12 [1,4,0,10,6,7,2,0,3,8] [] [] t157850 = true := by
  dsimp only [t157850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188344_ok,t188345_ok,t188346_ok]
  decide +kernel
def t121134 : CertTree := (.advance 0 3 t158071)
theorem t121134_ok : checkTreeNode 11 72 11 [1,4,6,0,8,0,2,7,0,3] [] [] t121134 = true := by
  dsimp only [t121134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158071_ok]
  decide +kernel
def t121133 : CertTree := (.advance 0 3 t158070)
theorem t121133_ok : checkTreeNode 11 72 11 [1,4,6,8,0,0,2,7,0,3] [] [] t121133 = true := by
  dsimp only [t121133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158070_ok]
  decide +kernel
def t121132 : CertTree := (.advance 0 3 t158069)
theorem t121132_ok : checkTreeNode 11 72 11 [1,4,6,8,7,0,2,0,9,3] [] [] t121132 = true := by
  dsimp only [t121132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158069_ok]
  decide +kernel
def t120942 : CertTree := (.branch false t157895 [(2,t157896),(3,t157897),(7,t157898)])
theorem t120942_ok : checkTreeNode 11 72 11 [1,4,0,0,7,8,2,0,3,6] [] [] t120942 = true := by
  dsimp only [t120942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157895_ok,t157896_ok,t157897_ok,t157898_ok]
  decide +kernel
def t120941 : CertTree := (.conflictDup 3 5 6 9)
theorem t120941_ok : checkTreeNode 11 72 11 [1,4,0,8,7,0,2,10,3,6] [] [] t120941 = true := by
  decide +kernel
def t120940 : CertTree := (.branch false t157892 [(2,t157893),(7,t157894)])
theorem t120940_ok : checkTreeNode 11 72 11 [1,4,0,8,7,10,2,0,3,6] [] [] t120940 = true := by
  dsimp only [t120940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157892_ok,t157893_ok,t157894_ok]
  decide +kernel
def t120939 : CertTree := (.conflictDup 0 3 3 5)
theorem t120939_ok : checkTreeNode 11 72 11 [1,4,10,8,7,0,2,0,3,6] [] [] t120939 = true := by
  decide +kernel
def t120938 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t120938_ok : checkTreeNode 11 72 11 [1,4,0,8,7,0,2,0,3,6] [10] [] t120938 = true := by
  decide +kernel
def t120937 : CertTree := (.conflictDup 0 3 7 9)
theorem t120937_ok : checkTreeNode 11 72 11 [1,4,8,0,7,0,2,10,3,6] [] [] t120937 = true := by
  decide +kernel
def t120936 : CertTree := (.conflictDup 1 3 5 7)
theorem t120936_ok : checkTreeNode 11 72 11 [1,4,8,0,7,10,2,0,3,6] [] [] t120936 = true := by
  decide +kernel
def t120935 : CertTree := (.branch false t157889 [(5,t157890),(7,t157891)])
theorem t120935_ok : checkTreeNode 11 72 11 [1,4,8,10,7,0,2,0,3,6] [] [] t120935 = true := by
  dsimp only [t120935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157889_ok,t157890_ok,t157891_ok]
  decide +kernel
def t120934 : CertTree := (.dual 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] [])
theorem t120934_ok : checkTreeNode 11 72 11 [1,4,8,0,7,0,2,0,3,6] [10] [] t120934 = true := by
  decide +kernel
def t120933 : CertTree := (.branch false t157885 [(2,t157886),(4,t157887),(7,t157888)])
theorem t120933_ok : checkTreeNode 11 72 11 [1,4,0,7,0,8,2,0,3,6] [] [] t120933 = true := by
  dsimp only [t120933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157885_ok,t157886_ok,t157887_ok,t157888_ok]
  decide +kernel
def t120932 : CertTree := (.conflictDup 3 5 6 9)
theorem t120932_ok : checkTreeNode 11 72 11 [1,4,0,7,8,0,2,10,3,6] [] [] t120932 = true := by
  decide +kernel
def t120931 : CertTree := (.branch false t157882 [(2,t157883),(7,t157884)])
theorem t120931_ok : checkTreeNode 11 72 11 [1,4,0,7,8,10,2,0,3,6] [] [] t120931 = true := by
  dsimp only [t120931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157882_ok,t157883_ok,t157884_ok]
  decide +kernel
def t120930 : CertTree := (.conflictDup 0 3 3 5)
theorem t120930_ok : checkTreeNode 11 72 11 [1,4,10,7,8,0,2,0,3,6] [] [] t120930 = true := by
  decide +kernel
def t120929 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t120929_ok : checkTreeNode 11 72 11 [1,4,0,7,8,0,2,0,3,6] [10] [] t120929 = true := by
  decide +kernel
def t120928 : CertTree := (.conflictDup 1 4 7 10)
theorem t120928_ok : checkTreeNode 11 72 11 [1,4,8,7,0,0,2,10,3,6] [] [] t120928 = true := by
  decide +kernel
def t120927 : CertTree := (.conflictDup 1 3 5 7)
theorem t120927_ok : checkTreeNode 11 72 11 [1,4,8,7,0,10,2,0,3,6] [] [] t120927 = true := by
  decide +kernel
def t120926 : CertTree := (.branch false t157879 [(5,t157880),(7,t157881)])
theorem t120926_ok : checkTreeNode 11 72 11 [1,4,8,7,10,0,2,0,3,6] [] [] t120926 = true := by
  dsimp only [t120926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157879_ok,t157880_ok,t157881_ok]
  decide +kernel
def t120925 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t120925_ok : checkTreeNode 11 72 11 [1,4,8,7,0,0,2,0,3,6] [10] [] t120925 = true := by
  decide +kernel
def t120924 : CertTree := (.conflictDup 0 3 6 8)
theorem t120924_ok : checkTreeNode 11 72 11 [1,4,7,0,8,0,2,10,3,6] [] [] t120924 = true := by
  decide +kernel
def t120923 : CertTree := (.conflictDup 0 3 5 7)
theorem t120923_ok : checkTreeNode 11 72 11 [1,4,7,0,8,10,2,0,3,6] [] [] t120923 = true := by
  decide +kernel
def t120922 : CertTree := (.advance 1 3 t157878)
theorem t120922_ok : checkTreeNode 11 72 11 [1,4,7,10,8,0,2,0,3,6] [] [] t120922 = true := by
  dsimp only [t120922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157878_ok]
  decide +kernel
def t120921 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t120921_ok : checkTreeNode 11 72 11 [1,4,7,0,8,0,2,0,3,6] [10] [] t120921 = true := by
  decide +kernel
def t120920 : CertTree := (.conflictDup 1 4 7 10)
theorem t120920_ok : checkTreeNode 11 72 11 [1,4,7,8,0,0,2,10,3,6] [] [] t120920 = true := by
  decide +kernel
def t120919 : CertTree := (.conflictDup 0 3 5 7)
theorem t120919_ok : checkTreeNode 11 72 11 [1,4,7,8,0,10,2,0,3,6] [] [] t120919 = true := by
  decide +kernel
def t120918 : CertTree := (.advance 1 3 t157877)
theorem t120918_ok : checkTreeNode 11 72 11 [1,4,7,8,10,0,2,0,3,6] [] [] t120918 = true := by
  dsimp only [t120918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157877_ok]
  decide +kernel
def t120917 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t120917_ok : checkTreeNode 11 72 11 [1,4,7,8,0,0,2,0,3,6] [10] [] t120917 = true := by
  decide +kernel
def t120916 : CertTree := (.branch false t157873 [(2,t157874),(3,t157875),(7,t157876)])
theorem t120916_ok : checkTreeNode 11 72 11 [1,4,0,0,9,6,2,0,3,7] [] [] t120916 = true := by
  dsimp only [t120916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157873_ok,t157874_ok,t157875_ok,t157876_ok]
  decide +kernel
def t120915 : CertTree := (.branch false t157869 [(2,t157870),(4,t157871),(7,t157872)])
theorem t120915_ok : checkTreeNode 11 72 11 [1,4,0,9,0,6,2,0,3,7] [] [] t120915 = true := by
  dsimp only [t120915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157869_ok,t157870_ok,t157871_ok,t157872_ok]
  decide +kernel
def t120914 : CertTree := (.branch false t157865 [(3,t157866),(4,t157867),(7,t157868)])
theorem t120914_ok : checkTreeNode 11 72 11 [1,4,9,0,0,6,2,0,3,7] [] [] t120914 = true := by
  dsimp only [t120914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157865_ok,t157866_ok,t157867_ok,t157868_ok]
  decide +kernel
def t120913 : CertTree := (.conflictDup 6 8 8 10)
theorem t120913_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,2,10,3,9] [] [] t120913 = true := by
  decide +kernel
def t120912 : CertTree := (.branch false t157862 [(2,t157863),(7,t157864)])
theorem t120912_ok : checkTreeNode 11 72 11 [1,4,0,10,7,6,2,0,3,9] [] [] t120912 = true := by
  dsimp only [t120912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157862_ok,t157863_ok,t157864_ok]
  decide +kernel
def t120911 : CertTree := (.conflictDup 0 3 4 7)
theorem t120911_ok : checkTreeNode 11 72 11 [1,4,10,0,7,6,2,0,3,9] [] [] t120911 = true := by
  decide +kernel
def t120910 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t120910_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,2,0,3,9] [10] [] t120910 = true := by
  decide +kernel
def t120909 : CertTree := (.conflictDup 6 8 8 10)
theorem t120909_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,2,10,3,9] [] [] t120909 = true := by
  decide +kernel
def t120908 : CertTree := (.branch false t157859 [(2,t157860),(7,t157861)])
theorem t120908_ok : checkTreeNode 11 72 11 [1,4,0,7,10,6,2,0,3,9] [] [] t120908 = true := by
  dsimp only [t120908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157859_ok,t157860_ok,t157861_ok]
  decide +kernel
def t120907 : CertTree := (.branch false t157856 [(4,t157857),(7,t157858)])
theorem t120907_ok : checkTreeNode 11 72 11 [1,4,10,7,0,6,2,0,3,9] [] [] t120907 = true := by
  dsimp only [t120907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157856_ok,t157857_ok,t157858_ok]
  decide +kernel
def t120906 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120906_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,2,0,3,9] [10] [] t120906 = true := by
  decide +kernel
def t120905 : CertTree := (.advance 5 7 t157855)
theorem t120905_ok : checkTreeNode 11 72 11 [1,4,0,8,6,9,2,0,3,7] [] [] t120905 = true := by
  dsimp only [t120905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157855_ok]
  decide +kernel
def t120904 : CertTree := (.advance 5 7 t157854)
theorem t120904_ok : checkTreeNode 11 72 11 [1,4,8,0,6,9,2,0,3,7] [] [] t120904 = true := by
  dsimp only [t120904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157854_ok]
  decide +kernel
def t120903 : CertTree := (.branch false t157851 [(5,t157852),(7,t157853)])
theorem t120903_ok : checkTreeNode 11 72 11 [1,4,8,9,6,0,2,0,3,7] [] [] t120903 = true := by
  dsimp only [t120903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157851_ok,t157852_ok,t157853_ok]
  decide +kernel
def t120902 : CertTree := (.conflictDup 4 6 7 9)
theorem t120902_ok : checkTreeNode 11 72 11 [1,4,0,0,6,7,2,10,3,8] [] [] t120902 = true := by
  decide +kernel
def t120901 : CertTree := (.advance 8 10 t157850)
theorem t120901_ok : checkTreeNode 11 72 11 [1,4,0,10,6,7,2,0,3,8] [] [] t120901 = true := by
  dsimp only [t120901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157850_ok]
  decide +kernel
def t120900 : CertTree := (.conflictDup 0 3 4 7)
theorem t120900_ok : checkTreeNode 11 72 11 [1,4,10,0,6,7,2,0,3,8] [] [] t120900 = true := by
  decide +kernel
def t120899 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t120899_ok : checkTreeNode 11 72 11 [1,4,0,0,6,7,2,0,3,8] [10] [] t120899 = true := by
  decide +kernel
def t82570 : CertTree := (.advance 1 3 t121134)
theorem t82570_ok : checkTreeNode 11 72 10 [1,4,6,0,8,0,2,7,0,3] [] [] t82570 = true := by
  dsimp only [t82570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121134_ok]
  decide +kernel
def t82569 : CertTree := (.advance 1 3 t121133)
theorem t82569_ok : checkTreeNode 11 72 10 [1,4,6,8,0,0,2,7,0,3] [] [] t82569 = true := by
  dsimp only [t82569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121133_ok]
  decide +kernel
def t82568 : CertTree := (.advance 1 3 t121132)
theorem t82568_ok : checkTreeNode 11 72 10 [1,4,6,8,7,0,2,0,9,3] [] [] t82568 = true := by
  dsimp only [t82568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121132_ok]
  decide +kernel
def t82567 : CertTree := (.conflictDup 0 3 6 8)
theorem t82567_ok : checkTreeNode 11 72 10 [1,4,6,8,7,0,2,9,0,3] [] [] t82567 = true := by
  decide +kernel
def t82566 : CertTree := (.conflictDup 0 3 5 7)
theorem t82566_ok : checkTreeNode 11 72 10 [1,4,6,8,7,9,2,0,0,3] [] [] t82566 = true := by
  decide +kernel
def t82565 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t82565_ok : checkTreeNode 11 72 10 [1,4,6,8,7,0,2,0,0,3] [9] [] t82565 = true := by
  decide +kernel
def t82384 : CertTree := (.advance 5 7 t120942)
theorem t82384_ok : checkTreeNode 11 72 10 [1,4,0,0,7,8,2,0,3,6] [] [] t82384 = true := by
  dsimp only [t82384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120942_ok]
  decide +kernel
def t82383 : CertTree := (.branch false t120938 [(2,t120939),(5,t120940),(7,t120941)])
theorem t82383_ok : checkTreeNode 11 72 10 [1,4,0,8,7,0,2,0,3,6] [] [] t82383 = true := by
  dsimp only [t82383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120938_ok,t120939_ok,t120940_ok,t120941_ok]
  decide +kernel
def t82382 : CertTree := (.branch false t120934 [(3,t120935),(5,t120936),(7,t120937)])
theorem t82382_ok : checkTreeNode 11 72 10 [1,4,8,0,7,0,2,0,3,6] [] [] t82382 = true := by
  dsimp only [t82382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120934_ok,t120935_ok,t120936_ok,t120937_ok]
  decide +kernel
def t82381 : CertTree := (.advance 5 7 t120933)
theorem t82381_ok : checkTreeNode 11 72 10 [1,4,0,7,0,8,2,0,3,6] [] [] t82381 = true := by
  dsimp only [t82381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120933_ok]
  decide +kernel
def t82380 : CertTree := (.branch false t120929 [(2,t120930),(5,t120931),(7,t120932)])
theorem t82380_ok : checkTreeNode 11 72 10 [1,4,0,7,8,0,2,0,3,6] [] [] t82380 = true := by
  dsimp only [t82380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120929_ok,t120930_ok,t120931_ok,t120932_ok]
  decide +kernel
def t82379 : CertTree := (.branch false t120925 [(4,t120926),(5,t120927),(7,t120928)])
theorem t82379_ok : checkTreeNode 11 72 10 [1,4,8,7,0,0,2,0,3,6] [] [] t82379 = true := by
  dsimp only [t82379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120925_ok,t120926_ok,t120927_ok,t120928_ok]
  decide +kernel
def t82378 : CertTree := (.branch false t120921 [(3,t120922),(5,t120923),(7,t120924)])
theorem t82378_ok : checkTreeNode 11 72 10 [1,4,7,0,8,0,2,0,3,6] [] [] t82378 = true := by
  dsimp only [t82378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120921_ok,t120922_ok,t120923_ok,t120924_ok]
  decide +kernel
def t82377 : CertTree := (.branch false t120917 [(4,t120918),(5,t120919),(7,t120920)])
theorem t82377_ok : checkTreeNode 11 72 10 [1,4,7,8,0,0,2,0,3,6] [] [] t82377 = true := by
  dsimp only [t82377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120917_ok,t120918_ok,t120919_ok,t120920_ok]
  decide +kernel
def t82376 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t82376_ok : checkTreeNode 11 72 10 [1,4,0,0,0,6,2,9,3,7] [] [] t82376 = true := by
  decide +kernel
def t82375 : CertTree := (.advance 8 10 t120916)
theorem t82375_ok : checkTreeNode 11 72 10 [1,4,0,0,9,6,2,0,3,7] [] [] t82375 = true := by
  dsimp only [t82375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120916_ok]
  decide +kernel
def t82374 : CertTree := (.advance 8 10 t120915)
theorem t82374_ok : checkTreeNode 11 72 10 [1,4,0,9,0,6,2,0,3,7] [] [] t82374 = true := by
  dsimp only [t82374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120915_ok]
  decide +kernel
def t82373 : CertTree := (.advance 8 10 t120914)
theorem t82373_ok : checkTreeNode 11 72 10 [1,4,9,0,0,6,2,0,3,7] [] [] t82373 = true := by
  dsimp only [t82373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120914_ok]
  decide +kernel
def t82372 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t82372_ok : checkTreeNode 11 72 10 [1,4,0,0,0,6,2,0,3,7] [9] [] t82372 = true := by
  decide +kernel
def t82371 : CertTree := (.branch false t120910 [(2,t120911),(3,t120912),(7,t120913)])
theorem t82371_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,2,0,3,9] [] [] t82371 = true := by
  dsimp only [t82371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120910_ok,t120911_ok,t120912_ok,t120913_ok]
  decide +kernel
def t82370 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t82370_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,2,9,3,0] [] [] t82370 = true := by
  decide +kernel
def t82369 : CertTree := (.dual 10 [(1,p 0x54a524a94838a418420a34518828c2)] [])
theorem t82369_ok : checkTreeNode 11 72 10 [1,4,0,9,7,6,2,0,3,0] [] [] t82369 = true := by
  decide +kernel
def t82368 : CertTree := (.conflictDup 1 3 4 6)
theorem t82368_ok : checkTreeNode 11 72 10 [1,4,9,0,7,6,2,0,3,0] [] [] t82368 = true := by
  decide +kernel
def t82367 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t82367_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,2,0,3,0] [9] [] t82367 = true := by
  decide +kernel
def t82366 : CertTree := (.branch false t120906 [(2,t120907),(4,t120908),(7,t120909)])
theorem t82366_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,2,0,3,9] [] [] t82366 = true := by
  dsimp only [t82366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120906_ok,t120907_ok,t120908_ok,t120909_ok]
  decide +kernel
def t82365 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t82365_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,2,9,3,0] [] [] t82365 = true := by
  decide +kernel
def t82364 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c2c518820c2),(666,p 0x2a529254a41c420c2c418820c2),(4667,p 0x5294)] [])
theorem t82364_ok : checkTreeNode 11 72 10 [1,4,0,7,9,6,2,0,3,0] [] [] t82364 = true := by
  decide +kernel
def t82363 : CertTree := (.dual 9999 [(667,p 0x54a524a94838941878e520528c2944),(666,p 0x2a529254a41c420c3c72902946),(4667,p 0x5294)] [])
theorem t82363_ok : checkTreeNode 11 72 10 [1,4,9,7,0,6,2,0,3,0] [] [] t82363 = true := by
  decide +kernel
def t82362 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t82362_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,2,0,3,0] [9] [] t82362 = true := by
  decide +kernel
def t82361 : CertTree := (.conflictDup 3 5 6 9)
theorem t82361_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,2,9,3,7] [] [] t82361 = true := by
  decide +kernel
def t82360 : CertTree := (.advance 8 10 t120905)
theorem t82360_ok : checkTreeNode 11 72 10 [1,4,0,8,6,9,2,0,3,7] [] [] t82360 = true := by
  dsimp only [t82360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120905_ok]
  decide +kernel
def t82359 : CertTree := (.conflictDup 0 3 3 5)
theorem t82359_ok : checkTreeNode 11 72 10 [1,4,9,8,6,0,2,0,3,7] [] [] t82359 = true := by
  decide +kernel
def t82358 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t82358_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,2,0,3,7] [9] [] t82358 = true := by
  decide +kernel
def t82357 : CertTree := (.conflictDup 1 3 7 9)
theorem t82357_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,2,9,3,7] [] [] t82357 = true := by
  decide +kernel
def t82356 : CertTree := (.advance 8 10 t120904)
theorem t82356_ok : checkTreeNode 11 72 10 [1,4,8,0,6,9,2,0,3,7] [] [] t82356 = true := by
  dsimp only [t82356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120904_ok]
  decide +kernel
def t82355 : CertTree := (.advance 8 10 t120903)
theorem t82355_ok : checkTreeNode 11 72 10 [1,4,8,9,6,0,2,0,3,7] [] [] t82355 = true := by
  dsimp only [t82355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120903_ok]
  decide +kernel
def t82354 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t82354_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,2,0,3,7] [9] [] t82354 = true := by
  decide +kernel
def t82353 : CertTree := (.branch false t120899 [(2,t120900),(3,t120901),(7,t120902)])
theorem t82353_ok : checkTreeNode 11 72 10 [1,4,0,0,6,7,2,0,3,8] [] [] t82353 = true := by
  dsimp only [t82353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120899_ok,t120900_ok,t120901_ok,t120902_ok]
  decide +kernel
def t82352 : CertTree := (.conflictDup 6 8 8 10)
theorem t82352_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,2,9,3,8] [] [] t82352 = true := by
  decide +kernel
def t82351 : CertTree := (.conflictDup 5 7 8 10)
theorem t82351_ok : checkTreeNode 11 72 10 [1,4,0,7,6,9,2,0,3,8] [] [] t82351 = true := by
  decide +kernel
def t82350 : CertTree := (.conflictDup 1 3 3 5)
theorem t82350_ok : checkTreeNode 11 72 10 [1,4,9,7,6,0,2,0,3,8] [] [] t82350 = true := by
  decide +kernel
def t82349 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t82349_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,2,0,3,8] [9] [] t82349 = true := by
  decide +kernel
def t48686 : CertTree := (.conflictDup 0 3 8 10)
theorem t48686_ok : checkTreeNode 11 72 9 [1,4,6,0,0,0,2,7,8,3] [] [] t48686 = true := by
  decide +kernel
def t48685 : CertTree := (.conflictDup 1 3 5 7)
theorem t48685_ok : checkTreeNode 11 72 9 [1,4,6,0,0,8,2,7,0,3] [] [] t48685 = true := by
  decide +kernel
def t48684 : CertTree := (.advance 6 8 t82570)
theorem t48684_ok : checkTreeNode 11 72 9 [1,4,6,0,8,0,2,7,0,3] [] [] t48684 = true := by
  dsimp only [t48684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82570_ok]
  decide +kernel
def t48683 : CertTree := (.advance 6 8 t82569)
theorem t48683_ok : checkTreeNode 11 72 9 [1,4,6,8,0,0,2,7,0,3] [] [] t48683 = true := by
  dsimp only [t48683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82569_ok]
  decide +kernel
def t48682 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t48682_ok : checkTreeNode 11 72 9 [1,4,6,0,0,0,2,7,0,3] [8] [] t48682 = true := by
  decide +kernel
def t48681 : CertTree := (.conflictDup 0 3 8 10)
theorem t48681_ok : checkTreeNode 11 72 9 [1,4,6,0,0,7,2,0,8,3] [] [] t48681 = true := by
  decide +kernel
def t48680 : CertTree := (.conflictDup 1 3 6 8)
theorem t48680_ok : checkTreeNode 11 72 9 [1,4,6,0,0,7,2,8,0,3] [] [] t48680 = true := by
  decide +kernel
def t48679 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t48679_ok : checkTreeNode 11 72 9 [1,4,6,0,8,7,2,0,0,3] [] [] t48679 = true := by
  decide +kernel
def t48678 : CertTree := (.dual 10001 [(1667,p 0xaa2420e21061e2948),(2500,p 0x1544841c294a),(833,p 0xa4a4294a)] [])
theorem t48678_ok : checkTreeNode 11 72 9 [1,4,6,8,0,7,2,0,0,3] [] [] t48678 = true := by
  decide +kernel
def t48677 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t48677_ok : checkTreeNode 11 72 9 [1,4,6,0,0,7,2,0,0,3] [8] [] t48677 = true := by
  decide +kernel
def t48676 : CertTree := (.conflictDup 0 3 8 10)
theorem t48676_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,2,0,8,3] [] [] t48676 = true := by
  decide +kernel
def t48675 : CertTree := (.conflictDup 1 3 6 8)
theorem t48675_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,2,8,0,3] [] [] t48675 = true := by
  decide +kernel
def t48674 : CertTree := (.conflictDup 1 3 5 7)
theorem t48674_ok : checkTreeNode 11 72 9 [1,4,6,0,7,8,2,0,0,3] [] [] t48674 = true := by
  decide +kernel
def t48673 : CertTree := (.branch false t82565 [(5,t82566),(7,t82567),(8,t82568)])
theorem t48673_ok : checkTreeNode 11 72 9 [1,4,6,8,7,0,2,0,0,3] [] [] t48673 = true := by
  dsimp only [t48673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82565_ok,t82566_ok,t82567_ok,t82568_ok]
  decide +kernel
def t48672 : CertTree := (.dual 16 [(2,p 0x555290722398a2c520c2904),(1,p 0x55121071e398a24420c2104),(1,p 0x1494873182108)] [])
theorem t48672_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,2,0,0,3] [8] [] t48672 = true := by
  decide +kernel
def t48536 : CertTree := (.dual 4 [(1,p 0x88c628b24318818c2),(1,p 0x2108)] [])
theorem t48536_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,2,8,3,6] [] [] t48536 = true := by
  decide +kernel
def t48535 : CertTree := (.advance 8 10 t82384)
theorem t48535_ok : checkTreeNode 11 72 9 [1,4,0,0,7,8,2,0,3,6] [] [] t48535 = true := by
  dsimp only [t48535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82384_ok]
  decide +kernel
def t48534 : CertTree := (.advance 8 10 t82383)
theorem t48534_ok : checkTreeNode 11 72 9 [1,4,0,8,7,0,2,0,3,6] [] [] t48534 = true := by
  dsimp only [t48534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82383_ok]
  decide +kernel
def t48533 : CertTree := (.advance 8 10 t82382)
theorem t48533_ok : checkTreeNode 11 72 9 [1,4,8,0,7,0,2,0,3,6] [] [] t48533 = true := by
  dsimp only [t48533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82382_ok]
  decide +kernel
def t48532 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t48532_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,2,0,3,6] [8] [] t48532 = true := by
  decide +kernel
def t48531 : CertTree := (.dual 4 [(1,p 0x89a294824318818c2),(1,p 0x294a)] [])
theorem t48531_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,2,8,3,6] [] [] t48531 = true := by
  decide +kernel
def t48530 : CertTree := (.advance 8 10 t82381)
theorem t48530_ok : checkTreeNode 11 72 9 [1,4,0,7,0,8,2,0,3,6] [] [] t48530 = true := by
  dsimp only [t48530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82381_ok]
  decide +kernel
def t48529 : CertTree := (.advance 8 10 t82380)
theorem t48529_ok : checkTreeNode 11 72 9 [1,4,0,7,8,0,2,0,3,6] [] [] t48529 = true := by
  dsimp only [t48529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82380_ok]
  decide +kernel
def t48528 : CertTree := (.advance 8 10 t82379)
theorem t48528_ok : checkTreeNode 11 72 9 [1,4,8,7,0,0,2,0,3,6] [] [] t48528 = true := by
  dsimp only [t48528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82379_ok]
  decide +kernel
def t48527 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48527_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,2,0,3,6] [8] [] t48527 = true := by
  decide +kernel
def t48526 : CertTree := (.conflictDup 1 3 7 9)
theorem t48526_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,2,8,3,6] [] [] t48526 = true := by
  decide +kernel
def t48525 : CertTree := (.dual 10000 [(3333,p 0x132107162108),(6667,p 0x162108)] [])
theorem t48525_ok : checkTreeNode 11 72 9 [1,4,7,0,0,8,2,0,3,6] [] [] t48525 = true := by
  decide +kernel
def t48524 : CertTree := (.advance 8 10 t82378)
theorem t48524_ok : checkTreeNode 11 72 9 [1,4,7,0,8,0,2,0,3,6] [] [] t48524 = true := by
  dsimp only [t48524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82378_ok]
  decide +kernel
def t48523 : CertTree := (.advance 8 10 t82377)
theorem t48523_ok : checkTreeNode 11 72 9 [1,4,7,8,0,0,2,0,3,6] [] [] t48523 = true := by
  dsimp only [t48523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82377_ok]
  decide +kernel
def t48522 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t48522_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,2,0,3,6] [8] [] t48522 = true := by
  decide +kernel
def t48521 : CertTree := (.branch false t82372 [(2,t82373),(3,t82374),(4,t82375),(7,t82376)])
theorem t48521_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,2,0,3,7] [] [] t48521 = true := by
  dsimp only [t48521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82372_ok,t82373_ok,t82374_ok,t82375_ok,t82376_ok]
  decide +kernel
def t48520 : CertTree := (.branch false t82367 [(2,t82368),(3,t82369),(7,t82370),(9,t82371)])
theorem t48520_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,2,0,3,0] [] [] t48520 = true := by
  dsimp only [t48520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82367_ok,t82368_ok,t82369_ok,t82370_ok,t82371_ok]
  decide +kernel
def t48519 : CertTree := (.branch false t82362 [(2,t82363),(4,t82364),(7,t82365),(9,t82366)])
theorem t48519_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,2,0,3,0] [] [] t48519 = true := by
  dsimp only [t48519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82362_ok,t82363_ok,t82364_ok,t82365_ok,t82366_ok]
  decide +kernel
def t48518 : CertTree := (.conflictDup 6 8 8 10)
theorem t48518_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,2,8,3,7] [] [] t48518 = true := by
  decide +kernel
def t48517 : CertTree := (.conflictDup 5 7 8 10)
theorem t48517_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,2,0,3,7] [] [] t48517 = true := by
  decide +kernel
def t48516 : CertTree := (.branch false t82358 [(2,t82359),(5,t82360),(7,t82361)])
theorem t48516_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,2,0,3,7] [] [] t48516 = true := by
  dsimp only [t48516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82358_ok,t82359_ok,t82360_ok,t82361_ok]
  decide +kernel
def t48515 : CertTree := (.branch false t82354 [(3,t82355),(5,t82356),(7,t82357)])
theorem t48515_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,2,0,3,7] [] [] t48515 = true := by
  dsimp only [t48515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82354_ok,t82355_ok,t82356_ok,t82357_ok]
  decide +kernel
def t48514 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t48514_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,2,0,3,7] [8] [] t48514 = true := by
  decide +kernel
def t48513 : CertTree := (.advance 5 7 t82353)
theorem t48513_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,2,0,3,8] [] [] t48513 = true := by
  dsimp only [t48513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82353_ok]
  decide +kernel
def t48512 : CertTree := (.conflictDup 4 6 6 9)
theorem t48512_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,2,8,3,0] [] [] t48512 = true := by
  decide +kernel
def t48511 : CertTree := (.dual 9999 [(577,p 0xa94a495290714830a4144a083c718838c2),(192,p 0x54a524a9483894184a0a2c418820c2)] [])
theorem t48511_ok : checkTreeNode 11 72 9 [1,4,0,8,6,7,2,0,3,0] [] [] t48511 = true := by
  decide +kernel
def t48510 : CertTree := (.conflictDup 0 3 4 6)
theorem t48510_ok : checkTreeNode 11 72 9 [1,4,8,0,6,7,2,0,3,0] [] [] t48510 = true := by
  decide +kernel
def t48509 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t48509_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,2,0,3,0] [8] [] t48509 = true := by
  decide +kernel
def t48508 : CertTree := (.branch false t82349 [(2,t82350),(5,t82351),(7,t82352)])
theorem t48508_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,2,0,3,8] [] [] t48508 = true := by
  dsimp only [t48508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82349_ok,t82350_ok,t82351_ok,t82352_ok]
  decide +kernel
def t48507 : CertTree := (.conflictDup 3 5 6 9)
theorem t48507_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,2,8,3,0] [] [] t48507 = true := by
  decide +kernel
def t48506 : CertTree := (.dual 9999 [(577,p 0xa94a495290714830a4144a083c718838c2),(192,p 0x54a524a9483894184a0a2c418820c2)] [])
theorem t48506_ok : checkTreeNode 11 72 9 [1,4,0,7,6,8,2,0,3,0] [] [] t48506 = true := by
  decide +kernel
def t48505 : CertTree := (.conflictDup 0 3 3 5)
theorem t48505_ok : checkTreeNode 11 72 9 [1,4,8,7,6,0,2,0,3,0] [] [] t48505 = true := by
  decide +kernel
def t48504 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t48504_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,2,0,3,0] [8] [] t48504 = true := by
  decide +kernel
def t48503 : CertTree := (.conflictDup 1 3 8 10)
theorem t48503_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,2,0,3,8] [] [] t48503 = true := by
  decide +kernel
def t48502 : CertTree := (.conflictDup 1 3 7 9)
theorem t48502_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,2,8,3,0] [] [] t48502 = true := by
  decide +kernel
def t48501 : CertTree := (.dual 9998 [(370,p 0xa94a495290714830941478e41872083902),(2963,p 0x2a529244841c2108),(1111,p 0x54a5242108)] [])
theorem t48501_ok : checkTreeNode 11 72 9 [1,4,7,0,6,8,2,0,3,0] [] [] t48501 = true := by
  decide +kernel
def t48500 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c73143988),(666,p 0x1529492a520e4473143988),(4667,p 0x5294)] [])
theorem t48500_ok : checkTreeNode 11 72 9 [1,4,7,8,6,0,2,0,3,0] [] [] t48500 = true := by
  decide +kernel
def t48499 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t48499_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,2,0,3,0] [8] [] t48499 = true := by
  decide +kernel
def t24603 : CertTree := (.conflictDup 1 3 8 10)
theorem t24603_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,2,0,7,3] [] [] t24603 = true := by
  decide +kernel
def t24602 : CertTree := (.branch false t48682 [(3,t48683),(4,t48684),(5,t48685),(8,t48686)])
theorem t24602_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,2,7,0,3] [] [] t24602 = true := by
  dsimp only [t24602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48682_ok,t48683_ok,t48684_ok,t48685_ok,t48686_ok]
  decide +kernel
def t24601 : CertTree := (.branch false t48677 [(3,t48678),(4,t48679),(7,t48680),(8,t48681)])
theorem t24601_ok : checkTreeNode 11 72 8 [1,4,6,0,0,7,2,0,0,3] [] [] t24601 = true := by
  dsimp only [t24601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48677_ok,t48678_ok,t48679_ok,t48680_ok,t48681_ok]
  decide +kernel
def t24600 : CertTree := (.branch false t48672 [(3,t48673),(5,t48674),(7,t48675),(8,t48676)])
theorem t24600_ok : checkTreeNode 11 72 8 [1,4,6,0,7,0,2,0,0,3] [] [] t24600 = true := by
  dsimp only [t24600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48672_ok,t48673_ok,t48674_ok,t48675_ok,t48676_ok]
  decide +kernel
def t24599 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t24599_ok : checkTreeNode 11 72 8 [1,4,6,7,0,0,2,0,0,3] [] [] t24599 = true := by
  decide +kernel
def t24598 : CertTree := (.dual 16 [(2,p 0xaaa520e44f2c520c2904),(1,p 0xaa2420e3cf24420c2104),(1,p 0xa4a47962108)] [])
theorem t24598_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,2,0,0,3] [7] [] t24598 = true := by
  decide +kernel
def t24504 : CertTree := (.conflictDup 6 8 8 10)
theorem t24504_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,2,7,3,6] [] [] t24504 = true := by
  decide +kernel
def t24503 : CertTree := (.conflictDup 5 7 8 10)
theorem t24503_ok : checkTreeNode 11 72 8 [1,4,0,0,0,7,2,0,3,6] [] [] t24503 = true := by
  decide +kernel
def t24502 : CertTree := (.branch false t48532 [(2,t48533),(3,t48534),(5,t48535),(7,t48536)])
theorem t24502_ok : checkTreeNode 11 72 8 [1,4,0,0,7,0,2,0,3,6] [] [] t24502 = true := by
  dsimp only [t24502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48532_ok,t48533_ok,t48534_ok,t48535_ok,t48536_ok]
  decide +kernel
def t24501 : CertTree := (.branch false t48527 [(2,t48528),(4,t48529),(5,t48530),(7,t48531)])
theorem t24501_ok : checkTreeNode 11 72 8 [1,4,0,7,0,0,2,0,3,6] [] [] t24501 = true := by
  dsimp only [t24501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48527_ok,t48528_ok,t48529_ok,t48530_ok,t48531_ok]
  decide +kernel
def t24500 : CertTree := (.branch false t48522 [(3,t48523),(4,t48524),(5,t48525),(7,t48526)])
theorem t24500_ok : checkTreeNode 11 72 8 [1,4,7,0,0,0,2,0,3,6] [] [] t24500 = true := by
  dsimp only [t24500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48522_ok,t48523_ok,t48524_ok,t48525_ok,t48526_ok]
  decide +kernel
def t24499 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t24499_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,2,0,3,6] [7] [] t24499 = true := by
  decide +kernel
def t24498 : CertTree := (.advance 5 7 t48521)
theorem t24498_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,2,0,3,7] [] [] t24498 = true := by
  dsimp only [t24498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48521_ok]
  decide +kernel
def t24497 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t24497_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,2,7,3,0] [] [] t24497 = true := by
  decide +kernel
def t24496 : CertTree := (.advance 5 7 t48520)
theorem t24496_ok : checkTreeNode 11 72 8 [1,4,0,0,7,6,2,0,3,0] [] [] t24496 = true := by
  dsimp only [t24496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48520_ok]
  decide +kernel
def t24495 : CertTree := (.advance 5 7 t48519)
theorem t24495_ok : checkTreeNode 11 72 8 [1,4,0,7,0,6,2,0,3,0] [] [] t24495 = true := by
  dsimp only [t24495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48519_ok]
  decide +kernel
def t24494 : CertTree := (.dual 10001 [(208,p 0x1529492a520e25061e58841842082102),(834,p 0x152949264a0e21061e58841842082102),(1041,p 0x2a52924c941c7922106),(2709,p 0x152949162108)] [])
theorem t24494_ok : checkTreeNode 11 72 8 [1,4,7,0,0,6,2,0,3,0] [] [] t24494 = true := by
  decide +kernel
def t24493 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t24493_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,2,0,3,0] [7] [] t24493 = true := by
  decide +kernel
def t24492 : CertTree := (.branch false t48514 [(2,t48515),(3,t48516),(5,t48517),(7,t48518)])
theorem t24492_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,2,0,3,7] [] [] t24492 = true := by
  dsimp only [t24492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48514_ok,t48515_ok,t48516_ok,t48517_ok,t48518_ok]
  decide +kernel
def t24491 : CertTree := (.dual 10000 [(167,p 0x15294914a40a51c992628f2c518828c2),(166,p 0x15294914a40a51c88e628d2c418820c2),(1500,p 0x15294914a40a51c78e628b24318818c2),(1334,p 0x2a529218c61618c6)] [])
theorem t24491_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,2,7,3,0] [] [] t24491 = true := by
  decide +kernel
def t24490 : CertTree := (.branch false t48509 [(2,t48510),(3,t48511),(7,t48512),(9,t48513)])
theorem t24490_ok : checkTreeNode 11 72 8 [1,4,0,0,6,7,2,0,3,0] [] [] t24490 = true := by
  dsimp only [t24490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48509_ok,t48510_ok,t48511_ok,t48512_ok,t48513_ok]
  decide +kernel
def t24489 : CertTree := (.branch false t48504 [(2,t48505),(5,t48506),(7,t48507),(9,t48508)])
theorem t24489_ok : checkTreeNode 11 72 8 [1,4,0,7,6,0,2,0,3,0] [] [] t24489 = true := by
  dsimp only [t24489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48504_ok,t48505_ok,t48506_ok,t48507_ok,t48508_ok]
  decide +kernel
def t24488 : CertTree := (.branch false t48499 [(3,t48500),(5,t48501),(7,t48502),(9,t48503)])
theorem t24488_ok : checkTreeNode 11 72 8 [1,4,7,0,6,0,2,0,3,0] [] [] t24488 = true := by
  dsimp only [t24488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48499_ok,t48500_ok,t48501_ok,t48502_ok,t48503_ok]
  decide +kernel
def t24487 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t24487_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,2,0,3,0] [7] [] t24487 = true := by
  decide +kernel
def t9886 : CertTree := (.branch false t24598 [(3,t24599),(4,t24600),(5,t24601),(7,t24602),(8,t24603)])
theorem t9886_ok : checkTreeNode 11 72 7 [1,4,6,0,0,0,2,0,0,3] [] [] t9886 = true := by
  dsimp only [t9886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24598_ok,t24599_ok,t24600_ok,t24601_ok,t24602_ok,t24603_ok]
  decide +kernel
def t9885 : CertTree := (.dual 10000 [(1176,p 0x2aa9483913cd2c418820c2),(589,p 0x2a990838f3cb1c318818c2),(588,p 0xa4a46962108)] [])
theorem t9885_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,2,0,0,3] [6] [] t9885 = true := by
  decide +kernel
def t9793 : CertTree := (.branch false t24499 [(2,t24500),(3,t24501),(4,t24502),(5,t24503),(7,t24504)])
theorem t9793_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,2,0,3,6] [] [] t9793 = true := by
  dsimp only [t9793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24499_ok,t24500_ok,t24501_ok,t24502_ok,t24503_ok,t24504_ok]
  decide +kernel
def t9792 : CertTree := (.dual 9 [(1,p 0x2a5292294814a3933cb24418820c2),(1,p 0x15294914a40f34b1c318818c2),(2,p 0x294a162108)] [])
theorem t9792_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,2,6,3,0] [] [] t9792 = true := by
  decide +kernel
def t9791 : CertTree := (.branch false t24493 [(2,t24494),(3,t24495),(4,t24496),(7,t24497),(9,t24498)])
theorem t9791_ok : checkTreeNode 11 72 7 [1,4,0,0,0,6,2,0,3,0] [] [] t9791 = true := by
  dsimp only [t9791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24493_ok,t24494_ok,t24495_ok,t24496_ok,t24497_ok,t24498_ok]
  decide +kernel
def t9790 : CertTree := (.branch false t24487 [(2,t24488),(3,t24489),(5,t24490),(7,t24491),(9,t24492)])
theorem t9790_ok : checkTreeNode 11 72 7 [1,4,0,0,6,0,2,0,3,0] [] [] t9790 = true := by
  dsimp only [t9790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24487_ok,t24488_ok,t24489_ok,t24490_ok,t24491_ok,t24492_ok]
  decide +kernel
end Pure11L72
