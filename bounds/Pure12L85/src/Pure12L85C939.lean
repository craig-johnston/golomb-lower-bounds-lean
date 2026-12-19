import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210419 : CertTree := (.conflictDup 3 6 7 11)
theorem t210419_ok : checkTreeNode 12 85 17 [1,6,11,8,14,9,4,16,10,2,3] [] [] t210419 = true := by
  decide +kernel
def t210418 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210418_ok : checkTreeNode 12 85 17 [1,6,11,8,14,9,4,0,10,2,3] [16] [] t210418 = true := by
  decide +kernel
def t208887 : CertTree := (.conflictDup 4 7 7 10)
theorem t208887_ok : checkTreeNode 12 85 16 [1,6,13,8,10,12,4,15,9,2,3] [] [] t208887 = true := by
  decide +kernel
def t208886 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208886_ok : checkTreeNode 12 85 16 [1,6,13,8,10,12,4,0,9,2,3] [15] [] t208886 = true := by
  decide +kernel
def t208885 : CertTree := (.branch false t210418 [(7,t210419)])
theorem t208885_ok : checkTreeNode 12 85 16 [1,6,11,8,14,9,4,0,10,2,3] [] [] t208885 = true := by
  dsimp only [t208885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210418_ok,t210419_ok]
  decide +kernel
def t203847 : CertTree := (.branch false t208886 [(7,t208887)])
theorem t203847_ok : checkTreeNode 12 85 15 [1,6,13,8,10,12,4,0,9,2,3] [] [] t203847 = true := by
  dsimp only [t203847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208886_ok,t208887_ok]
  decide +kernel
def t203846 : CertTree := (.conflictDup 4 7 7 9)
theorem t203846_ok : checkTreeNode 12 85 15 [1,6,0,8,11,9,4,14,10,2,3] [] [] t203846 = true := by
  decide +kernel
def t203845 : CertTree := (.conflictDup 1 3 4 6)
theorem t203845_ok : checkTreeNode 12 85 15 [1,6,14,8,11,9,4,0,10,2,3] [] [] t203845 = true := by
  decide +kernel
def t203844 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203844_ok : checkTreeNode 12 85 15 [1,6,0,8,11,9,4,0,10,2,3] [14] [] t203844 = true := by
  decide +kernel
def t203843 : CertTree := (.conflictDup 0 4 7 10)
theorem t203843_ok : checkTreeNode 12 85 15 [1,6,11,8,0,9,4,14,10,2,3] [] [] t203843 = true := by
  decide +kernel
def t203842 : CertTree := (.advance 8 11 t208885)
theorem t203842_ok : checkTreeNode 12 85 15 [1,6,11,8,14,9,4,0,10,2,3] [] [] t203842 = true := by
  dsimp only [t203842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208885_ok]
  decide +kernel
def t203841 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203841_ok : checkTreeNode 12 85 15 [1,6,11,8,0,9,4,0,10,2,3] [14] [] t203841 = true := by
  decide +kernel
def t203762 : CertTree := (.conflictDup 3 5 8 11)
theorem t203762_ok : checkTreeNode 12 85 15 [1,6,11,10,9,4,12,8,14,2,3] [] [] t203762 = true := by
  decide +kernel
def t203761 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203761_ok : checkTreeNode 12 85 15 [1,6,11,10,9,4,12,8,0,2,3] [14] [] t203761 = true := by
  decide +kernel
def t203760 : CertTree := (.conflictDup 6 8 8 11)
theorem t203760_ok : checkTreeNode 12 85 15 [1,6,10,12,9,4,11,8,14,2,3] [] [] t203760 = true := by
  decide +kernel
def t203759 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203759_ok : checkTreeNode 12 85 15 [1,6,10,12,9,4,11,8,0,2,3] [14] [] t203759 = true := by
  decide +kernel
def t191674 : CertTree := (.conflictDup 4 6 7 10)
theorem t191674_ok : checkTreeNode 12 85 14 [1,6,0,8,10,13,4,12,9,2,3] [] [] t191674 = true := by
  decide +kernel
def t191673 : CertTree := (.conflictDup 2 4 7 9)
theorem t191673_ok : checkTreeNode 12 85 14 [1,6,13,8,10,0,4,12,9,2,3] [] [] t191673 = true := by
  decide +kernel
def t191672 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191672_ok : checkTreeNode 12 85 14 [1,6,0,8,10,0,4,12,9,2,3] [13] [] t191672 = true := by
  decide +kernel
def t191671 : CertTree := (.conflictDup 4 6 7 9)
theorem t191671_ok : checkTreeNode 12 85 14 [1,6,0,8,10,12,4,13,9,2,3] [] [] t191671 = true := by
  decide +kernel
def t191670 : CertTree := (.advance 8 11 t203847)
theorem t191670_ok : checkTreeNode 12 85 14 [1,6,13,8,10,12,4,0,9,2,3] [] [] t191670 = true := by
  dsimp only [t191670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203847_ok]
  decide +kernel
def t191669 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191669_ok : checkTreeNode 12 85 14 [1,6,0,8,10,12,4,0,9,2,3] [13] [] t191669 = true := by
  decide +kernel
def t191668 : CertTree := (.branch false t203844 [(2,t203845),(7,t203846)])
theorem t191668_ok : checkTreeNode 12 85 14 [1,6,0,8,11,9,4,0,10,2,3] [] [] t191668 = true := by
  dsimp only [t191668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203844_ok,t203845_ok,t203846_ok]
  decide +kernel
def t191667 : CertTree := (.branch false t203841 [(4,t203842),(7,t203843)])
theorem t191667_ok : checkTreeNode 12 85 14 [1,6,11,8,0,9,4,0,10,2,3] [] [] t191667 = true := by
  dsimp only [t191667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203841_ok,t203842_ok,t203843_ok]
  decide +kernel
def t191489 : CertTree := (.branch false t203761 [(8,t203762)])
theorem t191489_ok : checkTreeNode 12 85 14 [1,6,11,10,9,4,12,8,0,2,3] [] [] t191489 = true := by
  dsimp only [t191489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203761_ok,t203762_ok]
  decide +kernel
def t191488 : CertTree := (.branch false t203759 [(8,t203760)])
theorem t191488_ok : checkTreeNode 12 85 14 [1,6,10,12,9,4,11,8,0,2,3] [] [] t191488 = true := by
  dsimp only [t191488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203759_ok,t203760_ok]
  decide +kernel
def t167397 : CertTree := (.branch false t191672 [(2,t191673),(5,t191674)])
theorem t167397_ok : checkTreeNode 12 85 13 [1,6,0,8,10,0,4,12,9,2,3] [] [] t167397 = true := by
  dsimp only [t167397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191672_ok,t191673_ok,t191674_ok]
  decide +kernel
def t167396 : CertTree := (.branch false t191669 [(2,t191670),(7,t191671)])
theorem t167396_ok : checkTreeNode 12 85 13 [1,6,0,8,10,12,4,0,9,2,3] [] [] t167396 = true := by
  dsimp only [t167396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191669_ok,t191670_ok,t191671_ok]
  decide +kernel
def t167395 : CertTree := (.conflictDup 1 3 3 5)
theorem t167395_ok : checkTreeNode 12 85 13 [1,6,12,8,10,0,4,0,9,2,3] [] [] t167395 = true := by
  decide +kernel
def t167394 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t167394_ok : checkTreeNode 12 85 13 [1,6,0,8,10,0,4,0,9,2,3] [12] [] t167394 = true := by
  decide +kernel
def t167393 : CertTree := (.conflictDup 5 7 8 10)
theorem t167393_ok : checkTreeNode 12 85 13 [1,6,0,8,11,10,4,9,12,2,3] [] [] t167393 = true := by
  decide +kernel
def t167392 : CertTree := (.conflictDup 0 3 3 5)
theorem t167392_ok : checkTreeNode 12 85 13 [1,6,12,8,11,10,4,9,0,2,3] [] [] t167392 = true := by
  decide +kernel
def t167391 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167391_ok : checkTreeNode 12 85 13 [1,6,0,8,11,10,4,9,0,2,3] [12] [] t167391 = true := by
  decide +kernel
def t167390 : CertTree := (.conflictDup 1 3 8 11)
theorem t167390_ok : checkTreeNode 12 85 13 [1,6,11,8,0,10,4,9,12,2,3] [] [] t167390 = true := by
  decide +kernel
def t167389 : CertTree := (.conflictDup 0 4 4 7)
theorem t167389_ok : checkTreeNode 12 85 13 [1,6,11,8,12,10,4,9,0,2,3] [] [] t167389 = true := by
  decide +kernel
def t167388 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167388_ok : checkTreeNode 12 85 13 [1,6,11,8,0,10,4,9,0,2,3] [12] [] t167388 = true := by
  decide +kernel
def t167387 : CertTree := (.conflictDup 4 6 7 9)
theorem t167387_ok : checkTreeNode 12 85 13 [1,6,0,8,10,11,4,9,12,2,3] [] [] t167387 = true := by
  decide +kernel
def t167386 : CertTree := (.conflictDup 1 3 3 5)
theorem t167386_ok : checkTreeNode 12 85 13 [1,6,12,8,10,11,4,9,0,2,3] [] [] t167386 = true := by
  decide +kernel
def t167385 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167385_ok : checkTreeNode 12 85 13 [1,6,0,8,10,11,4,9,0,2,3] [12] [] t167385 = true := by
  decide +kernel
def t167384 : CertTree := (.conflictDup 0 3 8 11)
theorem t167384_ok : checkTreeNode 12 85 13 [1,6,10,8,11,0,4,9,12,2,3] [] [] t167384 = true := by
  decide +kernel
def t167383 : CertTree := (.conflictDup 0 4 5 8)
theorem t167383_ok : checkTreeNode 12 85 13 [1,6,10,8,11,12,4,9,0,2,3] [] [] t167383 = true := by
  decide +kernel
def t167382 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167382_ok : checkTreeNode 12 85 13 [1,6,10,8,11,0,4,9,0,2,3] [12] [] t167382 = true := by
  decide +kernel
def t167381 : CertTree := (.advance 5 7 t191668)
theorem t167381_ok : checkTreeNode 12 85 13 [1,6,0,8,11,9,4,0,10,2,3] [] [] t167381 = true := by
  dsimp only [t167381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191668_ok]
  decide +kernel
def t167380 : CertTree := (.advance 5 7 t191667)
theorem t167380_ok : checkTreeNode 12 85 13 [1,6,11,8,0,9,4,0,10,2,3] [] [] t167380 = true := by
  dsimp only [t167380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191667_ok]
  decide +kernel
def t167379 : CertTree := (.conflictDup 6 8 8 10)
theorem t167379_ok : checkTreeNode 12 85 13 [1,6,0,8,11,9,4,10,12,2,3] [] [] t167379 = true := by
  decide +kernel
def t167378 : CertTree := (.conflictDup 2 4 4 6)
theorem t167378_ok : checkTreeNode 12 85 13 [1,6,12,8,11,9,4,10,0,2,3] [] [] t167378 = true := by
  decide +kernel
def t167377 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167377_ok : checkTreeNode 12 85 13 [1,6,0,8,11,9,4,10,0,2,3] [12] [] t167377 = true := by
  decide +kernel
def t167376 : CertTree := (.conflictDup 1 3 8 11)
theorem t167376_ok : checkTreeNode 12 85 13 [1,6,11,8,0,9,4,10,12,2,3] [] [] t167376 = true := by
  decide +kernel
def t167375 : CertTree := (.conflictDup 1 4 4 7)
theorem t167375_ok : checkTreeNode 12 85 13 [1,6,11,8,12,9,4,10,0,2,3] [] [] t167375 = true := by
  decide +kernel
def t167374 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167374_ok : checkTreeNode 12 85 13 [1,6,11,8,0,9,4,10,0,2,3] [12] [] t167374 = true := by
  decide +kernel
def t167373 : CertTree := (.conflictDup 4 7 7 9)
theorem t167373_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,4,11,12,2,3] [] [] t167373 = true := by
  decide +kernel
def t167372 : CertTree := (.conflictDup 0 3 4 6)
theorem t167372_ok : checkTreeNode 12 85 13 [1,6,12,8,10,9,4,11,0,2,3] [] [] t167372 = true := by
  decide +kernel
def t167371 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167371_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,4,11,0,2,3] [12] [] t167371 = true := by
  decide +kernel
def t167370 : CertTree := (.conflictDup 5 7 8 11)
theorem t167370_ok : checkTreeNode 12 85 13 [1,6,0,8,9,12,4,10,11,2,3] [] [] t167370 = true := by
  decide +kernel
def t167369 : CertTree := (.conflictDup 1 4 7 11)
theorem t167369_ok : checkTreeNode 12 85 13 [1,6,12,8,9,0,4,10,11,2,3] [] [] t167369 = true := by
  decide +kernel
def t167368 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t167368_ok : checkTreeNode 12 85 13 [1,6,0,8,9,0,4,10,11,2,3] [12] [] t167368 = true := by
  decide +kernel
def t167367 : CertTree := (.conflictDup 3 5 8 11)
theorem t167367_ok : checkTreeNode 12 85 13 [1,6,0,8,9,11,4,10,12,2,3] [] [] t167367 = true := by
  decide +kernel
def t167366 : CertTree := (.conflictDup 2 4 4 6)
theorem t167366_ok : checkTreeNode 12 85 13 [1,6,12,8,9,11,4,10,0,2,3] [] [] t167366 = true := by
  decide +kernel
def t167365 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167365_ok : checkTreeNode 12 85 13 [1,6,0,8,9,11,4,10,0,2,3] [12] [] t167365 = true := by
  decide +kernel
def t167364 : CertTree := (.conflictDup 6 8 8 11)
theorem t167364_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,4,12,11,2,3] [] [] t167364 = true := by
  decide +kernel
def t167363 : CertTree := (.conflictDup 0 3 4 6)
theorem t167363_ok : checkTreeNode 12 85 13 [1,6,12,8,9,10,4,0,11,2,3] [] [] t167363 = true := by
  decide +kernel
def t167362 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t167362_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,4,0,11,2,3] [12] [] t167362 = true := by
  decide +kernel
def t167361 : CertTree := (.conflictDup 3 5 8 11)
theorem t167361_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,4,11,12,2,3] [] [] t167361 = true := by
  decide +kernel
def t167360 : CertTree := (.conflictDup 0 3 4 6)
theorem t167360_ok : checkTreeNode 12 85 13 [1,6,12,8,9,10,4,11,0,2,3] [] [] t167360 = true := by
  decide +kernel
def t167359 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167359_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,4,11,0,2,3] [12] [] t167359 = true := by
  decide +kernel
def t167358 : CertTree := (.conflictDup 2 4 8 11)
theorem t167358_ok : checkTreeNode 12 85 13 [1,6,9,8,11,0,4,10,12,2,3] [] [] t167358 = true := by
  decide +kernel
def t167357 : CertTree := (.conflictDup 0 3 5 7)
theorem t167357_ok : checkTreeNode 12 85 13 [1,6,9,8,11,12,4,10,0,2,3] [] [] t167357 = true := by
  decide +kernel
def t167356 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167356_ok : checkTreeNode 12 85 13 [1,6,9,8,11,0,4,10,0,2,3] [12] [] t167356 = true := by
  decide +kernel
def t167355 : CertTree := (.conflictDup 2 4 8 11)
theorem t167355_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,4,0,12,2,3] [] [] t167355 = true := by
  decide +kernel
def t167354 : CertTree := (.conflictDup 0 3 6 8)
theorem t167354_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,4,12,0,2,3] [] [] t167354 = true := by
  decide +kernel
def t167353 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t167353_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,4,0,0,2,3] [12] [] t167353 = true := by
  decide +kernel
def t167352 : CertTree := (.conflictDup 1 3 8 10)
theorem t167352_ok : checkTreeNode 12 85 13 [1,6,8,11,10,0,4,9,12,2,3] [] [] t167352 = true := by
  decide +kernel
def t167351 : CertTree := (.conflictDup 1 4 5 8)
theorem t167351_ok : checkTreeNode 12 85 13 [1,6,8,11,10,12,4,9,0,2,3] [] [] t167351 = true := by
  decide +kernel
def t167350 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167350_ok : checkTreeNode 12 85 13 [1,6,8,11,10,0,4,9,0,2,3] [12] [] t167350 = true := by
  decide +kernel
def t167349 : CertTree := (.conflictDup 1 3 8 10)
theorem t167349_ok : checkTreeNode 12 85 13 [1,6,8,10,11,0,4,9,12,2,3] [] [] t167349 = true := by
  decide +kernel
def t167348 : CertTree := (.conflictDup 0 4 5 8)
theorem t167348_ok : checkTreeNode 12 85 13 [1,6,8,10,11,12,4,9,0,2,3] [] [] t167348 = true := by
  decide +kernel
def t167347 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167347_ok : checkTreeNode 12 85 13 [1,6,8,10,11,0,4,9,0,2,3] [12] [] t167347 = true := by
  decide +kernel
def t167043 : CertTree := (.conflictDup 5 7 8 10)
theorem t167043_ok : checkTreeNode 12 85 13 [1,6,0,11,9,4,10,8,12,2,3] [] [] t167043 = true := by
  decide +kernel
def t167042 : CertTree := (.conflictDup 1 3 6 8)
theorem t167042_ok : checkTreeNode 12 85 13 [1,6,12,11,9,4,10,8,0,2,3] [] [] t167042 = true := by
  decide +kernel
def t167041 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167041_ok : checkTreeNode 12 85 13 [1,6,0,11,9,4,10,8,0,2,3] [12] [] t167041 = true := by
  decide +kernel
def t167040 : CertTree := (.conflictDup 1 3 8 11)
theorem t167040_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,0,8,12,2,3] [] [] t167040 = true := by
  decide +kernel
def t167039 : CertTree := (.advance 4 6 t191489)
theorem t167039_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,12,8,0,2,3] [] [] t167039 = true := by
  dsimp only [t167039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191489_ok]
  decide +kernel
def t167038 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167038_ok : checkTreeNode 12 85 13 [1,6,11,10,9,4,0,8,0,2,3] [12] [] t167038 = true := by
  decide +kernel
def t167037 : CertTree := (.conflictDup 0 3 8 11)
theorem t167037_ok : checkTreeNode 12 85 13 [1,6,10,0,9,4,11,8,12,2,3] [] [] t167037 = true := by
  decide +kernel
def t167036 : CertTree := (.advance 4 6 t191488)
theorem t167036_ok : checkTreeNode 12 85 13 [1,6,10,12,9,4,11,8,0,2,3] [] [] t167036 = true := by
  dsimp only [t167036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191488_ok]
  decide +kernel
def t167035 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t167035_ok : checkTreeNode 12 85 13 [1,6,10,0,9,4,11,8,0,2,3] [12] [] t167035 = true := by
  decide +kernel
def t167034 : CertTree := (.conflictDup 0 3 8 11)
theorem t167034_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,0,8,12,2,3] [] [] t167034 = true := by
  decide +kernel
def t167033 : CertTree := (.conflictDup 3 5 6 8)
theorem t167033_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,12,8,0,2,3] [] [] t167033 = true := by
  decide +kernel
def t167032 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167032_ok : checkTreeNode 12 85 13 [1,6,10,11,9,4,0,8,0,2,3] [12] [] t167032 = true := by
  decide +kernel
def t167031 : CertTree := (.conflictDup 4 6 8 11)
theorem t167031_ok : checkTreeNode 12 85 13 [1,6,0,9,12,4,10,8,11,2,3] [] [] t167031 = true := by
  decide +kernel
def t167030 : CertTree := (.conflictDup 2 4 7 10)
theorem t167030_ok : checkTreeNode 12 85 13 [1,6,12,9,0,4,10,8,11,2,3] [] [] t167030 = true := by
  decide +kernel
def t167029 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t167029_ok : checkTreeNode 12 85 13 [1,6,0,9,0,4,10,8,11,2,3] [12] [] t167029 = true := by
  decide +kernel
def t167028 : CertTree := (.conflictDup 5 7 8 10)
theorem t167028_ok : checkTreeNode 12 85 13 [1,6,0,9,11,4,10,8,12,2,3] [] [] t167028 = true := by
  decide +kernel
def t167027 : CertTree := (.conflictDup 1 3 6 8)
theorem t167027_ok : checkTreeNode 12 85 13 [1,6,12,9,11,4,10,8,0,2,3] [] [] t167027 = true := by
  decide +kernel
def t167026 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167026_ok : checkTreeNode 12 85 13 [1,6,0,9,11,4,10,8,0,2,3] [12] [] t167026 = true := by
  decide +kernel
def t167025 : CertTree := (.conflictDup 1 3 8 11)
theorem t167025_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,0,8,12,2,3] [] [] t167025 = true := by
  decide +kernel
def t167024 : CertTree := (.conflictDup 2 4 6 8)
theorem t167024_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,12,8,0,2,3] [] [] t167024 = true := by
  decide +kernel
def t167023 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167023_ok : checkTreeNode 12 85 13 [1,6,11,9,10,4,0,8,0,2,3] [12] [] t167023 = true := by
  decide +kernel
def t167022 : CertTree := (.conflictDup 0 3 8 11)
theorem t167022_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,0,8,12,2,3] [] [] t167022 = true := by
  decide +kernel
def t167021 : CertTree := (.conflictDup 3 5 6 8)
theorem t167021_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,12,8,0,2,3] [] [] t167021 = true := by
  decide +kernel
def t167020 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167020_ok : checkTreeNode 12 85 13 [1,6,10,9,11,4,0,8,0,2,3] [12] [] t167020 = true := by
  decide +kernel
def t167019 : CertTree := (.conflictDup 5 7 8 10)
theorem t167019_ok : checkTreeNode 12 85 13 [1,6,9,11,0,4,10,8,12,2,3] [] [] t167019 = true := by
  decide +kernel
def t167018 : CertTree := (.conflictDup 1 4 4 7)
theorem t167018_ok : checkTreeNode 12 85 13 [1,6,9,11,12,4,10,8,0,2,3] [] [] t167018 = true := by
  decide +kernel
def t167017 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167017_ok : checkTreeNode 12 85 13 [1,6,9,11,0,4,10,8,0,2,3] [12] [] t167017 = true := by
  decide +kernel
def t167016 : CertTree := (.conflictDup 4 6 8 10)
theorem t167016_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,0,8,12,2,3] [] [] t167016 = true := by
  decide +kernel
def t167015 : CertTree := (.conflictDup 2 4 6 8)
theorem t167015_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,12,8,0,2,3] [] [] t167015 = true := by
  decide +kernel
def t167014 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167014_ok : checkTreeNode 12 85 13 [1,6,9,11,10,4,0,8,0,2,3] [12] [] t167014 = true := by
  decide +kernel
def t131685 : CertTree := (.branch false t167394 [(2,t167395),(5,t167396),(7,t167397)])
theorem t131685_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,4,0,9,2,3] [] [] t131685 = true := by
  dsimp only [t131685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167394_ok,t167395_ok,t167396_ok,t167397_ok]
  decide +kernel
def t131684 : CertTree := (.conflictDup 6 8 8 10)
theorem t131684_ok : checkTreeNode 12 85 12 [1,6,0,8,0,10,4,9,11,2,3] [] [] t131684 = true := by
  decide +kernel
def t131683 : CertTree := (.branch false t167391 [(2,t167392),(8,t167393)])
theorem t131683_ok : checkTreeNode 12 85 12 [1,6,0,8,11,10,4,9,0,2,3] [] [] t131683 = true := by
  dsimp only [t131683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167391_ok,t167392_ok,t167393_ok]
  decide +kernel
def t131682 : CertTree := (.branch false t167388 [(4,t167389),(8,t167390)])
theorem t131682_ok : checkTreeNode 12 85 12 [1,6,11,8,0,10,4,9,0,2,3] [] [] t131682 = true := by
  dsimp only [t131682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167388_ok,t167389_ok,t167390_ok]
  decide +kernel
def t131681 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131681_ok : checkTreeNode 12 85 12 [1,6,0,8,0,10,4,9,0,2,3] [11] [] t131681 = true := by
  decide +kernel
def t131680 : CertTree := (.conflictDup 6 8 8 10)
theorem t131680_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,4,9,11,2,3] [] [] t131680 = true := by
  decide +kernel
def t131679 : CertTree := (.branch false t167385 [(2,t167386),(8,t167387)])
theorem t131679_ok : checkTreeNode 12 85 12 [1,6,0,8,10,11,4,9,0,2,3] [] [] t131679 = true := by
  dsimp only [t131679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167385_ok,t167386_ok,t167387_ok]
  decide +kernel
def t131678 : CertTree := (.conflictDup 0 3 3 5)
theorem t131678_ok : checkTreeNode 12 85 12 [1,6,11,8,10,0,4,9,0,2,3] [] [] t131678 = true := by
  decide +kernel
def t131677 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131677_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,4,9,0,2,3] [11] [] t131677 = true := by
  decide +kernel
def t131676 : CertTree := (.conflictDup 1 3 8 11)
theorem t131676_ok : checkTreeNode 12 85 12 [1,6,10,8,0,0,4,9,11,2,3] [] [] t131676 = true := by
  decide +kernel
def t131675 : CertTree := (.conflictDup 1 4 5 8)
theorem t131675_ok : checkTreeNode 12 85 12 [1,6,10,8,0,11,4,9,0,2,3] [] [] t131675 = true := by
  decide +kernel
def t131674 : CertTree := (.branch false t167382 [(5,t167383),(8,t167384)])
theorem t131674_ok : checkTreeNode 12 85 12 [1,6,10,8,11,0,4,9,0,2,3] [] [] t131674 = true := by
  dsimp only [t131674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167382_ok,t167383_ok,t167384_ok]
  decide +kernel
def t131673 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131673_ok : checkTreeNode 12 85 12 [1,6,10,8,0,0,4,9,0,2,3] [11] [] t131673 = true := by
  decide +kernel
def t131672 : CertTree := (.conflictDup 6 8 8 11)
theorem t131672_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,4,11,10,2,3] [] [] t131672 = true := by
  decide +kernel
def t131671 : CertTree := (.advance 8 10 t167381)
theorem t131671_ok : checkTreeNode 12 85 12 [1,6,0,8,11,9,4,0,10,2,3] [] [] t131671 = true := by
  dsimp only [t131671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167381_ok]
  decide +kernel
def t131670 : CertTree := (.advance 8 10 t167380)
theorem t131670_ok : checkTreeNode 12 85 12 [1,6,11,8,0,9,4,0,10,2,3] [] [] t131670 = true := by
  dsimp only [t131670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167380_ok]
  decide +kernel
def t131669 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t131669_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,4,0,10,2,3] [11] [] t131669 = true := by
  decide +kernel
def t131668 : CertTree := (.conflictDup 5 7 8 10)
theorem t131668_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,4,10,11,2,3] [] [] t131668 = true := by
  decide +kernel
def t131667 : CertTree := (.branch false t167377 [(2,t167378),(8,t167379)])
theorem t131667_ok : checkTreeNode 12 85 12 [1,6,0,8,11,9,4,10,0,2,3] [] [] t131667 = true := by
  dsimp only [t131667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167377_ok,t167378_ok,t167379_ok]
  decide +kernel
def t131666 : CertTree := (.branch false t167374 [(4,t167375),(8,t167376)])
theorem t131666_ok : checkTreeNode 12 85 12 [1,6,11,8,0,9,4,10,0,2,3] [] [] t131666 = true := by
  dsimp only [t131666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167374_ok,t167375_ok,t167376_ok]
  decide +kernel
def t131665 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131665_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,4,10,0,2,3] [11] [] t131665 = true := by
  decide +kernel
def t131664 : CertTree := (.conflictDup 5 7 8 10)
theorem t131664_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,4,0,11,2,3] [] [] t131664 = true := by
  decide +kernel
def t131663 : CertTree := (.branch false t167371 [(2,t167372),(8,t167373)])
theorem t131663_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,4,11,0,2,3] [] [] t131663 = true := by
  dsimp only [t131663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167371_ok,t167372_ok,t167373_ok]
  decide +kernel
def t131662 : CertTree := (.conflictDup 2 4 4 6)
theorem t131662_ok : checkTreeNode 12 85 12 [1,6,11,8,10,9,4,0,0,2,3] [] [] t131662 = true := by
  decide +kernel
def t131661 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131661_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,4,0,0,2,3] [11] [] t131661 = true := by
  decide +kernel
def t131660 : CertTree := (.conflictDup 1 3 8 11)
theorem t131660_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,4,0,11,2,3] [] [] t131660 = true := by
  decide +kernel
def t131659 : CertTree := (.conflictDup 1 4 5 8)
theorem t131659_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,4,11,0,2,3] [] [] t131659 = true := by
  decide +kernel
def t131658 : CertTree := (.conflictDup 1 4 4 7)
theorem t131658_ok : checkTreeNode 12 85 12 [1,6,10,8,11,9,4,0,0,2,3] [] [] t131658 = true := by
  decide +kernel
def t131657 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131657_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,4,0,0,2,3] [11] [] t131657 = true := by
  decide +kernel
def t131656 : CertTree := (.conflictDup 6 8 8 11)
theorem t131656_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,4,11,10,2,3] [] [] t131656 = true := by
  decide +kernel
def t131655 : CertTree := (.conflictDup 5 7 8 11)
theorem t131655_ok : checkTreeNode 12 85 12 [1,6,0,8,9,11,4,0,10,2,3] [] [] t131655 = true := by
  decide +kernel
def t131654 : CertTree := (.conflictDup 1 3 3 5)
theorem t131654_ok : checkTreeNode 12 85 12 [1,6,11,8,9,0,4,0,10,2,3] [] [] t131654 = true := by
  decide +kernel
def t131653 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t131653_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,4,0,10,2,3] [11] [] t131653 = true := by
  decide +kernel
def t131652 : CertTree := (.branch false t167368 [(2,t167369),(5,t167370)])
theorem t131652_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,4,10,11,2,3] [] [] t131652 = true := by
  dsimp only [t131652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167368_ok,t167369_ok,t167370_ok]
  decide +kernel
def t131651 : CertTree := (.branch false t167365 [(2,t167366),(8,t167367)])
theorem t131651_ok : checkTreeNode 12 85 12 [1,6,0,8,9,11,4,10,0,2,3] [] [] t131651 = true := by
  dsimp only [t131651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167365_ok,t167366_ok,t167367_ok]
  decide +kernel
def t131650 : CertTree := (.conflictDup 1 3 3 5)
theorem t131650_ok : checkTreeNode 12 85 12 [1,6,11,8,9,0,4,10,0,2,3] [] [] t131650 = true := by
  decide +kernel
def t131649 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131649_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,4,10,0,2,3] [11] [] t131649 = true := by
  decide +kernel
def t131648 : CertTree := (.branch false t167362 [(2,t167363),(7,t167364)])
theorem t131648_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,4,0,11,2,3] [] [] t131648 = true := by
  dsimp only [t131648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167362_ok,t167363_ok,t167364_ok]
  decide +kernel
def t131647 : CertTree := (.branch false t167359 [(2,t167360),(8,t167361)])
theorem t131647_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,4,11,0,2,3] [] [] t131647 = true := by
  dsimp only [t131647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167359_ok,t167360_ok,t167361_ok]
  decide +kernel
def t131646 : CertTree := (.conflictDup 2 4 4 6)
theorem t131646_ok : checkTreeNode 12 85 12 [1,6,11,8,9,10,4,0,0,2,3] [] [] t131646 = true := by
  decide +kernel
def t131645 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131645_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,4,0,0,2,3] [11] [] t131645 = true := by
  decide +kernel
def t131644 : CertTree := (.conflictDup 0 3 8 11)
theorem t131644_ok : checkTreeNode 12 85 12 [1,6,9,8,0,0,4,10,11,2,3] [] [] t131644 = true := by
  decide +kernel
def t131643 : CertTree := (.conflictDup 1 3 5 7)
theorem t131643_ok : checkTreeNode 12 85 12 [1,6,9,8,0,11,4,10,0,2,3] [] [] t131643 = true := by
  decide +kernel
def t131642 : CertTree := (.branch false t167356 [(5,t167357),(8,t167358)])
theorem t131642_ok : checkTreeNode 12 85 12 [1,6,9,8,11,0,4,10,0,2,3] [] [] t131642 = true := by
  dsimp only [t131642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167356_ok,t167357_ok,t167358_ok]
  decide +kernel
def t131641 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131641_ok : checkTreeNode 12 85 12 [1,6,9,8,0,0,4,10,0,2,3] [11] [] t131641 = true := by
  decide +kernel
def t131640 : CertTree := (.conflictDup 0 3 8 11)
theorem t131640_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,4,0,11,2,3] [] [] t131640 = true := by
  decide +kernel
def t131639 : CertTree := (.conflictDup 1 3 6 8)
theorem t131639_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,4,11,0,2,3] [] [] t131639 = true := by
  decide +kernel
def t131638 : CertTree := (.branch false t167353 [(7,t167354),(8,t167355)])
theorem t131638_ok : checkTreeNode 12 85 12 [1,6,9,8,11,10,4,0,0,2,3] [] [] t131638 = true := by
  dsimp only [t131638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167353_ok,t167354_ok,t167355_ok]
  decide +kernel
def t131637 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131637_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,4,0,0,2,3] [11] [] t131637 = true := by
  decide +kernel
def t131636 : CertTree := (.conflictDup 0 3 8 11)
theorem t131636_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,4,0,11,2,3] [] [] t131636 = true := by
  decide +kernel
def t131635 : CertTree := (.conflictDup 1 3 6 8)
theorem t131635_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,4,11,0,2,3] [] [] t131635 = true := by
  decide +kernel
def t131634 : CertTree := (.conflictDup 1 3 5 7)
theorem t131634_ok : checkTreeNode 12 85 12 [1,6,9,8,10,11,4,0,0,2,3] [] [] t131634 = true := by
  decide +kernel
def t131633 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131633_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,4,0,0,2,3] [11] [] t131633 = true := by
  decide +kernel
def t131632 : CertTree := (.conflictDup 6 8 8 10)
theorem t131632_ok : checkTreeNode 12 85 12 [1,6,8,0,10,0,4,9,11,2,3] [] [] t131632 = true := by
  decide +kernel
def t131631 : CertTree := (.conflictDup 0 3 5 7)
theorem t131631_ok : checkTreeNode 12 85 12 [1,6,8,0,10,11,4,9,0,2,3] [] [] t131631 = true := by
  decide +kernel
def t131630 : CertTree := (.branch false t167350 [(5,t167351),(8,t167352)])
theorem t131630_ok : checkTreeNode 12 85 12 [1,6,8,11,10,0,4,9,0,2,3] [] [] t131630 = true := by
  dsimp only [t131630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167350_ok,t167351_ok,t167352_ok]
  decide +kernel
def t131629 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131629_ok : checkTreeNode 12 85 12 [1,6,8,0,10,0,4,9,0,2,3] [11] [] t131629 = true := by
  decide +kernel
def t131628 : CertTree := (.conflictDup 6 8 8 10)
theorem t131628_ok : checkTreeNode 12 85 12 [1,6,8,10,0,0,4,9,11,2,3] [] [] t131628 = true := by
  decide +kernel
def t131627 : CertTree := (.conflictDup 1 4 5 8)
theorem t131627_ok : checkTreeNode 12 85 12 [1,6,8,10,0,11,4,9,0,2,3] [] [] t131627 = true := by
  decide +kernel
def t131626 : CertTree := (.branch false t167347 [(5,t167348),(8,t167349)])
theorem t131626_ok : checkTreeNode 12 85 12 [1,6,8,10,11,0,4,9,0,2,3] [] [] t131626 = true := by
  dsimp only [t131626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167347_ok,t167348_ok,t167349_ok]
  decide +kernel
def t131625 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131625_ok : checkTreeNode 12 85 12 [1,6,8,10,0,0,4,9,0,2,3] [11] [] t131625 = true := by
  decide +kernel
def t131624 : CertTree := (.conflictDup 5 7 8 10)
theorem t131624_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,4,0,11,2,3] [] [] t131624 = true := by
  decide +kernel
def t131623 : CertTree := (.conflictDup 0 3 6 8)
theorem t131623_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,4,11,0,2,3] [] [] t131623 = true := by
  decide +kernel
def t131622 : CertTree := (.conflictDup 2 4 4 6)
theorem t131622_ok : checkTreeNode 12 85 12 [1,6,8,11,10,9,4,0,0,2,3] [] [] t131622 = true := by
  decide +kernel
def t131621 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t131621_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,4,0,0,2,3] [11] [] t131621 = true := by
  decide +kernel
def t131620 : CertTree := (.conflictDup 5 7 8 10)
theorem t131620_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,4,0,11,2,3] [] [] t131620 = true := by
  decide +kernel
def t131619 : CertTree := (.conflictDup 0 3 6 8)
theorem t131619_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,4,11,0,2,3] [] [] t131619 = true := by
  decide +kernel
def t131618 : CertTree := (.conflictDup 1 4 4 7)
theorem t131618_ok : checkTreeNode 12 85 12 [1,6,8,10,11,9,4,0,0,2,3] [] [] t131618 = true := by
  decide +kernel
def t131617 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131617_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,4,0,0,2,3] [11] [] t131617 = true := by
  decide +kernel
def t131616 : CertTree := (.dual 2 [(1,p 0x44841c398c)] [])
theorem t131616_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,4,0,11,2,3] [] [] t131616 = true := by
  decide +kernel
def t131615 : CertTree := (.conflictDup 0 3 6 8)
theorem t131615_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,4,11,0,2,3] [] [] t131615 = true := by
  decide +kernel
def t131614 : CertTree := (.conflictDup 0 3 5 7)
theorem t131614_ok : checkTreeNode 12 85 12 [1,6,8,10,9,11,4,0,0,2,3] [] [] t131614 = true := by
  decide +kernel
def t131613 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131613_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,4,0,0,2,3] [11] [] t131613 = true := by
  decide +kernel
def t131612 : CertTree := (.dual 2 [(1,p 0x44841c398c)] [])
theorem t131612_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,4,0,11,2,3] [] [] t131612 = true := by
  decide +kernel
def t131611 : CertTree := (.conflictDup 0 3 6 8)
theorem t131611_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,4,11,0,2,3] [] [] t131611 = true := by
  decide +kernel
def t131610 : CertTree := (.conflictDup 0 3 5 7)
theorem t131610_ok : checkTreeNode 12 85 12 [1,6,8,9,10,11,4,0,0,2,3] [] [] t131610 = true := by
  decide +kernel
def t131609 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131609_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,4,0,0,2,3] [11] [] t131609 = true := by
  decide +kernel
def t131271 : CertTree := (.conflictDup 5 7 8 10)
theorem t131271_ok : checkTreeNode 12 85 12 [1,6,0,0,10,4,9,8,11,2,3] [] [] t131271 = true := by
  decide +kernel
def t131270 : CertTree := (.conflictDup 3 5 5 8)
theorem t131270_ok : checkTreeNode 12 85 12 [1,6,0,11,10,4,9,8,0,2,3] [] [] t131270 = true := by
  decide +kernel
def t131269 : CertTree := (.conflictDup 1 3 6 8)
theorem t131269_ok : checkTreeNode 12 85 12 [1,6,11,0,10,4,9,8,0,2,3] [] [] t131269 = true := by
  decide +kernel
def t131268 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131268_ok : checkTreeNode 12 85 12 [1,6,0,0,10,4,9,8,0,2,3] [11] [] t131268 = true := by
  decide +kernel
def t131267 : CertTree := (.conflictDup 5 7 8 10)
theorem t131267_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,9,8,11,2,3] [] [] t131267 = true := by
  decide +kernel
def t131266 : CertTree := (.conflictDup 3 5 5 8)
theorem t131266_ok : checkTreeNode 12 85 12 [1,6,0,10,11,4,9,8,0,2,3] [] [] t131266 = true := by
  decide +kernel
def t131265 : CertTree := (.conflictDup 1 3 6 8)
theorem t131265_ok : checkTreeNode 12 85 12 [1,6,11,10,0,4,9,8,0,2,3] [] [] t131265 = true := by
  decide +kernel
def t131264 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131264_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,9,8,0,2,3] [11] [] t131264 = true := by
  decide +kernel
def t131263 : CertTree := (.conflictDup 5 7 8 11)
theorem t131263_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,11,8,10,2,3] [] [] t131263 = true := by
  decide +kernel
def t131262 : CertTree := (.conflictDup 3 5 7 10)
theorem t131262_ok : checkTreeNode 12 85 12 [1,6,0,11,9,4,0,8,10,2,3] [] [] t131262 = true := by
  decide +kernel
def t131261 : CertTree := (.conflictDup 0 3 7 9)
theorem t131261_ok : checkTreeNode 12 85 12 [1,6,11,0,9,4,0,8,10,2,3] [] [] t131261 = true := by
  decide +kernel
def t131260 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t131260_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,0,8,10,2,3] [11] [] t131260 = true := by
  decide +kernel
def t131259 : CertTree := (.conflictDup 4 6 8 10)
theorem t131259_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,10,8,11,2,3] [] [] t131259 = true := by
  decide +kernel
def t131258 : CertTree := (.branch false t167041 [(2,t167042),(8,t167043)])
theorem t131258_ok : checkTreeNode 12 85 12 [1,6,0,11,9,4,10,8,0,2,3] [] [] t131258 = true := by
  dsimp only [t131258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167041_ok,t167042_ok,t167043_ok]
  decide +kernel
def t131257 : CertTree := (.conflictDup 0 3 6 8)
theorem t131257_ok : checkTreeNode 12 85 12 [1,6,11,0,9,4,10,8,0,2,3] [] [] t131257 = true := by
  decide +kernel
def t131256 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131256_ok : checkTreeNode 12 85 12 [1,6,0,0,9,4,10,8,0,2,3] [11] [] t131256 = true := by
  decide +kernel
def t131255 : CertTree := (.conflictDup 4 6 8 10)
theorem t131255_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,0,8,11,2,3] [] [] t131255 = true := by
  decide +kernel
def t131254 : CertTree := (.conflictDup 3 5 6 8)
theorem t131254_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,11,8,0,2,3] [] [] t131254 = true := by
  decide +kernel
def t131253 : CertTree := (.branch false t167038 [(6,t167039),(8,t167040)])
theorem t131253_ok : checkTreeNode 12 85 12 [1,6,11,10,9,4,0,8,0,2,3] [] [] t131253 = true := by
  dsimp only [t131253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167038_ok,t167039_ok,t167040_ok]
  decide +kernel
def t131252 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131252_ok : checkTreeNode 12 85 12 [1,6,0,10,9,4,0,8,0,2,3] [11] [] t131252 = true := by
  decide +kernel
def t131251 : CertTree := (.conflictDup 1 3 8 11)
theorem t131251_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,0,8,11,2,3] [] [] t131251 = true := by
  decide +kernel
def t131250 : CertTree := (.branch false t167035 [(3,t167036),(8,t167037)])
theorem t131250_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,11,8,0,2,3] [] [] t131250 = true := by
  dsimp only [t131250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167035_ok,t167036_ok,t167037_ok]
  decide +kernel
def t131249 : CertTree := (.branch false t167032 [(6,t167033),(8,t167034)])
theorem t131249_ok : checkTreeNode 12 85 12 [1,6,10,11,9,4,0,8,0,2,3] [] [] t131249 = true := by
  dsimp only [t131249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167032_ok,t167033_ok,t167034_ok]
  decide +kernel
def t131248 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131248_ok : checkTreeNode 12 85 12 [1,6,10,0,9,4,0,8,0,2,3] [11] [] t131248 = true := by
  decide +kernel
def t131247 : CertTree := (.conflictDup 5 7 8 11)
theorem t131247_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,11,8,10,2,3] [] [] t131247 = true := by
  decide +kernel
def t131246 : CertTree := (.conflictDup 4 6 8 11)
theorem t131246_ok : checkTreeNode 12 85 12 [1,6,0,9,11,4,0,8,10,2,3] [] [] t131246 = true := by
  decide +kernel
def t131245 : CertTree := (.conflictDup 2 4 7 10)
theorem t131245_ok : checkTreeNode 12 85 12 [1,6,11,9,0,4,0,8,10,2,3] [] [] t131245 = true := by
  decide +kernel
def t131244 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t131244_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,0,8,10,2,3] [11] [] t131244 = true := by
  decide +kernel
def t131243 : CertTree := (.branch false t167029 [(2,t167030),(4,t167031)])
theorem t131243_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,10,8,11,2,3] [] [] t131243 = true := by
  dsimp only [t131243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167029_ok,t167030_ok,t167031_ok]
  decide +kernel
def t131242 : CertTree := (.branch false t167026 [(2,t167027),(8,t167028)])
theorem t131242_ok : checkTreeNode 12 85 12 [1,6,0,9,11,4,10,8,0,2,3] [] [] t131242 = true := by
  dsimp only [t131242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167026_ok,t167027_ok,t167028_ok]
  decide +kernel
def t131241 : CertTree := (.conflictDup 0 3 6 8)
theorem t131241_ok : checkTreeNode 12 85 12 [1,6,11,9,0,4,10,8,0,2,3] [] [] t131241 = true := by
  decide +kernel
def t131240 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131240_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,10,8,0,2,3] [11] [] t131240 = true := by
  decide +kernel
def t131239 : CertTree := (.conflictDup 3 5 7 9)
theorem t131239_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,0,8,11,2,3] [] [] t131239 = true := by
  decide +kernel
def t131238 : CertTree := (.conflictDup 3 5 6 8)
theorem t131238_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,11,8,0,2,3] [] [] t131238 = true := by
  decide +kernel
def t131237 : CertTree := (.branch false t167023 [(6,t167024),(8,t167025)])
theorem t131237_ok : checkTreeNode 12 85 12 [1,6,11,9,10,4,0,8,0,2,3] [] [] t131237 = true := by
  dsimp only [t131237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167023_ok,t167024_ok,t167025_ok]
  decide +kernel
def t131236 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t131236_ok : checkTreeNode 12 85 12 [1,6,0,9,10,4,0,8,0,2,3] [11] [] t131236 = true := by
  decide +kernel
def t131235 : CertTree := (.conflictDup 1 3 8 11)
theorem t131235_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,0,8,11,2,3] [] [] t131235 = true := by
  decide +kernel
def t131234 : CertTree := (.conflictDup 2 4 6 8)
theorem t131234_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,11,8,0,2,3] [] [] t131234 = true := by
  decide +kernel
def t131233 : CertTree := (.branch false t167020 [(6,t167021),(8,t167022)])
theorem t131233_ok : checkTreeNode 12 85 12 [1,6,10,9,11,4,0,8,0,2,3] [] [] t131233 = true := by
  dsimp only [t131233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167020_ok,t167021_ok,t167022_ok]
  decide +kernel
def t131232 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131232_ok : checkTreeNode 12 85 12 [1,6,10,9,0,4,0,8,0,2,3] [11] [] t131232 = true := by
  decide +kernel
def t131231 : CertTree := (.conflictDup 0 3 8 11)
theorem t131231_ok : checkTreeNode 12 85 12 [1,6,9,0,0,4,10,8,11,2,3] [] [] t131231 = true := by
  decide +kernel
def t131230 : CertTree := (.conflictDup 1 3 4 6)
theorem t131230_ok : checkTreeNode 12 85 12 [1,6,9,0,11,4,10,8,0,2,3] [] [] t131230 = true := by
  decide +kernel
def t131229 : CertTree := (.branch false t167017 [(4,t167018),(8,t167019)])
theorem t131229_ok : checkTreeNode 12 85 12 [1,6,9,11,0,4,10,8,0,2,3] [] [] t131229 = true := by
  dsimp only [t131229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167017_ok,t167018_ok,t167019_ok]
  decide +kernel
def t131228 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t131228_ok : checkTreeNode 12 85 12 [1,6,9,0,0,4,10,8,0,2,3] [11] [] t131228 = true := by
  decide +kernel
def t131227 : CertTree := (.conflictDup 0 3 8 11)
theorem t131227_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,0,8,11,2,3] [] [] t131227 = true := by
  decide +kernel
def t131226 : CertTree := (.conflictDup 1 3 5 7)
theorem t131226_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,11,8,0,2,3] [] [] t131226 = true := by
  decide +kernel
def t131225 : CertTree := (.branch false t167014 [(6,t167015),(8,t167016)])
theorem t131225_ok : checkTreeNode 12 85 12 [1,6,9,11,10,4,0,8,0,2,3] [] [] t131225 = true := by
  dsimp only [t131225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167014_ok,t167015_ok,t167016_ok]
  decide +kernel
def t131224 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131224_ok : checkTreeNode 12 85 12 [1,6,9,0,10,4,0,8,0,2,3] [11] [] t131224 = true := by
  decide +kernel
def t131223 : CertTree := (.conflictDup 0 3 8 11)
theorem t131223_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,0,8,11,2,3] [] [] t131223 = true := by
  decide +kernel
def t131222 : CertTree := (.conflictDup 2 4 6 8)
theorem t131222_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,11,8,0,2,3] [] [] t131222 = true := by
  decide +kernel
def t131221 : CertTree := (.conflictDup 1 3 4 6)
theorem t131221_ok : checkTreeNode 12 85 12 [1,6,9,10,11,4,0,8,0,2,3] [] [] t131221 = true := by
  decide +kernel
def t131220 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t131220_ok : checkTreeNode 12 85 12 [1,6,9,10,0,4,0,8,0,2,3] [11] [] t131220 = true := by
  decide +kernel
def t93515 : CertTree := (.conflictDup 6 8 8 11)
theorem t93515_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,4,10,9,2,3] [] [] t93515 = true := by
  decide +kernel
def t93514 : CertTree := (.conflictDup 5 7 8 11)
theorem t93514_ok : checkTreeNode 12 85 11 [1,6,0,8,0,10,4,0,9,2,3] [] [] t93514 = true := by
  decide +kernel
def t93513 : CertTree := (.advance 8 10 t131685)
theorem t93513_ok : checkTreeNode 12 85 11 [1,6,0,8,10,0,4,0,9,2,3] [] [] t93513 = true := by
  dsimp only [t93513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131685_ok]
  decide +kernel
def t93512 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t93512_ok : checkTreeNode 12 85 11 [1,6,10,8,0,0,4,0,9,2,3] [] [] t93512 = true := by
  decide +kernel
def t93511 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t93511_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,4,0,9,2,3] [10] [] t93511 = true := by
  decide +kernel
def t93510 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t93510_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,4,9,10,2,3] [] [] t93510 = true := by
  decide +kernel
def t93509 : CertTree := (.branch false t131681 [(2,t131682),(4,t131683),(8,t131684)])
theorem t93509_ok : checkTreeNode 12 85 11 [1,6,0,8,0,10,4,9,0,2,3] [] [] t93509 = true := by
  dsimp only [t93509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131681_ok,t131682_ok,t131683_ok,t131684_ok]
  decide +kernel
def t93508 : CertTree := (.branch false t131677 [(2,t131678),(5,t131679),(8,t131680)])
theorem t93508_ok : checkTreeNode 12 85 11 [1,6,0,8,10,0,4,9,0,2,3] [] [] t93508 = true := by
  dsimp only [t93508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131677_ok,t131678_ok,t131679_ok,t131680_ok]
  decide +kernel
def t93507 : CertTree := (.branch false t131673 [(4,t131674),(5,t131675),(8,t131676)])
theorem t93507_ok : checkTreeNode 12 85 11 [1,6,10,8,0,0,4,9,0,2,3] [] [] t93507 = true := by
  dsimp only [t93507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131673_ok,t131674_ok,t131675_ok,t131676_ok]
  decide +kernel
def t93506 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93506_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,4,9,0,2,3] [10] [] t93506 = true := by
  decide +kernel
def t93505 : CertTree := (.branch false t131669 [(2,t131670),(4,t131671),(7,t131672)])
theorem t93505_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,4,0,10,2,3] [] [] t93505 = true := by
  dsimp only [t93505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131669_ok,t131670_ok,t131671_ok,t131672_ok]
  decide +kernel
def t93504 : CertTree := (.branch false t131665 [(2,t131666),(4,t131667),(8,t131668)])
theorem t93504_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,4,10,0,2,3] [] [] t93504 = true := by
  dsimp only [t93504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131665_ok,t131666_ok,t131667_ok,t131668_ok]
  decide +kernel
def t93503 : CertTree := (.branch false t131661 [(2,t131662),(7,t131663),(8,t131664)])
theorem t93503_ok : checkTreeNode 12 85 11 [1,6,0,8,10,9,4,0,0,2,3] [] [] t93503 = true := by
  dsimp only [t93503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131661_ok,t131662_ok,t131663_ok,t131664_ok]
  decide +kernel
def t93502 : CertTree := (.branch false t131657 [(4,t131658),(7,t131659),(8,t131660)])
theorem t93502_ok : checkTreeNode 12 85 11 [1,6,10,8,0,9,4,0,0,2,3] [] [] t93502 = true := by
  dsimp only [t93502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131657_ok,t131658_ok,t131659_ok,t131660_ok]
  decide +kernel
def t93501 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t93501_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,4,0,0,2,3] [10] [] t93501 = true := by
  decide +kernel
def t93500 : CertTree := (.branch false t131653 [(2,t131654),(5,t131655),(7,t131656)])
theorem t93500_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,4,0,10,2,3] [] [] t93500 = true := by
  dsimp only [t93500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131653_ok,t131654_ok,t131655_ok,t131656_ok]
  decide +kernel
def t93499 : CertTree := (.branch false t131649 [(2,t131650),(5,t131651),(8,t131652)])
theorem t93499_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,4,10,0,2,3] [] [] t93499 = true := by
  dsimp only [t93499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131649_ok,t131650_ok,t131651_ok,t131652_ok]
  decide +kernel
def t93498 : CertTree := (.branch false t131645 [(2,t131646),(7,t131647),(8,t131648)])
theorem t93498_ok : checkTreeNode 12 85 11 [1,6,0,8,9,10,4,0,0,2,3] [] [] t93498 = true := by
  dsimp only [t93498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131645_ok,t131646_ok,t131647_ok,t131648_ok]
  decide +kernel
def t93497 : CertTree := (.conflictDup 0 3 3 5)
theorem t93497_ok : checkTreeNode 12 85 11 [1,6,10,8,9,0,4,0,0,2,3] [] [] t93497 = true := by
  decide +kernel
def t93496 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t93496_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,4,0,0,2,3] [10] [] t93496 = true := by
  decide +kernel
def t93495 : CertTree := (.conflictDup 1 3 8 11)
theorem t93495_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,4,0,10,2,3] [] [] t93495 = true := by
  decide +kernel
def t93494 : CertTree := (.branch false t131641 [(4,t131642),(5,t131643),(8,t131644)])
theorem t93494_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,4,10,0,2,3] [] [] t93494 = true := by
  dsimp only [t93494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131641_ok,t131642_ok,t131643_ok,t131644_ok]
  decide +kernel
def t93493 : CertTree := (.branch false t131637 [(4,t131638),(7,t131639),(8,t131640)])
theorem t93493_ok : checkTreeNode 12 85 11 [1,6,9,8,0,10,4,0,0,2,3] [] [] t93493 = true := by
  dsimp only [t93493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131637_ok,t131638_ok,t131639_ok,t131640_ok]
  decide +kernel
def t93492 : CertTree := (.branch false t131633 [(5,t131634),(7,t131635),(8,t131636)])
theorem t93492_ok : checkTreeNode 12 85 11 [1,6,9,8,10,0,4,0,0,2,3] [] [] t93492 = true := by
  dsimp only [t93492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131633_ok,t131634_ok,t131635_ok,t131636_ok]
  decide +kernel
def t93491 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t93491_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,4,0,0,2,3] [10] [] t93491 = true := by
  decide +kernel
def t93490 : CertTree := (.conflictDup 0 3 8 11)
theorem t93490_ok : checkTreeNode 12 85 11 [1,6,8,0,0,0,4,9,10,2,3] [] [] t93490 = true := by
  decide +kernel
def t93489 : CertTree := (.conflictDup 1 3 5 7)
theorem t93489_ok : checkTreeNode 12 85 11 [1,6,8,0,0,10,4,9,0,2,3] [] [] t93489 = true := by
  decide +kernel
def t93488 : CertTree := (.branch false t131629 [(3,t131630),(5,t131631),(8,t131632)])
theorem t93488_ok : checkTreeNode 12 85 11 [1,6,8,0,10,0,4,9,0,2,3] [] [] t93488 = true := by
  dsimp only [t93488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131629_ok,t131630_ok,t131631_ok,t131632_ok]
  decide +kernel
def t93487 : CertTree := (.branch false t131625 [(4,t131626),(5,t131627),(8,t131628)])
theorem t93487_ok : checkTreeNode 12 85 11 [1,6,8,10,0,0,4,9,0,2,3] [] [] t93487 = true := by
  dsimp only [t93487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131625_ok,t131626_ok,t131627_ok,t131628_ok]
  decide +kernel
def t93486 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t93486_ok : checkTreeNode 12 85 11 [1,6,8,0,0,0,4,9,0,2,3] [10] [] t93486 = true := by
  decide +kernel
def t93485 : CertTree := (.conflictDup 0 3 8 11)
theorem t93485_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,4,0,10,2,3] [] [] t93485 = true := by
  decide +kernel
def t93484 : CertTree := (.conflictDup 1 3 6 8)
theorem t93484_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,4,10,0,2,3] [] [] t93484 = true := by
  decide +kernel
def t93483 : CertTree := (.branch false t131621 [(3,t131622),(7,t131623),(8,t131624)])
theorem t93483_ok : checkTreeNode 12 85 11 [1,6,8,0,10,9,4,0,0,2,3] [] [] t93483 = true := by
  dsimp only [t93483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131621_ok,t131622_ok,t131623_ok,t131624_ok]
  decide +kernel
def t93482 : CertTree := (.branch false t131617 [(4,t131618),(7,t131619),(8,t131620)])
theorem t93482_ok : checkTreeNode 12 85 11 [1,6,8,10,0,9,4,0,0,2,3] [] [] t93482 = true := by
  dsimp only [t93482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131617_ok,t131618_ok,t131619_ok,t131620_ok]
  decide +kernel
def t93481 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t93481_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,4,0,0,2,3] [10] [] t93481 = true := by
  decide +kernel
def t93480 : CertTree := (.conflictDup 0 3 8 11)
theorem t93480_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,4,0,10,2,3] [] [] t93480 = true := by
  decide +kernel
def t93479 : CertTree := (.conflictDup 1 3 6 8)
theorem t93479_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,4,10,0,2,3] [] [] t93479 = true := by
  decide +kernel
def t93478 : CertTree := (.conflictDup 1 3 5 7)
theorem t93478_ok : checkTreeNode 12 85 11 [1,6,8,0,9,10,4,0,0,2,3] [] [] t93478 = true := by
  decide +kernel
def t93477 : CertTree := (.branch false t131613 [(5,t131614),(7,t131615),(8,t131616)])
theorem t93477_ok : checkTreeNode 12 85 11 [1,6,8,10,9,0,4,0,0,2,3] [] [] t93477 = true := by
  dsimp only [t93477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131613_ok,t131614_ok,t131615_ok,t131616_ok]
  decide +kernel
def t93476 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t93476_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,4,0,0,2,3] [10] [] t93476 = true := by
  decide +kernel
def t93475 : CertTree := (.conflictDup 0 3 8 11)
theorem t93475_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,4,0,10,2,3] [] [] t93475 = true := by
  decide +kernel
def t93474 : CertTree := (.conflictDup 1 3 6 8)
theorem t93474_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,4,10,0,2,3] [] [] t93474 = true := by
  decide +kernel
def t93473 : CertTree := (.conflictDup 1 3 5 7)
theorem t93473_ok : checkTreeNode 12 85 11 [1,6,8,9,0,10,4,0,0,2,3] [] [] t93473 = true := by
  decide +kernel
def t93472 : CertTree := (.branch false t131609 [(5,t131610),(7,t131611),(8,t131612)])
theorem t93472_ok : checkTreeNode 12 85 11 [1,6,8,9,10,0,4,0,0,2,3] [] [] t93472 = true := by
  dsimp only [t93472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131609_ok,t131610_ok,t131611_ok,t131612_ok]
  decide +kernel
def t93471 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t93471_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,4,0,0,2,3] [10] [] t93471 = true := by
  decide +kernel
def t93211 : CertTree := (.dual 5 [(1,p 0x3cd24418818c2)] [])
theorem t93211_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,9,8,10,2,3] [] [] t93211 = true := by
  decide +kernel
def t93210 : CertTree := (.branch false t131268 [(2,t131269),(3,t131270),(8,t131271)])
theorem t93210_ok : checkTreeNode 12 85 11 [1,6,0,0,10,4,9,8,0,2,3] [] [] t93210 = true := by
  dsimp only [t93210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131268_ok,t131269_ok,t131270_ok,t131271_ok]
  decide +kernel
def t93209 : CertTree := (.branch false t131264 [(2,t131265),(4,t131266),(8,t131267)])
theorem t93209_ok : checkTreeNode 12 85 11 [1,6,0,10,0,4,9,8,0,2,3] [] [] t93209 = true := by
  dsimp only [t93209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131264_ok,t131265_ok,t131266_ok,t131267_ok]
  decide +kernel
def t93208 : CertTree := (.conflictDup 0 3 6 8)
theorem t93208_ok : checkTreeNode 12 85 11 [1,6,10,0,0,4,9,8,0,2,3] [] [] t93208 = true := by
  decide +kernel
def t93207 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t93207_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,9,8,0,2,3] [10] [] t93207 = true := by
  decide +kernel
def t93206 : CertTree := (.branch false t131260 [(2,t131261),(3,t131262),(6,t131263)])
theorem t93206_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,0,8,10,2,3] [] [] t93206 = true := by
  dsimp only [t93206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131260_ok,t131261_ok,t131262_ok,t131263_ok]
  decide +kernel
def t93205 : CertTree := (.branch false t131256 [(2,t131257),(3,t131258),(8,t131259)])
theorem t93205_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,10,8,0,2,3] [] [] t93205 = true := by
  dsimp only [t93205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131256_ok,t131257_ok,t131258_ok,t131259_ok]
  decide +kernel
def t93204 : CertTree := (.branch false t131252 [(2,t131253),(6,t131254),(8,t131255)])
theorem t93204_ok : checkTreeNode 12 85 11 [1,6,0,10,9,4,0,8,0,2,3] [] [] t93204 = true := by
  dsimp only [t93204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131252_ok,t131253_ok,t131254_ok,t131255_ok]
  decide +kernel
def t93203 : CertTree := (.branch false t131248 [(3,t131249),(6,t131250),(8,t131251)])
theorem t93203_ok : checkTreeNode 12 85 11 [1,6,10,0,9,4,0,8,0,2,3] [] [] t93203 = true := by
  dsimp only [t93203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131248_ok,t131249_ok,t131250_ok,t131251_ok]
  decide +kernel
def t93202 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93202_ok : checkTreeNode 12 85 11 [1,6,0,0,9,4,0,8,0,2,3] [10] [] t93202 = true := by
  decide +kernel
def t93201 : CertTree := (.branch false t131244 [(2,t131245),(4,t131246),(6,t131247)])
theorem t93201_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,8,10,2,3] [] [] t93201 = true := by
  dsimp only [t93201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131244_ok,t131245_ok,t131246_ok,t131247_ok]
  decide +kernel
def t93200 : CertTree := (.branch false t131240 [(2,t131241),(4,t131242),(8,t131243)])
theorem t93200_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,10,8,0,2,3] [] [] t93200 = true := by
  dsimp only [t93200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131240_ok,t131241_ok,t131242_ok,t131243_ok]
  decide +kernel
def t93199 : CertTree := (.branch false t131236 [(2,t131237),(6,t131238),(8,t131239)])
theorem t93199_ok : checkTreeNode 12 85 11 [1,6,0,9,10,4,0,8,0,2,3] [] [] t93199 = true := by
  dsimp only [t93199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131236_ok,t131237_ok,t131238_ok,t131239_ok]
  decide +kernel
def t93198 : CertTree := (.branch false t131232 [(4,t131233),(6,t131234),(8,t131235)])
theorem t93198_ok : checkTreeNode 12 85 11 [1,6,10,9,0,4,0,8,0,2,3] [] [] t93198 = true := by
  dsimp only [t93198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131232_ok,t131233_ok,t131234_ok,t131235_ok]
  decide +kernel
def t93197 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93197_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,8,0,2,3] [10] [] t93197 = true := by
  decide +kernel
def t93196 : CertTree := (.conflictDup 1 3 8 11)
theorem t93196_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,0,8,10,2,3] [] [] t93196 = true := by
  decide +kernel
def t93195 : CertTree := (.branch false t131228 [(3,t131229),(4,t131230),(8,t131231)])
theorem t93195_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,10,8,0,2,3] [] [] t93195 = true := by
  dsimp only [t93195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131228_ok,t131229_ok,t131230_ok,t131231_ok]
  decide +kernel
def t93194 : CertTree := (.branch false t131224 [(3,t131225),(6,t131226),(8,t131227)])
theorem t93194_ok : checkTreeNode 12 85 11 [1,6,9,0,10,4,0,8,0,2,3] [] [] t93194 = true := by
  dsimp only [t93194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131224_ok,t131225_ok,t131226_ok,t131227_ok]
  decide +kernel
def t93193 : CertTree := (.branch false t131220 [(4,t131221),(6,t131222),(8,t131223)])
theorem t93193_ok : checkTreeNode 12 85 11 [1,6,9,10,0,4,0,8,0,2,3] [] [] t93193 = true := by
  dsimp only [t93193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131220_ok,t131221_ok,t131222_ok,t131223_ok]
  decide +kernel
def t93192 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t93192_ok : checkTreeNode 12 85 11 [1,6,9,0,0,4,0,8,0,2,3] [10] [] t93192 = true := by
  decide +kernel
def t56829 : CertTree := (.branch false t93511 [(2,t93512),(4,t93513),(5,t93514),(7,t93515)])
theorem t56829_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,4,0,9,2,3] [] [] t56829 = true := by
  dsimp only [t56829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93511_ok,t93512_ok,t93513_ok,t93514_ok,t93515_ok]
  decide +kernel
def t56828 : CertTree := (.branch false t93506 [(2,t93507),(4,t93508),(5,t93509),(8,t93510)])
theorem t56828_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,4,9,0,2,3] [] [] t56828 = true := by
  dsimp only [t56828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93506_ok,t93507_ok,t93508_ok,t93509_ok,t93510_ok]
  decide +kernel
def t56827 : CertTree := (.branch false t93501 [(2,t93502),(4,t93503),(7,t93504),(8,t93505)])
theorem t56827_ok : checkTreeNode 12 85 10 [1,6,0,8,0,9,4,0,0,2,3] [] [] t56827 = true := by
  dsimp only [t56827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93501_ok,t93502_ok,t93503_ok,t93504_ok,t93505_ok]
  decide +kernel
def t56826 : CertTree := (.branch false t93496 [(2,t93497),(5,t93498),(7,t93499),(8,t93500)])
theorem t56826_ok : checkTreeNode 12 85 10 [1,6,0,8,9,0,4,0,0,2,3] [] [] t56826 = true := by
  dsimp only [t56826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93496_ok,t93497_ok,t93498_ok,t93499_ok,t93500_ok]
  decide +kernel
def t56825 : CertTree := (.branch false t93491 [(4,t93492),(5,t93493),(7,t93494),(8,t93495)])
theorem t56825_ok : checkTreeNode 12 85 10 [1,6,9,8,0,0,4,0,0,2,3] [] [] t56825 = true := by
  dsimp only [t56825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93491_ok,t93492_ok,t93493_ok,t93494_ok,t93495_ok]
  decide +kernel
def t56824 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t56824_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,4,0,0,2,3] [9] [] t56824 = true := by
  decide +kernel
def t56823 : CertTree := (.conflictDup 1 3 8 11)
theorem t56823_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,4,0,9,2,3] [] [] t56823 = true := by
  decide +kernel
def t56822 : CertTree := (.branch false t93486 [(3,t93487),(4,t93488),(5,t93489),(8,t93490)])
theorem t56822_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,4,9,0,2,3] [] [] t56822 = true := by
  dsimp only [t56822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93486_ok,t93487_ok,t93488_ok,t93489_ok,t93490_ok]
  decide +kernel
def t56821 : CertTree := (.branch false t93481 [(3,t93482),(4,t93483),(7,t93484),(8,t93485)])
theorem t56821_ok : checkTreeNode 12 85 10 [1,6,8,0,0,9,4,0,0,2,3] [] [] t56821 = true := by
  dsimp only [t56821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93481_ok,t93482_ok,t93483_ok,t93484_ok,t93485_ok]
  decide +kernel
def t56820 : CertTree := (.branch false t93476 [(3,t93477),(5,t93478),(7,t93479),(8,t93480)])
theorem t56820_ok : checkTreeNode 12 85 10 [1,6,8,0,9,0,4,0,0,2,3] [] [] t56820 = true := by
  dsimp only [t56820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93476_ok,t93477_ok,t93478_ok,t93479_ok,t93480_ok]
  decide +kernel
def t56819 : CertTree := (.branch false t93471 [(4,t93472),(5,t93473),(7,t93474),(8,t93475)])
theorem t56819_ok : checkTreeNode 12 85 10 [1,6,8,9,0,0,4,0,0,2,3] [] [] t56819 = true := by
  dsimp only [t56819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93471_ok,t93472_ok,t93473_ok,t93474_ok,t93475_ok]
  decide +kernel
def t56818 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t56818_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,4,0,0,2,3] [9] [] t56818 = true := by
  decide +kernel
def t56530 : CertTree := (.dual 4 [(1,p 0x2241cc34d24318818c2)] [])
theorem t56530_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,8,9,2,3] [] [] t56530 = true := by
  decide +kernel
def t56529 : CertTree := (.branch false t93207 [(2,t93208),(3,t93209),(4,t93210),(8,t93211)])
theorem t56529_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,9,8,0,2,3] [] [] t56529 = true := by
  dsimp only [t56529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93207_ok,t93208_ok,t93209_ok,t93210_ok,t93211_ok]
  decide +kernel
def t56528 : CertTree := (.branch false t93202 [(2,t93203),(3,t93204),(6,t93205),(8,t93206)])
theorem t56528_ok : checkTreeNode 12 85 10 [1,6,0,0,9,4,0,8,0,2,3] [] [] t56528 = true := by
  dsimp only [t56528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93202_ok,t93203_ok,t93204_ok,t93205_ok,t93206_ok]
  decide +kernel
def t56527 : CertTree := (.branch false t93197 [(2,t93198),(4,t93199),(6,t93200),(8,t93201)])
theorem t56527_ok : checkTreeNode 12 85 10 [1,6,0,9,0,4,0,8,0,2,3] [] [] t56527 = true := by
  dsimp only [t56527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93197_ok,t93198_ok,t93199_ok,t93200_ok,t93201_ok]
  decide +kernel
def t56526 : CertTree := (.branch false t93192 [(3,t93193),(4,t93194),(6,t93195),(8,t93196)])
theorem t56526_ok : checkTreeNode 12 85 10 [1,6,9,0,0,4,0,8,0,2,3] [] [] t56526 = true := by
  dsimp only [t56526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93192_ok,t93193_ok,t93194_ok,t93195_ok,t93196_ok]
  decide +kernel
def t56525 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t56525_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,8,0,2,3] [9] [] t56525 = true := by
  decide +kernel
def t30374 : CertTree := (.branch false t56824 [(2,t56825),(4,t56826),(5,t56827),(7,t56828),(8,t56829)])
theorem t30374_ok : checkTreeNode 12 85 9 [1,6,0,8,0,0,4,0,0,2,3] [] [] t30374 = true := by
  dsimp only [t30374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56824_ok,t56825_ok,t56826_ok,t56827_ok,t56828_ok,t56829_ok]
  decide +kernel
def t30373 : CertTree := (.branch false t56818 [(3,t56819),(4,t56820),(5,t56821),(7,t56822),(8,t56823)])
theorem t30373_ok : checkTreeNode 12 85 9 [1,6,8,0,0,0,4,0,0,2,3] [] [] t30373 = true := by
  dsimp only [t30373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56818_ok,t56819_ok,t56820_ok,t56821_ok,t56822_ok,t56823_ok]
  decide +kernel
def t30372 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t30372_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,4,0,0,2,3] [8] [] t30372 = true := by
  decide +kernel
def t30232 : CertTree := (.dual 1 [(1,p 0x44739c59218c6)] [])
theorem t30232_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,0,0,8,2,3] [] [] t30232 = true := by
  decide +kernel
def t30231 : CertTree := (.branch false t56525 [(2,t56526),(3,t56527),(4,t56528),(6,t56529),(8,t56530)])
theorem t30231_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,0,8,0,2,3] [] [] t30231 = true := by
  dsimp only [t30231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56525_ok,t56526_ok,t56527_ok,t56528_ok,t56529_ok,t56530_ok]
  decide +kernel
end Pure12L85
