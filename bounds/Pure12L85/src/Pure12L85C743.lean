import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210211 : CertTree := (.conflictDup 2 5 6 10)
theorem t210211_ok : checkTreeNode 12 85 17 [1,2,16,10,8,6,7,12,11,4,5] [] [] t210211 = true := by
  decide +kernel
def t210210 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210210_ok : checkTreeNode 12 85 17 [1,2,0,10,8,6,7,12,11,4,5] [16] [] t210210 = true := by
  decide +kernel
def t208179 : CertTree := (.conflictDup 2 4 8 10)
theorem t208179_ok : checkTreeNode 12 85 16 [1,2,11,8,12,6,10,7,15,4,5] [] [] t208179 = true := by
  decide +kernel
def t208178 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208178_ok : checkTreeNode 12 85 16 [1,2,11,8,12,6,10,7,0,4,5] [15] [] t208178 = true := by
  decide +kernel
def t208177 : CertTree := (.branch false t210210 [(2,t210211)])
theorem t208177_ok : checkTreeNode 12 85 16 [1,2,0,10,8,6,7,12,11,4,5] [] [] t208177 = true := by
  dsimp only [t208177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210210_ok,t210211_ok]
  decide +kernel
def t201739 : CertTree := (.branch false t208178 [(8,t208179)])
theorem t201739_ok : checkTreeNode 12 85 15 [1,2,11,8,12,6,10,7,0,4,5] [] [] t201739 = true := by
  dsimp only [t201739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208178_ok,t208179_ok]
  decide +kernel
def t201738 : CertTree := (.conflictDup 3 5 6 8)
theorem t201738_ok : checkTreeNode 12 85 15 [1,2,0,11,10,6,7,14,8,4,5] [] [] t201738 = true := by
  decide +kernel
def t201737 : CertTree := (.conflictDup 0 3 8 11)
theorem t201737_ok : checkTreeNode 12 85 15 [1,2,14,11,10,6,7,0,8,4,5] [] [] t201737 = true := by
  decide +kernel
def t201736 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201736_ok : checkTreeNode 12 85 15 [1,2,0,11,10,6,7,0,8,4,5] [14] [] t201736 = true := by
  decide +kernel
def t201735 : CertTree := (.advance 8 10 t208177)
theorem t201735_ok : checkTreeNode 12 85 15 [1,2,0,10,8,6,7,12,11,4,5] [] [] t201735 = true := by
  dsimp only [t201735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208177_ok]
  decide +kernel
def t186895 : CertTree := (.conflictDup 4 6 7 9)
theorem t186895_ok : checkTreeNode 12 85 14 [1,2,0,7,11,10,6,13,8,4,5] [] [] t186895 = true := by
  decide +kernel
def t186894 : CertTree := (.conflictDup 0 3 5 7)
theorem t186894_ok : checkTreeNode 12 85 14 [1,2,13,7,11,10,6,0,8,4,5] [] [] t186894 = true := by
  decide +kernel
def t186893 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186893_ok : checkTreeNode 12 85 14 [1,2,0,7,11,10,6,0,8,4,5] [13] [] t186893 = true := by
  decide +kernel
def t186892 : CertTree := (.conflictDup 3 5 7 10)
theorem t186892_ok : checkTreeNode 12 85 14 [1,2,0,10,13,6,8,12,7,4,5] [] [] t186892 = true := by
  decide +kernel
def t186891 : CertTree := (.conflictDup 0 3 8 11)
theorem t186891_ok : checkTreeNode 12 85 14 [1,2,13,10,0,6,8,12,7,4,5] [] [] t186891 = true := by
  decide +kernel
def t186890 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186890_ok : checkTreeNode 12 85 14 [1,2,0,10,0,6,8,12,7,4,5] [13] [] t186890 = true := by
  decide +kernel
def t186889 : CertTree := (.conflictDup 3 6 6 9)
theorem t186889_ok : checkTreeNode 12 85 14 [1,2,0,10,12,6,8,13,7,4,5] [] [] t186889 = true := by
  decide +kernel
def t186888 : CertTree := (.conflictDup 0 3 8 11)
theorem t186888_ok : checkTreeNode 12 85 14 [1,2,13,10,12,6,8,0,7,4,5] [] [] t186888 = true := by
  decide +kernel
def t186887 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186887_ok : checkTreeNode 12 85 14 [1,2,0,10,12,6,8,0,7,4,5] [13] [] t186887 = true := by
  decide +kernel
def t186886 : CertTree := (.conflictDup 3 5 7 10)
theorem t186886_ok : checkTreeNode 12 85 14 [1,2,0,8,13,6,12,10,7,4,5] [] [] t186886 = true := by
  decide +kernel
def t186885 : CertTree := (.conflictDup 0 3 8 11)
theorem t186885_ok : checkTreeNode 12 85 14 [1,2,13,8,0,6,12,10,7,4,5] [] [] t186885 = true := by
  decide +kernel
def t186884 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t186884_ok : checkTreeNode 12 85 14 [1,2,0,8,0,6,12,10,7,4,5] [13] [] t186884 = true := by
  decide +kernel
def t186883 : CertTree := (.advance 0 3 t201739)
theorem t186883_ok : checkTreeNode 12 85 14 [1,2,11,8,12,6,10,7,0,4,5] [] [] t186883 = true := by
  dsimp only [t186883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201739_ok]
  decide +kernel
def t186882 : CertTree := (.branch false t201736 [(2,t201737),(7,t201738)])
theorem t186882_ok : checkTreeNode 12 85 14 [1,2,0,11,10,6,7,0,8,4,5] [] [] t186882 = true := by
  dsimp only [t186882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201736_ok,t201737_ok,t201738_ok]
  decide +kernel
def t186881 : CertTree := (.advance 4 6 t201735)
theorem t186881_ok : checkTreeNode 12 85 14 [1,2,0,10,8,6,7,12,11,4,5] [] [] t186881 = true := by
  dsimp only [t186881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201735_ok]
  decide +kernel
def t158427 : CertTree := (.branch false t186893 [(2,t186894),(7,t186895)])
theorem t158427_ok : checkTreeNode 12 85 13 [1,2,0,7,11,10,6,0,8,4,5] [] [] t158427 = true := by
  dsimp only [t158427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186893_ok,t186894_ok,t186895_ok]
  decide +kernel
def t158426 : CertTree := (.conflictDup 4 7 7 11)
theorem t158426_ok : checkTreeNode 12 85 13 [1,2,0,7,12,10,6,8,11,4,5] [] [] t158426 = true := by
  decide +kernel
def t158425 : CertTree := (.conflictDup 0 3 8 10)
theorem t158425_ok : checkTreeNode 12 85 13 [1,2,12,7,0,10,6,8,11,4,5] [] [] t158425 = true := by
  decide +kernel
def t158424 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158424_ok : checkTreeNode 12 85 13 [1,2,0,7,0,10,6,8,11,4,5] [12] [] t158424 = true := by
  decide +kernel
def t158423 : CertTree := (.conflictDup 4 6 8 11)
theorem t158423_ok : checkTreeNode 12 85 13 [1,2,0,7,11,10,6,8,12,4,5] [] [] t158423 = true := by
  decide +kernel
def t158422 : CertTree := (.conflictDup 1 3 6 8)
theorem t158422_ok : checkTreeNode 12 85 13 [1,2,12,7,11,10,6,8,0,4,5] [] [] t158422 = true := by
  decide +kernel
def t158421 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158421_ok : checkTreeNode 12 85 13 [1,2,0,7,11,10,6,8,0,4,5] [12] [] t158421 = true := by
  decide +kernel
def t158420 : CertTree := (.conflictDup 4 7 7 11)
theorem t158420_ok : checkTreeNode 12 85 13 [1,2,0,7,10,12,6,8,11,4,5] [] [] t158420 = true := by
  decide +kernel
def t158419 : CertTree := (.conflictDup 0 3 8 10)
theorem t158419_ok : checkTreeNode 12 85 13 [1,2,12,7,10,0,6,8,11,4,5] [] [] t158419 = true := by
  decide +kernel
def t158418 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158418_ok : checkTreeNode 12 85 13 [1,2,0,7,10,0,6,8,11,4,5] [12] [] t158418 = true := by
  decide +kernel
def t158417 : CertTree := (.conflictDup 4 6 8 11)
theorem t158417_ok : checkTreeNode 12 85 13 [1,2,0,7,12,8,6,10,11,4,5] [] [] t158417 = true := by
  decide +kernel
def t158416 : CertTree := (.conflictDup 0 3 8 10)
theorem t158416_ok : checkTreeNode 12 85 13 [1,2,12,7,0,8,6,10,11,4,5] [] [] t158416 = true := by
  decide +kernel
def t158415 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158415_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,6,10,11,4,5] [12] [] t158415 = true := by
  decide +kernel
def t158414 : CertTree := (.conflictDup 6 8 8 10)
theorem t158414_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,6,10,12,4,5] [] [] t158414 = true := by
  decide +kernel
def t158413 : CertTree := (.conflictDup 1 3 5 7)
theorem t158413_ok : checkTreeNode 12 85 13 [1,2,12,7,11,8,6,10,0,4,5] [] [] t158413 = true := by
  decide +kernel
def t158412 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158412_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,6,10,0,4,5] [12] [] t158412 = true := by
  decide +kernel
def t158411 : CertTree := (.conflictDup 4 6 6 8)
theorem t158411_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,6,12,11,4,5] [] [] t158411 = true := by
  decide +kernel
def t158410 : CertTree := (.conflictDup 0 3 8 10)
theorem t158410_ok : checkTreeNode 12 85 13 [1,2,12,7,10,8,6,0,11,4,5] [] [] t158410 = true := by
  decide +kernel
def t158409 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158409_ok : checkTreeNode 12 85 13 [1,2,0,7,10,8,6,0,11,4,5] [12] [] t158409 = true := by
  decide +kernel
def t158408 : CertTree := (.conflictDup 3 6 6 9)
theorem t158408_ok : checkTreeNode 12 85 13 [1,2,0,7,8,12,6,11,10,4,5] [] [] t158408 = true := by
  decide +kernel
def t158407 : CertTree := (.conflictDup 2 4 8 11)
theorem t158407_ok : checkTreeNode 12 85 13 [1,2,12,7,8,0,6,11,10,4,5] [] [] t158407 = true := by
  decide +kernel
def t158406 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158406_ok : checkTreeNode 12 85 13 [1,2,0,7,8,0,6,11,10,4,5] [12] [] t158406 = true := by
  decide +kernel
def t158405 : CertTree := (.conflictDup 6 8 8 10)
theorem t158405_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,6,10,12,4,5] [] [] t158405 = true := by
  decide +kernel
def t158404 : CertTree := (.conflictDup 2 5 5 8)
theorem t158404_ok : checkTreeNode 12 85 13 [1,2,12,7,8,11,6,10,0,4,5] [] [] t158404 = true := by
  decide +kernel
def t158403 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158403_ok : checkTreeNode 12 85 13 [1,2,0,7,8,11,6,10,0,4,5] [12] [] t158403 = true := by
  decide +kernel
def t158402 : CertTree := (.conflictDup 5 7 8 10)
theorem t158402_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,6,11,12,4,5] [] [] t158402 = true := by
  decide +kernel
def t158401 : CertTree := (.conflictDup 2 5 5 8)
theorem t158401_ok : checkTreeNode 12 85 13 [1,2,12,7,8,10,6,11,0,4,5] [] [] t158401 = true := by
  decide +kernel
def t158400 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158400_ok : checkTreeNode 12 85 13 [1,2,0,7,8,10,6,11,0,4,5] [12] [] t158400 = true := by
  decide +kernel
def t158399 : CertTree := (.branch false t186890 [(2,t186891),(4,t186892)])
theorem t158399_ok : checkTreeNode 12 85 13 [1,2,0,10,0,6,8,12,7,4,5] [] [] t158399 = true := by
  dsimp only [t158399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186890_ok,t186891_ok,t186892_ok]
  decide +kernel
def t158398 : CertTree := (.branch false t186887 [(2,t186888),(7,t186889)])
theorem t158398_ok : checkTreeNode 12 85 13 [1,2,0,10,12,6,8,0,7,4,5] [] [] t158398 = true := by
  dsimp only [t158398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186887_ok,t186888_ok,t186889_ok]
  decide +kernel
def t158397 : CertTree := (.conflictDup 1 3 5 7)
theorem t158397_ok : checkTreeNode 12 85 13 [1,2,12,10,0,6,8,0,7,4,5] [] [] t158397 = true := by
  decide +kernel
def t158396 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158396_ok : checkTreeNode 12 85 13 [1,2,0,10,0,6,8,0,7,4,5] [12] [] t158396 = true := by
  decide +kernel
def t158395 : CertTree := (.branch false t186884 [(2,t186885),(4,t186886)])
theorem t158395_ok : checkTreeNode 12 85 13 [1,2,0,8,0,6,12,10,7,4,5] [] [] t158395 = true := by
  dsimp only [t158395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186884_ok,t186885_ok,t186886_ok]
  decide +kernel
def t158394 : CertTree := (.conflictDup 3 6 7 11)
theorem t158394_ok : checkTreeNode 12 85 13 [1,2,0,8,12,6,0,10,7,4,5] [] [] t158394 = true := by
  decide +kernel
def t158393 : CertTree := (.dual 10001 [(1429,p 0x1120e61e3148),(1428,p 0x3c7398314a)] [])
theorem t158393_ok : checkTreeNode 12 85 13 [1,2,12,8,0,6,0,10,7,4,5] [] [] t158393 = true := by
  decide +kernel
def t158392 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t158392_ok : checkTreeNode 12 85 13 [1,2,0,8,0,6,0,10,7,4,5] [12] [] t158392 = true := by
  decide +kernel
def t158391 : CertTree := (.conflictDup 3 5 8 11)
theorem t158391_ok : checkTreeNode 12 85 13 [1,2,0,12,8,6,10,7,11,4,5] [] [] t158391 = true := by
  decide +kernel
def t158390 : CertTree := (.conflictDup 0 3 8 10)
theorem t158390_ok : checkTreeNode 12 85 13 [1,2,12,0,8,6,10,7,11,4,5] [] [] t158390 = true := by
  decide +kernel
def t158389 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t158389_ok : checkTreeNode 12 85 13 [1,2,0,0,8,6,10,7,11,4,5] [12] [] t158389 = true := by
  decide +kernel
def t158388 : CertTree := (.conflictDup 5 7 8 10)
theorem t158388_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,10,7,12,4,5] [] [] t158388 = true := by
  decide +kernel
def t158387 : CertTree := (.conflictDup 2 4 5 8)
theorem t158387_ok : checkTreeNode 12 85 13 [1,2,12,11,8,6,10,7,0,4,5] [] [] t158387 = true := by
  decide +kernel
def t158386 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158386_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,10,7,0,4,5] [12] [] t158386 = true := by
  decide +kernel
def t158385 : CertTree := (.conflictDup 3 5 8 11)
theorem t158385_ok : checkTreeNode 12 85 13 [1,2,0,8,12,6,10,7,11,4,5] [] [] t158385 = true := by
  decide +kernel
def t158384 : CertTree := (.conflictDup 2 4 8 11)
theorem t158384_ok : checkTreeNode 12 85 13 [1,2,12,8,0,6,10,7,11,4,5] [] [] t158384 = true := by
  decide +kernel
def t158383 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158383_ok : checkTreeNode 12 85 13 [1,2,0,8,0,6,10,7,11,4,5] [12] [] t158383 = true := by
  decide +kernel
def t158382 : CertTree := (.conflictDup 1 4 8 11)
theorem t158382_ok : checkTreeNode 12 85 13 [1,2,11,8,0,6,10,7,12,4,5] [] [] t158382 = true := by
  decide +kernel
def t158381 : CertTree := (.advance 1 3 t186883)
theorem t158381_ok : checkTreeNode 12 85 13 [1,2,11,8,12,6,10,7,0,4,5] [] [] t158381 = true := by
  dsimp only [t158381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186883_ok]
  decide +kernel
def t158380 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t158380_ok : checkTreeNode 12 85 13 [1,2,11,8,0,6,10,7,0,4,5] [12] [] t158380 = true := by
  decide +kernel
def t158379 : CertTree := (.conflictDup 1 4 8 11)
theorem t158379_ok : checkTreeNode 12 85 13 [1,2,11,8,10,6,0,7,12,4,5] [] [] t158379 = true := by
  decide +kernel
def t158378 : CertTree := (.conflictDup 2 4 6 8)
theorem t158378_ok : checkTreeNode 12 85 13 [1,2,11,8,10,6,12,7,0,4,5] [] [] t158378 = true := by
  decide +kernel
def t158377 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t158377_ok : checkTreeNode 12 85 13 [1,2,11,8,10,6,0,7,0,4,5] [12] [] t158377 = true := by
  decide +kernel
def t158376 : CertTree := (.advance 5 7 t186882)
theorem t158376_ok : checkTreeNode 12 85 13 [1,2,0,11,10,6,7,0,8,4,5] [] [] t158376 = true := by
  dsimp only [t158376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186882_ok]
  decide +kernel
def t158375 : CertTree := (.conflictDup 4 7 8 11)
theorem t158375_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,7,10,12,4,5] [] [] t158375 = true := by
  decide +kernel
def t158374 : CertTree := (.conflictDup 2 4 5 8)
theorem t158374_ok : checkTreeNode 12 85 13 [1,2,12,11,8,6,7,10,0,4,5] [] [] t158374 = true := by
  decide +kernel
def t158373 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158373_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,7,10,0,4,5] [12] [] t158373 = true := by
  decide +kernel
def t158372 : CertTree := (.advance 5 7 t186881)
theorem t158372_ok : checkTreeNode 12 85 13 [1,2,0,10,8,6,7,12,11,4,5] [] [] t158372 = true := by
  dsimp only [t158372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186881_ok]
  decide +kernel
def t158371 : CertTree := (.conflictDup 0 3 8 10)
theorem t158371_ok : checkTreeNode 12 85 13 [1,2,12,10,8,6,7,0,11,4,5] [] [] t158371 = true := by
  decide +kernel
def t158370 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158370_ok : checkTreeNode 12 85 13 [1,2,0,10,8,6,7,0,11,4,5] [12] [] t158370 = true := by
  decide +kernel
def t158369 : CertTree := (.conflictDup 4 7 7 10)
theorem t158369_ok : checkTreeNode 12 85 13 [1,2,0,8,12,6,7,11,10,4,5] [] [] t158369 = true := by
  decide +kernel
def t158368 : CertTree := (.conflictDup 1 3 8 10)
theorem t158368_ok : checkTreeNode 12 85 13 [1,2,12,8,0,6,7,11,10,4,5] [] [] t158368 = true := by
  decide +kernel
def t158367 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158367_ok : checkTreeNode 12 85 13 [1,2,0,8,0,6,7,11,10,4,5] [12] [] t158367 = true := by
  decide +kernel
def t158366 : CertTree := (.conflictDup 3 5 8 11)
theorem t158366_ok : checkTreeNode 12 85 13 [1,2,0,8,12,6,7,10,11,4,5] [] [] t158366 = true := by
  decide +kernel
def t158365 : CertTree := (.conflictDup 2 4 8 11)
theorem t158365_ok : checkTreeNode 12 85 13 [1,2,12,8,0,6,7,10,11,4,5] [] [] t158365 = true := by
  decide +kernel
def t158364 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158364_ok : checkTreeNode 12 85 13 [1,2,0,8,0,6,7,10,11,4,5] [12] [] t158364 = true := by
  decide +kernel
def t158363 : CertTree := (.conflictDup 4 7 7 9)
theorem t158363_ok : checkTreeNode 12 85 13 [1,2,0,8,10,6,7,12,11,4,5] [] [] t158363 = true := by
  decide +kernel
def t158362 : CertTree := (.conflictDup 2 4 8 11)
theorem t158362_ok : checkTreeNode 12 85 13 [1,2,12,8,10,6,7,0,11,4,5] [] [] t158362 = true := by
  decide +kernel
def t158361 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158361_ok : checkTreeNode 12 85 13 [1,2,0,8,10,6,7,0,11,4,5] [12] [] t158361 = true := by
  decide +kernel
def t119066 : CertTree := (.conflictDup 6 8 8 11)
theorem t119066_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,6,11,8,4,5] [] [] t119066 = true := by
  decide +kernel
def t119065 : CertTree := (.advance 8 10 t158427)
theorem t119065_ok : checkTreeNode 12 85 12 [1,2,0,7,11,10,6,0,8,4,5] [] [] t119065 = true := by
  dsimp only [t119065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158427_ok]
  decide +kernel
def t119064 : CertTree := (.dual 4 [(1,p 0x1121071a2948),(1,p 0x8420294a),(1,p 0x4210)] [])
theorem t119064_ok : checkTreeNode 12 85 12 [1,2,11,7,0,10,6,0,8,4,5] [] [] t119064 = true := by
  decide +kernel
def t119063 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t119063_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,6,0,8,4,5] [11] [] t119063 = true := by
  decide +kernel
def t119062 : CertTree := (.branch false t158424 [(2,t158425),(4,t158426)])
theorem t119062_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,6,8,11,4,5] [] [] t119062 = true := by
  dsimp only [t119062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158424_ok,t158425_ok,t158426_ok]
  decide +kernel
def t119061 : CertTree := (.branch false t158421 [(2,t158422),(8,t158423)])
theorem t119061_ok : checkTreeNode 12 85 12 [1,2,0,7,11,10,6,8,0,4,5] [] [] t119061 = true := by
  dsimp only [t119061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158421_ok,t158422_ok,t158423_ok]
  decide +kernel
def t119060 : CertTree := (.conflictDup 0 3 6 8)
theorem t119060_ok : checkTreeNode 12 85 12 [1,2,11,7,0,10,6,8,0,4,5] [] [] t119060 = true := by
  decide +kernel
def t119059 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119059_ok : checkTreeNode 12 85 12 [1,2,0,7,0,10,6,8,0,4,5] [11] [] t119059 = true := by
  decide +kernel
def t119058 : CertTree := (.branch false t158418 [(2,t158419),(5,t158420)])
theorem t119058_ok : checkTreeNode 12 85 12 [1,2,0,7,10,0,6,8,11,4,5] [] [] t119058 = true := by
  dsimp only [t119058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158418_ok,t158419_ok,t158420_ok]
  decide +kernel
def t119057 : CertTree := (.conflictDup 3 5 5 7)
theorem t119057_ok : checkTreeNode 12 85 12 [1,2,0,7,10,11,6,8,0,4,5] [] [] t119057 = true := by
  decide +kernel
def t119056 : CertTree := (.conflictDup 0 3 6 8)
theorem t119056_ok : checkTreeNode 12 85 12 [1,2,11,7,10,0,6,8,0,4,5] [] [] t119056 = true := by
  decide +kernel
def t119055 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119055_ok : checkTreeNode 12 85 12 [1,2,0,7,10,0,6,8,0,4,5] [11] [] t119055 = true := by
  decide +kernel
def t119054 : CertTree := (.branch false t158415 [(2,t158416),(4,t158417)])
theorem t119054_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,6,10,11,4,5] [] [] t119054 = true := by
  dsimp only [t119054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158415_ok,t158416_ok,t158417_ok]
  decide +kernel
def t119053 : CertTree := (.branch false t158412 [(2,t158413),(8,t158414)])
theorem t119053_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,6,10,0,4,5] [] [] t119053 = true := by
  dsimp only [t119053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158412_ok,t158413_ok,t158414_ok]
  decide +kernel
def t119052 : CertTree := (.conflictDup 0 3 5 7)
theorem t119052_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,6,10,0,4,5] [] [] t119052 = true := by
  decide +kernel
def t119051 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119051_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,6,10,0,4,5] [11] [] t119051 = true := by
  decide +kernel
def t119050 : CertTree := (.branch false t158409 [(2,t158410),(7,t158411)])
theorem t119050_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,6,0,11,4,5] [] [] t119050 = true := by
  dsimp only [t119050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158409_ok,t158410_ok,t158411_ok]
  decide +kernel
def t119049 : CertTree := (.conflictDup 3 5 6 8)
theorem t119049_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,6,11,0,4,5] [] [] t119049 = true := by
  decide +kernel
def t119048 : CertTree := (.conflictDup 0 3 5 7)
theorem t119048_ok : checkTreeNode 12 85 12 [1,2,11,7,10,8,6,0,0,4,5] [] [] t119048 = true := by
  decide +kernel
def t119047 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119047_ok : checkTreeNode 12 85 12 [1,2,0,7,10,8,6,0,0,4,5] [11] [] t119047 = true := by
  decide +kernel
def t119046 : CertTree := (.branch false t158406 [(2,t158407),(5,t158408)])
theorem t119046_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,6,11,10,4,5] [] [] t119046 = true := by
  dsimp only [t119046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158406_ok,t158407_ok,t158408_ok]
  decide +kernel
def t119045 : CertTree := (.conflictDup 4 6 8 11)
theorem t119045_ok : checkTreeNode 12 85 12 [1,2,0,7,8,11,6,0,10,4,5] [] [] t119045 = true := by
  decide +kernel
def t119044 : CertTree := (.conflictDup 0 3 8 10)
theorem t119044_ok : checkTreeNode 12 85 12 [1,2,11,7,8,0,6,0,10,4,5] [] [] t119044 = true := by
  decide +kernel
def t119043 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119043_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,6,0,10,4,5] [11] [] t119043 = true := by
  decide +kernel
def t119042 : CertTree := (.conflictDup 3 5 8 10)
theorem t119042_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,6,10,11,4,5] [] [] t119042 = true := by
  decide +kernel
def t119041 : CertTree := (.branch false t158403 [(2,t158404),(8,t158405)])
theorem t119041_ok : checkTreeNode 12 85 12 [1,2,0,7,8,11,6,10,0,4,5] [] [] t119041 = true := by
  dsimp only [t119041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158403_ok,t158404_ok,t158405_ok]
  decide +kernel
def t119040 : CertTree := (.dual 33 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143988),(2,p 0x5cb4a04a4e4473143188),(1,p 0x2e4a503c73143188)] [])
theorem t119040_ok : checkTreeNode 12 85 12 [1,2,11,7,8,0,6,10,0,4,5] [] [] t119040 = true := by
  decide +kernel
def t119039 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119039_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,6,10,0,4,5] [11] [] t119039 = true := by
  decide +kernel
def t119038 : CertTree := (.conflictDup 3 5 8 10)
theorem t119038_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,6,0,11,4,5] [] [] t119038 = true := by
  decide +kernel
def t119037 : CertTree := (.branch false t158400 [(2,t158401),(8,t158402)])
theorem t119037_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,6,11,0,4,5] [] [] t119037 = true := by
  dsimp only [t119037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158400_ok,t158401_ok,t158402_ok]
  decide +kernel
def t119036 : CertTree := (.conflictDup 2 4 4 6)
theorem t119036_ok : checkTreeNode 12 85 12 [1,2,11,7,8,10,6,0,0,4,5] [] [] t119036 = true := by
  decide +kernel
def t119035 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119035_ok : checkTreeNode 12 85 12 [1,2,0,7,8,10,6,0,0,4,5] [11] [] t119035 = true := by
  decide +kernel
def t119034 : CertTree := (.branch false t158396 [(2,t158397),(4,t158398),(7,t158399)])
theorem t119034_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,8,0,7,4,5] [] [] t119034 = true := by
  dsimp only [t119034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158396_ok,t158397_ok,t158398_ok,t158399_ok]
  decide +kernel
def t119033 : CertTree := (.branch false t158392 [(2,t158393),(4,t158394),(6,t158395)])
theorem t119033_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,0,10,7,4,5] [] [] t119033 = true := by
  dsimp only [t119033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158392_ok,t158393_ok,t158394_ok,t158395_ok]
  decide +kernel
def t119032 : CertTree := (.conflictDup 6 8 8 10)
theorem t119032_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,8,7,11,4,5] [] [] t119032 = true := by
  decide +kernel
def t119031 : CertTree := (.conflictDup 3 5 5 8)
theorem t119031_ok : checkTreeNode 12 85 12 [1,2,0,11,10,6,8,7,0,4,5] [] [] t119031 = true := by
  decide +kernel
def t119030 : CertTree := (.conflictDup 0 3 5 7)
theorem t119030_ok : checkTreeNode 12 85 12 [1,2,11,0,10,6,8,7,0,4,5] [] [] t119030 = true := by
  decide +kernel
def t119029 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119029_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,8,7,0,4,5] [11] [] t119029 = true := by
  decide +kernel
def t119028 : CertTree := (.conflictDup 6 8 8 10)
theorem t119028_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,8,7,11,4,5] [] [] t119028 = true := by
  decide +kernel
def t119027 : CertTree := (.conflictDup 3 5 5 8)
theorem t119027_ok : checkTreeNode 12 85 12 [1,2,0,10,11,6,8,7,0,4,5] [] [] t119027 = true := by
  decide +kernel
def t119026 : CertTree := (.conflictDup 2 4 5 8)
theorem t119026_ok : checkTreeNode 12 85 12 [1,2,11,10,0,6,8,7,0,4,5] [] [] t119026 = true := by
  decide +kernel
def t119025 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119025_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,8,7,0,4,5] [11] [] t119025 = true := by
  decide +kernel
def t119024 : CertTree := (.branch false t158389 [(2,t158390),(3,t158391)])
theorem t119024_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,10,7,11,4,5] [] [] t119024 = true := by
  dsimp only [t119024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158389_ok,t158390_ok,t158391_ok]
  decide +kernel
def t119023 : CertTree := (.branch false t158386 [(2,t158387),(8,t158388)])
theorem t119023_ok : checkTreeNode 12 85 12 [1,2,0,11,8,6,10,7,0,4,5] [] [] t119023 = true := by
  dsimp only [t119023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158386_ok,t158387_ok,t158388_ok]
  decide +kernel
def t119022 : CertTree := (.conflictDup 0 3 4 6)
theorem t119022_ok : checkTreeNode 12 85 12 [1,2,11,0,8,6,10,7,0,4,5] [] [] t119022 = true := by
  decide +kernel
def t119021 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119021_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,10,7,0,4,5] [11] [] t119021 = true := by
  decide +kernel
def t119020 : CertTree := (.conflictDup 3 5 7 9)
theorem t119020_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,0,7,11,4,5] [] [] t119020 = true := by
  decide +kernel
def t119019 : CertTree := (.conflictDup 3 5 6 8)
theorem t119019_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,11,7,0,4,5] [] [] t119019 = true := by
  decide +kernel
def t119018 : CertTree := (.conflictDup 0 3 4 6)
theorem t119018_ok : checkTreeNode 12 85 12 [1,2,11,10,8,6,0,7,0,4,5] [] [] t119018 = true := by
  decide +kernel
def t119017 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119017_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,0,7,0,4,5] [11] [] t119017 = true := by
  decide +kernel
def t119016 : CertTree := (.conflictDup 5 7 7 9)
theorem t119016_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,11,7,10,4,5] [] [] t119016 = true := by
  decide +kernel
def t119015 : CertTree := (.conflictDup 3 5 8 11)
theorem t119015_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,0,7,10,4,5] [] [] t119015 = true := by
  decide +kernel
def t119014 : CertTree := (.conflictDup 2 4 8 11)
theorem t119014_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,0,7,10,4,5] [] [] t119014 = true := by
  decide +kernel
def t119013 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119013_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,0,7,10,4,5] [11] [] t119013 = true := by
  decide +kernel
def t119012 : CertTree := (.branch false t158383 [(2,t158384),(4,t158385)])
theorem t119012_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,10,7,11,4,5] [] [] t119012 = true := by
  dsimp only [t119012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158383_ok,t158384_ok,t158385_ok]
  decide +kernel
def t119011 : CertTree := (.conflictDup 4 6 6 8)
theorem t119011_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,10,7,0,4,5] [] [] t119011 = true := by
  decide +kernel
def t119010 : CertTree := (.branch false t158380 [(4,t158381),(8,t158382)])
theorem t119010_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,10,7,0,4,5] [] [] t119010 = true := by
  dsimp only [t119010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158380_ok,t158381_ok,t158382_ok]
  decide +kernel
def t119009 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119009_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,10,7,0,4,5] [11] [] t119009 = true := by
  decide +kernel
def t119008 : CertTree := (.conflictDup 3 5 7 9)
theorem t119008_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,0,7,11,4,5] [] [] t119008 = true := by
  decide +kernel
def t119007 : CertTree := (.conflictDup 3 5 6 8)
theorem t119007_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,11,7,0,4,5] [] [] t119007 = true := by
  decide +kernel
def t119006 : CertTree := (.branch false t158377 [(6,t158378),(8,t158379)])
theorem t119006_ok : checkTreeNode 12 85 12 [1,2,11,8,10,6,0,7,0,4,5] [] [] t119006 = true := by
  dsimp only [t119006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158377_ok,t158378_ok,t158379_ok]
  decide +kernel
def t119005 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119005_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,0,7,0,4,5] [11] [] t119005 = true := by
  decide +kernel
def t119004 : CertTree := (.conflictDup 4 7 7 10)
theorem t119004_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,7,11,8,4,5] [] [] t119004 = true := by
  decide +kernel
def t119003 : CertTree := (.advance 8 10 t158376)
theorem t119003_ok : checkTreeNode 12 85 12 [1,2,0,11,10,6,7,0,8,4,5] [] [] t119003 = true := by
  dsimp only [t119003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158376_ok]
  decide +kernel
def t119002 : CertTree := (.conflictDup 1 3 5 7)
theorem t119002_ok : checkTreeNode 12 85 12 [1,2,11,0,10,6,7,0,8,4,5] [] [] t119002 = true := by
  decide +kernel
def t119001 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t119001_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,7,0,8,4,5] [11] [] t119001 = true := by
  decide +kernel
def t119000 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t119000_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,7,11,8,4,5] [] [] t119000 = true := by
  decide +kernel
def t118999 : CertTree := (.conflictDup 4 6 8 11)
theorem t118999_ok : checkTreeNode 12 85 12 [1,2,0,10,11,6,7,0,8,4,5] [] [] t118999 = true := by
  decide +kernel
def t118998 : CertTree := (.conflictDup 1 3 5 7)
theorem t118998_ok : checkTreeNode 12 85 12 [1,2,11,10,0,6,7,0,8,4,5] [] [] t118998 = true := by
  decide +kernel
def t118997 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118997_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,7,0,8,4,5] [11] [] t118997 = true := by
  decide +kernel
def t118996 : CertTree := (.conflictDup 6 8 8 10)
theorem t118996_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,7,8,11,4,5] [] [] t118996 = true := by
  decide +kernel
def t118995 : CertTree := (.conflictDup 3 5 5 8)
theorem t118995_ok : checkTreeNode 12 85 12 [1,2,0,11,10,6,7,8,0,4,5] [] [] t118995 = true := by
  decide +kernel
def t118994 : CertTree := (.conflictDup 1 3 5 7)
theorem t118994_ok : checkTreeNode 12 85 12 [1,2,11,0,10,6,7,8,0,4,5] [] [] t118994 = true := by
  decide +kernel
def t118993 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118993_ok : checkTreeNode 12 85 12 [1,2,0,0,10,6,7,8,0,4,5] [11] [] t118993 = true := by
  decide +kernel
def t118992 : CertTree := (.conflictDup 6 8 8 10)
theorem t118992_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,7,8,11,4,5] [] [] t118992 = true := by
  decide +kernel
def t118991 : CertTree := (.conflictDup 3 5 5 8)
theorem t118991_ok : checkTreeNode 12 85 12 [1,2,0,10,11,6,7,8,0,4,5] [] [] t118991 = true := by
  decide +kernel
def t118990 : CertTree := (.conflictDup 2 4 5 8)
theorem t118990_ok : checkTreeNode 12 85 12 [1,2,11,10,0,6,7,8,0,4,5] [] [] t118990 = true := by
  decide +kernel
def t118989 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118989_ok : checkTreeNode 12 85 12 [1,2,0,10,0,6,7,8,0,4,5] [11] [] t118989 = true := by
  decide +kernel
def t118988 : CertTree := (.conflictDup 4 7 7 9)
theorem t118988_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,7,10,11,4,5] [] [] t118988 = true := by
  decide +kernel
def t118987 : CertTree := (.branch false t158373 [(2,t158374),(8,t158375)])
theorem t118987_ok : checkTreeNode 12 85 12 [1,2,0,11,8,6,7,10,0,4,5] [] [] t118987 = true := by
  dsimp only [t118987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158373_ok,t158374_ok,t158375_ok]
  decide +kernel
def t118986 : CertTree := (.conflictDup 1 3 5 7)
theorem t118986_ok : checkTreeNode 12 85 12 [1,2,11,0,8,6,7,10,0,4,5] [] [] t118986 = true := by
  decide +kernel
def t118985 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118985_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,7,10,0,4,5] [11] [] t118985 = true := by
  decide +kernel
def t118984 : CertTree := (.branch false t158370 [(2,t158371),(7,t158372)])
theorem t118984_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,7,0,11,4,5] [] [] t118984 = true := by
  dsimp only [t118984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158370_ok,t158371_ok,t158372_ok]
  decide +kernel
def t118983 : CertTree := (.conflictDup 3 5 6 8)
theorem t118983_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,7,11,0,4,5] [] [] t118983 = true := by
  decide +kernel
def t118982 : CertTree := (.conflictDup 1 3 5 7)
theorem t118982_ok : checkTreeNode 12 85 12 [1,2,11,10,8,6,7,0,0,4,5] [] [] t118982 = true := by
  decide +kernel
def t118981 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118981_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,7,0,0,4,5] [11] [] t118981 = true := by
  decide +kernel
def t118980 : CertTree := (.branch false t158367 [(2,t158368),(4,t158369)])
theorem t118980_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,7,11,10,4,5] [] [] t118980 = true := by
  dsimp only [t118980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158367_ok,t158368_ok,t158369_ok]
  decide +kernel
def t118979 : CertTree := (.conflictDup 3 5 8 11)
theorem t118979_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,7,0,10,4,5] [] [] t118979 = true := by
  decide +kernel
def t118978 : CertTree := (.conflictDup 2 4 8 11)
theorem t118978_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,7,0,10,4,5] [] [] t118978 = true := by
  decide +kernel
def t118977 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118977_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,7,0,10,4,5] [11] [] t118977 = true := by
  decide +kernel
def t118976 : CertTree := (.branch false t158364 [(2,t158365),(4,t158366)])
theorem t118976_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,7,10,11,4,5] [] [] t118976 = true := by
  dsimp only [t118976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158364_ok,t158365_ok,t158366_ok]
  decide +kernel
def t118975 : CertTree := (.conflictDup 4 6 6 8)
theorem t118975_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,7,10,0,4,5] [] [] t118975 = true := by
  decide +kernel
def t118974 : CertTree := (.conflictDup 1 3 5 7)
theorem t118974_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,7,10,0,4,5] [] [] t118974 = true := by
  decide +kernel
def t118973 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118973_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,7,10,0,4,5] [11] [] t118973 = true := by
  decide +kernel
def t118972 : CertTree := (.branch false t158361 [(2,t158362),(7,t158363)])
theorem t118972_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,7,0,11,4,5] [] [] t118972 = true := by
  dsimp only [t118972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158361_ok,t158362_ok,t158363_ok]
  decide +kernel
def t118971 : CertTree := (.conflictDup 3 5 6 8)
theorem t118971_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,7,11,0,4,5] [] [] t118971 = true := by
  decide +kernel
def t118970 : CertTree := (.conflictDup 1 3 5 7)
theorem t118970_ok : checkTreeNode 12 85 12 [1,2,11,8,10,6,7,0,0,4,5] [] [] t118970 = true := by
  decide +kernel
def t118969 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118969_ok : checkTreeNode 12 85 12 [1,2,0,8,10,6,7,0,0,4,5] [11] [] t118969 = true := by
  decide +kernel
def t81152 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t81152_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,6,10,8,4,5] [] [] t81152 = true := by
  decide +kernel
def t81151 : CertTree := (.branch false t119063 [(2,t119064),(4,t119065),(7,t119066)])
theorem t81151_ok : checkTreeNode 12 85 11 [1,2,0,7,0,10,6,0,8,4,5] [] [] t81151 = true := by
  dsimp only [t81151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119063_ok,t119064_ok,t119065_ok,t119066_ok]
  decide +kernel
def t81150 : CertTree := (.conflictDup 3 5 8 11)
theorem t81150_ok : checkTreeNode 12 85 11 [1,2,0,7,10,0,6,0,8,4,5] [] [] t81150 = true := by
  decide +kernel
def t81149 : CertTree := (.conflictDup 2 4 8 11)
theorem t81149_ok : checkTreeNode 12 85 11 [1,2,10,7,0,0,6,0,8,4,5] [] [] t81149 = true := by
  decide +kernel
def t81148 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t81148_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,6,0,8,4,5] [10] [] t81148 = true := by
  decide +kernel
def t81147 : CertTree := (.conflictDup 6 8 8 10)
theorem t81147_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,6,8,10,4,5] [] [] t81147 = true := by
  decide +kernel
def t81146 : CertTree := (.branch false t119059 [(2,t119060),(4,t119061),(8,t119062)])
theorem t81146_ok : checkTreeNode 12 85 11 [1,2,0,7,0,10,6,8,0,4,5] [] [] t81146 = true := by
  dsimp only [t81146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119059_ok,t119060_ok,t119061_ok,t119062_ok]
  decide +kernel
def t81145 : CertTree := (.branch false t119055 [(2,t119056),(5,t119057),(8,t119058)])
theorem t81145_ok : checkTreeNode 12 85 11 [1,2,0,7,10,0,6,8,0,4,5] [] [] t81145 = true := by
  dsimp only [t81145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119055_ok,t119056_ok,t119057_ok,t119058_ok]
  decide +kernel
def t81144 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t81144_ok : checkTreeNode 12 85 11 [1,2,10,7,0,0,6,8,0,4,5] [] [] t81144 = true := by
  decide +kernel
def t81143 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81143_ok : checkTreeNode 12 85 11 [1,2,0,7,0,0,6,8,0,4,5] [10] [] t81143 = true := by
  decide +kernel
def t81142 : CertTree := (.conflictDup 5 7 8 10)
theorem t81142_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,6,0,10,4,5] [] [] t81142 = true := by
  decide +kernel
def t81141 : CertTree := (.branch false t119051 [(2,t119052),(4,t119053),(8,t119054)])
theorem t81141_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,6,10,0,4,5] [] [] t81141 = true := by
  dsimp only [t81141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119051_ok,t119052_ok,t119053_ok,t119054_ok]
  decide +kernel
def t81140 : CertTree := (.branch false t119047 [(2,t119048),(7,t119049),(8,t119050)])
theorem t81140_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,6,0,0,4,5] [] [] t81140 = true := by
  dsimp only [t81140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119047_ok,t119048_ok,t119049_ok,t119050_ok]
  decide +kernel
def t81139 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t81139_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,6,0,0,4,5] [] [] t81139 = true := by
  decide +kernel
def t81138 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81138_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,6,0,0,4,5] [10] [] t81138 = true := by
  decide +kernel
def t81137 : CertTree := (.branch false t119043 [(2,t119044),(5,t119045),(7,t119046)])
theorem t81137_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,0,10,4,5] [] [] t81137 = true := by
  dsimp only [t81137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119043_ok,t119044_ok,t119045_ok,t119046_ok]
  decide +kernel
def t81136 : CertTree := (.branch false t119039 [(2,t119040),(5,t119041),(8,t119042)])
theorem t81136_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,10,0,4,5] [] [] t81136 = true := by
  dsimp only [t81136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119039_ok,t119040_ok,t119041_ok,t119042_ok]
  decide +kernel
def t81135 : CertTree := (.branch false t119035 [(2,t119036),(7,t119037),(8,t119038)])
theorem t81135_ok : checkTreeNode 12 85 11 [1,2,0,7,8,10,6,0,0,4,5] [] [] t81135 = true := by
  dsimp only [t81135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119035_ok,t119036_ok,t119037_ok,t119038_ok]
  decide +kernel
def t81134 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t81134_ok : checkTreeNode 12 85 11 [1,2,10,7,8,0,6,0,0,4,5] [] [] t81134 = true := by
  decide +kernel
def t81133 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81133_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,6,0,0,4,5] [10] [] t81133 = true := by
  decide +kernel
def t81132 : CertTree := (.dual 2 [(1,p 0x1a48e18c4),(1,p 0x2108)] [])
theorem t81132_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,8,10,7,4,5] [] [] t81132 = true := by
  decide +kernel
def t81131 : CertTree := (.conflictDup 4 6 8 11)
theorem t81131_ok : checkTreeNode 12 85 11 [1,2,0,0,10,6,8,0,7,4,5] [] [] t81131 = true := by
  decide +kernel
def t81130 : CertTree := (.advance 8 10 t119034)
theorem t81130_ok : checkTreeNode 12 85 11 [1,2,0,10,0,6,8,0,7,4,5] [] [] t81130 = true := by
  dsimp only [t81130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119034_ok]
  decide +kernel
def t81129 : CertTree := (.dual 10005 [(541,p 0x2e5a0e2d062278c41842082102),(270,p 0x89083884187922106),(2162,p 0x21081a2108),(2432,p 0x2108)] [])
theorem t81129_ok : checkTreeNode 12 85 11 [1,2,10,0,0,6,8,0,7,4,5] [] [] t81129 = true := by
  decide +kernel
def t81128 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t81128_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,8,0,7,4,5] [10] [] t81128 = true := by
  decide +kernel
def t81127 : CertTree := (.advance 8 10 t119033)
theorem t81127_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,10,7,4,5] [] [] t81127 = true := by
  dsimp only [t81127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119033_ok]
  decide +kernel
def t81126 : CertTree := (.conflictDup 5 7 8 11)
theorem t81126_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,10,0,7,4,5] [] [] t81126 = true := by
  decide +kernel
def t81125 : CertTree := (.conflictDup 4 6 8 11)
theorem t81125_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,0,0,7,4,5] [] [] t81125 = true := by
  decide +kernel
def t81124 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t81124_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,0,0,7,4,5] [] [] t81124 = true := by
  decide +kernel
def t81123 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t81123_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,0,7,4,5] [10] [] t81123 = true := by
  decide +kernel
def t81122 : CertTree := (.conflictDup 5 7 8 10)
theorem t81122_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,8,7,10,4,5] [] [] t81122 = true := by
  decide +kernel
def t81121 : CertTree := (.branch false t119029 [(2,t119030),(3,t119031),(8,t119032)])
theorem t81121_ok : checkTreeNode 12 85 11 [1,2,0,0,10,6,8,7,0,4,5] [] [] t81121 = true := by
  dsimp only [t81121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119029_ok,t119030_ok,t119031_ok,t119032_ok]
  decide +kernel
def t81120 : CertTree := (.branch false t119025 [(2,t119026),(4,t119027),(8,t119028)])
theorem t81120_ok : checkTreeNode 12 85 11 [1,2,0,10,0,6,8,7,0,4,5] [] [] t81120 = true := by
  dsimp only [t81120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119025_ok,t119026_ok,t119027_ok,t119028_ok]
  decide +kernel
def t81119 : CertTree := (.dual 10000 [(3333,p 0x29291a2108),(3334,p 0x2529162108),(3333,p 0x2108)] [])
theorem t81119_ok : checkTreeNode 12 85 11 [1,2,10,0,0,6,8,7,0,4,5] [] [] t81119 = true := by
  decide +kernel
def t81118 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t81118_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,8,7,0,4,5] [10] [] t81118 = true := by
  decide +kernel
def t81117 : CertTree := (.conflictDup 4 6 8 10)
theorem t81117_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,0,7,10,4,5] [] [] t81117 = true := by
  decide +kernel
def t81116 : CertTree := (.branch false t119021 [(2,t119022),(3,t119023),(8,t119024)])
theorem t81116_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,10,7,0,4,5] [] [] t81116 = true := by
  dsimp only [t81116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119021_ok,t119022_ok,t119023_ok,t119024_ok]
  decide +kernel
def t81115 : CertTree := (.branch false t119017 [(2,t119018),(6,t119019),(8,t119020)])
theorem t81115_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,0,7,0,4,5] [] [] t81115 = true := by
  dsimp only [t81115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119017_ok,t119018_ok,t119019_ok,t119020_ok]
  decide +kernel
def t81114 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t81114_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,0,7,0,4,5] [] [] t81114 = true := by
  decide +kernel
def t81113 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t81113_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,0,7,0,4,5] [10] [] t81113 = true := by
  decide +kernel
def t81112 : CertTree := (.branch false t119013 [(2,t119014),(4,t119015),(6,t119016)])
theorem t81112_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,7,10,4,5] [] [] t81112 = true := by
  dsimp only [t81112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119013_ok,t119014_ok,t119015_ok,t119016_ok]
  decide +kernel
def t81111 : CertTree := (.branch false t119009 [(2,t119010),(4,t119011),(8,t119012)])
theorem t81111_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,10,7,0,4,5] [] [] t81111 = true := by
  dsimp only [t81111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119009_ok,t119010_ok,t119011_ok,t119012_ok]
  decide +kernel
def t81110 : CertTree := (.branch false t119005 [(2,t119006),(6,t119007),(8,t119008)])
theorem t81110_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,0,7,0,4,5] [] [] t81110 = true := by
  dsimp only [t81110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119005_ok,t119006_ok,t119007_ok,t119008_ok]
  decide +kernel
def t81109 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t81109_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,0,7,0,4,5] [] [] t81109 = true := by
  decide +kernel
def t81108 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81108_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,0,7,0,4,5] [10] [] t81108 = true := by
  decide +kernel
def t81107 : CertTree := (.conflictDup 6 8 8 11)
theorem t81107_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,7,10,8,4,5] [] [] t81107 = true := by
  decide +kernel
def t81106 : CertTree := (.branch false t119001 [(2,t119002),(3,t119003),(7,t119004)])
theorem t81106_ok : checkTreeNode 12 85 11 [1,2,0,0,10,6,7,0,8,4,5] [] [] t81106 = true := by
  dsimp only [t81106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119001_ok,t119002_ok,t119003_ok,t119004_ok]
  decide +kernel
def t81105 : CertTree := (.branch false t118997 [(2,t118998),(4,t118999),(7,t119000)])
theorem t81105_ok : checkTreeNode 12 85 11 [1,2,0,10,0,6,7,0,8,4,5] [] [] t81105 = true := by
  dsimp only [t81105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118997_ok,t118998_ok,t118999_ok,t119000_ok]
  decide +kernel
def t81104 : CertTree := (.conflictDup 1 3 8 10)
theorem t81104_ok : checkTreeNode 12 85 11 [1,2,10,0,0,6,7,0,8,4,5] [] [] t81104 = true := by
  decide +kernel
def t81103 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t81103_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,7,0,8,4,5] [10] [] t81103 = true := by
  decide +kernel
def t81102 : CertTree := (.dual 10002 [(909,p 0x44d2c518820c2),(455,p 0x44d24418820c2)] [])
theorem t81102_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,7,8,10,4,5] [] [] t81102 = true := by
  decide +kernel
def t81101 : CertTree := (.branch false t118993 [(2,t118994),(3,t118995),(8,t118996)])
theorem t81101_ok : checkTreeNode 12 85 11 [1,2,0,0,10,6,7,8,0,4,5] [] [] t81101 = true := by
  dsimp only [t81101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118993_ok,t118994_ok,t118995_ok,t118996_ok]
  decide +kernel
def t81100 : CertTree := (.branch false t118989 [(2,t118990),(4,t118991),(8,t118992)])
theorem t81100_ok : checkTreeNode 12 85 11 [1,2,0,10,0,6,7,8,0,4,5] [] [] t81100 = true := by
  dsimp only [t81100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118989_ok,t118990_ok,t118991_ok,t118992_ok]
  decide +kernel
def t81099 : CertTree := (.conflictDup 0 3 5 7)
theorem t81099_ok : checkTreeNode 12 85 11 [1,2,10,0,0,6,7,8,0,4,5] [] [] t81099 = true := by
  decide +kernel
def t81098 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t81098_ok : checkTreeNode 12 85 11 [1,2,0,0,0,6,7,8,0,4,5] [10] [] t81098 = true := by
  decide +kernel
def t81097 : CertTree := (.conflictDup 4 6 8 10)
theorem t81097_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,7,0,10,4,5] [] [] t81097 = true := by
  decide +kernel
def t81096 : CertTree := (.branch false t118985 [(2,t118986),(3,t118987),(8,t118988)])
theorem t81096_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,7,10,0,4,5] [] [] t81096 = true := by
  dsimp only [t81096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118985_ok,t118986_ok,t118987_ok,t118988_ok]
  decide +kernel
def t81095 : CertTree := (.branch false t118981 [(2,t118982),(7,t118983),(8,t118984)])
theorem t81095_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,7,0,0,4,5] [] [] t81095 = true := by
  dsimp only [t81095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118981_ok,t118982_ok,t118983_ok,t118984_ok]
  decide +kernel
def t81094 : CertTree := (.conflictDup 0 3 5 7)
theorem t81094_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,7,0,0,4,5] [] [] t81094 = true := by
  decide +kernel
def t81093 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t81093_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,7,0,0,4,5] [10] [] t81093 = true := by
  decide +kernel
def t81092 : CertTree := (.branch false t118977 [(2,t118978),(4,t118979),(7,t118980)])
theorem t81092_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,7,0,10,4,5] [] [] t81092 = true := by
  dsimp only [t81092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118977_ok,t118978_ok,t118979_ok,t118980_ok]
  decide +kernel
def t81091 : CertTree := (.branch false t118973 [(2,t118974),(4,t118975),(8,t118976)])
theorem t81091_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,7,10,0,4,5] [] [] t81091 = true := by
  dsimp only [t81091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118973_ok,t118974_ok,t118975_ok,t118976_ok]
  decide +kernel
def t81090 : CertTree := (.branch false t118969 [(2,t118970),(7,t118971),(8,t118972)])
theorem t81090_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,7,0,0,4,5] [] [] t81090 = true := by
  dsimp only [t81090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118969_ok,t118970_ok,t118971_ok,t118972_ok]
  decide +kernel
def t81089 : CertTree := (.conflictDup 0 3 5 7)
theorem t81089_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,7,0,0,4,5] [] [] t81089 = true := by
  decide +kernel
def t81088 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81088_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,7,0,0,4,5] [10] [] t81088 = true := by
  decide +kernel
def t45426 : CertTree := (.branch false t81148 [(2,t81149),(4,t81150),(5,t81151),(7,t81152)])
theorem t45426_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,0,8,4,5] [] [] t45426 = true := by
  dsimp only [t45426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81148_ok,t81149_ok,t81150_ok,t81151_ok,t81152_ok]
  decide +kernel
def t45425 : CertTree := (.branch false t81143 [(2,t81144),(4,t81145),(5,t81146),(8,t81147)])
theorem t45425_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,6,8,0,4,5] [] [] t45425 = true := by
  dsimp only [t45425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81143_ok,t81144_ok,t81145_ok,t81146_ok,t81147_ok]
  decide +kernel
def t45424 : CertTree := (.branch false t81138 [(2,t81139),(4,t81140),(7,t81141),(8,t81142)])
theorem t45424_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,6,0,0,4,5] [] [] t45424 = true := by
  dsimp only [t45424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81138_ok,t81139_ok,t81140_ok,t81141_ok,t81142_ok]
  decide +kernel
def t45423 : CertTree := (.branch false t81133 [(2,t81134),(5,t81135),(7,t81136),(8,t81137)])
theorem t45423_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,6,0,0,4,5] [] [] t45423 = true := by
  dsimp only [t45423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81133_ok,t81134_ok,t81135_ok,t81136_ok,t81137_ok]
  decide +kernel
def t45422 : CertTree := (.branch false t81128 [(2,t81129),(3,t81130),(4,t81131),(7,t81132)])
theorem t45422_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,0,7,4,5] [] [] t45422 = true := by
  dsimp only [t45422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81128_ok,t81129_ok,t81130_ok,t81131_ok,t81132_ok]
  decide +kernel
def t45421 : CertTree := (.branch false t81123 [(2,t81124),(4,t81125),(6,t81126),(7,t81127)])
theorem t45421_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,0,7,4,5] [] [] t45421 = true := by
  dsimp only [t45421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81123_ok,t81124_ok,t81125_ok,t81126_ok,t81127_ok]
  decide +kernel
def t45420 : CertTree := (.branch false t81118 [(2,t81119),(3,t81120),(4,t81121),(8,t81122)])
theorem t45420_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,8,7,0,4,5] [] [] t45420 = true := by
  dsimp only [t45420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81118_ok,t81119_ok,t81120_ok,t81121_ok,t81122_ok]
  decide +kernel
def t45419 : CertTree := (.branch false t81113 [(2,t81114),(3,t81115),(6,t81116),(8,t81117)])
theorem t45419_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,0,7,0,4,5] [] [] t45419 = true := by
  dsimp only [t45419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81113_ok,t81114_ok,t81115_ok,t81116_ok,t81117_ok]
  decide +kernel
def t45418 : CertTree := (.branch false t81108 [(2,t81109),(4,t81110),(6,t81111),(8,t81112)])
theorem t45418_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,0,7,0,4,5] [] [] t45418 = true := by
  dsimp only [t45418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81108_ok,t81109_ok,t81110_ok,t81111_ok,t81112_ok]
  decide +kernel
def t45417 : CertTree := (.branch false t81103 [(2,t81104),(3,t81105),(4,t81106),(7,t81107)])
theorem t45417_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,7,0,8,4,5] [] [] t45417 = true := by
  dsimp only [t45417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81103_ok,t81104_ok,t81105_ok,t81106_ok,t81107_ok]
  decide +kernel
def t45416 : CertTree := (.branch false t81098 [(2,t81099),(3,t81100),(4,t81101),(8,t81102)])
theorem t45416_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,7,8,0,4,5] [] [] t45416 = true := by
  dsimp only [t45416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81098_ok,t81099_ok,t81100_ok,t81101_ok,t81102_ok]
  decide +kernel
def t45415 : CertTree := (.branch false t81093 [(2,t81094),(3,t81095),(7,t81096),(8,t81097)])
theorem t45415_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,7,0,0,4,5] [] [] t45415 = true := by
  dsimp only [t45415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81093_ok,t81094_ok,t81095_ok,t81096_ok,t81097_ok]
  decide +kernel
def t45414 : CertTree := (.branch false t81088 [(2,t81089),(4,t81090),(7,t81091),(8,t81092)])
theorem t45414_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,7,0,0,4,5] [] [] t45414 = true := by
  dsimp only [t45414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81088_ok,t81089_ok,t81090_ok,t81091_ok,t81092_ok]
  decide +kernel
def t23096 : CertTree := (.advance 9 11 t45426)
theorem t23096_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,0,8,4,5] [] [] t23096 = true := by
  dsimp only [t23096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45426_ok]
  decide +kernel
def t23095 : CertTree := (.advance 9 11 t45425)
theorem t23095_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,8,0,4,5] [] [] t23095 = true := by
  dsimp only [t23095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45425_ok]
  decide +kernel
def t23094 : CertTree := (.advance 9 11 t45424)
theorem t23094_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,6,0,0,4,5] [] [] t23094 = true := by
  dsimp only [t23094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45424_ok]
  decide +kernel
def t23093 : CertTree := (.advance 9 11 t45423)
theorem t23093_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,6,0,0,4,5] [] [] t23093 = true := by
  dsimp only [t23093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45423_ok]
  decide +kernel
def t23092 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t23092_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,6,0,0,4,5] [] [] t23092 = true := by
  decide +kernel
def t23091 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t23091_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,6,0,0,4,5] [8] [] t23091 = true := by
  decide +kernel
def t23090 : CertTree := (.dual 10000 [(3333,p 0x2239cc34b1c318818c2),(3334,p 0x2108)] [])
theorem t23090_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,8,7,4,5] [] [] t23090 = true := by
  decide +kernel
def t23089 : CertTree := (.advance 9 11 t45422)
theorem t23089_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,0,7,4,5] [] [] t23089 = true := by
  dsimp only [t23089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45422_ok]
  decide +kernel
def t23088 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t23088_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,0,7,4,5] [] [] t23088 = true := by
  decide +kernel
def t23087 : CertTree := (.advance 9 11 t45421)
theorem t23087_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,0,7,4,5] [] [] t23087 = true := by
  dsimp only [t23087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45421_ok]
  decide +kernel
def t23086 : CertTree := (.conflictDup 0 3 8 10)
theorem t23086_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,0,7,4,5] [] [] t23086 = true := by
  decide +kernel
def t23085 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t23085_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,0,7,4,5] [8] [] t23085 = true := by
  decide +kernel
def t23084 : CertTree := (.dual 10000 [(3333,p 0x2239cc34b1c318818c2),(3334,p 0x2108)] [])
theorem t23084_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,7,8,4,5] [] [] t23084 = true := by
  decide +kernel
def t23083 : CertTree := (.advance 9 11 t45420)
theorem t23083_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,8,7,0,4,5] [] [] t23083 = true := by
  dsimp only [t23083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45420_ok]
  decide +kernel
def t23082 : CertTree := (.advance 9 11 t45419)
theorem t23082_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,0,7,0,4,5] [] [] t23082 = true := by
  dsimp only [t23082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45419_ok]
  decide +kernel
def t23081 : CertTree := (.advance 9 11 t45418)
theorem t23081_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,0,7,0,4,5] [] [] t23081 = true := by
  dsimp only [t23081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45418_ok]
  decide +kernel
def t23080 : CertTree := (.dual 10002 [(1429,p 0xb9494111ce61a58841842082102),(2857,p 0x4a521ce7162108),(2857,p 0x739c294a)] [])
theorem t23080_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,0,7,0,4,5] [] [] t23080 = true := by
  decide +kernel
def t23079 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t23079_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,0,7,0,4,5] [8] [] t23079 = true := by
  decide +kernel
def t23078 : CertTree := (.advance 9 11 t45417)
theorem t23078_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,0,8,4,5] [] [] t23078 = true := by
  dsimp only [t23078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45417_ok]
  decide +kernel
def t23077 : CertTree := (.advance 9 11 t45416)
theorem t23077_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,8,0,4,5] [] [] t23077 = true := by
  dsimp only [t23077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45416_ok]
  decide +kernel
def t23076 : CertTree := (.advance 9 11 t45415)
theorem t23076_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,7,0,0,4,5] [] [] t23076 = true := by
  dsimp only [t23076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45415_ok]
  decide +kernel
def t23075 : CertTree := (.advance 9 11 t45414)
theorem t23075_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,7,0,0,4,5] [] [] t23075 = true := by
  dsimp only [t23075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45414_ok]
  decide +kernel
def t23074 : CertTree := (.dual 10000 [(909,p 0x5d321071a2908),(909,p 0x5d121071a2108),(1818,p 0x152108162108),(3637,p 0x2108162108),(1818,p 0x2108)] [])
theorem t23074_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,7,0,0,4,5] [] [] t23074 = true := by
  decide +kernel
def t23073 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t23073_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,7,0,0,4,5] [8] [] t23073 = true := by
  decide +kernel
def t11192 : CertTree := (.branch false t23091 [(2,t23092),(4,t23093),(5,t23094),(7,t23095),(8,t23096)])
theorem t11192_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,6,0,0,4,5] [] [] t11192 = true := by
  dsimp only [t11192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23091_ok,t23092_ok,t23093_ok,t23094_ok,t23095_ok,t23096_ok]
  decide +kernel
def t11191 : CertTree := (.conflictDup 1 3 9 11)
theorem t11191_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,6,0,0,4,5] [] [] t11191 = true := by
  decide +kernel
def t11190 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t11190_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,0,4,5] [7] [] t11190 = true := by
  decide +kernel
def t11189 : CertTree := (.branch false t23085 [(2,t23086),(3,t23087),(4,t23088),(6,t23089),(7,t23090)])
theorem t11189_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,0,7,4,5] [] [] t11189 = true := by
  dsimp only [t11189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23085_ok,t23086_ok,t23087_ok,t23088_ok,t23089_ok,t23090_ok]
  decide +kernel
def t11188 : CertTree := (.branch false t23079 [(2,t23080),(3,t23081),(4,t23082),(6,t23083),(8,t23084)])
theorem t11188_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,0,7,0,4,5] [] [] t11188 = true := by
  dsimp only [t11188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23079_ok,t23080_ok,t23081_ok,t23082_ok,t23083_ok,t23084_ok]
  decide +kernel
def t11187 : CertTree := (.branch false t23073 [(2,t23074),(3,t23075),(4,t23076),(7,t23077),(8,t23078)])
theorem t11187_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,7,0,0,4,5] [] [] t11187 = true := by
  dsimp only [t11187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23073_ok,t23074_ok,t23075_ok,t23076_ok,t23077_ok,t23078_ok]
  decide +kernel
end Pure12L85
