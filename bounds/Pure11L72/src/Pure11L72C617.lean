import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225828 : CertTree := (.conflictDup 5 7 7 10)
theorem t225828_ok : checkTreeNode 11 72 16 [1,2,7,11,12,4,15,6,8,5] [] [] t225828 = true := by
  decide +kernel
def t225827 : CertTree := (.dual 1 [] [])
theorem t225827_ok : checkTreeNode 11 72 16 [1,2,7,11,12,4,0,6,8,5] [15] [] t225827 = true := by
  decide +kernel
def t225826 : CertTree := (.conflictDup 2 4 5 9)
theorem t225826_ok : checkTreeNode 11 72 16 [1,2,15,11,8,4,6,7,9,5] [] [] t225826 = true := by
  decide +kernel
def t225825 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225825_ok : checkTreeNode 11 72 16 [1,2,0,11,8,4,6,7,9,5] [15] [] t225825 = true := by
  decide +kernel
def t225824 : CertTree := (.conflictDup 3 5 7 9)
theorem t225824_ok : checkTreeNode 11 72 16 [1,2,9,7,15,4,6,14,8,5] [] [] t225824 = true := by
  decide +kernel
def t225823 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t225823_ok : checkTreeNode 11 72 16 [1,2,9,7,0,4,6,14,8,5] [15] [] t225823 = true := by
  decide +kernel
def t220341 : CertTree := (.branch false t225827 [(6,t225828)])
theorem t220341_ok : checkTreeNode 11 72 15 [1,2,7,11,12,4,0,6,8,5] [] [] t220341 = true := by
  dsimp only [t220341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225827_ok,t225828_ok]
  decide +kernel
def t220340 : CertTree := (.conflictDup 0 4 7 10)
theorem t220340_ok : checkTreeNode 11 72 15 [1,2,7,14,8,4,11,6,13,5] [] [] t220340 = true := by
  decide +kernel
def t220339 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220339_ok : checkTreeNode 11 72 15 [1,2,7,0,8,4,11,6,13,5] [14] [] t220339 = true := by
  decide +kernel
def t220338 : CertTree := (.branch false t225825 [(2,t225826)])
theorem t220338_ok : checkTreeNode 11 72 15 [1,2,0,11,8,4,6,7,9,5] [] [] t220338 = true := by
  dsimp only [t220338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225825_ok,t225826_ok]
  decide +kernel
def t220337 : CertTree := (.branch false t225823 [(4,t225824)])
theorem t220337_ok : checkTreeNode 11 72 15 [1,2,9,7,0,4,6,14,8,5] [] [] t220337 = true := by
  dsimp only [t220337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225823_ok,t225824_ok]
  decide +kernel
def t220336 : CertTree := (.conflictDup 1 4 4 6)
theorem t220336_ok : checkTreeNode 11 72 15 [1,2,9,7,14,4,6,0,8,5] [] [] t220336 = true := by
  decide +kernel
def t220335 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t220335_ok : checkTreeNode 11 72 15 [1,2,9,7,0,4,6,0,8,5] [14] [] t220335 = true := by
  decide +kernel
def t207708 : CertTree := (.advance 7 9 t220341)
theorem t207708_ok : checkTreeNode 11 72 14 [1,2,7,11,12,4,0,6,8,5] [] [] t207708 = true := by
  dsimp only [t207708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220341_ok]
  decide +kernel
def t207707 : CertTree := (.conflictDup 5 7 7 9)
theorem t207707_ok : checkTreeNode 11 72 14 [1,2,7,0,8,4,13,6,11,5] [] [] t207707 = true := by
  decide +kernel
def t207706 : CertTree := (.conflictDup 1 4 7 10)
theorem t207706_ok : checkTreeNode 11 72 14 [1,2,7,13,8,4,0,6,11,5] [] [] t207706 = true := by
  decide +kernel
def t207705 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t207705_ok : checkTreeNode 11 72 14 [1,2,7,0,8,4,0,6,11,5] [13] [] t207705 = true := by
  decide +kernel
def t207704 : CertTree := (.branch false t220339 [(3,t220340)])
theorem t207704_ok : checkTreeNode 11 72 14 [1,2,7,0,8,4,11,6,13,5] [] [] t207704 = true := by
  dsimp only [t207704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220339_ok,t220340_ok]
  decide +kernel
def t207703 : CertTree := (.conflictDup 3 5 5 8)
theorem t207703_ok : checkTreeNode 11 72 14 [1,2,7,13,8,4,11,6,0,5] [] [] t207703 = true := by
  decide +kernel
def t207702 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t207702_ok : checkTreeNode 11 72 14 [1,2,7,0,8,4,11,6,0,5] [13] [] t207702 = true := by
  decide +kernel
def t207701 : CertTree := (.conflictDup 2 4 8 10)
theorem t207701_ok : checkTreeNode 11 72 14 [1,2,7,11,8,4,0,6,13,5] [] [] t207701 = true := by
  decide +kernel
def t207700 : CertTree := (.conflictDup 3 5 6 8)
theorem t207700_ok : checkTreeNode 11 72 14 [1,2,7,11,8,4,13,6,0,5] [] [] t207700 = true := by
  decide +kernel
def t207699 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t207699_ok : checkTreeNode 11 72 14 [1,2,7,11,8,4,0,6,0,5] [13] [] t207699 = true := by
  decide +kernel
def t207698 : CertTree := (.advance 8 10 t220338)
theorem t207698_ok : checkTreeNode 11 72 14 [1,2,0,11,8,4,6,7,9,5] [] [] t207698 = true := by
  dsimp only [t207698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220338_ok]
  decide +kernel
def t207697 : CertTree := (.conflictDup 2 4 7 9)
theorem t207697_ok : checkTreeNode 11 72 14 [1,2,13,8,7,4,6,12,9,5] [] [] t207697 = true := by
  decide +kernel
def t207696 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207696_ok : checkTreeNode 11 72 14 [1,2,0,8,7,4,6,12,9,5] [13] [] t207696 = true := by
  decide +kernel
def t207695 : CertTree := (.branch false t220335 [(4,t220336),(7,t220337)])
theorem t207695_ok : checkTreeNode 11 72 14 [1,2,9,7,0,4,6,0,8,5] [] [] t207695 = true := by
  dsimp only [t207695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220335_ok,t220336_ok,t220337_ok]
  decide +kernel
def t183502 : CertTree := (.conflictDup 4 6 8 10)
theorem t183502_ok : checkTreeNode 11 72 13 [1,2,6,0,5,12,4,11,10,7] [] [] t183502 = true := by
  decide +kernel
def t183501 : CertTree := (.conflictDup 3 5 8 10)
theorem t183501_ok : checkTreeNode 11 72 13 [1,2,6,12,5,0,4,11,10,7] [] [] t183501 = true := by
  decide +kernel
def t183500 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183500_ok : checkTreeNode 11 72 13 [1,2,6,0,5,0,4,11,10,7] [12] [] t183500 = true := by
  decide +kernel
def t183499 : CertTree := (.conflictDup 4 6 6 8)
theorem t183499_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,4,12,10,7] [] [] t183499 = true := by
  decide +kernel
def t183498 : CertTree := (.conflictDup 3 5 8 10)
theorem t183498_ok : checkTreeNode 11 72 13 [1,2,6,12,5,11,4,0,10,7] [] [] t183498 = true := by
  decide +kernel
def t183497 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t183497_ok : checkTreeNode 11 72 13 [1,2,6,0,5,11,4,0,10,7] [12] [] t183497 = true := by
  decide +kernel
def t183494 : CertTree := (.conflictDup 2 4 6 8)
theorem t183494_ok : checkTreeNode 11 72 13 [1,2,7,11,0,4,12,6,8,5] [] [] t183494 = true := by
  decide +kernel
def t183493 : CertTree := (.advance 8 10 t207708)
theorem t183493_ok : checkTreeNode 11 72 13 [1,2,7,11,12,4,0,6,8,5] [] [] t183493 = true := by
  dsimp only [t183493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207708_ok]
  decide +kernel
def t183492 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t183492_ok : checkTreeNode 11 72 13 [1,2,7,11,0,4,0,6,8,5] [12] [] t183492 = true := by
  decide +kernel
def t183491 : CertTree := (.branch false t207705 [(3,t207706),(6,t207707)])
theorem t183491_ok : checkTreeNode 11 72 13 [1,2,7,0,8,4,0,6,11,5] [] [] t183491 = true := by
  dsimp only [t183491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207705_ok,t207706_ok,t207707_ok]
  decide +kernel
def t183490 : CertTree := (.branch false t207702 [(3,t207703),(8,t207704)])
theorem t183490_ok : checkTreeNode 11 72 13 [1,2,7,0,8,4,11,6,0,5] [] [] t183490 = true := by
  dsimp only [t183490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207702_ok,t207703_ok,t207704_ok]
  decide +kernel
def t183489 : CertTree := (.branch false t207699 [(6,t207700),(8,t207701)])
theorem t183489_ok : checkTreeNode 11 72 13 [1,2,7,11,8,4,0,6,0,5] [] [] t183489 = true := by
  dsimp only [t183489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207699_ok,t207700_ok,t207701_ok]
  decide +kernel
def t183488 : CertTree := (.advance 6 8 t207698)
theorem t183488_ok : checkTreeNode 11 72 13 [1,2,0,11,8,4,6,7,9,5] [] [] t183488 = true := by
  dsimp only [t183488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207698_ok]
  decide +kernel
def t183487 : CertTree := (.conflictDup 3 6 7 9)
theorem t183487_ok : checkTreeNode 11 72 13 [1,2,0,9,7,4,6,12,8,5] [] [] t183487 = true := by
  decide +kernel
def t183486 : CertTree := (.dual 2 [(2,p 0x4210)] [])
theorem t183486_ok : checkTreeNode 11 72 13 [1,2,12,9,7,4,6,0,8,5] [] [] t183486 = true := by
  decide +kernel
def t183485 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t183485_ok : checkTreeNode 11 72 13 [1,2,0,9,7,4,6,0,8,5] [12] [] t183485 = true := by
  decide +kernel
def t183484 : CertTree := (.conflictDup 4 7 8 10)
theorem t183484_ok : checkTreeNode 11 72 13 [1,2,0,9,7,4,6,8,12,5] [] [] t183484 = true := by
  decide +kernel
def t183483 : CertTree := (.conflictDup 1 3 6 8)
theorem t183483_ok : checkTreeNode 11 72 13 [1,2,12,9,7,4,6,8,0,5] [] [] t183483 = true := by
  decide +kernel
def t183482 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t183482_ok : checkTreeNode 11 72 13 [1,2,0,9,7,4,6,8,0,5] [12] [] t183482 = true := by
  decide +kernel
def t183481 : CertTree := (.branch false t207696 [(2,t207697)])
theorem t183481_ok : checkTreeNode 11 72 13 [1,2,0,8,7,4,6,12,9,5] [] [] t183481 = true := by
  dsimp only [t183481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207696_ok,t207697_ok]
  decide +kernel
def t183480 : CertTree := (.conflictDup 1 3 8 10)
theorem t183480_ok : checkTreeNode 11 72 13 [1,2,12,8,7,4,6,0,9,5] [] [] t183480 = true := by
  decide +kernel
def t183479 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183479_ok : checkTreeNode 11 72 13 [1,2,0,8,7,4,6,0,9,5] [12] [] t183479 = true := by
  decide +kernel
def t183478 : CertTree := (.advance 8 10 t207695)
theorem t183478_ok : checkTreeNode 11 72 13 [1,2,9,7,0,4,6,0,8,5] [] [] t183478 = true := by
  dsimp only [t183478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207695_ok]
  decide +kernel
def t151046 : CertTree := (.branch false t183500 [(3,t183501),(5,t183502)])
theorem t151046_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,4,11,10,7] [] [] t151046 = true := by
  dsimp only [t151046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183500_ok,t183501_ok,t183502_ok]
  decide +kernel
def t151045 : CertTree := (.branch false t183497 [(3,t183498),(7,t183499)])
theorem t151045_ok : checkTreeNode 11 72 12 [1,2,6,0,5,11,4,0,10,7] [] [] t151045 = true := by
  dsimp only [t151045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183497_ok,t183498_ok,t183499_ok]
  decide +kernel
def t151044 : CertTree := (.conflictDup 2 4 8 10)
theorem t151044_ok : checkTreeNode 11 72 12 [1,2,6,11,5,0,4,0,10,7] [] [] t151044 = true := by
  decide +kernel
def t151043 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t151043_ok : checkTreeNode 11 72 12 [1,2,6,0,5,0,4,0,10,7] [11] [] t151043 = true := by
  decide +kernel
def t151027 : CertTree := (.dual 4 [(1,p 0xd24420c2104),(1,p 0x1a2108)] [])
theorem t151027_ok : checkTreeNode 11 72 12 [1,2,7,0,0,4,11,6,8,5] [] [] t151027 = true := by
  decide +kernel
def t151026 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t151026_ok : checkTreeNode 11 72 12 [1,2,7,0,11,4,0,6,8,5] [] [] t151026 = true := by
  decide +kernel
def t151025 : CertTree := (.branch false t183492 [(4,t183493),(6,t183494)])
theorem t151025_ok : checkTreeNode 11 72 12 [1,2,7,11,0,4,0,6,8,5] [] [] t151025 = true := by
  dsimp only [t151025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183492_ok,t183493_ok,t183494_ok]
  decide +kernel
def t151024 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t151024_ok : checkTreeNode 11 72 12 [1,2,7,0,0,4,0,6,8,5] [11] [] t151024 = true := by
  decide +kernel
def t151023 : CertTree := (.advance 4 6 t183491)
theorem t151023_ok : checkTreeNode 11 72 12 [1,2,7,0,8,4,0,6,11,5] [] [] t151023 = true := by
  dsimp only [t151023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183491_ok]
  decide +kernel
def t151022 : CertTree := (.advance 4 6 t183490)
theorem t151022_ok : checkTreeNode 11 72 12 [1,2,7,0,8,4,11,6,0,5] [] [] t151022 = true := by
  dsimp only [t151022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183490_ok]
  decide +kernel
def t151021 : CertTree := (.advance 4 6 t183489)
theorem t151021_ok : checkTreeNode 11 72 12 [1,2,7,11,8,4,0,6,0,5] [] [] t151021 = true := by
  dsimp only [t151021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183489_ok]
  decide +kernel
def t151020 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t151020_ok : checkTreeNode 11 72 12 [1,2,7,0,8,4,0,6,0,5] [11] [] t151020 = true := by
  decide +kernel
def t151019 : CertTree := (.conflictDup 3 5 7 10)
theorem t151019_ok : checkTreeNode 11 72 12 [1,2,0,11,9,4,6,8,7,5] [] [] t151019 = true := by
  decide +kernel
def t151018 : CertTree := (.conflictDup 0 3 6 8)
theorem t151018_ok : checkTreeNode 11 72 12 [1,2,11,0,9,4,6,8,7,5] [] [] t151018 = true := by
  decide +kernel
def t151017 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t151017_ok : checkTreeNode 11 72 12 [1,2,0,0,9,4,6,8,7,5] [11] [] t151017 = true := by
  decide +kernel
def t151016 : CertTree := (.conflictDup 3 5 7 10)
theorem t151016_ok : checkTreeNode 11 72 12 [1,2,0,9,11,4,6,8,7,5] [] [] t151016 = true := by
  decide +kernel
def t151015 : CertTree := (.conflictDup 2 4 7 10)
theorem t151015_ok : checkTreeNode 11 72 12 [1,2,11,9,0,4,6,8,7,5] [] [] t151015 = true := by
  decide +kernel
def t151014 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151014_ok : checkTreeNode 11 72 12 [1,2,0,9,0,4,6,8,7,5] [11] [] t151014 = true := by
  decide +kernel
def t151013 : CertTree := (.conflictDup 4 7 7 10)
theorem t151013_ok : checkTreeNode 11 72 12 [1,2,0,8,11,4,6,9,7,5] [] [] t151013 = true := by
  decide +kernel
def t151012 : CertTree := (.conflictDup 1 4 7 10)
theorem t151012_ok : checkTreeNode 11 72 12 [1,2,11,8,0,4,6,9,7,5] [] [] t151012 = true := by
  decide +kernel
def t151011 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151011_ok : checkTreeNode 11 72 12 [1,2,0,8,0,4,6,9,7,5] [11] [] t151011 = true := by
  decide +kernel
def t151010 : CertTree := (.conflictDup 3 5 6 8)
theorem t151010_ok : checkTreeNode 11 72 12 [1,2,0,8,9,4,6,11,7,5] [] [] t151010 = true := by
  decide +kernel
def t151009 : CertTree := (.conflictDup 2 4 4 7)
theorem t151009_ok : checkTreeNode 11 72 12 [1,2,11,8,9,4,6,0,7,5] [] [] t151009 = true := by
  decide +kernel
def t151008 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(714,p 0xe18c4)] [])
theorem t151008_ok : checkTreeNode 11 72 12 [1,2,0,8,9,4,6,0,7,5] [11] [] t151008 = true := by
  decide +kernel
def t151007 : CertTree := (.advance 4 6 t183488)
theorem t151007_ok : checkTreeNode 11 72 12 [1,2,0,11,8,4,6,7,9,5] [] [] t151007 = true := by
  dsimp only [t151007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183488_ok]
  decide +kernel
def t151006 : CertTree := (.conflictDup 0 3 8 10)
theorem t151006_ok : checkTreeNode 11 72 12 [1,2,11,0,8,4,6,7,9,5] [] [] t151006 = true := by
  decide +kernel
def t151005 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t151005_ok : checkTreeNode 11 72 12 [1,2,0,0,8,4,6,7,9,5] [11] [] t151005 = true := by
  decide +kernel
def t151004 : CertTree := (.conflictDup 4 7 7 10)
theorem t151004_ok : checkTreeNode 11 72 12 [1,2,0,8,11,4,6,7,9,5] [] [] t151004 = true := by
  decide +kernel
def t151003 : CertTree := (.conflictDup 0 3 8 10)
theorem t151003_ok : checkTreeNode 11 72 12 [1,2,11,8,0,4,6,7,9,5] [] [] t151003 = true := by
  decide +kernel
def t151002 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151002_ok : checkTreeNode 11 72 12 [1,2,0,8,0,4,6,7,9,5] [11] [] t151002 = true := by
  decide +kernel
def t151001 : CertTree := (.branch false t183485 [(2,t183486),(7,t183487)])
theorem t151001_ok : checkTreeNode 11 72 12 [1,2,0,9,7,4,6,0,8,5] [] [] t151001 = true := by
  dsimp only [t151001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183485_ok,t183486_ok,t183487_ok]
  decide +kernel
def t151000 : CertTree := (.branch false t183482 [(2,t183483),(8,t183484)])
theorem t151000_ok : checkTreeNode 11 72 12 [1,2,0,9,7,4,6,8,0,5] [] [] t151000 = true := by
  dsimp only [t151000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183482_ok,t183483_ok,t183484_ok]
  decide +kernel
def t150999 : CertTree := (.branch false t183479 [(2,t183480),(7,t183481)])
theorem t150999_ok : checkTreeNode 11 72 12 [1,2,0,8,7,4,6,0,9,5] [] [] t150999 = true := by
  dsimp only [t150999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183479_ok,t183480_ok,t183481_ok]
  decide +kernel
def t150998 : CertTree := (.conflictDup 3 6 7 10)
theorem t150998_ok : checkTreeNode 11 72 12 [1,2,0,7,11,4,6,9,8,5] [] [] t150998 = true := by
  decide +kernel
def t150997 : CertTree := (.conflictDup 1 3 8 10)
theorem t150997_ok : checkTreeNode 11 72 12 [1,2,11,7,0,4,6,9,8,5] [] [] t150997 = true := by
  decide +kernel
def t150996 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150996_ok : checkTreeNode 11 72 12 [1,2,0,7,0,4,6,9,8,5] [11] [] t150996 = true := by
  decide +kernel
def t150995 : CertTree := (.advance 0 3 t183478)
theorem t150995_ok : checkTreeNode 11 72 12 [1,2,9,7,0,4,6,0,8,5] [] [] t150995 = true := by
  dsimp only [t150995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183478_ok]
  decide +kernel
def t150994 : CertTree := (.conflictDup 3 5 8 10)
theorem t150994_ok : checkTreeNode 11 72 12 [1,2,0,7,9,4,6,8,11,5] [] [] t150994 = true := by
  decide +kernel
def t150993 : CertTree := (.conflictDup 0 3 6 8)
theorem t150993_ok : checkTreeNode 11 72 12 [1,2,11,7,9,4,6,8,0,5] [] [] t150993 = true := by
  decide +kernel
def t150992 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t150992_ok : checkTreeNode 11 72 12 [1,2,0,7,9,4,6,8,0,5] [11] [] t150992 = true := by
  decide +kernel
def t150991 : CertTree := (.conflictDup 3 7 7 10)
theorem t150991_ok : checkTreeNode 11 72 12 [1,2,0,7,8,4,6,11,9,5] [] [] t150991 = true := by
  decide +kernel
def t150990 : CertTree := (.conflictDup 0 3 8 10)
theorem t150990_ok : checkTreeNode 11 72 12 [1,2,11,7,8,4,6,0,9,5] [] [] t150990 = true := by
  decide +kernel
def t150989 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150989_ok : checkTreeNode 11 72 12 [1,2,0,7,8,4,6,0,9,5] [11] [] t150989 = true := by
  decide +kernel
def t112392 : CertTree := (.branch false t151043 [(3,t151044),(5,t151045),(7,t151046)])
theorem t112392_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,4,0,10,7] [] [] t112392 = true := by
  dsimp only [t112392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151043_ok,t151044_ok,t151045_ok,t151046_ok]
  decide +kernel
def t112391 : CertTree := (.dual 9 [(1,p 0x54a4a04a4e44731468a41852082902),(3,p 0x94a4318c)] [])
theorem t112391_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,4,10,0,7] [] [] t112391 = true := by
  decide +kernel
def t112390 : CertTree := (.dual 9 [(1,p 0x555250710830841468a41852082902),(2,p 0x264210)] [])
theorem t112390_ok : checkTreeNode 11 72 11 [1,2,6,0,5,10,4,0,0,7] [] [] t112390 = true := by
  decide +kernel
def t112389 : CertTree := (.dual 10001 [(270,p 0x1554a41c88e62873103186),(1081,p 0xaaa520e4473143188),(271,p 0xaa2420e3c73143188)] [])
theorem t112389_ok : checkTreeNode 11 72 11 [1,2,6,10,5,0,4,0,0,7] [] [] t112389 = true := by
  decide +kernel
def t112388 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t112388_ok : checkTreeNode 11 72 11 [1,2,6,0,5,0,4,0,0,7] [10] [] t112388 = true := by
  decide +kernel
def t112331 : CertTree := (.conflictDup 3 5 5 8)
theorem t112331_ok : checkTreeNode 11 72 11 [1,2,0,9,10,4,8,7,6,5] [] [] t112331 = true := by
  decide +kernel
def t112330 : CertTree := (.conflictDup 0 3 7 9)
theorem t112330_ok : checkTreeNode 11 72 11 [1,2,10,9,0,4,8,7,6,5] [] [] t112330 = true := by
  decide +kernel
def t112329 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112329_ok : checkTreeNode 11 72 11 [1,2,0,9,0,4,8,7,6,5] [10] [] t112329 = true := by
  decide +kernel
def t112328 : CertTree := (.conflictDup 3 5 6 8)
theorem t112328_ok : checkTreeNode 11 72 11 [1,2,0,9,8,4,10,7,6,5] [] [] t112328 = true := by
  decide +kernel
def t112327 : CertTree := (.conflictDup 0 3 7 9)
theorem t112327_ok : checkTreeNode 11 72 11 [1,2,10,9,8,4,0,7,6,5] [] [] t112327 = true := by
  decide +kernel
def t112326 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t112326_ok : checkTreeNode 11 72 11 [1,2,0,9,8,4,0,7,6,5] [10] [] t112326 = true := by
  decide +kernel
def t112325 : CertTree := (.conflictDup 4 6 7 9)
theorem t112325_ok : checkTreeNode 11 72 11 [1,2,0,7,10,4,9,8,6,5] [] [] t112325 = true := by
  decide +kernel
def t112324 : CertTree := (.conflictDup 1 4 7 10)
theorem t112324_ok : checkTreeNode 11 72 11 [1,2,10,7,0,4,9,8,6,5] [] [] t112324 = true := by
  decide +kernel
def t112323 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112323_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,9,8,6,5] [10] [] t112323 = true := by
  decide +kernel
def t112322 : CertTree := (.conflictDup 5 7 7 9)
theorem t112322_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,10,8,6,5] [] [] t112322 = true := by
  decide +kernel
def t112321 : CertTree := (.conflictDup 1 4 7 10)
theorem t112321_ok : checkTreeNode 11 72 11 [1,2,10,7,9,4,0,8,6,5] [] [] t112321 = true := by
  decide +kernel
def t112320 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t112320_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,0,8,6,5] [10] [] t112320 = true := by
  decide +kernel
def t112319 : CertTree := (.conflictDup 3 5 6 8)
theorem t112319_ok : checkTreeNode 11 72 11 [1,2,0,7,10,4,8,9,6,5] [] [] t112319 = true := by
  decide +kernel
def t112318 : CertTree := (.conflictDup 0 4 7 10)
theorem t112318_ok : checkTreeNode 11 72 11 [1,2,10,7,0,4,8,9,6,5] [] [] t112318 = true := by
  decide +kernel
def t112317 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112317_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,8,9,6,5] [10] [] t112317 = true := by
  decide +kernel
def t112316 : CertTree := (.conflictDup 4 7 7 10)
theorem t112316_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,8,10,6,5] [] [] t112316 = true := by
  decide +kernel
def t112315 : CertTree := (.conflictDup 1 3 5 7)
theorem t112315_ok : checkTreeNode 11 72 11 [1,2,10,7,9,4,8,0,6,5] [] [] t112315 = true := by
  decide +kernel
def t112314 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t112314_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,8,0,6,5] [10] [] t112314 = true := by
  decide +kernel
def t112313 : CertTree := (.conflictDup 4 7 7 10)
theorem t112313_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,9,10,6,5] [] [] t112313 = true := by
  decide +kernel
def t112312 : CertTree := (.conflictDup 0 3 5 7)
theorem t112312_ok : checkTreeNode 11 72 11 [1,2,10,7,8,4,9,0,6,5] [] [] t112312 = true := by
  decide +kernel
def t112311 : CertTree := (.dual 10004 [(667,p 0x15290714830a41442083c618830c2),(1333,p 0x842018c6)] [])
theorem t112311_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,9,0,6,5] [10] [] t112311 = true := by
  decide +kernel
def t112310 : CertTree := (.conflictDup 3 6 6 9)
theorem t112310_ok : checkTreeNode 11 72 11 [1,2,0,10,8,4,7,6,9,5] [] [] t112310 = true := by
  decide +kernel
def t112309 : CertTree := (.conflictDup 0 3 6 8)
theorem t112309_ok : checkTreeNode 11 72 11 [1,2,10,0,8,4,7,6,9,5] [] [] t112309 = true := by
  decide +kernel
def t112308 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t112308_ok : checkTreeNode 11 72 11 [1,2,0,0,8,4,7,6,9,5] [10] [] t112308 = true := by
  decide +kernel
def t112307 : CertTree := (.conflictDup 4 6 8 10)
theorem t112307_ok : checkTreeNode 11 72 11 [1,2,0,8,10,4,7,6,9,5] [] [] t112307 = true := by
  decide +kernel
def t112306 : CertTree := (.conflictDup 1 4 7 10)
theorem t112306_ok : checkTreeNode 11 72 11 [1,2,10,8,0,4,7,6,9,5] [] [] t112306 = true := by
  decide +kernel
def t112305 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t112305_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,7,6,9,5] [10] [] t112305 = true := by
  decide +kernel
def t112304 : CertTree := (.conflictDup 5 7 7 9)
theorem t112304_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,10,6,8,5] [] [] t112304 = true := by
  decide +kernel
def t112303 : CertTree := (.conflictDup 0 3 8 10)
theorem t112303_ok : checkTreeNode 11 72 11 [1,2,10,9,7,4,0,6,8,5] [] [] t112303 = true := by
  decide +kernel
def t112302 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t112302_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,0,6,8,5] [10] [] t112302 = true := by
  decide +kernel
def t112301 : CertTree := (.conflictDup 3 5 7 9)
theorem t112301_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,8,6,10,5] [] [] t112301 = true := by
  decide +kernel
def t112300 : CertTree := (.conflictDup 1 3 5 7)
theorem t112300_ok : checkTreeNode 11 72 11 [1,2,10,9,7,4,8,6,0,5] [] [] t112300 = true := by
  decide +kernel
def t112299 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112299_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,8,6,0,5] [10] [] t112299 = true := by
  decide +kernel
def t112298 : CertTree := (.conflictDup 4 7 7 10)
theorem t112298_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,8,6,10,5] [] [] t112298 = true := by
  decide +kernel
def t112297 : CertTree := (.conflictDup 1 3 5 7)
theorem t112297_ok : checkTreeNode 11 72 11 [1,2,10,7,9,4,8,6,0,5] [] [] t112297 = true := by
  decide +kernel
def t112296 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t112296_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,8,6,0,5] [10] [] t112296 = true := by
  decide +kernel
def t112295 : CertTree := (.branch false t151024 [(3,t151025),(4,t151026),(6,t151027)])
theorem t112295_ok : checkTreeNode 11 72 11 [1,2,7,0,0,4,0,6,8,5] [] [] t112295 = true := by
  dsimp only [t112295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151024_ok,t151025_ok,t151026_ok,t151027_ok]
  decide +kernel
def t112294 : CertTree := (.branch false t151020 [(3,t151021),(6,t151022),(8,t151023)])
theorem t112294_ok : checkTreeNode 11 72 11 [1,2,7,0,8,4,0,6,0,5] [] [] t112294 = true := by
  dsimp only [t112294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151020_ok,t151021_ok,t151022_ok,t151023_ok]
  decide +kernel
def t112293 : CertTree := (.branch false t151017 [(2,t151018),(3,t151019)])
theorem t112293_ok : checkTreeNode 11 72 11 [1,2,0,0,9,4,6,8,7,5] [] [] t112293 = true := by
  dsimp only [t112293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151017_ok,t151018_ok,t151019_ok]
  decide +kernel
def t112292 : CertTree := (.branch false t151014 [(2,t151015),(4,t151016)])
theorem t112292_ok : checkTreeNode 11 72 11 [1,2,0,9,0,4,6,8,7,5] [] [] t112292 = true := by
  dsimp only [t112292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151014_ok,t151015_ok,t151016_ok]
  decide +kernel
def t112291 : CertTree := (.branch false t151011 [(2,t151012),(4,t151013)])
theorem t112291_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,6,9,7,5] [] [] t112291 = true := by
  dsimp only [t112291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151011_ok,t151012_ok,t151013_ok]
  decide +kernel
def t112290 : CertTree := (.branch false t151008 [(2,t151009),(7,t151010)])
theorem t112290_ok : checkTreeNode 11 72 11 [1,2,0,8,9,4,6,0,7,5] [] [] t112290 = true := by
  dsimp only [t112290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151008_ok,t151009_ok,t151010_ok]
  decide +kernel
def t112289 : CertTree := (.branch false t151005 [(2,t151006),(3,t151007)])
theorem t112289_ok : checkTreeNode 11 72 11 [1,2,0,0,8,4,6,7,9,5] [] [] t112289 = true := by
  dsimp only [t112289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151005_ok,t151006_ok,t151007_ok]
  decide +kernel
def t112288 : CertTree := (.branch false t151002 [(2,t151003),(4,t151004)])
theorem t112288_ok : checkTreeNode 11 72 11 [1,2,0,8,0,4,6,7,9,5] [] [] t112288 = true := by
  dsimp only [t112288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151002_ok,t151003_ok,t151004_ok]
  decide +kernel
def t112287 : CertTree := (.advance 4 6 t151001)
theorem t112287_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,6,0,8,5] [] [] t112287 = true := by
  dsimp only [t112287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151001_ok]
  decide +kernel
def t112286 : CertTree := (.advance 4 6 t151000)
theorem t112286_ok : checkTreeNode 11 72 11 [1,2,0,9,7,4,6,8,0,5] [] [] t112286 = true := by
  dsimp only [t112286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151000_ok]
  decide +kernel
def t112285 : CertTree := (.advance 4 6 t150999)
theorem t112285_ok : checkTreeNode 11 72 11 [1,2,0,8,7,4,6,0,9,5] [] [] t112285 = true := by
  dsimp only [t112285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150999_ok]
  decide +kernel
def t112284 : CertTree := (.branch false t150996 [(2,t150997),(4,t150998)])
theorem t112284_ok : checkTreeNode 11 72 11 [1,2,0,7,0,4,6,9,8,5] [] [] t112284 = true := by
  dsimp only [t112284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150996_ok,t150997_ok,t150998_ok]
  decide +kernel
def t112283 : CertTree := (.advance 1 3 t150995)
theorem t112283_ok : checkTreeNode 11 72 11 [1,2,9,7,0,4,6,0,8,5] [] [] t112283 = true := by
  dsimp only [t112283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150995_ok]
  decide +kernel
def t112282 : CertTree := (.branch false t150992 [(2,t150993),(8,t150994)])
theorem t112282_ok : checkTreeNode 11 72 11 [1,2,0,7,9,4,6,8,0,5] [] [] t112282 = true := by
  dsimp only [t112282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150992_ok,t150993_ok,t150994_ok]
  decide +kernel
def t112281 : CertTree := (.branch false t150989 [(2,t150990),(7,t150991)])
theorem t112281_ok : checkTreeNode 11 72 11 [1,2,0,7,8,4,6,0,9,5] [] [] t112281 = true := by
  dsimp only [t112281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150989_ok,t150990_ok,t150991_ok]
  decide +kernel
def t73091 : CertTree := (.branch false t112388 [(3,t112389),(5,t112390),(7,t112391),(8,t112392)])
theorem t73091_ok : checkTreeNode 11 72 10 [1,2,6,0,5,0,4,0,0,7] [] [] t73091 = true := by
  dsimp only [t73091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112388_ok,t112389_ok,t112390_ok,t112391_ok,t112392_ok]
  decide +kernel
def t72990 : CertTree := (.conflictDup 4 6 7 9)
theorem t72990_ok : checkTreeNode 11 72 10 [1,2,0,0,9,4,8,7,6,5] [] [] t72990 = true := by
  decide +kernel
def t72989 : CertTree := (.branch false t112329 [(2,t112330),(4,t112331)])
theorem t72989_ok : checkTreeNode 11 72 10 [1,2,0,9,0,4,8,7,6,5] [] [] t72989 = true := by
  dsimp only [t72989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112329_ok,t112330_ok,t112331_ok]
  decide +kernel
def t72988 : CertTree := (.conflictDup 1 3 8 10)
theorem t72988_ok : checkTreeNode 11 72 10 [1,2,9,0,0,4,8,7,6,5] [] [] t72988 = true := by
  decide +kernel
def t72987 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t72987_ok : checkTreeNode 11 72 10 [1,2,0,0,0,4,8,7,6,5] [9] [] t72987 = true := by
  decide +kernel
def t72986 : CertTree := (.conflictDup 5 7 7 9)
theorem t72986_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,9,7,6,5] [] [] t72986 = true := by
  decide +kernel
def t72985 : CertTree := (.branch false t112326 [(2,t112327),(6,t112328)])
theorem t72985_ok : checkTreeNode 11 72 10 [1,2,0,9,8,4,0,7,6,5] [] [] t72985 = true := by
  dsimp only [t72985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112326_ok,t112327_ok,t112328_ok]
  decide +kernel
def t72984 : CertTree := (.conflictDup 1 3 8 10)
theorem t72984_ok : checkTreeNode 11 72 10 [1,2,9,0,8,4,0,7,6,5] [] [] t72984 = true := by
  decide +kernel
def t72983 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t72983_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,0,7,6,5] [9] [] t72983 = true := by
  decide +kernel
def t72982 : CertTree := (.conflictDup 5 7 7 9)
theorem t72982_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,9,7,6,5] [] [] t72982 = true := by
  decide +kernel
def t72981 : CertTree := (.conflictDup 4 6 7 9)
theorem t72981_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,0,7,6,5] [] [] t72981 = true := by
  decide +kernel
def t72980 : CertTree := (.conflictDup 1 3 8 10)
theorem t72980_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,0,7,6,5] [] [] t72980 = true := by
  decide +kernel
def t72979 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t72979_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,0,7,6,5] [9] [] t72979 = true := by
  decide +kernel
def t72978 : CertTree := (.branch false t112323 [(2,t112324),(4,t112325)])
theorem t72978_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,9,8,6,5] [] [] t72978 = true := by
  dsimp only [t72978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112323_ok,t112324_ok,t112325_ok]
  decide +kernel
def t72977 : CertTree := (.branch false t112320 [(2,t112321),(6,t112322)])
theorem t72977_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,0,8,6,5] [] [] t72977 = true := by
  dsimp only [t72977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112320_ok,t112321_ok,t112322_ok]
  decide +kernel
def t72976 : CertTree := (.conflictDup 1 3 8 10)
theorem t72976_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,0,8,6,5] [] [] t72976 = true := by
  decide +kernel
def t72975 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t72975_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,0,8,6,5] [9] [] t72975 = true := by
  decide +kernel
def t72974 : CertTree := (.branch false t112317 [(2,t112318),(4,t112319)])
theorem t72974_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,8,9,6,5] [] [] t72974 = true := by
  dsimp only [t72974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112317_ok,t112318_ok,t112319_ok]
  decide +kernel
def t72973 : CertTree := (.branch false t112314 [(2,t112315),(7,t112316)])
theorem t72973_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,8,0,6,5] [] [] t72973 = true := by
  dsimp only [t72973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112314_ok,t112315_ok,t112316_ok]
  decide +kernel
def t72972 : CertTree := (.conflictDup 1 3 8 10)
theorem t72972_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,8,0,6,5] [] [] t72972 = true := by
  decide +kernel
def t72971 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t72971_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,8,0,6,5] [9] [] t72971 = true := by
  decide +kernel
def t72970 : CertTree := (.conflictDup 3 5 7 9)
theorem t72970_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,9,6,5] [] [] t72970 = true := by
  decide +kernel
def t72969 : CertTree := (.branch false t112311 [(2,t112312),(7,t112313)])
theorem t72969_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,9,0,6,5] [] [] t72969 = true := by
  dsimp only [t72969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112311_ok,t112312_ok,t112313_ok]
  decide +kernel
def t72968 : CertTree := (.conflictDup 1 3 8 10)
theorem t72968_ok : checkTreeNode 11 72 10 [1,2,9,7,8,4,0,0,6,5] [] [] t72968 = true := by
  decide +kernel
def t72967 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t72967_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,0,6,5] [9] [] t72967 = true := by
  decide +kernel
def t72966 : CertTree := (.conflictDup 5 7 7 9)
theorem t72966_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,9,6,7,5] [] [] t72966 = true := by
  decide +kernel
def t72965 : CertTree := (.conflictDup 4 6 7 9)
theorem t72965_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,0,6,7,5] [] [] t72965 = true := by
  decide +kernel
def t72964 : CertTree := (.conflictDup 0 3 8 10)
theorem t72964_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,0,6,7,5] [] [] t72964 = true := by
  decide +kernel
def t72963 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t72963_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,0,6,7,5] [9] [] t72963 = true := by
  decide +kernel
def t72962 : CertTree := (.conflictDup 5 7 7 9)
theorem t72962_ok : checkTreeNode 11 72 10 [1,2,8,0,0,4,9,6,7,5] [] [] t72962 = true := by
  decide +kernel
def t72961 : CertTree := (.conflictDup 4 6 7 9)
theorem t72961_ok : checkTreeNode 11 72 10 [1,2,8,0,9,4,0,6,7,5] [] [] t72961 = true := by
  decide +kernel
def t72960 : CertTree := (.dual 3 [(1,p 0x111ce61a2948)] [])
theorem t72960_ok : checkTreeNode 11 72 10 [1,2,8,9,0,4,0,6,7,5] [] [] t72960 = true := by
  decide +kernel
def t72959 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t72959_ok : checkTreeNode 11 72 10 [1,2,8,0,0,4,0,6,7,5] [9] [] t72959 = true := by
  decide +kernel
def t72958 : CertTree := (.branch false t112308 [(2,t112309),(3,t112310)])
theorem t72958_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,7,6,9,5] [] [] t72958 = true := by
  dsimp only [t72958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112308_ok,t112309_ok,t112310_ok]
  decide +kernel
def t72957 : CertTree := (.conflictDup 3 5 5 8)
theorem t72957_ok : checkTreeNode 11 72 10 [1,2,0,9,8,4,7,6,0,5] [] [] t72957 = true := by
  decide +kernel
def t72956 : CertTree := (.conflictDup 1 3 5 7)
theorem t72956_ok : checkTreeNode 11 72 10 [1,2,9,0,8,4,7,6,0,5] [] [] t72956 = true := by
  decide +kernel
def t72955 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72955_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,7,6,0,5] [9] [] t72955 = true := by
  decide +kernel
def t72954 : CertTree := (.branch false t112305 [(2,t112306),(4,t112307)])
theorem t72954_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,7,6,9,5] [] [] t72954 = true := by
  dsimp only [t72954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112305_ok,t112306_ok,t112307_ok]
  decide +kernel
def t72953 : CertTree := (.conflictDup 4 6 6 8)
theorem t72953_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,7,6,0,5] [] [] t72953 = true := by
  decide +kernel
def t72952 : CertTree := (.conflictDup 2 4 5 8)
theorem t72952_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,7,6,0,5] [] [] t72952 = true := by
  decide +kernel
def t72951 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72951_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,7,6,0,5] [9] [] t72951 = true := by
  decide +kernel
def t72950 : CertTree := (.conflictDup 5 7 8 10)
theorem t72950_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,9,6,8,5] [] [] t72950 = true := by
  decide +kernel
def t72949 : CertTree := (.branch false t112302 [(2,t112303),(6,t112304)])
theorem t72949_ok : checkTreeNode 11 72 10 [1,2,0,9,7,4,0,6,8,5] [] [] t72949 = true := by
  dsimp only [t72949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112302_ok,t112303_ok,t112304_ok]
  decide +kernel
def t72948 : CertTree := (.conflictDup 1 3 4 6)
theorem t72948_ok : checkTreeNode 11 72 10 [1,2,9,0,7,4,0,6,8,5] [] [] t72948 = true := by
  decide +kernel
def t72947 : CertTree := (.dual 10005 [(556,p 0x1528e614728f34618830c2),(555,p 0xf1ce60e728d1c318818c2),(556,p 0x78e730b1c318818c2)] [])
theorem t72947_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,0,6,8,5] [9] [] t72947 = true := by
  decide +kernel
def t72946 : CertTree := (.conflictDup 6 8 8 10)
theorem t72946_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,8,6,9,5] [] [] t72946 = true := by
  decide +kernel
def t72945 : CertTree := (.branch false t112299 [(2,t112300),(8,t112301)])
theorem t72945_ok : checkTreeNode 11 72 10 [1,2,0,9,7,4,8,6,0,5] [] [] t72945 = true := by
  dsimp only [t72945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112299_ok,t112300_ok,t112301_ok]
  decide +kernel
def t72944 : CertTree := (.conflictDup 0 3 5 7)
theorem t72944_ok : checkTreeNode 11 72 10 [1,2,9,0,7,4,8,6,0,5] [] [] t72944 = true := by
  decide +kernel
def t72943 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72943_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,8,6,0,5] [9] [] t72943 = true := by
  decide +kernel
def t72942 : CertTree := (.conflictDup 3 5 7 9)
theorem t72942_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,0,6,9,5] [] [] t72942 = true := by
  decide +kernel
def t72941 : CertTree := (.conflictDup 3 5 6 8)
theorem t72941_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,9,6,0,5] [] [] t72941 = true := by
  decide +kernel
def t72940 : CertTree := (.conflictDup 1 3 4 6)
theorem t72940_ok : checkTreeNode 11 72 10 [1,2,9,8,7,4,0,6,0,5] [] [] t72940 = true := by
  decide +kernel
def t72939 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t72939_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,0,6,0,5] [9] [] t72939 = true := by
  decide +kernel
def t72938 : CertTree := (.conflictDup 5 7 8 10)
theorem t72938_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,9,6,8,5] [] [] t72938 = true := by
  decide +kernel
def t72937 : CertTree := (.conflictDup 4 6 8 10)
theorem t72937_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,0,6,8,5] [] [] t72937 = true := by
  decide +kernel
def t72936 : CertTree := (.conflictDup 0 4 7 10)
theorem t72936_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,0,6,8,5] [] [] t72936 = true := by
  decide +kernel
def t72935 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t72935_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,0,6,8,5] [9] [] t72935 = true := by
  decide +kernel
def t72934 : CertTree := (.conflictDup 6 8 8 10)
theorem t72934_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,8,6,9,5] [] [] t72934 = true := by
  decide +kernel
def t72933 : CertTree := (.branch false t112296 [(2,t112297),(8,t112298)])
theorem t72933_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,8,6,0,5] [] [] t72933 = true := by
  dsimp only [t72933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112296_ok,t112297_ok,t112298_ok]
  decide +kernel
def t72932 : CertTree := (.conflictDup 1 4 5 8)
theorem t72932_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,8,6,0,5] [] [] t72932 = true := by
  decide +kernel
def t72931 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72931_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,8,6,0,5] [9] [] t72931 = true := by
  decide +kernel
def t72930 : CertTree := (.conflictDup 3 5 7 9)
theorem t72930_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,6,9,5] [] [] t72930 = true := by
  decide +kernel
def t72929 : CertTree := (.conflictDup 3 5 6 8)
theorem t72929_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,9,6,0,5] [] [] t72929 = true := by
  decide +kernel
def t72928 : CertTree := (.conflictDup 0 3 4 6)
theorem t72928_ok : checkTreeNode 11 72 10 [1,2,9,7,8,4,0,6,0,5] [] [] t72928 = true := by
  decide +kernel
def t72927 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t72927_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,0,6,0,5] [9] [] t72927 = true := by
  decide +kernel
def t72926 : CertTree := (.advance 0 3 t112295)
theorem t72926_ok : checkTreeNode 11 72 10 [1,2,7,0,0,4,0,6,8,5] [] [] t72926 = true := by
  dsimp only [t72926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112295_ok]
  decide +kernel
def t72925 : CertTree := (.advance 0 3 t112294)
theorem t72925_ok : checkTreeNode 11 72 10 [1,2,7,0,8,4,0,6,0,5] [] [] t72925 = true := by
  dsimp only [t72925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112294_ok]
  decide +kernel
def t72924 : CertTree := (.advance 5 7 t112293)
theorem t72924_ok : checkTreeNode 11 72 10 [1,2,0,0,9,4,6,8,7,5] [] [] t72924 = true := by
  dsimp only [t72924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112293_ok]
  decide +kernel
def t72923 : CertTree := (.advance 5 7 t112292)
theorem t72923_ok : checkTreeNode 11 72 10 [1,2,0,9,0,4,6,8,7,5] [] [] t72923 = true := by
  dsimp only [t72923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112292_ok]
  decide +kernel
def t72922 : CertTree := (.conflictDup 0 3 8 10)
theorem t72922_ok : checkTreeNode 11 72 10 [1,2,9,0,0,4,6,8,7,5] [] [] t72922 = true := by
  decide +kernel
def t72921 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t72921_ok : checkTreeNode 11 72 10 [1,2,0,0,0,4,6,8,7,5] [9] [] t72921 = true := by
  decide +kernel
def t72920 : CertTree := (.advance 5 7 t112291)
theorem t72920_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,6,9,7,5] [] [] t72920 = true := by
  dsimp only [t72920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112291_ok]
  decide +kernel
def t72919 : CertTree := (.advance 5 7 t112290)
theorem t72919_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,6,0,7,5] [] [] t72919 = true := by
  dsimp only [t72919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112290_ok]
  decide +kernel
def t72918 : CertTree := (.conflictDup 0 3 8 10)
theorem t72918_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,6,0,7,5] [] [] t72918 = true := by
  decide +kernel
def t72917 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t72917_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,6,0,7,5] [9] [] t72917 = true := by
  decide +kernel
def t72916 : CertTree := (.advance 5 7 t112289)
theorem t72916_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,6,7,9,5] [] [] t72916 = true := by
  dsimp only [t72916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112289_ok]
  decide +kernel
def t72915 : CertTree := (.conflictDup 3 5 5 8)
theorem t72915_ok : checkTreeNode 11 72 10 [1,2,0,9,8,4,6,7,0,5] [] [] t72915 = true := by
  decide +kernel
def t72914 : CertTree := (.conflictDup 0 3 4 6)
theorem t72914_ok : checkTreeNode 11 72 10 [1,2,9,0,8,4,6,7,0,5] [] [] t72914 = true := by
  decide +kernel
def t72913 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72913_ok : checkTreeNode 11 72 10 [1,2,0,0,8,4,6,7,0,5] [9] [] t72913 = true := by
  decide +kernel
def t72912 : CertTree := (.advance 5 7 t112288)
theorem t72912_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,6,7,9,5] [] [] t72912 = true := by
  dsimp only [t72912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112288_ok]
  decide +kernel
def t72911 : CertTree := (.conflictDup 4 6 6 8)
theorem t72911_ok : checkTreeNode 11 72 10 [1,2,0,8,9,4,6,7,0,5] [] [] t72911 = true := by
  decide +kernel
def t72910 : CertTree := (.conflictDup 2 4 5 8)
theorem t72910_ok : checkTreeNode 11 72 10 [1,2,9,8,0,4,6,7,0,5] [] [] t72910 = true := by
  decide +kernel
def t72909 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72909_ok : checkTreeNode 11 72 10 [1,2,0,8,0,4,6,7,0,5] [9] [] t72909 = true := by
  decide +kernel
def t72908 : CertTree := (.conflictDup 4 7 7 9)
theorem t72908_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,6,9,8,5] [] [] t72908 = true := by
  decide +kernel
def t72907 : CertTree := (.advance 5 7 t112287)
theorem t72907_ok : checkTreeNode 11 72 10 [1,2,0,9,7,4,6,0,8,5] [] [] t72907 = true := by
  dsimp only [t72907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112287_ok]
  decide +kernel
def t72906 : CertTree := (.conflictDup 1 3 4 6)
theorem t72906_ok : checkTreeNode 11 72 10 [1,2,9,0,7,4,6,0,8,5] [] [] t72906 = true := by
  decide +kernel
def t72905 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t72905_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,6,0,8,5] [9] [] t72905 = true := by
  decide +kernel
def t72904 : CertTree := (.conflictDup 6 8 8 10)
theorem t72904_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,6,8,9,5] [] [] t72904 = true := by
  decide +kernel
def t72903 : CertTree := (.advance 5 7 t112286)
theorem t72903_ok : checkTreeNode 11 72 10 [1,2,0,9,7,4,6,8,0,5] [] [] t72903 = true := by
  dsimp only [t72903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112286_ok]
  decide +kernel
def t72902 : CertTree := (.conflictDup 1 3 4 6)
theorem t72902_ok : checkTreeNode 11 72 10 [1,2,9,0,7,4,6,8,0,5] [] [] t72902 = true := by
  decide +kernel
def t72901 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72901_ok : checkTreeNode 11 72 10 [1,2,0,0,7,4,6,8,0,5] [9] [] t72901 = true := by
  decide +kernel
def t72900 : CertTree := (.advance 5 7 t112285)
theorem t72900_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,6,0,9,5] [] [] t72900 = true := by
  dsimp only [t72900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112285_ok]
  decide +kernel
def t72899 : CertTree := (.conflictDup 3 5 6 8)
theorem t72899_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,6,9,0,5] [] [] t72899 = true := by
  decide +kernel
def t72898 : CertTree := (.conflictDup 2 4 4 7)
theorem t72898_ok : checkTreeNode 11 72 10 [1,2,9,8,7,4,6,0,0,5] [] [] t72898 = true := by
  decide +kernel
def t72897 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72897_ok : checkTreeNode 11 72 10 [1,2,0,8,7,4,6,0,0,5] [9] [] t72897 = true := by
  decide +kernel
def t72896 : CertTree := (.advance 5 7 t112284)
theorem t72896_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,6,9,8,5] [] [] t72896 = true := by
  dsimp only [t72896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112284_ok]
  decide +kernel
def t72895 : CertTree := (.conflictDup 4 6 8 10)
theorem t72895_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,6,0,8,5] [] [] t72895 = true := by
  decide +kernel
def t72894 : CertTree := (.advance 5 7 t112283)
theorem t72894_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,6,0,8,5] [] [] t72894 = true := by
  dsimp only [t72894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112283_ok]
  decide +kernel
def t72893 : CertTree := (.dual 9999 [(833,p 0x2a520e29061e394834618820c2),(278,p 0x2a520e29061e394824418820c2)] [])
theorem t72893_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,6,0,8,5] [9] [] t72893 = true := by
  decide +kernel
def t72892 : CertTree := (.conflictDup 6 8 8 10)
theorem t72892_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,6,8,9,5] [] [] t72892 = true := by
  decide +kernel
def t72891 : CertTree := (.advance 5 7 t112282)
theorem t72891_ok : checkTreeNode 11 72 10 [1,2,0,7,9,4,6,8,0,5] [] [] t72891 = true := by
  dsimp only [t72891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112282_ok]
  decide +kernel
def t72890 : CertTree := (.conflictDup 1 4 5 8)
theorem t72890_ok : checkTreeNode 11 72 10 [1,2,9,7,0,4,6,8,0,5] [] [] t72890 = true := by
  decide +kernel
def t72889 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t72889_ok : checkTreeNode 11 72 10 [1,2,0,7,0,4,6,8,0,5] [9] [] t72889 = true := by
  decide +kernel
def t72888 : CertTree := (.advance 5 7 t112281)
theorem t72888_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,6,0,9,5] [] [] t72888 = true := by
  dsimp only [t72888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112281_ok]
  decide +kernel
def t72887 : CertTree := (.conflictDup 3 5 6 8)
theorem t72887_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,6,9,0,5] [] [] t72887 = true := by
  decide +kernel
def t72886 : CertTree := (.conflictDup 1 4 4 7)
theorem t72886_ok : checkTreeNode 11 72 10 [1,2,9,7,8,4,6,0,0,5] [] [] t72886 = true := by
  decide +kernel
def t72885 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72885_ok : checkTreeNode 11 72 10 [1,2,0,7,8,4,6,0,0,5] [9] [] t72885 = true := by
  decide +kernel
def t40703 : CertTree := (.advance 0 3 t73091)
theorem t40703_ok : checkTreeNode 11 72 9 [1,2,6,0,5,0,4,0,0,7] [] [] t40703 = true := by
  dsimp only [t40703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73091_ok]
  decide +kernel
def t40637 : CertTree := (.branch false t72987 [(2,t72988),(3,t72989),(4,t72990)])
theorem t40637_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,8,7,6,5] [] [] t40637 = true := by
  dsimp only [t40637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72987_ok,t72988_ok,t72989_ok,t72990_ok]
  decide +kernel
def t40636 : CertTree := (.branch false t72983 [(2,t72984),(3,t72985),(6,t72986)])
theorem t40636_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,0,7,6,5] [] [] t40636 = true := by
  dsimp only [t40636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72983_ok,t72984_ok,t72985_ok,t72986_ok]
  decide +kernel
def t40635 : CertTree := (.branch false t72979 [(2,t72980),(4,t72981),(6,t72982)])
theorem t40635_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,0,7,6,5] [] [] t40635 = true := by
  dsimp only [t40635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72979_ok,t72980_ok,t72981_ok,t72982_ok]
  decide +kernel
def t40634 : CertTree := (.conflictDup 0 3 8 10)
theorem t40634_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,0,7,6,5] [] [] t40634 = true := by
  decide +kernel
def t40633 : CertTree := (.dual 10 [(1,p 0x2a41cc3cd2c418820c2),(1,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40633_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,0,7,6,5] [8] [] t40633 = true := by
  decide +kernel
def t40632 : CertTree := (.branch false t72975 [(2,t72976),(4,t72977),(6,t72978)])
theorem t40632_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,8,6,5] [] [] t40632 = true := by
  dsimp only [t40632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72975_ok,t72976_ok,t72977_ok,t72978_ok]
  decide +kernel
def t40631 : CertTree := (.branch false t72971 [(2,t72972),(4,t72973),(7,t72974)])
theorem t40631_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,8,0,6,5] [] [] t40631 = true := by
  dsimp only [t40631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72971_ok,t72972_ok,t72973_ok,t72974_ok]
  decide +kernel
def t40630 : CertTree := (.branch false t72967 [(2,t72968),(6,t72969),(7,t72970)])
theorem t40630_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,0,0,6,5] [] [] t40630 = true := by
  dsimp only [t40630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72967_ok,t72968_ok,t72969_ok,t72970_ok]
  decide +kernel
def t40629 : CertTree := (.conflictDup 0 3 8 10)
theorem t40629_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,0,0,6,5] [] [] t40629 = true := by
  decide +kernel
def t40628 : CertTree := (.dual 10002 [(1667,p 0x55120e61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t40628_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,0,6,5] [8] [] t40628 = true := by
  decide +kernel
def t40627 : CertTree := (.conflictDup 5 7 8 10)
theorem t40627_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,8,6,7,5] [] [] t40627 = true := by
  decide +kernel
def t40626 : CertTree := (.conflictDup 4 6 8 10)
theorem t40626_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,0,6,7,5] [] [] t40626 = true := by
  decide +kernel
def t40625 : CertTree := (.branch false t72963 [(2,t72964),(4,t72965),(6,t72966)])
theorem t40625_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,0,6,7,5] [] [] t40625 = true := by
  dsimp only [t40625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72963_ok,t72964_ok,t72965_ok,t72966_ok]
  decide +kernel
def t40624 : CertTree := (.branch false t72959 [(3,t72960),(4,t72961),(6,t72962)])
theorem t40624_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,0,6,7,5] [] [] t40624 = true := by
  dsimp only [t40624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72959_ok,t72960_ok,t72961_ok,t72962_ok]
  decide +kernel
def t40623 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40623_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,0,6,7,5] [8] [] t40623 = true := by
  decide +kernel
def t40622 : CertTree := (.conflictDup 6 8 8 10)
theorem t40622_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,7,6,8,5] [] [] t40622 = true := by
  decide +kernel
def t40621 : CertTree := (.branch false t72955 [(2,t72956),(3,t72957),(8,t72958)])
theorem t40621_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,7,6,0,5] [] [] t40621 = true := by
  dsimp only [t40621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72955_ok,t72956_ok,t72957_ok,t72958_ok]
  decide +kernel
def t40620 : CertTree := (.branch false t72951 [(2,t72952),(4,t72953),(8,t72954)])
theorem t40620_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,7,6,0,5] [] [] t40620 = true := by
  dsimp only [t40620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72951_ok,t72952_ok,t72953_ok,t72954_ok]
  decide +kernel
def t40619 : CertTree := (.conflictDup 0 3 5 7)
theorem t40619_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,7,6,0,5] [] [] t40619 = true := by
  decide +kernel
def t40618 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t40618_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,7,6,0,5] [8] [] t40618 = true := by
  decide +kernel
def t40617 : CertTree := (.branch false t72947 [(2,t72948),(3,t72949),(6,t72950)])
theorem t40617_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,0,6,8,5] [] [] t40617 = true := by
  dsimp only [t40617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72947_ok,t72948_ok,t72949_ok,t72950_ok]
  decide +kernel
def t40616 : CertTree := (.branch false t72943 [(2,t72944),(3,t72945),(8,t72946)])
theorem t40616_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,8,6,0,5] [] [] t40616 = true := by
  dsimp only [t40616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72943_ok,t72944_ok,t72945_ok,t72946_ok]
  decide +kernel
def t40615 : CertTree := (.branch false t72939 [(2,t72940),(6,t72941),(8,t72942)])
theorem t40615_ok : checkTreeNode 11 72 9 [1,2,0,8,7,4,0,6,0,5] [] [] t40615 = true := by
  dsimp only [t40615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72939_ok,t72940_ok,t72941_ok,t72942_ok]
  decide +kernel
def t40614 : CertTree := (.conflictDup 0 3 4 6)
theorem t40614_ok : checkTreeNode 11 72 9 [1,2,8,0,7,4,0,6,0,5] [] [] t40614 = true := by
  decide +kernel
def t40613 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t40613_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,0,6,0,5] [8] [] t40613 = true := by
  decide +kernel
def t40612 : CertTree := (.branch false t72935 [(2,t72936),(4,t72937),(6,t72938)])
theorem t40612_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,6,8,5] [] [] t40612 = true := by
  dsimp only [t40612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72935_ok,t72936_ok,t72937_ok,t72938_ok]
  decide +kernel
def t40611 : CertTree := (.branch false t72931 [(2,t72932),(4,t72933),(8,t72934)])
theorem t40611_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,8,6,0,5] [] [] t40611 = true := by
  dsimp only [t40611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72931_ok,t72932_ok,t72933_ok,t72934_ok]
  decide +kernel
def t40610 : CertTree := (.branch false t72927 [(2,t72928),(6,t72929),(8,t72930)])
theorem t40610_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,0,6,0,5] [] [] t40610 = true := by
  dsimp only [t40610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72927_ok,t72928_ok,t72929_ok,t72930_ok]
  decide +kernel
def t40609 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t40609_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,0,6,0,5] [] [] t40609 = true := by
  decide +kernel
def t40608 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t40608_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,0,6,0,5] [8] [] t40608 = true := by
  decide +kernel
def t40607 : CertTree := (.advance 1 3 t72926)
theorem t40607_ok : checkTreeNode 11 72 9 [1,2,7,0,0,4,0,6,8,5] [] [] t40607 = true := by
  dsimp only [t40607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72926_ok]
  decide +kernel
def t40606 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t40606_ok : checkTreeNode 11 72 9 [1,2,7,0,0,4,8,6,0,5] [] [] t40606 = true := by
  decide +kernel
def t40605 : CertTree := (.advance 1 3 t72925)
theorem t40605_ok : checkTreeNode 11 72 9 [1,2,7,0,8,4,0,6,0,5] [] [] t40605 = true := by
  dsimp only [t40605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72925_ok]
  decide +kernel
def t40604 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t40604_ok : checkTreeNode 11 72 9 [1,2,7,8,0,4,0,6,0,5] [] [] t40604 = true := by
  decide +kernel
def t40603 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t40603_ok : checkTreeNode 11 72 9 [1,2,7,0,0,4,0,6,0,5] [8] [] t40603 = true := by
  decide +kernel
def t40602 : CertTree := (.branch false t72921 [(2,t72922),(3,t72923),(4,t72924)])
theorem t40602_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,6,8,7,5] [] [] t40602 = true := by
  dsimp only [t40602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72921_ok,t72922_ok,t72923_ok,t72924_ok]
  decide +kernel
def t40601 : CertTree := (.conflictDup 4 6 8 10)
theorem t40601_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,6,0,7,5] [] [] t40601 = true := by
  decide +kernel
def t40600 : CertTree := (.branch false t72917 [(2,t72918),(4,t72919),(7,t72920)])
theorem t40600_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,6,0,7,5] [] [] t40600 = true := by
  dsimp only [t40600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72917_ok,t72918_ok,t72919_ok,t72920_ok]
  decide +kernel
def t40599 : CertTree := (.conflictDup 1 3 5 7)
theorem t40599_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,6,0,7,5] [] [] t40599 = true := by
  decide +kernel
def t40598 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd2c418820c2),(1,p 0x842069218c6)] [])
theorem t40598_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,6,0,7,5] [8] [] t40598 = true := by
  decide +kernel
def t40597 : CertTree := (.conflictDup 6 8 8 10)
theorem t40597_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,6,7,8,5] [] [] t40597 = true := by
  decide +kernel
def t40596 : CertTree := (.branch false t72913 [(2,t72914),(3,t72915),(8,t72916)])
theorem t40596_ok : checkTreeNode 11 72 9 [1,2,0,0,8,4,6,7,0,5] [] [] t40596 = true := by
  dsimp only [t40596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72913_ok,t72914_ok,t72915_ok,t72916_ok]
  decide +kernel
def t40595 : CertTree := (.branch false t72909 [(2,t72910),(4,t72911),(8,t72912)])
theorem t40595_ok : checkTreeNode 11 72 9 [1,2,0,8,0,4,6,7,0,5] [] [] t40595 = true := by
  dsimp only [t40595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72909_ok,t72910_ok,t72911_ok,t72912_ok]
  decide +kernel
def t40594 : CertTree := (.conflictDup 1 3 5 7)
theorem t40594_ok : checkTreeNode 11 72 9 [1,2,8,0,0,4,6,7,0,5] [] [] t40594 = true := by
  decide +kernel
def t40593 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t40593_ok : checkTreeNode 11 72 9 [1,2,0,0,0,4,6,7,0,5] [8] [] t40593 = true := by
  decide +kernel
def t40592 : CertTree := (.branch false t72905 [(2,t72906),(3,t72907),(7,t72908)])
theorem t40592_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,6,0,8,5] [] [] t40592 = true := by
  dsimp only [t40592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72905_ok,t72906_ok,t72907_ok,t72908_ok]
  decide +kernel
def t40591 : CertTree := (.branch false t72901 [(2,t72902),(3,t72903),(8,t72904)])
theorem t40591_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,6,8,0,5] [] [] t40591 = true := by
  dsimp only [t40591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72901_ok,t72902_ok,t72903_ok,t72904_ok]
  decide +kernel
def t40590 : CertTree := (.branch false t72897 [(2,t72898),(7,t72899),(8,t72900)])
theorem t40590_ok : checkTreeNode 11 72 9 [1,2,0,8,7,4,6,0,0,5] [] [] t40590 = true := by
  dsimp only [t40590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72897_ok,t72898_ok,t72899_ok,t72900_ok]
  decide +kernel
def t40589 : CertTree := (.conflictDup 1 3 5 7)
theorem t40589_ok : checkTreeNode 11 72 9 [1,2,8,0,7,4,6,0,0,5] [] [] t40589 = true := by
  decide +kernel
def t40588 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40588_ok : checkTreeNode 11 72 9 [1,2,0,0,7,4,6,0,0,5] [8] [] t40588 = true := by
  decide +kernel
def t40587 : CertTree := (.branch false t72893 [(2,t72894),(4,t72895),(7,t72896)])
theorem t40587_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,6,0,8,5] [] [] t40587 = true := by
  dsimp only [t40587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72893_ok,t72894_ok,t72895_ok,t72896_ok]
  decide +kernel
def t40586 : CertTree := (.branch false t72889 [(2,t72890),(4,t72891),(8,t72892)])
theorem t40586_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,6,8,0,5] [] [] t40586 = true := by
  dsimp only [t40586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72889_ok,t72890_ok,t72891_ok,t72892_ok]
  decide +kernel
def t40585 : CertTree := (.branch false t72885 [(2,t72886),(7,t72887),(8,t72888)])
theorem t40585_ok : checkTreeNode 11 72 9 [1,2,0,7,8,4,6,0,0,5] [] [] t40585 = true := by
  dsimp only [t40585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72885_ok,t72886_ok,t72887_ok,t72888_ok]
  decide +kernel
def t40584 : CertTree := (.conflictDup 1 3 5 7)
theorem t40584_ok : checkTreeNode 11 72 9 [1,2,8,7,0,4,6,0,0,5] [] [] t40584 = true := by
  decide +kernel
def t40583 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t40583_ok : checkTreeNode 11 72 9 [1,2,0,7,0,4,6,0,0,5] [8] [] t40583 = true := by
  decide +kernel
def t19547 : CertTree := (.advance 1 3 t40703)
theorem t19547_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,4,0,0,7] [] [] t19547 = true := by
  dsimp only [t19547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40703_ok]
  decide +kernel
def t19546 : CertTree := (.dual 10000 [(1111,p 0x1529492a4a0e44731468a41852082902),(3333,p 0x14a508420318c),(3334,p 0x5294)] [])
theorem t19546_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,4,0,7,0] [] [] t19546 = true := by
  decide +kernel
def t19545 : CertTree := (.dual 11 [(1,p 0x1554a4a0524e44831468a41852082902),(1,p 0xaaa4a503c73142908),(2,p 0x2a4a52)] [])
theorem t19545_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,4,7,0,0] [] [] t19545 = true := by
  decide +kernel
def t19544 : CertTree := (.dual 11 [(1,p 0x15555290710830841468a41852082902),(1,p 0x5554c841c2908),(2,p 0x2a4a52)] [])
theorem t19544_ok : checkTreeNode 11 72 8 [1,2,6,0,5,7,4,0,0,0] [] [] t19544 = true := by
  decide +kernel
def t19543 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t19543_ok : checkTreeNode 11 72 8 [1,2,6,7,5,0,4,0,0,0] [] [] t19543 = true := by
  decide +kernel
def t19542 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t19542_ok : checkTreeNode 11 72 8 [1,2,6,0,5,0,4,0,0,0] [7] [] t19542 = true := by
  decide +kernel
def t19511 : CertTree := (.branch false t40633 [(2,t40634),(3,t40635),(4,t40636),(6,t40637)])
theorem t19511_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,7,6,5] [] [] t19511 = true := by
  dsimp only [t19511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40633_ok,t40634_ok,t40635_ok,t40636_ok,t40637_ok]
  decide +kernel
def t19510 : CertTree := (.conflictDup 5 7 8 10)
theorem t19510_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,7,0,6,5] [] [] t19510 = true := by
  decide +kernel
def t19509 : CertTree := (.conflictDup 4 6 8 10)
theorem t19509_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,0,0,6,5] [] [] t19509 = true := by
  decide +kernel
def t19508 : CertTree := (.branch false t40628 [(2,t40629),(4,t40630),(6,t40631),(7,t40632)])
theorem t19508_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,0,0,6,5] [] [] t19508 = true := by
  dsimp only [t19508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40628_ok,t40629_ok,t40630_ok,t40631_ok,t40632_ok]
  decide +kernel
def t19507 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t19507_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,0,0,6,5] [] [] t19507 = true := by
  decide +kernel
def t19506 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t19506_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,0,6,5] [7] [] t19506 = true := by
  decide +kernel
def t19505 : CertTree := (.branch false t40623 [(2,t40624),(3,t40625),(4,t40626),(6,t40627)])
theorem t19505_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,6,7,5] [] [] t19505 = true := by
  dsimp only [t19505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40623_ok,t40624_ok,t40625_ok,t40626_ok,t40627_ok]
  decide +kernel
def t19504 : CertTree := (.branch false t40618 [(2,t40619),(3,t40620),(4,t40621),(8,t40622)])
theorem t19504_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,7,6,0,5] [] [] t19504 = true := by
  dsimp only [t19504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40618_ok,t40619_ok,t40620_ok,t40621_ok,t40622_ok]
  decide +kernel
def t19503 : CertTree := (.branch false t40613 [(2,t40614),(3,t40615),(6,t40616),(8,t40617)])
theorem t19503_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,0,6,0,5] [] [] t19503 = true := by
  dsimp only [t19503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40613_ok,t40614_ok,t40615_ok,t40616_ok,t40617_ok]
  decide +kernel
def t19502 : CertTree := (.branch false t40608 [(2,t40609),(4,t40610),(6,t40611),(8,t40612)])
theorem t19502_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,0,6,0,5] [] [] t19502 = true := by
  dsimp only [t19502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40608_ok,t40609_ok,t40610_ok,t40611_ok,t40612_ok]
  decide +kernel
def t19501 : CertTree := (.branch false t40603 [(3,t40604),(4,t40605),(6,t40606),(8,t40607)])
theorem t19501_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,0,6,0,5] [] [] t19501 = true := by
  dsimp only [t19501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40603_ok,t40604_ok,t40605_ok,t40606_ok,t40607_ok]
  decide +kernel
def t19500 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t19500_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,0,6,0,5] [7] [] t19500 = true := by
  decide +kernel
def t19499 : CertTree := (.branch false t40598 [(2,t40599),(3,t40600),(4,t40601),(7,t40602)])
theorem t19499_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,6,0,7,5] [] [] t19499 = true := by
  dsimp only [t19499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40598_ok,t40599_ok,t40600_ok,t40601_ok,t40602_ok]
  decide +kernel
def t19498 : CertTree := (.branch false t40593 [(2,t40594),(3,t40595),(4,t40596),(8,t40597)])
theorem t19498_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,6,7,0,5] [] [] t19498 = true := by
  dsimp only [t19498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40593_ok,t40594_ok,t40595_ok,t40596_ok,t40597_ok]
  decide +kernel
def t19497 : CertTree := (.branch false t40588 [(2,t40589),(3,t40590),(7,t40591),(8,t40592)])
theorem t19497_ok : checkTreeNode 11 72 8 [1,2,0,0,7,4,6,0,0,5] [] [] t19497 = true := by
  dsimp only [t19497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40588_ok,t40589_ok,t40590_ok,t40591_ok,t40592_ok]
  decide +kernel
def t19496 : CertTree := (.branch false t40583 [(2,t40584),(4,t40585),(7,t40586),(8,t40587)])
theorem t19496_ok : checkTreeNode 11 72 8 [1,2,0,7,0,4,6,0,0,5] [] [] t19496 = true := by
  dsimp only [t19496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40583_ok,t40584_ok,t40585_ok,t40586_ok,t40587_ok]
  decide +kernel
def t19495 : CertTree := (.conflictDup 0 3 5 7)
theorem t19495_ok : checkTreeNode 11 72 8 [1,2,7,0,0,4,6,0,0,5] [] [] t19495 = true := by
  decide +kernel
def t19494 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t19494_ok : checkTreeNode 11 72 8 [1,2,0,0,0,4,6,0,0,5] [7] [] t19494 = true := by
  decide +kernel
def t7053 : CertTree := (.branch false t19542 [(3,t19543),(5,t19544),(7,t19545),(8,t19546),(9,t19547)])
theorem t7053_ok : checkTreeNode 11 72 7 [1,2,6,0,5,0,4,0,0,0] [] [] t7053 = true := by
  dsimp only [t7053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19542_ok,t19543_ok,t19544_ok,t19545_ok,t19546_ok,t19547_ok]
  decide +kernel
def t7052 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t7052_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,4,0,0,0] [6] [] t7052 = true := by
  decide +kernel
def t7044 : CertTree := (.branch false t19506 [(2,t19507),(3,t19508),(4,t19509),(6,t19510),(7,t19511)])
theorem t7044_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,0,0,6,5] [] [] t7044 = true := by
  dsimp only [t7044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19506_ok,t19507_ok,t19508_ok,t19509_ok,t19510_ok,t19511_ok]
  decide +kernel
def t7043 : CertTree := (.branch false t19500 [(2,t19501),(3,t19502),(4,t19503),(6,t19504),(8,t19505)])
theorem t7043_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,0,6,0,5] [] [] t7043 = true := by
  dsimp only [t7043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19500_ok,t19501_ok,t19502_ok,t19503_ok,t19504_ok,t19505_ok]
  decide +kernel
def t7042 : CertTree := (.branch false t19494 [(2,t19495),(3,t19496),(4,t19497),(7,t19498),(8,t19499)])
theorem t7042_ok : checkTreeNode 11 72 7 [1,2,0,0,0,4,6,0,0,5] [] [] t7042 = true := by
  dsimp only [t7042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19494_ok,t19495_ok,t19496_ok,t19497_ok,t19498_ok,t19499_ok]
  decide +kernel
end Pure11L72
