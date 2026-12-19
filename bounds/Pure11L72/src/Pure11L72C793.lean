import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215333 : CertTree := (.conflictDup 0 3 7 9)
theorem t215333_ok : checkTreeNode 11 72 14 [2,1,13,4,6,8,11,9,7,5] [] [] t215333 = true := by
  decide +kernel
def t215332 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t215332_ok : checkTreeNode 11 72 14 [2,1,0,4,6,8,11,9,7,5] [13] [] t215332 = true := by
  decide +kernel
def t215331 : CertTree := (.conflictDup 1 4 7 10)
theorem t215331_ok : checkTreeNode 11 72 14 [2,1,13,4,10,9,8,7,5,6] [] [] t215331 = true := by
  decide +kernel
def t215330 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215330_ok : checkTreeNode 11 72 14 [2,1,0,4,10,9,8,7,5,6] [13] [] t215330 = true := by
  decide +kernel
def t215329 : CertTree := (.conflictDup 0 4 7 10)
theorem t215329_ok : checkTreeNode 11 72 14 [2,1,13,4,8,10,7,9,5,6] [] [] t215329 = true := by
  decide +kernel
def t215328 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215328_ok : checkTreeNode 11 72 14 [2,1,0,4,8,10,7,9,5,6] [13] [] t215328 = true := by
  decide +kernel
def t215327 : CertTree := (.conflictDup 1 3 8 10)
theorem t215327_ok : checkTreeNode 11 72 14 [2,1,13,4,8,7,10,6,5,9] [] [] t215327 = true := by
  decide +kernel
def t215326 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215326_ok : checkTreeNode 11 72 14 [2,1,0,4,8,7,10,6,5,9] [13] [] t215326 = true := by
  decide +kernel
def t197811 : CertTree := (.branch false t215332 [(2,t215333)])
theorem t197811_ok : checkTreeNode 11 72 13 [2,1,0,4,6,8,11,9,7,5] [] [] t197811 = true := by
  dsimp only [t197811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215332_ok,t215333_ok]
  decide +kernel
def t197810 : CertTree := (.branch false t215330 [(2,t215331)])
theorem t197810_ok : checkTreeNode 11 72 13 [2,1,0,4,10,9,8,7,5,6] [] [] t197810 = true := by
  dsimp only [t197810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215330_ok,t215331_ok]
  decide +kernel
def t197809 : CertTree := (.branch false t215328 [(2,t215329)])
theorem t197809_ok : checkTreeNode 11 72 13 [2,1,0,4,8,10,7,9,5,6] [] [] t197809 = true := by
  dsimp only [t197809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215328_ok,t215329_ok]
  decide +kernel
def t197808 : CertTree := (.conflictDup 1 3 8 10)
theorem t197808_ok : checkTreeNode 11 72 13 [2,1,12,4,10,7,9,6,5,8] [] [] t197808 = true := by
  decide +kernel
def t197807 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t197807_ok : checkTreeNode 11 72 13 [2,1,0,4,10,7,9,6,5,8] [12] [] t197807 = true := by
  decide +kernel
def t197806 : CertTree := (.branch false t215326 [(2,t215327)])
theorem t197806_ok : checkTreeNode 11 72 13 [2,1,0,4,8,7,10,6,5,9] [] [] t197806 = true := by
  dsimp only [t197806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215326_ok,t215327_ok]
  decide +kernel
def t169718 : CertTree := (.conflictDup 5 7 7 10)
theorem t169718_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,9,8,7,5] [] [] t169718 = true := by
  decide +kernel
def t169717 : CertTree := (.conflictDup 1 3 8 10)
theorem t169717_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,9,8,7,5] [] [] t169717 = true := by
  decide +kernel
def t169716 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169716_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,9,8,7,5] [11] [] t169716 = true := by
  decide +kernel
def t169715 : CertTree := (.conflictDup 3 6 7 10)
theorem t169715_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,8,9,7,5] [] [] t169715 = true := by
  decide +kernel
def t169714 : CertTree := (.conflictDup 1 3 8 10)
theorem t169714_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,8,9,7,5] [] [] t169714 = true := by
  decide +kernel
def t169713 : CertTree := (.dual 10003 [(1429,p 0x3c731439882c418820c2),(1428,p 0x318c)] [])
theorem t169713_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,8,9,7,5] [11] [] t169713 = true := by
  decide +kernel
def t169712 : CertTree := (.conflictDup 4 7 7 10)
theorem t169712_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,8,11,7,5] [] [] t169712 = true := by
  decide +kernel
def t169711 : CertTree := (.conflictDup 1 3 8 10)
theorem t169711_ok : checkTreeNode 11 72 12 [2,1,11,4,6,9,8,0,7,5] [] [] t169711 = true := by
  decide +kernel
def t169710 : CertTree := (.dual 10003 [(1429,p 0x2a520e2c418820c2),(1428,p 0x4210)] [])
theorem t169710_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,8,0,7,5] [11] [] t169710 = true := by
  decide +kernel
def t169709 : CertTree := (.advance 8 10 t197811)
theorem t169709_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,11,9,7,5] [] [] t169709 = true := by
  dsimp only [t169709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197811_ok]
  decide +kernel
def t169708 : CertTree := (.conflictDup 1 3 8 10)
theorem t169708_ok : checkTreeNode 11 72 12 [2,1,11,4,6,8,0,9,7,5] [] [] t169708 = true := by
  decide +kernel
def t169707 : CertTree := (.dual 16 [(1,p 0x2a39cc2c518828c2),(1,p 0x2239cc2c418820c2),(8,p 0x39ce)] [])
theorem t169707_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,0,9,7,5] [11] [] t169707 = true := by
  decide +kernel
def t169706 : CertTree := (.conflictDup 4 7 7 10)
theorem t169706_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,9,11,7,5] [] [] t169706 = true := by
  decide +kernel
def t169705 : CertTree := (.conflictDup 1 3 8 10)
theorem t169705_ok : checkTreeNode 11 72 12 [2,1,11,4,6,8,9,0,7,5] [] [] t169705 = true := by
  decide +kernel
def t169704 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169704_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,9,0,7,5] [11] [] t169704 = true := by
  decide +kernel
def t169703 : CertTree := (.conflictDup 5 7 7 10)
theorem t169703_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,9,7,8,5] [] [] t169703 = true := by
  decide +kernel
def t169702 : CertTree := (.conflictDup 2 4 7 9)
theorem t169702_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,9,7,8,5] [] [] t169702 = true := by
  decide +kernel
def t169701 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169701_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,9,7,8,5] [11] [] t169701 = true := by
  decide +kernel
def t169700 : CertTree := (.conflictDup 3 6 7 10)
theorem t169700_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,8,7,9,5] [] [] t169700 = true := by
  decide +kernel
def t169699 : CertTree := (.conflictDup 0 3 8 10)
theorem t169699_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,8,7,9,5] [] [] t169699 = true := by
  decide +kernel
def t169698 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169698_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,8,7,9,5] [11] [] t169698 = true := by
  decide +kernel
def t169697 : CertTree := (.conflictDup 6 8 8 10)
theorem t169697_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,9,7,11,5] [] [] t169697 = true := by
  decide +kernel
def t169696 : CertTree := (.conflictDup 1 4 6 8)
theorem t169696_ok : checkTreeNode 11 72 12 [2,1,11,4,6,8,9,7,0,5] [] [] t169696 = true := by
  decide +kernel
def t169695 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t169695_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,9,7,0,5] [11] [] t169695 = true := by
  decide +kernel
def t169694 : CertTree := (.conflictDup 4 6 7 9)
theorem t169694_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,7,9,8,5] [] [] t169694 = true := by
  decide +kernel
def t169693 : CertTree := (.conflictDup 1 5 7 10)
theorem t169693_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,7,9,8,5] [] [] t169693 = true := by
  decide +kernel
def t169692 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169692_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,7,9,8,5] [11] [] t169692 = true := by
  decide +kernel
def t169691 : CertTree := (.conflictDup 3 6 7 9)
theorem t169691_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,7,11,8,5] [] [] t169691 = true := by
  decide +kernel
def t169690 : CertTree := (.conflictDup 1 4 5 7)
theorem t169690_ok : checkTreeNode 11 72 12 [2,1,11,4,6,9,7,0,8,5] [] [] t169690 = true := by
  decide +kernel
def t169689 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169689_ok : checkTreeNode 11 72 12 [2,1,0,4,6,9,7,0,8,5] [11] [] t169689 = true := by
  decide +kernel
def t169688 : CertTree := (.conflictDup 4 6 7 9)
theorem t169688_ok : checkTreeNode 11 72 12 [2,1,0,4,6,11,7,8,9,5] [] [] t169688 = true := by
  decide +kernel
def t169687 : CertTree := (.conflictDup 0 3 8 10)
theorem t169687_ok : checkTreeNode 11 72 12 [2,1,11,4,6,0,7,8,9,5] [] [] t169687 = true := by
  decide +kernel
def t169686 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169686_ok : checkTreeNode 11 72 12 [2,1,0,4,6,0,7,8,9,5] [11] [] t169686 = true := by
  decide +kernel
def t169685 : CertTree := (.conflictDup 6 8 8 10)
theorem t169685_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,7,9,11,5] [] [] t169685 = true := by
  decide +kernel
def t169684 : CertTree := (.conflictDup 1 4 6 8)
theorem t169684_ok : checkTreeNode 11 72 12 [2,1,11,4,6,8,7,9,0,5] [] [] t169684 = true := by
  decide +kernel
def t169683 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t169683_ok : checkTreeNode 11 72 12 [2,1,0,4,6,8,7,9,0,5] [11] [] t169683 = true := by
  decide +kernel
def t169682 : CertTree := (.conflictDup 3 7 7 10)
theorem t169682_ok : checkTreeNode 11 72 12 [2,1,0,4,6,7,8,11,9,5] [] [] t169682 = true := by
  decide +kernel
def t169681 : CertTree := (.conflictDup 0 3 8 10)
theorem t169681_ok : checkTreeNode 11 72 12 [2,1,11,4,6,7,8,0,9,5] [] [] t169681 = true := by
  decide +kernel
def t169680 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169680_ok : checkTreeNode 11 72 12 [2,1,0,4,6,7,8,0,9,5] [11] [] t169680 = true := by
  decide +kernel
def t169679 : CertTree := (.advance 7 9 t197810)
theorem t169679_ok : checkTreeNode 11 72 12 [2,1,0,4,10,9,8,7,5,6] [] [] t169679 = true := by
  dsimp only [t169679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197810_ok]
  decide +kernel
def t169678 : CertTree := (.advance 3 5 t197809)
theorem t169678_ok : checkTreeNode 11 72 12 [2,1,0,4,8,10,7,9,5,6] [] [] t169678 = true := by
  dsimp only [t169678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197809_ok]
  decide +kernel
def t169677 : CertTree := (.branch false t197807 [(2,t197808)])
theorem t169677_ok : checkTreeNode 11 72 12 [2,1,0,4,10,7,9,6,5,8] [] [] t169677 = true := by
  dsimp only [t169677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197807_ok,t197808_ok]
  decide +kernel
def t169676 : CertTree := (.advance 3 5 t197806)
theorem t169676_ok : checkTreeNode 11 72 12 [2,1,0,4,8,7,10,6,5,9] [] [] t169676 = true := by
  dsimp only [t169676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197806_ok]
  decide +kernel
def t133031 : CertTree := (.branch false t169716 [(2,t169717),(5,t169718)])
theorem t133031_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,9,8,7,5] [] [] t133031 = true := by
  dsimp only [t133031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169716_ok,t169717_ok,t169718_ok]
  decide +kernel
def t133030 : CertTree := (.branch false t169713 [(2,t169714),(5,t169715)])
theorem t133030_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,8,9,7,5] [] [] t133030 = true := by
  dsimp only [t133030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169713_ok,t169714_ok,t169715_ok]
  decide +kernel
def t133029 : CertTree := (.branch false t169710 [(2,t169711),(7,t169712)])
theorem t133029_ok : checkTreeNode 11 72 11 [2,1,0,4,6,9,8,0,7,5] [] [] t133029 = true := by
  dsimp only [t133029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169710_ok,t169711_ok,t169712_ok]
  decide +kernel
def t133028 : CertTree := (.branch false t169707 [(2,t169708),(6,t169709)])
theorem t133028_ok : checkTreeNode 11 72 11 [2,1,0,4,6,8,0,9,7,5] [] [] t133028 = true := by
  dsimp only [t133028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169707_ok,t169708_ok,t169709_ok]
  decide +kernel
def t133027 : CertTree := (.branch false t169704 [(2,t169705),(7,t169706)])
theorem t133027_ok : checkTreeNode 11 72 11 [2,1,0,4,6,8,9,0,7,5] [] [] t133027 = true := by
  dsimp only [t133027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169704_ok,t169705_ok,t169706_ok]
  decide +kernel
def t133026 : CertTree := (.branch false t169701 [(2,t169702),(5,t169703)])
theorem t133026_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,9,7,8,5] [] [] t133026 = true := by
  dsimp only [t133026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169701_ok,t169702_ok,t169703_ok]
  decide +kernel
def t133025 : CertTree := (.branch false t169698 [(2,t169699),(5,t169700)])
theorem t133025_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,8,7,9,5] [] [] t133025 = true := by
  dsimp only [t133025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169698_ok,t169699_ok,t169700_ok]
  decide +kernel
def t133024 : CertTree := (.branch false t169695 [(2,t169696),(8,t169697)])
theorem t133024_ok : checkTreeNode 11 72 11 [2,1,0,4,6,8,9,7,0,5] [] [] t133024 = true := by
  dsimp only [t133024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169695_ok,t169696_ok,t169697_ok]
  decide +kernel
def t133023 : CertTree := (.branch false t169692 [(2,t169693),(5,t169694)])
theorem t133023_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,7,9,8,5] [] [] t133023 = true := by
  dsimp only [t133023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169692_ok,t169693_ok,t169694_ok]
  decide +kernel
def t133022 : CertTree := (.branch false t169689 [(2,t169690),(7,t169691)])
theorem t133022_ok : checkTreeNode 11 72 11 [2,1,0,4,6,9,7,0,8,5] [] [] t133022 = true := by
  dsimp only [t133022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169689_ok,t169690_ok,t169691_ok]
  decide +kernel
def t133021 : CertTree := (.branch false t169686 [(2,t169687),(5,t169688)])
theorem t133021_ok : checkTreeNode 11 72 11 [2,1,0,4,6,0,7,8,9,5] [] [] t133021 = true := by
  dsimp only [t133021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169686_ok,t169687_ok,t169688_ok]
  decide +kernel
def t133020 : CertTree := (.branch false t169683 [(2,t169684),(8,t169685)])
theorem t133020_ok : checkTreeNode 11 72 11 [2,1,0,4,6,8,7,9,0,5] [] [] t133020 = true := by
  dsimp only [t133020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169683_ok,t169684_ok,t169685_ok]
  decide +kernel
def t133019 : CertTree := (.branch false t169680 [(2,t169681),(7,t169682)])
theorem t133019_ok : checkTreeNode 11 72 11 [2,1,0,4,6,7,8,0,9,5] [] [] t133019 = true := by
  dsimp only [t133019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169680_ok,t169681_ok,t169682_ok]
  decide +kernel
def t133018 : CertTree := (.advance 8 10 t169679)
theorem t133018_ok : checkTreeNode 11 72 11 [2,1,0,4,10,9,8,7,5,6] [] [] t133018 = true := by
  dsimp only [t133018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169679_ok]
  decide +kernel
def t133017 : CertTree := (.conflictDup 1 3 8 10)
theorem t133017_ok : checkTreeNode 11 72 11 [2,1,10,4,0,9,8,7,5,6] [] [] t133017 = true := by
  decide +kernel
def t133016 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133016_ok : checkTreeNode 11 72 11 [2,1,0,4,0,9,8,7,5,6] [10] [] t133016 = true := by
  decide +kernel
def t133015 : CertTree := (.conflictDup 5 7 7 10)
theorem t133015_ok : checkTreeNode 11 72 11 [2,1,0,4,9,10,8,7,5,6] [] [] t133015 = true := by
  decide +kernel
def t133014 : CertTree := (.conflictDup 1 3 8 10)
theorem t133014_ok : checkTreeNode 11 72 11 [2,1,10,4,9,0,8,7,5,6] [] [] t133014 = true := by
  decide +kernel
def t133013 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133013_ok : checkTreeNode 11 72 11 [2,1,0,4,9,0,8,7,5,6] [10] [] t133013 = true := by
  decide +kernel
def t133012 : CertTree := (.conflictDup 4 6 7 10)
theorem t133012_ok : checkTreeNode 11 72 11 [2,1,0,4,10,8,9,7,5,6] [] [] t133012 = true := by
  decide +kernel
def t133011 : CertTree := (.conflictDup 1 3 8 10)
theorem t133011_ok : checkTreeNode 11 72 11 [2,1,10,4,0,8,9,7,5,6] [] [] t133011 = true := by
  decide +kernel
def t133010 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133010_ok : checkTreeNode 11 72 11 [2,1,0,4,0,8,9,7,5,6] [10] [] t133010 = true := by
  decide +kernel
def t133009 : CertTree := (.conflictDup 5 7 7 10)
theorem t133009_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,10,7,5,6] [] [] t133009 = true := by
  decide +kernel
def t133008 : CertTree := (.conflictDup 1 3 8 10)
theorem t133008_ok : checkTreeNode 11 72 11 [2,1,10,4,9,8,0,7,5,6] [] [] t133008 = true := by
  decide +kernel
def t133007 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133007_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,0,7,5,6] [10] [] t133007 = true := by
  decide +kernel
def t133006 : CertTree := (.conflictDup 4 6 7 10)
theorem t133006_ok : checkTreeNode 11 72 11 [2,1,0,4,10,9,7,8,5,6] [] [] t133006 = true := by
  decide +kernel
def t133005 : CertTree := (.conflictDup 1 3 8 10)
theorem t133005_ok : checkTreeNode 11 72 11 [2,1,10,4,0,9,7,8,5,6] [] [] t133005 = true := by
  decide +kernel
def t133004 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133004_ok : checkTreeNode 11 72 11 [2,1,0,4,0,9,7,8,5,6] [10] [] t133004 = true := by
  decide +kernel
def t133003 : CertTree := (.conflictDup 3 5 7 9)
theorem t133003_ok : checkTreeNode 11 72 11 [2,1,0,4,10,8,7,9,5,6] [] [] t133003 = true := by
  decide +kernel
def t133002 : CertTree := (.conflictDup 1 3 8 10)
theorem t133002_ok : checkTreeNode 11 72 11 [2,1,10,4,0,8,7,9,5,6] [] [] t133002 = true := by
  decide +kernel
def t133001 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133001_ok : checkTreeNode 11 72 11 [2,1,0,4,0,8,7,9,5,6] [10] [] t133001 = true := by
  decide +kernel
def t133000 : CertTree := (.conflictDup 3 6 7 10)
theorem t133000_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,7,10,5,6] [] [] t133000 = true := by
  decide +kernel
def t132999 : CertTree := (.conflictDup 1 3 8 10)
theorem t132999_ok : checkTreeNode 11 72 11 [2,1,10,4,9,8,7,0,5,6] [] [] t132999 = true := by
  decide +kernel
def t132998 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132998_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,7,0,5,6] [10] [] t132998 = true := by
  decide +kernel
def t132997 : CertTree := (.advance 8 10 t169678)
theorem t132997_ok : checkTreeNode 11 72 11 [2,1,0,4,8,10,7,9,5,6] [] [] t132997 = true := by
  dsimp only [t132997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169678_ok]
  decide +kernel
def t132996 : CertTree := (.conflictDup 1 3 8 10)
theorem t132996_ok : checkTreeNode 11 72 11 [2,1,10,4,8,0,7,9,5,6] [] [] t132996 = true := by
  decide +kernel
def t132995 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132995_ok : checkTreeNode 11 72 11 [2,1,0,4,8,0,7,9,5,6] [10] [] t132995 = true := by
  decide +kernel
def t132994 : CertTree := (.conflictDup 3 6 7 10)
theorem t132994_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,7,10,5,6] [] [] t132994 = true := by
  decide +kernel
def t132993 : CertTree := (.conflictDup 1 3 8 10)
theorem t132993_ok : checkTreeNode 11 72 11 [2,1,10,4,8,9,7,0,5,6] [] [] t132993 = true := by
  decide +kernel
def t132992 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132992_ok : checkTreeNode 11 72 11 [2,1,0,4,8,9,7,0,5,6] [10] [] t132992 = true := by
  decide +kernel
def t132991 : CertTree := (.conflictDup 4 6 6 8)
theorem t132991_ok : checkTreeNode 11 72 11 [2,1,0,4,10,7,9,8,5,6] [] [] t132991 = true := by
  decide +kernel
def t132990 : CertTree := (.conflictDup 1 3 8 10)
theorem t132990_ok : checkTreeNode 11 72 11 [2,1,10,4,0,7,9,8,5,6] [] [] t132990 = true := by
  decide +kernel
def t132989 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132989_ok : checkTreeNode 11 72 11 [2,1,0,4,0,7,9,8,5,6] [10] [] t132989 = true := by
  decide +kernel
def t132988 : CertTree := (.conflictDup 3 5 7 9)
theorem t132988_ok : checkTreeNode 11 72 11 [2,1,0,4,10,7,8,9,5,6] [] [] t132988 = true := by
  decide +kernel
def t132987 : CertTree := (.conflictDup 1 3 8 10)
theorem t132987_ok : checkTreeNode 11 72 11 [2,1,10,4,0,7,8,9,5,6] [] [] t132987 = true := by
  decide +kernel
def t132986 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132986_ok : checkTreeNode 11 72 11 [2,1,0,4,0,7,8,9,5,6] [10] [] t132986 = true := by
  decide +kernel
def t132985 : CertTree := (.conflictDup 5 7 7 9)
theorem t132985_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,8,10,5,6] [] [] t132985 = true := by
  decide +kernel
def t132984 : CertTree := (.conflictDup 1 3 8 10)
theorem t132984_ok : checkTreeNode 11 72 11 [2,1,10,4,9,7,8,0,5,6] [] [] t132984 = true := by
  decide +kernel
def t132983 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132983_ok : checkTreeNode 11 72 11 [2,1,0,4,9,7,8,0,5,6] [10] [] t132983 = true := by
  decide +kernel
def t132982 : CertTree := (.conflictDup 3 6 6 8)
theorem t132982_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,10,9,5,6] [] [] t132982 = true := by
  decide +kernel
def t132981 : CertTree := (.conflictDup 1 3 8 10)
theorem t132981_ok : checkTreeNode 11 72 11 [2,1,10,4,8,7,0,9,5,6] [] [] t132981 = true := by
  decide +kernel
def t132980 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132980_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,0,9,5,6] [10] [] t132980 = true := by
  decide +kernel
def t132979 : CertTree := (.conflictDup 4 6 7 9)
theorem t132979_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,9,10,5,6] [] [] t132979 = true := by
  decide +kernel
def t132978 : CertTree := (.conflictDup 1 3 8 10)
theorem t132978_ok : checkTreeNode 11 72 11 [2,1,10,4,8,7,9,0,5,6] [] [] t132978 = true := by
  decide +kernel
def t132977 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t132977_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,9,0,5,6] [10] [] t132977 = true := by
  decide +kernel
def t132976 : CertTree := (.conflictDup 4 6 6 9)
theorem t132976_ok : checkTreeNode 11 72 11 [2,1,0,4,10,9,8,6,5,7] [] [] t132976 = true := by
  decide +kernel
def t132975 : CertTree := (.conflictDup 1 3 7 9)
theorem t132975_ok : checkTreeNode 11 72 11 [2,1,10,4,0,9,8,6,5,7] [] [] t132975 = true := by
  decide +kernel
def t132974 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132974_ok : checkTreeNode 11 72 11 [2,1,0,4,0,9,8,6,5,7] [10] [] t132974 = true := by
  decide +kernel
def t132973 : CertTree := (.conflictDup 5 7 7 10)
theorem t132973_ok : checkTreeNode 11 72 11 [2,1,0,4,9,10,8,6,5,7] [] [] t132973 = true := by
  decide +kernel
def t132972 : CertTree := (.conflictDup 1 3 7 9)
theorem t132972_ok : checkTreeNode 11 72 11 [2,1,10,4,9,0,8,6,5,7] [] [] t132972 = true := by
  decide +kernel
def t132971 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132971_ok : checkTreeNode 11 72 11 [2,1,0,4,9,0,8,6,5,7] [10] [] t132971 = true := by
  decide +kernel
def t132970 : CertTree := (.conflictDup 4 6 7 10)
theorem t132970_ok : checkTreeNode 11 72 11 [2,1,0,4,10,8,9,6,5,7] [] [] t132970 = true := by
  decide +kernel
def t132969 : CertTree := (.conflictDup 1 3 7 9)
theorem t132969_ok : checkTreeNode 11 72 11 [2,1,10,4,0,8,9,6,5,7] [] [] t132969 = true := by
  decide +kernel
def t132968 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132968_ok : checkTreeNode 11 72 11 [2,1,0,4,0,8,9,6,5,7] [10] [] t132968 = true := by
  decide +kernel
def t132967 : CertTree := (.conflictDup 5 7 7 10)
theorem t132967_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,10,6,5,7] [] [] t132967 = true := by
  decide +kernel
def t132966 : CertTree := (.conflictDup 1 3 7 9)
theorem t132966_ok : checkTreeNode 11 72 11 [2,1,10,4,9,8,0,6,5,7] [] [] t132966 = true := by
  decide +kernel
def t132965 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132965_ok : checkTreeNode 11 72 11 [2,1,0,4,9,8,0,6,5,7] [10] [] t132965 = true := by
  decide +kernel
def t132964 : CertTree := (.advance 7 9 t169677)
theorem t132964_ok : checkTreeNode 11 72 11 [2,1,0,4,10,7,9,6,5,8] [] [] t132964 = true := by
  dsimp only [t132964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169677_ok]
  decide +kernel
def t132963 : CertTree := (.conflictDup 0 3 8 10)
theorem t132963_ok : checkTreeNode 11 72 11 [2,1,10,4,0,7,9,6,5,8] [] [] t132963 = true := by
  decide +kernel
def t132962 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132962_ok : checkTreeNode 11 72 11 [2,1,0,4,0,7,9,6,5,8] [10] [] t132962 = true := by
  decide +kernel
def t132961 : CertTree := (.advance 7 9 t169676)
theorem t132961_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,10,6,5,9] [] [] t132961 = true := by
  dsimp only [t132961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169676_ok]
  decide +kernel
def t132960 : CertTree := (.conflictDup 2 4 8 10)
theorem t132960_ok : checkTreeNode 11 72 11 [2,1,10,4,8,7,0,6,5,9] [] [] t132960 = true := by
  decide +kernel
def t132959 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t132959_ok : checkTreeNode 11 72 11 [2,1,0,4,8,7,0,6,5,9] [10] [] t132959 = true := by
  decide +kernel
def t93370 : CertTree := (.advance 3 5 t133031)
theorem t93370_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,9,8,7,5] [] [] t93370 = true := by
  dsimp only [t93370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133031_ok]
  decide +kernel
def t93369 : CertTree := (.conflictDup 4 6 7 9)
theorem t93369_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,0,8,7,5] [] [] t93369 = true := by
  decide +kernel
def t93368 : CertTree := (.conflictDup 0 3 8 10)
theorem t93368_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,0,8,7,5] [] [] t93368 = true := by
  decide +kernel
def t93367 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93367_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,0,8,7,5] [9] [] t93367 = true := by
  decide +kernel
def t93366 : CertTree := (.advance 3 5 t133030)
theorem t93366_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,8,9,7,5] [] [] t93366 = true := by
  dsimp only [t93366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133030_ok]
  decide +kernel
def t93365 : CertTree := (.advance 3 5 t133029)
theorem t93365_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,8,0,7,5] [] [] t93365 = true := by
  dsimp only [t93365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133029_ok]
  decide +kernel
def t93364 : CertTree := (.conflictDup 0 3 8 10)
theorem t93364_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,8,0,7,5] [] [] t93364 = true := by
  decide +kernel
def t93363 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t93363_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,8,0,7,5] [9] [] t93363 = true := by
  decide +kernel
def t93362 : CertTree := (.advance 3 5 t133028)
theorem t93362_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,9,7,5] [] [] t93362 = true := by
  dsimp only [t93362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133028_ok]
  decide +kernel
def t93361 : CertTree := (.advance 3 5 t133027)
theorem t93361_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,9,0,7,5] [] [] t93361 = true := by
  dsimp only [t93361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133027_ok]
  decide +kernel
def t93360 : CertTree := (.conflictDup 0 3 8 10)
theorem t93360_ok : checkTreeNode 11 72 10 [2,1,9,4,6,8,0,0,7,5] [] [] t93360 = true := by
  decide +kernel
def t93359 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93359_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,0,7,5] [9] [] t93359 = true := by
  decide +kernel
def t93358 : CertTree := (.advance 3 5 t133026)
theorem t93358_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,9,7,8,5] [] [] t93358 = true := by
  dsimp only [t93358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133026_ok]
  decide +kernel
def t93357 : CertTree := (.conflictDup 4 6 7 9)
theorem t93357_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,0,7,8,5] [] [] t93357 = true := by
  decide +kernel
def t93356 : CertTree := (.conflictDup 2 4 8 10)
theorem t93356_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,0,7,8,5] [] [] t93356 = true := by
  decide +kernel
def t93355 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93355_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,0,7,8,5] [9] [] t93355 = true := by
  decide +kernel
def t93354 : CertTree := (.advance 3 5 t133025)
theorem t93354_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,8,7,9,5] [] [] t93354 = true := by
  dsimp only [t93354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133025_ok]
  decide +kernel
def t93353 : CertTree := (.conflictDup 4 6 6 8)
theorem t93353_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,8,7,0,5] [] [] t93353 = true := by
  decide +kernel
def t93352 : CertTree := (.conflictDup 1 3 3 5)
theorem t93352_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,8,7,0,5] [] [] t93352 = true := by
  decide +kernel
def t93351 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93351_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,8,7,0,5] [9] [] t93351 = true := by
  decide +kernel
def t93350 : CertTree := (.conflictDup 4 6 8 10)
theorem t93350_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,7,9,5] [] [] t93350 = true := by
  decide +kernel
def t93349 : CertTree := (.advance 3 5 t133024)
theorem t93349_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,9,7,0,5] [] [] t93349 = true := by
  dsimp only [t93349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133024_ok]
  decide +kernel
def t93348 : CertTree := (.conflictDup 1 4 4 6)
theorem t93348_ok : checkTreeNode 11 72 10 [2,1,9,4,6,8,0,7,0,5] [] [] t93348 = true := by
  decide +kernel
def t93347 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93347_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,0,7,0,5] [9] [] t93347 = true := by
  decide +kernel
def t93346 : CertTree := (.advance 3 5 t133023)
theorem t93346_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,7,9,8,5] [] [] t93346 = true := by
  dsimp only [t93346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133023_ok]
  decide +kernel
def t93345 : CertTree := (.advance 3 5 t133022)
theorem t93345_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,7,0,8,5] [] [] t93345 = true := by
  dsimp only [t93345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133022_ok]
  decide +kernel
def t93344 : CertTree := (.conflictDup 2 4 8 10)
theorem t93344_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,7,0,8,5] [] [] t93344 = true := by
  decide +kernel
def t93343 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93343_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,7,0,8,5] [9] [] t93343 = true := by
  decide +kernel
def t93342 : CertTree := (.advance 3 5 t133021)
theorem t93342_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,7,8,9,5] [] [] t93342 = true := by
  dsimp only [t93342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133021_ok]
  decide +kernel
def t93341 : CertTree := (.conflictDup 4 6 6 8)
theorem t93341_ok : checkTreeNode 11 72 10 [2,1,0,4,6,9,7,8,0,5] [] [] t93341 = true := by
  decide +kernel
def t93340 : CertTree := (.conflictDup 1 3 3 5)
theorem t93340_ok : checkTreeNode 11 72 10 [2,1,9,4,6,0,7,8,0,5] [] [] t93340 = true := by
  decide +kernel
def t93339 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93339_ok : checkTreeNode 11 72 10 [2,1,0,4,6,0,7,8,0,5] [9] [] t93339 = true := by
  decide +kernel
def t93338 : CertTree := (.conflictDup 4 6 8 10)
theorem t93338_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,7,0,9,5] [] [] t93338 = true := by
  decide +kernel
def t93337 : CertTree := (.advance 3 5 t133020)
theorem t93337_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,7,9,0,5] [] [] t93337 = true := by
  dsimp only [t93337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133020_ok]
  decide +kernel
def t93336 : CertTree := (.conflictDup 1 4 4 6)
theorem t93336_ok : checkTreeNode 11 72 10 [2,1,9,4,6,8,7,0,0,5] [] [] t93336 = true := by
  decide +kernel
def t93335 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93335_ok : checkTreeNode 11 72 10 [2,1,0,4,6,8,7,0,0,5] [9] [] t93335 = true := by
  decide +kernel
def t93334 : CertTree := (.conflictDup 3 6 7 9)
theorem t93334_ok : checkTreeNode 11 72 10 [2,1,0,4,6,7,0,8,9,5] [] [] t93334 = true := by
  decide +kernel
def t93333 : CertTree := (.conflictDup 3 6 6 8)
theorem t93333_ok : checkTreeNode 11 72 10 [2,1,0,4,6,7,9,8,0,5] [] [] t93333 = true := by
  decide +kernel
def t93332 : CertTree := (.conflictDup 2 4 4 6)
theorem t93332_ok : checkTreeNode 11 72 10 [2,1,9,4,6,7,0,8,0,5] [] [] t93332 = true := by
  decide +kernel
def t93331 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93331_ok : checkTreeNode 11 72 10 [2,1,0,4,6,7,0,8,0,5] [9] [] t93331 = true := by
  decide +kernel
def t93330 : CertTree := (.advance 3 5 t133019)
theorem t93330_ok : checkTreeNode 11 72 10 [2,1,0,4,6,7,8,0,9,5] [] [] t93330 = true := by
  dsimp only [t93330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133019_ok]
  decide +kernel
def t93329 : CertTree := (.conflictDup 3 6 6 8)
theorem t93329_ok : checkTreeNode 11 72 10 [2,1,0,4,6,7,8,9,0,5] [] [] t93329 = true := by
  decide +kernel
def t93328 : CertTree := (.conflictDup 2 4 4 6)
theorem t93328_ok : checkTreeNode 11 72 10 [2,1,9,4,6,7,8,0,0,5] [] [] t93328 = true := by
  decide +kernel
def t93327 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93327_ok : checkTreeNode 11 72 10 [2,1,0,4,6,7,8,0,0,5] [9] [] t93327 = true := by
  decide +kernel
def t93326 : CertTree := (.branch false t133016 [(2,t133017),(4,t133018)])
theorem t93326_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,8,7,5,6] [] [] t93326 = true := by
  dsimp only [t93326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133016_ok,t133017_ok,t133018_ok]
  decide +kernel
def t93325 : CertTree := (.branch false t133013 [(2,t133014),(5,t133015)])
theorem t93325_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,8,7,5,6] [] [] t93325 = true := by
  dsimp only [t93325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133013_ok,t133014_ok,t133015_ok]
  decide +kernel
def t93324 : CertTree := (.conflictDup 0 3 7 9)
theorem t93324_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,8,7,5,6] [] [] t93324 = true := by
  decide +kernel
def t93323 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93323_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,8,7,5,6] [9] [] t93323 = true := by
  decide +kernel
def t93322 : CertTree := (.branch false t133010 [(2,t133011),(4,t133012)])
theorem t93322_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,9,7,5,6] [] [] t93322 = true := by
  dsimp only [t93322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133010_ok,t133011_ok,t133012_ok]
  decide +kernel
def t93321 : CertTree := (.branch false t133007 [(2,t133008),(6,t133009)])
theorem t93321_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,0,7,5,6] [] [] t93321 = true := by
  dsimp only [t93321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133007_ok,t133008_ok,t133009_ok]
  decide +kernel
def t93320 : CertTree := (.conflictDup 0 3 7 9)
theorem t93320_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,0,7,5,6] [] [] t93320 = true := by
  decide +kernel
def t93319 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93319_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,0,7,5,6] [9] [] t93319 = true := by
  decide +kernel
def t93318 : CertTree := (.branch false t133004 [(2,t133005),(4,t133006)])
theorem t93318_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,7,8,5,6] [] [] t93318 = true := by
  dsimp only [t93318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133004_ok,t133005_ok,t133006_ok]
  decide +kernel
def t93317 : CertTree := (.conflictDup 3 5 7 9)
theorem t93317_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,7,8,5,6] [] [] t93317 = true := by
  decide +kernel
def t93316 : CertTree := (.conflictDup 2 4 7 9)
theorem t93316_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,7,8,5,6] [] [] t93316 = true := by
  decide +kernel
def t93315 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93315_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,7,8,5,6] [9] [] t93315 = true := by
  decide +kernel
def t93314 : CertTree := (.branch false t133001 [(2,t133002),(4,t133003)])
theorem t93314_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,7,9,5,6] [] [] t93314 = true := by
  dsimp only [t93314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133001_ok,t133002_ok,t133003_ok]
  decide +kernel
def t93313 : CertTree := (.branch false t132998 [(2,t132999),(7,t133000)])
theorem t93313_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,7,0,5,6] [] [] t93313 = true := by
  dsimp only [t93313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132998_ok,t132999_ok,t133000_ok]
  decide +kernel
def t93312 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t93312_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,7,0,5,6] [] [] t93312 = true := by
  decide +kernel
def t93311 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93311_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,7,0,5,6] [9] [] t93311 = true := by
  decide +kernel
def t93310 : CertTree := (.branch false t132995 [(2,t132996),(5,t132997)])
theorem t93310_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,7,9,5,6] [] [] t93310 = true := by
  dsimp only [t93310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132995_ok,t132996_ok,t132997_ok]
  decide +kernel
def t93309 : CertTree := (.branch false t132992 [(2,t132993),(7,t132994)])
theorem t93309_ok : checkTreeNode 11 72 10 [2,1,0,4,8,9,7,0,5,6] [] [] t93309 = true := by
  dsimp only [t93309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132992_ok,t132993_ok,t132994_ok]
  decide +kernel
def t93308 : CertTree := (.conflictDup 0 3 3 5)
theorem t93308_ok : checkTreeNode 11 72 10 [2,1,9,4,8,0,7,0,5,6] [] [] t93308 = true := by
  decide +kernel
def t93307 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t93307_ok : checkTreeNode 11 72 10 [2,1,0,4,8,0,7,0,5,6] [9] [] t93307 = true := by
  decide +kernel
def t93306 : CertTree := (.branch false t132989 [(2,t132990),(4,t132991)])
theorem t93306_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,9,8,5,6] [] [] t93306 = true := by
  dsimp only [t93306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132989_ok,t132990_ok,t132991_ok]
  decide +kernel
def t93305 : CertTree := (.conflictDup 3 5 7 9)
theorem t93305_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,0,8,5,6] [] [] t93305 = true := by
  decide +kernel
def t93304 : CertTree := (.conflictDup 2 4 7 9)
theorem t93304_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,0,8,5,6] [] [] t93304 = true := by
  decide +kernel
def t93303 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93303_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,0,8,5,6] [9] [] t93303 = true := by
  decide +kernel
def t93302 : CertTree := (.branch false t132986 [(2,t132987),(4,t132988)])
theorem t93302_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,8,9,5,6] [] [] t93302 = true := by
  dsimp only [t93302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132986_ok,t132987_ok,t132988_ok]
  decide +kernel
def t93301 : CertTree := (.branch false t132983 [(2,t132984),(7,t132985)])
theorem t93301_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,8,0,5,6] [] [] t93301 = true := by
  dsimp only [t93301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132983_ok,t132984_ok,t132985_ok]
  decide +kernel
def t93300 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t93300_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,8,0,5,6] [] [] t93300 = true := by
  decide +kernel
def t93299 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t93299_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,8,0,5,6] [9] [] t93299 = true := by
  decide +kernel
def t93298 : CertTree := (.branch false t132980 [(2,t132981),(6,t132982)])
theorem t93298_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,9,5,6] [] [] t93298 = true := by
  dsimp only [t93298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132980_ok,t132981_ok,t132982_ok]
  decide +kernel
def t93297 : CertTree := (.branch false t132977 [(2,t132978),(7,t132979)])
theorem t93297_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,9,0,5,6] [] [] t93297 = true := by
  dsimp only [t93297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132977_ok,t132978_ok,t132979_ok]
  decide +kernel
def t93296 : CertTree := (.conflictDup 0 3 3 5)
theorem t93296_ok : checkTreeNode 11 72 10 [2,1,9,4,8,7,0,0,5,6] [] [] t93296 = true := by
  decide +kernel
def t93295 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93295_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,0,5,6] [9] [] t93295 = true := by
  decide +kernel
def t93294 : CertTree := (.branch false t132974 [(2,t132975),(4,t132976)])
theorem t93294_ok : checkTreeNode 11 72 10 [2,1,0,4,0,9,8,6,5,7] [] [] t93294 = true := by
  dsimp only [t93294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132974_ok,t132975_ok,t132976_ok]
  decide +kernel
def t93293 : CertTree := (.branch false t132971 [(2,t132972),(5,t132973)])
theorem t93293_ok : checkTreeNode 11 72 10 [2,1,0,4,9,0,8,6,5,7] [] [] t93293 = true := by
  dsimp only [t93293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132971_ok,t132972_ok,t132973_ok]
  decide +kernel
def t93292 : CertTree := (.conflictDup 0 3 8 10)
theorem t93292_ok : checkTreeNode 11 72 10 [2,1,9,4,0,0,8,6,5,7] [] [] t93292 = true := by
  decide +kernel
def t93291 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93291_ok : checkTreeNode 11 72 10 [2,1,0,4,0,0,8,6,5,7] [9] [] t93291 = true := by
  decide +kernel
def t93290 : CertTree := (.branch false t132968 [(2,t132969),(4,t132970)])
theorem t93290_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,9,6,5,7] [] [] t93290 = true := by
  dsimp only [t93290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132968_ok,t132969_ok,t132970_ok]
  decide +kernel
def t93289 : CertTree := (.branch false t132965 [(2,t132966),(6,t132967)])
theorem t93289_ok : checkTreeNode 11 72 10 [2,1,0,4,9,8,0,6,5,7] [] [] t93289 = true := by
  dsimp only [t93289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132965_ok,t132966_ok,t132967_ok]
  decide +kernel
def t93288 : CertTree := (.conflictDup 0 3 8 10)
theorem t93288_ok : checkTreeNode 11 72 10 [2,1,9,4,0,8,0,6,5,7] [] [] t93288 = true := by
  decide +kernel
def t93287 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93287_ok : checkTreeNode 11 72 10 [2,1,0,4,0,8,0,6,5,7] [9] [] t93287 = true := by
  decide +kernel
def t93286 : CertTree := (.branch false t132962 [(2,t132963),(4,t132964)])
theorem t93286_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,9,6,5,8] [] [] t93286 = true := by
  dsimp only [t93286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132962_ok,t132963_ok,t132964_ok]
  decide +kernel
def t93285 : CertTree := (.conflictDup 3 5 8 10)
theorem t93285_ok : checkTreeNode 11 72 10 [2,1,0,4,9,7,0,6,5,8] [] [] t93285 = true := by
  decide +kernel
def t93284 : CertTree := (.conflictDup 2 4 8 10)
theorem t93284_ok : checkTreeNode 11 72 10 [2,1,9,4,0,7,0,6,5,8] [] [] t93284 = true := by
  decide +kernel
def t93283 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93283_ok : checkTreeNode 11 72 10 [2,1,0,4,0,7,0,6,5,8] [9] [] t93283 = true := by
  decide +kernel
def t93282 : CertTree := (.branch false t132959 [(2,t132960),(6,t132961)])
theorem t93282_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,6,5,9] [] [] t93282 = true := by
  dsimp only [t93282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132959_ok,t132960_ok,t132961_ok]
  decide +kernel
def t93281 : CertTree := (.conflictDup 4 6 6 8)
theorem t93281_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,9,6,5,0] [] [] t93281 = true := by
  decide +kernel
def t93280 : CertTree := (.conflictDup 0 3 3 5)
theorem t93280_ok : checkTreeNode 11 72 10 [2,1,9,4,8,7,0,6,5,0] [] [] t93280 = true := by
  decide +kernel
def t93279 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t93279_ok : checkTreeNode 11 72 10 [2,1,0,4,8,7,0,6,5,0] [9] [] t93279 = true := by
  decide +kernel
def t56534 : CertTree := (.branch false t93367 [(2,t93368),(5,t93369),(6,t93370)])
theorem t56534_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,8,7,5] [] [] t56534 = true := by
  dsimp only [t56534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93367_ok,t93368_ok,t93369_ok,t93370_ok]
  decide +kernel
def t56533 : CertTree := (.branch false t93363 [(2,t93364),(5,t93365),(7,t93366)])
theorem t56533_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,8,0,7,5] [] [] t56533 = true := by
  dsimp only [t56533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93363_ok,t93364_ok,t93365_ok,t93366_ok]
  decide +kernel
def t56532 : CertTree := (.branch false t93359 [(2,t93360),(6,t93361),(7,t93362)])
theorem t56532_ok : checkTreeNode 11 72 9 [2,1,0,4,6,8,0,0,7,5] [] [] t56532 = true := by
  dsimp only [t56532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93359_ok,t93360_ok,t93361_ok,t93362_ok]
  decide +kernel
def t56531 : CertTree := (.conflictDup 2 4 8 10)
theorem t56531_ok : checkTreeNode 11 72 9 [2,1,8,4,6,0,0,0,7,5] [] [] t56531 = true := by
  decide +kernel
def t56530 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t56530_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,0,7,5] [8] [] t56530 = true := by
  decide +kernel
def t56529 : CertTree := (.branch false t93355 [(2,t93356),(5,t93357),(6,t93358)])
theorem t56529_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,7,8,5] [] [] t56529 = true := by
  dsimp only [t56529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93355_ok,t93356_ok,t93357_ok,t93358_ok]
  decide +kernel
def t56528 : CertTree := (.branch false t93351 [(2,t93352),(5,t93353),(8,t93354)])
theorem t56528_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,8,7,0,5] [] [] t56528 = true := by
  dsimp only [t56528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93351_ok,t93352_ok,t93353_ok,t93354_ok]
  decide +kernel
def t56527 : CertTree := (.branch false t93347 [(2,t93348),(6,t93349),(8,t93350)])
theorem t56527_ok : checkTreeNode 11 72 9 [2,1,0,4,6,8,0,7,0,5] [] [] t56527 = true := by
  dsimp only [t56527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93347_ok,t93348_ok,t93349_ok,t93350_ok]
  decide +kernel
def t56526 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t56526_ok : checkTreeNode 11 72 9 [2,1,8,4,6,0,0,7,0,5] [] [] t56526 = true := by
  decide +kernel
def t56525 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56525_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,0,7,0,5] [8] [] t56525 = true := by
  decide +kernel
def t56524 : CertTree := (.branch false t93343 [(2,t93344),(5,t93345),(7,t93346)])
theorem t56524_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,7,0,8,5] [] [] t56524 = true := by
  dsimp only [t56524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93343_ok,t93344_ok,t93345_ok,t93346_ok]
  decide +kernel
def t56523 : CertTree := (.branch false t93339 [(2,t93340),(5,t93341),(8,t93342)])
theorem t56523_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,7,8,0,5] [] [] t56523 = true := by
  dsimp only [t56523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93339_ok,t93340_ok,t93341_ok,t93342_ok]
  decide +kernel
def t56522 : CertTree := (.branch false t93335 [(2,t93336),(7,t93337),(8,t93338)])
theorem t56522_ok : checkTreeNode 11 72 9 [2,1,0,4,6,8,7,0,0,5] [] [] t56522 = true := by
  dsimp only [t56522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93335_ok,t93336_ok,t93337_ok,t93338_ok]
  decide +kernel
def t56521 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t56521_ok : checkTreeNode 11 72 9 [2,1,8,4,6,0,7,0,0,5] [] [] t56521 = true := by
  decide +kernel
def t56520 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t56520_ok : checkTreeNode 11 72 9 [2,1,0,4,6,0,7,0,0,5] [8] [] t56520 = true := by
  decide +kernel
def t56519 : CertTree := (.conflictDup 4 6 8 10)
theorem t56519_ok : checkTreeNode 11 72 9 [2,1,0,4,6,7,0,0,8,5] [] [] t56519 = true := by
  decide +kernel
def t56518 : CertTree := (.branch false t93331 [(2,t93332),(6,t93333),(8,t93334)])
theorem t56518_ok : checkTreeNode 11 72 9 [2,1,0,4,6,7,0,8,0,5] [] [] t56518 = true := by
  dsimp only [t56518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93331_ok,t93332_ok,t93333_ok,t93334_ok]
  decide +kernel
def t56517 : CertTree := (.branch false t93327 [(2,t93328),(7,t93329),(8,t93330)])
theorem t56517_ok : checkTreeNode 11 72 9 [2,1,0,4,6,7,8,0,0,5] [] [] t56517 = true := by
  dsimp only [t56517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93327_ok,t93328_ok,t93329_ok,t93330_ok]
  decide +kernel
def t56516 : CertTree := (.conflictDup 1 4 4 6)
theorem t56516_ok : checkTreeNode 11 72 9 [2,1,8,4,6,7,0,0,0,5] [] [] t56516 = true := by
  decide +kernel
def t56515 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t56515_ok : checkTreeNode 11 72 9 [2,1,0,4,6,7,0,0,0,5] [8] [] t56515 = true := by
  decide +kernel
def t56514 : CertTree := (.branch false t93323 [(2,t93324),(4,t93325),(5,t93326)])
theorem t56514_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,8,7,5,6] [] [] t56514 = true := by
  dsimp only [t56514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93323_ok,t93324_ok,t93325_ok,t93326_ok]
  decide +kernel
def t56513 : CertTree := (.branch false t93319 [(2,t93320),(4,t93321),(6,t93322)])
theorem t56513_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,0,7,5,6] [] [] t56513 = true := by
  dsimp only [t56513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93319_ok,t93320_ok,t93321_ok,t93322_ok]
  decide +kernel
def t56512 : CertTree := (.conflictDup 3 5 7 9)
theorem t56512_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,0,7,5,6] [] [] t56512 = true := by
  decide +kernel
def t56511 : CertTree := (.conflictDup 0 3 8 10)
theorem t56511_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,0,7,5,6] [] [] t56511 = true := by
  decide +kernel
def t56510 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t56510_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,0,7,5,6] [8] [] t56510 = true := by
  decide +kernel
def t56509 : CertTree := (.branch false t93315 [(2,t93316),(4,t93317),(5,t93318)])
theorem t56509_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,8,5,6] [] [] t56509 = true := by
  dsimp only [t56509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93315_ok,t93316_ok,t93317_ok,t93318_ok]
  decide +kernel
def t56508 : CertTree := (.branch false t93311 [(2,t93312),(4,t93313),(7,t93314)])
theorem t56508_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,7,0,5,6] [] [] t56508 = true := by
  dsimp only [t56508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93311_ok,t93312_ok,t93313_ok,t93314_ok]
  decide +kernel
def t56507 : CertTree := (.branch false t93307 [(2,t93308),(5,t93309),(7,t93310)])
theorem t56507_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,7,0,5,6] [] [] t56507 = true := by
  dsimp only [t56507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93307_ok,t93308_ok,t93309_ok,t93310_ok]
  decide +kernel
def t56506 : CertTree := (.conflictDup 0 3 8 10)
theorem t56506_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,7,0,5,6] [] [] t56506 = true := by
  decide +kernel
def t56505 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t56505_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,0,5,6] [8] [] t56505 = true := by
  decide +kernel
def t56504 : CertTree := (.branch false t93303 [(2,t93304),(4,t93305),(6,t93306)])
theorem t56504_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,8,5,6] [] [] t56504 = true := by
  dsimp only [t56504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93303_ok,t93304_ok,t93305_ok,t93306_ok]
  decide +kernel
def t56503 : CertTree := (.branch false t93299 [(2,t93300),(4,t93301),(7,t93302)])
theorem t56503_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,8,0,5,6] [] [] t56503 = true := by
  dsimp only [t56503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93299_ok,t93300_ok,t93301_ok,t93302_ok]
  decide +kernel
def t56502 : CertTree := (.branch false t93295 [(2,t93296),(6,t93297),(7,t93298)])
theorem t56502_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,0,0,5,6] [] [] t56502 = true := by
  dsimp only [t56502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93295_ok,t93296_ok,t93297_ok,t93298_ok]
  decide +kernel
def t56501 : CertTree := (.conflictDup 0 3 8 10)
theorem t56501_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,0,0,5,6] [] [] t56501 = true := by
  decide +kernel
def t56500 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t56500_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,0,5,6] [8] [] t56500 = true := by
  decide +kernel
def t56499 : CertTree := (.branch false t93291 [(2,t93292),(4,t93293),(5,t93294)])
theorem t56499_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,8,6,5,7] [] [] t56499 = true := by
  dsimp only [t56499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93291_ok,t93292_ok,t93293_ok,t93294_ok]
  decide +kernel
def t56498 : CertTree := (.branch false t93287 [(2,t93288),(4,t93289),(6,t93290)])
theorem t56498_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,0,6,5,7] [] [] t56498 = true := by
  dsimp only [t56498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93287_ok,t93288_ok,t93289_ok,t93290_ok]
  decide +kernel
def t56497 : CertTree := (.conflictDup 3 5 8 10)
theorem t56497_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,0,6,5,7] [] [] t56497 = true := by
  decide +kernel
def t56496 : CertTree := (.conflictDup 2 4 8 10)
theorem t56496_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,0,6,5,7] [] [] t56496 = true := by
  decide +kernel
def t56495 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t56495_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,0,6,5,7] [8] [] t56495 = true := by
  decide +kernel
def t56494 : CertTree := (.conflictDup 6 8 8 10)
theorem t56494_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,6,5,8] [] [] t56494 = true := by
  decide +kernel
def t56493 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t56493_ok : checkTreeNode 11 72 9 [2,1,0,4,0,8,7,6,5,0] [] [] t56493 = true := by
  decide +kernel
def t56492 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t56492_ok : checkTreeNode 11 72 9 [2,1,0,4,8,0,7,6,5,0] [] [] t56492 = true := by
  decide +kernel
def t56491 : CertTree := (.conflictDup 0 3 7 9)
theorem t56491_ok : checkTreeNode 11 72 9 [2,1,8,4,0,0,7,6,5,0] [] [] t56491 = true := by
  decide +kernel
def t56490 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t56490_ok : checkTreeNode 11 72 9 [2,1,0,4,0,0,7,6,5,0] [8] [] t56490 = true := by
  decide +kernel
def t56489 : CertTree := (.branch false t93283 [(2,t93284),(4,t93285),(6,t93286)])
theorem t56489_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,6,5,8] [] [] t56489 = true := by
  dsimp only [t56489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93283_ok,t93284_ok,t93285_ok,t93286_ok]
  decide +kernel
def t56488 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t56488_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,8,6,5,0] [] [] t56488 = true := by
  decide +kernel
def t56487 : CertTree := (.branch false t93279 [(2,t93280),(6,t93281),(9,t93282)])
theorem t56487_ok : checkTreeNode 11 72 9 [2,1,0,4,8,7,0,6,5,0] [] [] t56487 = true := by
  dsimp only [t56487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93279_ok,t93280_ok,t93281_ok,t93282_ok]
  decide +kernel
def t56486 : CertTree := (.conflictDup 0 3 7 9)
theorem t56486_ok : checkTreeNode 11 72 9 [2,1,8,4,0,7,0,6,5,0] [] [] t56486 = true := by
  decide +kernel
def t56485 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t56485_ok : checkTreeNode 11 72 9 [2,1,0,4,0,7,0,6,5,0] [8] [] t56485 = true := by
  decide +kernel
def t29099 : CertTree := (.branch false t56530 [(2,t56531),(5,t56532),(6,t56533),(7,t56534)])
theorem t29099_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,0,0,7,5] [] [] t29099 = true := by
  dsimp only [t29099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56530_ok,t56531_ok,t56532_ok,t56533_ok,t56534_ok]
  decide +kernel
def t29098 : CertTree := (.branch false t56525 [(2,t56526),(5,t56527),(6,t56528),(8,t56529)])
theorem t29098_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,0,7,0,5] [] [] t29098 = true := by
  dsimp only [t29098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56525_ok,t56526_ok,t56527_ok,t56528_ok,t56529_ok]
  decide +kernel
def t29097 : CertTree := (.branch false t56520 [(2,t56521),(5,t56522),(7,t56523),(8,t56524)])
theorem t29097_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,7,0,0,5] [] [] t29097 = true := by
  dsimp only [t29097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56520_ok,t56521_ok,t56522_ok,t56523_ok,t56524_ok]
  decide +kernel
def t29096 : CertTree := (.branch false t56515 [(2,t56516),(6,t56517),(7,t56518),(8,t56519)])
theorem t29096_ok : checkTreeNode 11 72 8 [2,1,0,4,6,7,0,0,0,5] [] [] t29096 = true := by
  dsimp only [t29096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56515_ok,t56516_ok,t56517_ok,t56518_ok,t56519_ok]
  decide +kernel
def t29095 : CertTree := (.conflictDup 0 3 3 5)
theorem t29095_ok : checkTreeNode 11 72 8 [2,1,7,4,6,0,0,0,0,5] [] [] t29095 = true := by
  decide +kernel
def t29094 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t29094_ok : checkTreeNode 11 72 8 [2,1,0,4,6,0,0,0,0,5] [7] [] t29094 = true := by
  decide +kernel
def t29093 : CertTree := (.branch false t56510 [(2,t56511),(4,t56512),(5,t56513),(6,t56514)])
theorem t29093_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,7,5,6] [] [] t29093 = true := by
  dsimp only [t29093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56510_ok,t56511_ok,t56512_ok,t56513_ok,t56514_ok]
  decide +kernel
def t29092 : CertTree := (.branch false t56505 [(2,t56506),(4,t56507),(5,t56508),(7,t56509)])
theorem t29092_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,7,0,5,6] [] [] t29092 = true := by
  dsimp only [t29092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56505_ok,t56506_ok,t56507_ok,t56508_ok,t56509_ok]
  decide +kernel
def t29091 : CertTree := (.branch false t56500 [(2,t56501),(4,t56502),(6,t56503),(7,t56504)])
theorem t29091_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,0,0,5,6] [] [] t29091 = true := by
  dsimp only [t29091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56500_ok,t56501_ok,t56502_ok,t56503_ok,t56504_ok]
  decide +kernel
def t29090 : CertTree := (.conflictDup 3 5 8 10)
theorem t29090_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,0,0,5,6] [] [] t29090 = true := by
  decide +kernel
def t29089 : CertTree := (.conflictDup 2 4 8 10)
theorem t29089_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,0,0,5,6] [] [] t29089 = true := by
  decide +kernel
def t29088 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t29088_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,0,5,6] [7] [] t29088 = true := by
  decide +kernel
def t29087 : CertTree := (.branch false t56495 [(2,t56496),(4,t56497),(5,t56498),(6,t56499)])
theorem t29087_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,6,5,7] [] [] t29087 = true := by
  dsimp only [t29087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56495_ok,t56496_ok,t56497_ok,t56498_ok,t56499_ok]
  decide +kernel
def t29086 : CertTree := (.branch false t56490 [(2,t56491),(4,t56492),(5,t56493),(9,t56494)])
theorem t29086_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,7,6,5,0] [] [] t29086 = true := by
  dsimp only [t29086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56490_ok,t56491_ok,t56492_ok,t56493_ok,t56494_ok]
  decide +kernel
def t29085 : CertTree := (.branch false t56485 [(2,t56486),(4,t56487),(6,t56488),(9,t56489)])
theorem t29085_ok : checkTreeNode 11 72 8 [2,1,0,4,0,7,0,6,5,0] [] [] t29085 = true := by
  dsimp only [t29085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56485_ok,t56486_ok,t56487_ok,t56488_ok,t56489_ok]
  decide +kernel
def t29084 : CertTree := (.conflictDup 3 5 7 9)
theorem t29084_ok : checkTreeNode 11 72 8 [2,1,0,4,7,0,0,6,5,0] [] [] t29084 = true := by
  decide +kernel
def t29083 : CertTree := (.conflictDup 2 4 7 9)
theorem t29083_ok : checkTreeNode 11 72 8 [2,1,7,4,0,0,0,6,5,0] [] [] t29083 = true := by
  decide +kernel
def t29082 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t29082_ok : checkTreeNode 11 72 8 [2,1,0,4,0,0,0,6,5,0] [7] [] t29082 = true := by
  decide +kernel
def t12125 : CertTree := (.branch false t29094 [(2,t29095),(5,t29096),(6,t29097),(7,t29098),(8,t29099)])
theorem t12125_ok : checkTreeNode 11 72 7 [2,1,0,4,6,0,0,0,0,5] [] [] t12125 = true := by
  dsimp only [t12125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29094_ok,t29095_ok,t29096_ok,t29097_ok,t29098_ok,t29099_ok]
  decide +kernel
def t12124 : CertTree := (.dual 1 [(1,p 0x2279a294a)] [])
theorem t12124_ok : checkTreeNode 11 72 7 [2,1,6,4,0,0,0,0,0,5] [] [] t12124 = true := by
  decide +kernel
def t12123 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t12123_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,0,0,0,5] [6] [] t12123 = true := by
  decide +kernel
def t12122 : CertTree := (.branch false t29088 [(2,t29089),(4,t29090),(5,t29091),(6,t29092),(7,t29093)])
theorem t12122_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,0,0,5,6] [] [] t12122 = true := by
  dsimp only [t12122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29088_ok,t29089_ok,t29090_ok,t29091_ok,t29092_ok,t29093_ok]
  decide +kernel
def t12121 : CertTree := (.branch false t29082 [(2,t29083),(4,t29084),(5,t29085),(6,t29086),(9,t29087)])
theorem t12121_ok : checkTreeNode 11 72 7 [2,1,0,4,0,0,0,6,5,0] [] [] t12121 = true := by
  dsimp only [t12121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29082_ok,t29083_ok,t29084_ok,t29085_ok,t29086_ok,t29087_ok]
  decide +kernel
end Pure11L72
