import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225547 : CertTree := (.conflictDup 4 7 7 10)
theorem t225547_ok : checkTreeNode 11 72 15 [3,8,2,0,1,6,14,12,5,4] [] [] t225547 = true := by
  decide +kernel
def t225546 : CertTree := (.conflictDup 3 6 7 10)
theorem t225546_ok : checkTreeNode 11 72 15 [3,8,2,14,1,6,0,12,5,4] [] [] t225546 = true := by
  decide +kernel
def t225545 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t225545_ok : checkTreeNode 11 72 15 [3,8,2,0,1,6,0,12,5,4] [14] [] t225545 = true := by
  decide +kernel
def t225544 : CertTree := (.conflictDup 4 7 7 9)
theorem t225544_ok : checkTreeNode 11 72 15 [3,8,2,0,1,6,12,14,5,4] [] [] t225544 = true := by
  decide +kernel
def t225543 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225543_ok : checkTreeNode 11 72 15 [3,8,2,14,1,6,12,0,5,4] [] [] t225543 = true := by
  decide +kernel
def t225542 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t225542_ok : checkTreeNode 11 72 15 [3,8,2,0,1,6,12,0,5,4] [14] [] t225542 = true := by
  decide +kernel
def t219731 : CertTree := (.branch false t225545 [(3,t225546),(6,t225547)])
theorem t219731_ok : checkTreeNode 11 72 14 [3,8,2,0,1,6,0,12,5,4] [] [] t219731 = true := by
  dsimp only [t219731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225545_ok,t225546_ok,t225547_ok]
  decide +kernel
def t219730 : CertTree := (.branch false t225542 [(3,t225543),(7,t225544)])
theorem t219730_ok : checkTreeNode 11 72 14 [3,8,2,0,1,6,12,0,5,4] [] [] t219730 = true := by
  dsimp only [t219730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225542_ok,t225543_ok,t225544_ok]
  decide +kernel
def t219729 : CertTree := (.conflictDup 4 6 8 10)
theorem t219729_ok : checkTreeNode 11 72 14 [3,6,2,0,1,13,7,5,10,4] [] [] t219729 = true := by
  decide +kernel
def t219728 : CertTree := (.conflictDup 3 5 8 10)
theorem t219728_ok : checkTreeNode 11 72 14 [3,6,2,13,1,0,7,5,10,4] [] [] t219728 = true := by
  decide +kernel
def t219727 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219727_ok : checkTreeNode 11 72 14 [3,6,2,0,1,0,7,5,10,4] [13] [] t219727 = true := by
  decide +kernel
def t219726 : CertTree := (.conflictDup 4 6 8 10)
theorem t219726_ok : checkTreeNode 11 72 14 [3,6,2,0,1,13,5,7,10,4] [] [] t219726 = true := by
  decide +kernel
def t219725 : CertTree := (.conflictDup 3 5 8 10)
theorem t219725_ok : checkTreeNode 11 72 14 [3,6,2,13,1,0,5,7,10,4] [] [] t219725 = true := by
  decide +kernel
def t219724 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219724_ok : checkTreeNode 11 72 14 [3,6,2,0,1,0,5,7,10,4] [13] [] t219724 = true := by
  decide +kernel
def t206673 : CertTree := (.advance 0 3 t219731)
theorem t206673_ok : checkTreeNode 11 72 13 [3,8,2,0,1,6,0,12,5,4] [] [] t206673 = true := by
  dsimp only [t206673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219731_ok]
  decide +kernel
def t206672 : CertTree := (.advance 0 3 t219730)
theorem t206672_ok : checkTreeNode 11 72 13 [3,8,2,0,1,6,12,0,5,4] [] [] t206672 = true := by
  dsimp only [t206672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219730_ok]
  decide +kernel
def t206671 : CertTree := (.conflictDup 0 3 3 5)
theorem t206671_ok : checkTreeNode 11 72 13 [3,8,2,12,1,6,0,0,5,4] [] [] t206671 = true := by
  decide +kernel
def t206670 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t206670_ok : checkTreeNode 11 72 13 [3,8,2,0,1,6,0,0,5,4] [12] [] t206670 = true := by
  decide +kernel
def t206669 : CertTree := (.branch false t219727 [(3,t219728),(5,t219729)])
theorem t206669_ok : checkTreeNode 11 72 13 [3,6,2,0,1,0,7,5,10,4] [] [] t206669 = true := by
  dsimp only [t206669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219727_ok,t219728_ok,t219729_ok]
  decide +kernel
def t206668 : CertTree := (.branch false t219724 [(3,t219725),(5,t219726)])
theorem t206668_ok : checkTreeNode 11 72 13 [3,6,2,0,1,0,5,7,10,4] [] [] t206668 = true := by
  dsimp only [t206668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219724_ok,t219725_ok,t219726_ok]
  decide +kernel
def t206667 : CertTree := (.conflictDup 4 6 8 10)
theorem t206667_ok : checkTreeNode 11 72 13 [3,5,2,0,1,12,11,6,9,4] [] [] t206667 = true := by
  decide +kernel
def t206666 : CertTree := (.conflictDup 3 5 8 10)
theorem t206666_ok : checkTreeNode 11 72 13 [3,5,2,12,1,0,11,6,9,4] [] [] t206666 = true := by
  decide +kernel
def t206665 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206665_ok : checkTreeNode 11 72 13 [3,5,2,0,1,0,11,6,9,4] [12] [] t206665 = true := by
  decide +kernel
def t206664 : CertTree := (.conflictDup 4 6 8 10)
theorem t206664_ok : checkTreeNode 11 72 13 [3,5,2,0,1,12,6,11,9,4] [] [] t206664 = true := by
  decide +kernel
def t206663 : CertTree := (.conflictDup 3 5 8 10)
theorem t206663_ok : checkTreeNode 11 72 13 [3,5,2,12,1,0,6,11,9,4] [] [] t206663 = true := by
  decide +kernel
def t206662 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206662_ok : checkTreeNode 11 72 13 [3,5,2,0,1,0,6,11,9,4] [12] [] t206662 = true := by
  decide +kernel
def t182025 : CertTree := (.branch false t206670 [(3,t206671),(6,t206672),(7,t206673)])
theorem t182025_ok : checkTreeNode 11 72 12 [3,8,2,0,1,6,0,0,5,4] [] [] t182025 = true := by
  dsimp only [t182025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206670_ok,t206671_ok,t206672_ok,t206673_ok]
  decide +kernel
def t182024 : CertTree := (.advance 6 8 t206669)
theorem t182024_ok : checkTreeNode 11 72 12 [3,6,2,0,1,0,7,5,10,4] [] [] t182024 = true := by
  dsimp only [t182024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206669_ok]
  decide +kernel
def t182023 : CertTree := (.advance 6 8 t206668)
theorem t182023_ok : checkTreeNode 11 72 12 [3,6,2,0,1,0,5,7,10,4] [] [] t182023 = true := by
  dsimp only [t182023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206668_ok]
  decide +kernel
def t182022 : CertTree := (.branch false t206665 [(3,t206666),(5,t206667)])
theorem t182022_ok : checkTreeNode 11 72 12 [3,5,2,0,1,0,11,6,9,4] [] [] t182022 = true := by
  dsimp only [t182022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206665_ok,t206666_ok,t206667_ok]
  decide +kernel
def t182021 : CertTree := (.dual 4 [(1,p 0x20e7162906),(2,p 0x39ce)] [])
theorem t182021_ok : checkTreeNode 11 72 12 [3,5,2,0,1,11,0,6,9,4] [] [] t182021 = true := by
  decide +kernel
def t182020 : CertTree := (.conflictDup 2 4 8 10)
theorem t182020_ok : checkTreeNode 11 72 12 [3,5,2,11,1,0,0,6,9,4] [] [] t182020 = true := by
  decide +kernel
def t182019 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t182019_ok : checkTreeNode 11 72 12 [3,5,2,0,1,0,0,6,9,4] [11] [] t182019 = true := by
  decide +kernel
def t182018 : CertTree := (.conflictDup 6 8 8 10)
theorem t182018_ok : checkTreeNode 11 72 12 [3,5,2,0,1,0,9,6,11,4] [] [] t182018 = true := by
  decide +kernel
def t182017 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t182017_ok : checkTreeNode 11 72 12 [3,5,2,0,1,11,9,6,0,4] [] [] t182017 = true := by
  decide +kernel
def t182016 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t182016_ok : checkTreeNode 11 72 12 [3,5,2,11,1,0,9,6,0,4] [] [] t182016 = true := by
  decide +kernel
def t182015 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t182015_ok : checkTreeNode 11 72 12 [3,5,2,0,1,0,9,6,0,4] [11] [] t182015 = true := by
  decide +kernel
def t182014 : CertTree := (.branch false t206662 [(3,t206663),(5,t206664)])
theorem t182014_ok : checkTreeNode 11 72 12 [3,5,2,0,1,0,6,11,9,4] [] [] t182014 = true := by
  dsimp only [t182014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206662_ok,t206663_ok,t206664_ok]
  decide +kernel
def t182013 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t182013_ok : checkTreeNode 11 72 12 [3,5,2,0,1,11,6,0,9,4] [] [] t182013 = true := by
  decide +kernel
def t182012 : CertTree := (.conflictDup 2 4 8 10)
theorem t182012_ok : checkTreeNode 11 72 12 [3,5,2,11,1,0,6,0,9,4] [] [] t182012 = true := by
  decide +kernel
def t182011 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182011_ok : checkTreeNode 11 72 12 [3,5,2,0,1,0,6,0,9,4] [11] [] t182011 = true := by
  decide +kernel
def t182010 : CertTree := (.conflictDup 6 8 8 10)
theorem t182010_ok : checkTreeNode 11 72 12 [3,5,2,0,1,0,6,9,11,4] [] [] t182010 = true := by
  decide +kernel
def t182009 : CertTree := (.dual 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] [])
theorem t182009_ok : checkTreeNode 11 72 12 [3,5,2,0,1,11,6,9,0,4] [] [] t182009 = true := by
  decide +kernel
def t182008 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t182008_ok : checkTreeNode 11 72 12 [3,5,2,11,1,0,6,9,0,4] [] [] t182008 = true := by
  decide +kernel
def t182007 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t182007_ok : checkTreeNode 11 72 12 [3,5,2,0,1,0,6,9,0,4] [11] [] t182007 = true := by
  decide +kernel
def t148716 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t148716_ok : checkTreeNode 11 72 11 [3,0,2,0,1,7,10,6,5,4] [] [] t148716 = true := by
  decide +kernel
def t148715 : CertTree := (.conflictDup 3 5 7 9)
theorem t148715_ok : checkTreeNode 11 72 11 [3,0,2,10,1,7,0,6,5,4] [] [] t148715 = true := by
  decide +kernel
def t148714 : CertTree := (.conflictDup 0 3 7 10)
theorem t148714_ok : checkTreeNode 11 72 11 [3,10,2,0,1,7,0,6,5,4] [] [] t148714 = true := by
  decide +kernel
def t148713 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148713_ok : checkTreeNode 11 72 11 [3,0,2,0,1,7,0,6,5,4] [10] [] t148713 = true := by
  decide +kernel
def t148712 : CertTree := (.dual 7 [(1,p 0xf18830e1882)] [])
theorem t148712_ok : checkTreeNode 11 72 11 [3,0,2,0,1,7,6,10,5,4] [] [] t148712 = true := by
  decide +kernel
def t148711 : CertTree := (.conflictDup 2 5 5 7)
theorem t148711_ok : checkTreeNode 11 72 11 [3,0,2,10,1,7,6,0,5,4] [] [] t148711 = true := by
  decide +kernel
def t148710 : CertTree := (.conflictDup 0 2 5 7)
theorem t148710_ok : checkTreeNode 11 72 11 [3,10,2,0,1,7,6,0,5,4] [] [] t148710 = true := by
  decide +kernel
def t148709 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148709_ok : checkTreeNode 11 72 11 [3,0,2,0,1,7,6,0,5,4] [10] [] t148709 = true := by
  decide +kernel
def t148708 : CertTree := (.conflictDup 4 7 7 10)
theorem t148708_ok : checkTreeNode 11 72 11 [3,0,2,0,1,6,10,8,5,4] [] [] t148708 = true := by
  decide +kernel
def t148707 : CertTree := (.conflictDup 3 6 7 10)
theorem t148707_ok : checkTreeNode 11 72 11 [3,0,2,10,1,6,0,8,5,4] [] [] t148707 = true := by
  decide +kernel
def t148706 : CertTree := (.conflictDup 0 2 7 9)
theorem t148706_ok : checkTreeNode 11 72 11 [3,10,2,0,1,6,0,8,5,4] [] [] t148706 = true := by
  decide +kernel
def t148705 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148705_ok : checkTreeNode 11 72 11 [3,0,2,0,1,6,0,8,5,4] [10] [] t148705 = true := by
  decide +kernel
def t148704 : CertTree := (.conflictDup 4 7 7 9)
theorem t148704_ok : checkTreeNode 11 72 11 [3,0,2,0,1,6,8,10,5,4] [] [] t148704 = true := by
  decide +kernel
def t148703 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t148703_ok : checkTreeNode 11 72 11 [3,0,2,10,1,6,8,0,5,4] [] [] t148703 = true := by
  decide +kernel
def t148702 : CertTree := (.conflictDup 0 3 4 7)
theorem t148702_ok : checkTreeNode 11 72 11 [3,10,2,0,1,6,8,0,5,4] [] [] t148702 = true := by
  decide +kernel
def t148701 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148701_ok : checkTreeNode 11 72 11 [3,0,2,0,1,6,8,0,5,4] [10] [] t148701 = true := by
  decide +kernel
def t148700 : CertTree := (.advance 0 2 t182025)
theorem t148700_ok : checkTreeNode 11 72 11 [3,8,2,0,1,6,0,0,5,4] [] [] t148700 = true := by
  dsimp only [t148700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182025_ok]
  decide +kernel
def t148699 : CertTree := (.advance 0 3 t182024)
theorem t148699_ok : checkTreeNode 11 72 11 [3,6,2,0,1,0,7,5,10,4] [] [] t148699 = true := by
  dsimp only [t148699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182024_ok]
  decide +kernel
def t148698 : CertTree := (.conflictDup 0 3 4 6)
theorem t148698_ok : checkTreeNode 11 72 11 [3,6,2,0,1,10,7,5,0,4] [] [] t148698 = true := by
  decide +kernel
def t148697 : CertTree := (.conflictDup 2 4 6 8)
theorem t148697_ok : checkTreeNode 11 72 11 [3,6,2,10,1,0,7,5,0,4] [] [] t148697 = true := by
  decide +kernel
def t148696 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148696_ok : checkTreeNode 11 72 11 [3,6,2,0,1,0,7,5,0,4] [10] [] t148696 = true := by
  decide +kernel
def t148695 : CertTree := (.advance 0 3 t182023)
theorem t148695_ok : checkTreeNode 11 72 11 [3,6,2,0,1,0,5,7,10,4] [] [] t148695 = true := by
  dsimp only [t148695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182023_ok]
  decide +kernel
def t148694 : CertTree := (.conflictDup 0 3 4 6)
theorem t148694_ok : checkTreeNode 11 72 11 [3,6,2,0,1,10,5,7,0,4] [] [] t148694 = true := by
  decide +kernel
def t148693 : CertTree := (.conflictDup 2 4 6 8)
theorem t148693_ok : checkTreeNode 11 72 11 [3,6,2,10,1,0,5,7,0,4] [] [] t148693 = true := by
  decide +kernel
def t148692 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148692_ok : checkTreeNode 11 72 11 [3,6,2,0,1,0,5,7,0,4] [10] [] t148692 = true := by
  decide +kernel
def t148691 : CertTree := (.branch false t182019 [(3,t182020),(5,t182021),(6,t182022)])
theorem t148691_ok : checkTreeNode 11 72 11 [3,5,2,0,1,0,0,6,9,4] [] [] t148691 = true := by
  dsimp only [t148691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182019_ok,t182020_ok,t182021_ok,t182022_ok]
  decide +kernel
def t148690 : CertTree := (.branch false t182015 [(3,t182016),(5,t182017),(8,t182018)])
theorem t148690_ok : checkTreeNode 11 72 11 [3,5,2,0,1,0,9,6,0,4] [] [] t148690 = true := by
  dsimp only [t148690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182015_ok,t182016_ok,t182017_ok,t182018_ok]
  decide +kernel
def t148689 : CertTree := (.branch false t182011 [(3,t182012),(5,t182013),(7,t182014)])
theorem t148689_ok : checkTreeNode 11 72 11 [3,5,2,0,1,0,6,0,9,4] [] [] t148689 = true := by
  dsimp only [t148689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182011_ok,t182012_ok,t182013_ok,t182014_ok]
  decide +kernel
def t148688 : CertTree := (.branch false t182007 [(3,t182008),(5,t182009),(8,t182010)])
theorem t148688_ok : checkTreeNode 11 72 11 [3,5,2,0,1,0,6,9,0,4] [] [] t148688 = true := by
  dsimp only [t148688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182007_ok,t182008_ok,t182009_ok,t182010_ok]
  decide +kernel
def t109387 : CertTree := (.branch false t148713 [(1,t148714),(3,t148715),(6,t148716)])
theorem t109387_ok : checkTreeNode 11 72 10 [3,0,2,0,1,7,0,6,5,4] [] [] t109387 = true := by
  dsimp only [t109387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148713_ok,t148714_ok,t148715_ok,t148716_ok]
  decide +kernel
def t109386 : CertTree := (.branch false t148709 [(1,t148710),(3,t148711),(7,t148712)])
theorem t109386_ok : checkTreeNode 11 72 10 [3,0,2,0,1,7,6,0,5,4] [] [] t109386 = true := by
  dsimp only [t109386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148709_ok,t148710_ok,t148711_ok,t148712_ok]
  decide +kernel
def t109385 : CertTree := (.branch false t148705 [(1,t148706),(3,t148707),(6,t148708)])
theorem t109385_ok : checkTreeNode 11 72 10 [3,0,2,0,1,6,0,8,5,4] [] [] t109385 = true := by
  dsimp only [t109385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148705_ok,t148706_ok,t148707_ok,t148708_ok]
  decide +kernel
def t109384 : CertTree := (.branch false t148701 [(1,t148702),(3,t148703),(7,t148704)])
theorem t109384_ok : checkTreeNode 11 72 10 [3,0,2,0,1,6,8,0,5,4] [] [] t109384 = true := by
  dsimp only [t109384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148701_ok,t148702_ok,t148703_ok,t148704_ok]
  decide +kernel
def t109383 : CertTree := (.advance 1 3 t148700)
theorem t109383_ok : checkTreeNode 11 72 10 [3,8,2,0,1,6,0,0,5,4] [] [] t109383 = true := by
  dsimp only [t109383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148700_ok]
  decide +kernel
def t109382 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t109382_ok : checkTreeNode 11 72 10 [3,0,2,0,1,7,9,5,6,4] [] [] t109382 = true := by
  decide +kernel
def t109381 : CertTree := (.conflictDup 3 5 8 10)
theorem t109381_ok : checkTreeNode 11 72 10 [3,0,2,9,1,7,0,5,6,4] [] [] t109381 = true := by
  decide +kernel
def t109380 : CertTree := (.conflictDup 1 3 7 9)
theorem t109380_ok : checkTreeNode 11 72 10 [3,9,2,0,1,7,0,5,6,4] [] [] t109380 = true := by
  decide +kernel
def t109379 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109379_ok : checkTreeNode 11 72 10 [3,0,2,0,1,7,0,5,6,4] [9] [] t109379 = true := by
  decide +kernel
def t109378 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t109378_ok : checkTreeNode 11 72 10 [3,0,2,0,1,6,9,5,8,4] [] [] t109378 = true := by
  decide +kernel
def t109377 : CertTree := (.conflictDup 2 5 8 10)
theorem t109377_ok : checkTreeNode 11 72 10 [3,0,2,9,1,6,0,5,8,4] [] [] t109377 = true := by
  decide +kernel
def t109376 : CertTree := (.conflictDup 0 2 8 10)
theorem t109376_ok : checkTreeNode 11 72 10 [3,9,2,0,1,6,0,5,8,4] [] [] t109376 = true := by
  decide +kernel
def t109375 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109375_ok : checkTreeNode 11 72 10 [3,0,2,0,1,6,0,5,8,4] [9] [] t109375 = true := by
  decide +kernel
def t109374 : CertTree := (.conflictDup 0 3 8 10)
theorem t109374_ok : checkTreeNode 11 72 10 [3,8,2,0,1,6,0,5,9,4] [] [] t109374 = true := by
  decide +kernel
def t109373 : CertTree := (.dual 10001 [(1667,p 0x1529281a2906),(833,p 0x54a4a02908)] [])
theorem t109373_ok : checkTreeNode 11 72 10 [3,8,2,0,1,6,9,5,0,4] [] [] t109373 = true := by
  decide +kernel
def t109372 : CertTree := (.conflictDup 1 3 3 5)
theorem t109372_ok : checkTreeNode 11 72 10 [3,8,2,9,1,6,0,5,0,4] [] [] t109372 = true := by
  decide +kernel
def t109371 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109371_ok : checkTreeNode 11 72 10 [3,8,2,0,1,6,0,5,0,4] [9] [] t109371 = true := by
  decide +kernel
def t109370 : CertTree := (.branch false t148696 [(3,t148697),(5,t148698),(8,t148699)])
theorem t109370_ok : checkTreeNode 11 72 10 [3,6,2,0,1,0,7,5,0,4] [] [] t109370 = true := by
  dsimp only [t109370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148696_ok,t148697_ok,t148698_ok,t148699_ok]
  decide +kernel
def t109369 : CertTree := (.branch false t148692 [(3,t148693),(5,t148694),(8,t148695)])
theorem t109369_ok : checkTreeNode 11 72 10 [3,6,2,0,1,0,5,7,0,4] [] [] t109369 = true := by
  dsimp only [t109369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148692_ok,t148693_ok,t148694_ok,t148695_ok]
  decide +kernel
def t109368 : CertTree := (.conflictDup 4 7 7 9)
theorem t109368_ok : checkTreeNode 11 72 10 [3,0,2,0,1,5,9,8,7,4] [] [] t109368 = true := by
  decide +kernel
def t109367 : CertTree := (.conflictDup 2 4 8 10)
theorem t109367_ok : checkTreeNode 11 72 10 [3,0,2,9,1,5,0,8,7,4] [] [] t109367 = true := by
  decide +kernel
def t109366 : CertTree := (.conflictDup 1 3 8 10)
theorem t109366_ok : checkTreeNode 11 72 10 [3,9,2,0,1,5,0,8,7,4] [] [] t109366 = true := by
  decide +kernel
def t109365 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109365_ok : checkTreeNode 11 72 10 [3,0,2,0,1,5,0,8,7,4] [9] [] t109365 = true := by
  decide +kernel
def t109364 : CertTree := (.conflictDup 4 7 7 9)
theorem t109364_ok : checkTreeNode 11 72 10 [3,0,2,0,1,5,9,7,8,4] [] [] t109364 = true := by
  decide +kernel
def t109363 : CertTree := (.conflictDup 2 5 8 10)
theorem t109363_ok : checkTreeNode 11 72 10 [3,0,2,9,1,5,0,7,8,4] [] [] t109363 = true := by
  decide +kernel
def t109362 : CertTree := (.conflictDup 0 2 8 10)
theorem t109362_ok : checkTreeNode 11 72 10 [3,9,2,0,1,5,0,7,8,4] [] [] t109362 = true := by
  decide +kernel
def t109361 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109361_ok : checkTreeNode 11 72 10 [3,0,2,0,1,5,0,7,8,4] [9] [] t109361 = true := by
  decide +kernel
def t109360 : CertTree := (.conflictDup 0 3 8 10)
theorem t109360_ok : checkTreeNode 11 72 10 [3,8,2,0,1,5,0,7,9,4] [] [] t109360 = true := by
  decide +kernel
def t109359 : CertTree := (.dual 10001 [(1667,p 0x1529281a2906),(833,p 0x54a4a02908)] [])
theorem t109359_ok : checkTreeNode 11 72 10 [3,8,2,0,1,5,9,7,0,4] [] [] t109359 = true := by
  decide +kernel
def t109358 : CertTree := (.conflictDup 1 3 3 5)
theorem t109358_ok : checkTreeNode 11 72 10 [3,8,2,9,1,5,0,7,0,4] [] [] t109358 = true := by
  decide +kernel
def t109357 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109357_ok : checkTreeNode 11 72 10 [3,8,2,0,1,5,0,7,0,4] [9] [] t109357 = true := by
  decide +kernel
def t109356 : CertTree := (.advance 0 3 t148691)
theorem t109356_ok : checkTreeNode 11 72 10 [3,5,2,0,1,0,0,6,9,4] [] [] t109356 = true := by
  dsimp only [t109356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148691_ok]
  decide +kernel
def t109355 : CertTree := (.advance 0 3 t148690)
theorem t109355_ok : checkTreeNode 11 72 10 [3,5,2,0,1,0,9,6,0,4] [] [] t109355 = true := by
  dsimp only [t109355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148690_ok]
  decide +kernel
def t109354 : CertTree := (.conflictDup 0 3 4 6)
theorem t109354_ok : checkTreeNode 11 72 10 [3,5,2,0,1,9,0,6,0,4] [] [] t109354 = true := by
  decide +kernel
def t109353 : CertTree := (.conflictDup 0 3 3 5)
theorem t109353_ok : checkTreeNode 11 72 10 [3,5,2,9,1,0,0,6,0,4] [] [] t109353 = true := by
  decide +kernel
def t109352 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t109352_ok : checkTreeNode 11 72 10 [3,5,2,0,1,0,0,6,0,4] [9] [] t109352 = true := by
  decide +kernel
def t109351 : CertTree := (.advance 0 3 t148689)
theorem t109351_ok : checkTreeNode 11 72 10 [3,5,2,0,1,0,6,0,9,4] [] [] t109351 = true := by
  dsimp only [t109351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148689_ok]
  decide +kernel
def t109350 : CertTree := (.advance 0 3 t148688)
theorem t109350_ok : checkTreeNode 11 72 10 [3,5,2,0,1,0,6,9,0,4] [] [] t109350 = true := by
  dsimp only [t109350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148688_ok]
  decide +kernel
def t109349 : CertTree := (.conflictDup 0 3 4 6)
theorem t109349_ok : checkTreeNode 11 72 10 [3,5,2,0,1,9,6,0,0,4] [] [] t109349 = true := by
  decide +kernel
def t109348 : CertTree := (.conflictDup 0 3 3 5)
theorem t109348_ok : checkTreeNode 11 72 10 [3,5,2,9,1,0,6,0,0,4] [] [] t109348 = true := by
  decide +kernel
def t109347 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t109347_ok : checkTreeNode 11 72 10 [3,5,2,0,1,0,6,0,0,4] [9] [] t109347 = true := by
  decide +kernel
def t69744 : CertTree := (.advance 8 10 t109387)
theorem t69744_ok : checkTreeNode 11 72 9 [3,0,2,0,1,7,0,6,5,4] [] [] t69744 = true := by
  dsimp only [t69744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109387_ok]
  decide +kernel
def t69743 : CertTree := (.advance 8 10 t109386)
theorem t69743_ok : checkTreeNode 11 72 9 [3,0,2,0,1,7,6,0,5,4] [] [] t69743 = true := by
  dsimp only [t69743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109386_ok]
  decide +kernel
def t69742 : CertTree := (.advance 8 10 t109385)
theorem t69742_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,0,8,5,4] [] [] t69742 = true := by
  dsimp only [t69742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109385_ok]
  decide +kernel
def t69741 : CertTree := (.advance 8 10 t109384)
theorem t69741_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,8,0,5,4] [] [] t69741 = true := by
  dsimp only [t69741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109384_ok]
  decide +kernel
def t69740 : CertTree := (.conflictDup 3 5 8 10)
theorem t69740_ok : checkTreeNode 11 72 9 [3,0,2,8,1,6,0,0,5,4] [] [] t69740 = true := by
  decide +kernel
def t69739 : CertTree := (.advance 8 10 t109383)
theorem t69739_ok : checkTreeNode 11 72 9 [3,8,2,0,1,6,0,0,5,4] [] [] t69739 = true := by
  dsimp only [t69739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109383_ok]
  decide +kernel
def t69738 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t69738_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,0,0,5,4] [8] [] t69738 = true := by
  decide +kernel
def t69737 : CertTree := (.branch false t109379 [(1,t109380),(3,t109381),(6,t109382)])
theorem t69737_ok : checkTreeNode 11 72 9 [3,0,2,0,1,7,0,5,6,4] [] [] t69737 = true := by
  dsimp only [t69737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109379_ok,t109380_ok,t109381_ok,t109382_ok]
  decide +kernel
def t69736 : CertTree := (.branch false t109375 [(1,t109376),(3,t109377),(6,t109378)])
theorem t69736_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,0,5,8,4] [] [] t69736 = true := by
  dsimp only [t69736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109375_ok,t109376_ok,t109377_ok,t109378_ok]
  decide +kernel
def t69735 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69735_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,8,5,0,4] [] [] t69735 = true := by
  decide +kernel
def t69734 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t69734_ok : checkTreeNode 11 72 9 [3,0,2,8,1,6,0,5,0,4] [] [] t69734 = true := by
  decide +kernel
def t69733 : CertTree := (.branch false t109371 [(3,t109372),(6,t109373),(8,t109374)])
theorem t69733_ok : checkTreeNode 11 72 9 [3,8,2,0,1,6,0,5,0,4] [] [] t69733 = true := by
  dsimp only [t69733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109371_ok,t109372_ok,t109373_ok,t109374_ok]
  decide +kernel
def t69732 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69732_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,0,5,0,4] [8] [] t69732 = true := by
  decide +kernel
def t69731 : CertTree := (.advance 0 2 t109370)
theorem t69731_ok : checkTreeNode 11 72 9 [3,6,2,0,1,0,7,5,0,4] [] [] t69731 = true := by
  dsimp only [t69731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109370_ok]
  decide +kernel
def t69730 : CertTree := (.advance 0 2 t109369)
theorem t69730_ok : checkTreeNode 11 72 9 [3,6,2,0,1,0,5,7,0,4] [] [] t69730 = true := by
  dsimp only [t69730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109369_ok]
  decide +kernel
def t69729 : CertTree := (.branch false t109365 [(1,t109366),(3,t109367),(6,t109368)])
theorem t69729_ok : checkTreeNode 11 72 9 [3,0,2,0,1,5,0,8,7,4] [] [] t69729 = true := by
  dsimp only [t69729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109365_ok,t109366_ok,t109367_ok,t109368_ok]
  decide +kernel
def t69728 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c831a2882),(385,p 0x25080e1882),(1538,p 0x1084)] [])
theorem t69728_ok : checkTreeNode 11 72 9 [3,0,2,0,1,5,8,0,7,4] [] [] t69728 = true := by
  decide +kernel
def t69727 : CertTree := (.conflictDup 2 5 8 10)
theorem t69727_ok : checkTreeNode 11 72 9 [3,0,2,8,1,5,0,0,7,4] [] [] t69727 = true := by
  decide +kernel
def t69726 : CertTree := (.conflictDup 0 2 8 10)
theorem t69726_ok : checkTreeNode 11 72 9 [3,8,2,0,1,5,0,0,7,4] [] [] t69726 = true := by
  decide +kernel
def t69725 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t69725_ok : checkTreeNode 11 72 9 [3,0,2,0,1,5,0,0,7,4] [8] [] t69725 = true := by
  decide +kernel
def t69724 : CertTree := (.branch false t109361 [(1,t109362),(3,t109363),(6,t109364)])
theorem t69724_ok : checkTreeNode 11 72 9 [3,0,2,0,1,5,0,7,8,4] [] [] t69724 = true := by
  dsimp only [t69724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109361_ok,t109362_ok,t109363_ok,t109364_ok]
  decide +kernel
def t69723 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69723_ok : checkTreeNode 11 72 9 [3,0,2,0,1,5,8,7,0,4] [] [] t69723 = true := by
  decide +kernel
def t69722 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t69722_ok : checkTreeNode 11 72 9 [3,0,2,8,1,5,0,7,0,4] [] [] t69722 = true := by
  decide +kernel
def t69721 : CertTree := (.branch false t109357 [(3,t109358),(6,t109359),(8,t109360)])
theorem t69721_ok : checkTreeNode 11 72 9 [3,8,2,0,1,5,0,7,0,4] [] [] t69721 = true := by
  dsimp only [t69721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109357_ok,t109358_ok,t109359_ok,t109360_ok]
  decide +kernel
def t69720 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69720_ok : checkTreeNode 11 72 9 [3,0,2,0,1,5,0,7,0,4] [8] [] t69720 = true := by
  decide +kernel
def t69719 : CertTree := (.branch false t109352 [(3,t109353),(5,t109354),(6,t109355),(8,t109356)])
theorem t69719_ok : checkTreeNode 11 72 9 [3,5,2,0,1,0,0,6,0,4] [] [] t69719 = true := by
  dsimp only [t69719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109352_ok,t109353_ok,t109354_ok,t109355_ok,t109356_ok]
  decide +kernel
def t69718 : CertTree := (.branch false t109347 [(3,t109348),(5,t109349),(7,t109350),(8,t109351)])
theorem t69718_ok : checkTreeNode 11 72 9 [3,5,2,0,1,0,6,0,0,4] [] [] t69718 = true := by
  dsimp only [t69718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109347_ok,t109348_ok,t109349_ok,t109350_ok,t109351_ok]
  decide +kernel
def t37855 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37855_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,7,6,5,4] [] [] t37855 = true := by
  decide +kernel
def t37854 : CertTree := (.advance 4 6 t69744)
theorem t37854_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,0,6,5,4] [] [] t37854 = true := by
  dsimp only [t37854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69744_ok]
  decide +kernel
def t37853 : CertTree := (.conflictDup 2 4 8 10)
theorem t37853_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,0,6,5,4] [] [] t37853 = true := by
  decide +kernel
def t37852 : CertTree := (.conflictDup 1 3 8 10)
theorem t37852_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,0,6,5,4] [] [] t37852 = true := by
  decide +kernel
def t37851 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37851_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,0,6,5,4] [7] [] t37851 = true := by
  decide +kernel
def t37850 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37850_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,6,7,5,4] [] [] t37850 = true := by
  decide +kernel
def t37849 : CertTree := (.advance 4 6 t69743)
theorem t37849_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,6,0,5,4] [] [] t37849 = true := by
  dsimp only [t37849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69743_ok]
  decide +kernel
def t37848 : CertTree := (.conflictDup 2 4 8 10)
theorem t37848_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,6,0,5,4] [] [] t37848 = true := by
  decide +kernel
def t37847 : CertTree := (.conflictDup 1 3 8 10)
theorem t37847_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,6,0,5,4] [] [] t37847 = true := by
  decide +kernel
def t37846 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37846_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,6,0,5,4] [7] [] t37846 = true := by
  decide +kernel
def t37845 : CertTree := (.branch false t69738 [(1,t69739),(3,t69740),(6,t69741),(7,t69742)])
theorem t37845_ok : checkTreeNode 11 72 8 [3,0,2,0,1,6,0,0,5,4] [] [] t37845 = true := by
  dsimp only [t37845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69738_ok,t69739_ok,t69740_ok,t69741_ok,t69742_ok]
  decide +kernel
def t37844 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37844_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,7,5,6,4] [] [] t37844 = true := by
  decide +kernel
def t37843 : CertTree := (.advance 4 6 t69737)
theorem t37843_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,0,5,6,4] [] [] t37843 = true := by
  dsimp only [t37843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69737_ok]
  decide +kernel
def t37842 : CertTree := (.conflictDup 2 5 8 10)
theorem t37842_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,0,5,6,4] [] [] t37842 = true := by
  decide +kernel
def t37841 : CertTree := (.conflictDup 0 2 8 10)
theorem t37841_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,0,5,6,4] [] [] t37841 = true := by
  decide +kernel
def t37840 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37840_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,0,5,6,4] [7] [] t37840 = true := by
  decide +kernel
def t37839 : CertTree := (.branch false t69732 [(1,t69733),(3,t69734),(6,t69735),(8,t69736)])
theorem t37839_ok : checkTreeNode 11 72 8 [3,0,2,0,1,6,0,5,0,4] [] [] t37839 = true := by
  dsimp only [t37839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69732_ok,t69733_ok,t69734_ok,t69735_ok,t69736_ok]
  decide +kernel
def t37838 : CertTree := (.conflictDup 0 3 8 10)
theorem t37838_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,0,5,7,4] [] [] t37838 = true := by
  decide +kernel
def t37837 : CertTree := (.advance 1 3 t69731)
theorem t37837_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,7,5,0,4] [] [] t37837 = true := by
  dsimp only [t37837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69731_ok]
  decide +kernel
def t37836 : CertTree := (.conflictDup 1 3 4 6)
theorem t37836_ok : checkTreeNode 11 72 8 [3,6,2,0,1,7,0,5,0,4] [] [] t37836 = true := by
  decide +kernel
def t37835 : CertTree := (.conflictDup 1 3 3 5)
theorem t37835_ok : checkTreeNode 11 72 8 [3,6,2,7,1,0,0,5,0,4] [] [] t37835 = true := by
  decide +kernel
def t37834 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37834_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,0,5,0,4] [7] [] t37834 = true := by
  decide +kernel
def t37833 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37833_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,5,7,6,4] [] [] t37833 = true := by
  decide +kernel
def t37832 : CertTree := (.dual 9998 [(385,p 0x2a520e290614828f1c831a3082),(384,p 0x2a520e290614828f1c83162882),(769,p 0x21080e1882)] [])
theorem t37832_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,5,0,6,4] [] [] t37832 = true := by
  decide +kernel
def t37831 : CertTree := (.conflictDup 2 5 8 10)
theorem t37831_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,5,0,6,4] [] [] t37831 = true := by
  decide +kernel
def t37830 : CertTree := (.conflictDup 0 2 8 10)
theorem t37830_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,5,0,6,4] [] [] t37830 = true := by
  decide +kernel
def t37829 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37829_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,5,0,6,4] [7] [] t37829 = true := by
  decide +kernel
def t37828 : CertTree := (.conflictDup 0 3 8 10)
theorem t37828_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,5,0,7,4] [] [] t37828 = true := by
  decide +kernel
def t37827 : CertTree := (.advance 1 3 t69730)
theorem t37827_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,5,7,0,4] [] [] t37827 = true := by
  dsimp only [t37827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69730_ok]
  decide +kernel
def t37826 : CertTree := (.conflictDup 1 3 4 6)
theorem t37826_ok : checkTreeNode 11 72 8 [3,6,2,0,1,7,5,0,0,4] [] [] t37826 = true := by
  decide +kernel
def t37825 : CertTree := (.conflictDup 1 3 3 5)
theorem t37825_ok : checkTreeNode 11 72 8 [3,6,2,7,1,0,5,0,0,4] [] [] t37825 = true := by
  decide +kernel
def t37824 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37824_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,5,0,0,4] [7] [] t37824 = true := by
  decide +kernel
def t37823 : CertTree := (.branch false t69725 [(1,t69726),(3,t69727),(6,t69728),(7,t69729)])
theorem t37823_ok : checkTreeNode 11 72 8 [3,0,2,0,1,5,0,0,7,4] [] [] t37823 = true := by
  dsimp only [t37823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69725_ok,t69726_ok,t69727_ok,t69728_ok,t69729_ok]
  decide +kernel
def t37822 : CertTree := (.branch false t69720 [(1,t69721),(3,t69722),(6,t69723),(8,t69724)])
theorem t37822_ok : checkTreeNode 11 72 8 [3,0,2,0,1,5,0,7,0,4] [] [] t37822 = true := by
  dsimp only [t37822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69720_ok,t69721_ok,t69722_ok,t69723_ok,t69724_ok]
  decide +kernel
def t37821 : CertTree := (.dual 9996 [(616,p 0xaaa520e290614828f1c831a3082),(274,p 0xaaa4a0e210610828d14830e1882),(685,p 0x1521080e1882)] [])
theorem t37821_ok : checkTreeNode 11 72 8 [3,0,2,0,1,5,7,0,0,4] [] [] t37821 = true := by
  decide +kernel
def t37820 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t37820_ok : checkTreeNode 11 72 8 [3,0,2,7,1,5,0,0,0,4] [] [] t37820 = true := by
  decide +kernel
def t37819 : CertTree := (.dual 9999 [(833,p 0xaaa990730839468c41862083102),(1667,p 0xaa239ce),(2500,p 0x9a239ce)] [])
theorem t37819_ok : checkTreeNode 11 72 8 [3,7,2,0,1,5,0,0,0,4] [] [] t37819 = true := by
  decide +kernel
def t37818 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t37818_ok : checkTreeNode 11 72 8 [3,0,2,0,1,5,0,0,0,4] [7] [] t37818 = true := by
  decide +kernel
def t37817 : CertTree := (.advance 0 2 t69719)
theorem t37817_ok : checkTreeNode 11 72 8 [3,5,2,0,1,0,0,6,0,4] [] [] t37817 = true := by
  dsimp only [t37817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69719_ok]
  decide +kernel
def t37816 : CertTree := (.advance 0 2 t69718)
theorem t37816_ok : checkTreeNode 11 72 8 [3,5,2,0,1,0,6,0,0,4] [] [] t37816 = true := by
  dsimp only [t37816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69718_ok]
  decide +kernel
def t17844 : CertTree := (.branch false t37851 [(1,t37852),(3,t37853),(5,t37854),(6,t37855)])
theorem t17844_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,6,5,4] [] [] t17844 = true := by
  dsimp only [t17844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37851_ok,t37852_ok,t37853_ok,t37854_ok,t37855_ok]
  decide +kernel
def t17843 : CertTree := (.branch false t37846 [(1,t37847),(3,t37848),(5,t37849),(7,t37850)])
theorem t17843_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,6,0,5,4] [] [] t17843 = true := by
  dsimp only [t17843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37846_ok,t37847_ok,t37848_ok,t37849_ok,t37850_ok]
  decide +kernel
def t17842 : CertTree := (.advance 4 6 t37845)
theorem t17842_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,0,0,5,4] [] [] t17842 = true := by
  dsimp only [t17842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37845_ok]
  decide +kernel
def t17841 : CertTree := (.conflictDup 2 5 8 10)
theorem t17841_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,0,0,5,4] [] [] t17841 = true := by
  decide +kernel
def t17840 : CertTree := (.conflictDup 0 2 8 10)
theorem t17840_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,0,0,5,4] [] [] t17840 = true := by
  decide +kernel
def t17839 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17839_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,0,5,4] [6] [] t17839 = true := by
  decide +kernel
def t17838 : CertTree := (.branch false t37840 [(1,t37841),(3,t37842),(5,t37843),(6,t37844)])
theorem t17838_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,5,6,4] [] [] t17838 = true := by
  dsimp only [t17838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37840_ok,t37841_ok,t37842_ok,t37843_ok,t37844_ok]
  decide +kernel
def t17837 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17837_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,6,5,0,4] [] [] t17837 = true := by
  decide +kernel
def t17836 : CertTree := (.advance 4 6 t37839)
theorem t17836_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,0,5,0,4] [] [] t17836 = true := by
  dsimp only [t17836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37839_ok]
  decide +kernel
def t17835 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t17835_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,0,5,0,4] [] [] t17835 = true := by
  decide +kernel
def t17834 : CertTree := (.branch false t37834 [(3,t37835),(5,t37836),(6,t37837),(8,t37838)])
theorem t17834_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,0,5,0,4] [] [] t17834 = true := by
  dsimp only [t17834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37834_ok,t37835_ok,t37836_ok,t37837_ok,t37838_ok]
  decide +kernel
def t17833 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17833_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,5,0,4] [6] [] t17833 = true := by
  decide +kernel
def t17832 : CertTree := (.branch false t37829 [(1,t37830),(3,t37831),(5,t37832),(7,t37833)])
theorem t17832_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,5,0,6,4] [] [] t17832 = true := by
  dsimp only [t17832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37829_ok,t37830_ok,t37831_ok,t37832_ok,t37833_ok]
  decide +kernel
def t17831 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17831_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,5,6,0,4] [] [] t17831 = true := by
  decide +kernel
def t17830 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t17830_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,5,0,0,4] [] [] t17830 = true := by
  decide +kernel
def t17829 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t17829_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,5,0,0,4] [] [] t17829 = true := by
  decide +kernel
def t17828 : CertTree := (.branch false t37824 [(3,t37825),(5,t37826),(7,t37827),(8,t37828)])
theorem t17828_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,5,0,0,4] [] [] t17828 = true := by
  dsimp only [t17828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37824_ok,t37825_ok,t37826_ok,t37827_ok,t37828_ok]
  decide +kernel
def t17827 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17827_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,5,0,0,4] [6] [] t17827 = true := by
  decide +kernel
def t17826 : CertTree := (.branch false t37818 [(1,t37819),(3,t37820),(6,t37821),(7,t37822),(8,t37823)])
theorem t17826_ok : checkTreeNode 11 72 7 [3,0,2,0,1,5,0,0,0,4] [] [] t17826 = true := by
  dsimp only [t17826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37818_ok,t37819_ok,t37820_ok,t37821_ok,t37822_ok,t37823_ok]
  decide +kernel
def t17825 : CertTree := (.conflictDup 0 3 8 10)
theorem t17825_ok : checkTreeNode 11 72 7 [3,5,2,0,1,0,0,0,6,4] [] [] t17825 = true := by
  decide +kernel
def t17824 : CertTree := (.advance 1 3 t37817)
theorem t17824_ok : checkTreeNode 11 72 7 [3,5,2,0,1,0,0,6,0,4] [] [] t17824 = true := by
  dsimp only [t17824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37817_ok]
  decide +kernel
def t17823 : CertTree := (.advance 1 3 t37816)
theorem t17823_ok : checkTreeNode 11 72 7 [3,5,2,0,1,0,6,0,0,4] [] [] t17823 = true := by
  dsimp only [t17823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37816_ok]
  decide +kernel
def t17822 : CertTree := (.conflictDup 1 3 4 6)
theorem t17822_ok : checkTreeNode 11 72 7 [3,5,2,0,1,6,0,0,0,4] [] [] t17822 = true := by
  decide +kernel
def t17821 : CertTree := (.conflictDup 1 3 3 5)
theorem t17821_ok : checkTreeNode 11 72 7 [3,5,2,6,1,0,0,0,0,4] [] [] t17821 = true := by
  decide +kernel
def t17820 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t17820_ok : checkTreeNode 11 72 7 [3,5,2,0,1,0,0,0,0,4] [6] [] t17820 = true := by
  decide +kernel
def t6377 : CertTree := (.branch false t17839 [(1,t17840),(3,t17841),(5,t17842),(6,t17843),(7,t17844)])
theorem t6377_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,0,0,5,4] [] [] t6377 = true := by
  dsimp only [t6377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17839_ok,t17840_ok,t17841_ok,t17842_ok,t17843_ok,t17844_ok]
  decide +kernel
def t6376 : CertTree := (.branch false t17833 [(1,t17834),(3,t17835),(5,t17836),(6,t17837),(8,t17838)])
theorem t6376_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,0,5,0,4] [] [] t6376 = true := by
  dsimp only [t6376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17833_ok,t17834_ok,t17835_ok,t17836_ok,t17837_ok,t17838_ok]
  decide +kernel
def t6375 : CertTree := (.branch false t17827 [(1,t17828),(3,t17829),(5,t17830),(7,t17831),(8,t17832)])
theorem t6375_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,5,0,0,4] [] [] t6375 = true := by
  dsimp only [t6375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17827_ok,t17828_ok,t17829_ok,t17830_ok,t17831_ok,t17832_ok]
  decide +kernel
def t6374 : CertTree := (.advance 4 6 t17826)
theorem t6374_ok : checkTreeNode 11 72 6 [3,0,2,0,1,5,0,0,0,4] [] [] t6374 = true := by
  dsimp only [t6374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17826_ok]
  decide +kernel
def t6373 : CertTree := (.dual 10000 [(312,p 0x15555548314398818c3162882),(938,p 0x155553c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t6373_ok : checkTreeNode 11 72 6 [3,0,2,5,1,0,0,0,0,4] [] [] t6373 = true := by
  decide +kernel
def t6372 : CertTree := (.branch false t17820 [(3,t17821),(5,t17822),(6,t17823),(7,t17824),(8,t17825)])
theorem t6372_ok : checkTreeNode 11 72 6 [3,5,2,0,1,0,0,0,0,4] [] [] t6372 = true := by
  dsimp only [t6372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17820_ok,t17821_ok,t17822_ok,t17823_ok,t17824_ok,t17825_ok]
  decide +kernel
def t6371 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6371_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,0,0,0,4] [5] [] t6371 = true := by
  decide +kernel
def t1805 : CertTree := (.dual 30 [(1,p 0x55555520c51e31062cb),(2,p 0x5555511cc51a2906249),(2,p 0x1554f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t1805_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,0,0,0,3] [4] [] t1805 = true := by
  decide +kernel
def t1780 : CertTree := (.branch false t6371 [(1,t6372),(3,t6373),(5,t6374),(6,t6375),(7,t6376),(8,t6377)])
theorem t1780_ok : checkTreeNode 11 72 5 [3,0,2,0,1,0,0,0,0,4] [] [] t1780 = true := by
  dsimp only [t1780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6371_ok,t6372_ok,t6373_ok,t6374_ok,t6375_ok,t6376_ok,t6377_ok]
  decide +kernel
end Pure11L72
