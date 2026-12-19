import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227052 : CertTree := (.conflictDup 2 5 6 8)
theorem t227052_ok : checkTreeNode 11 72 16 [1,9,14,4,3,5,15,6,11,2] [] [] t227052 = true := by
  decide +kernel
def t227051 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t227051_ok : checkTreeNode 11 72 16 [1,9,14,4,3,5,0,6,11,2] [15] [] t227051 = true := by
  decide +kernel
def t227050 : CertTree := (.conflictDup 2 4 7 10)
theorem t227050_ok : checkTreeNode 11 72 16 [1,5,15,4,3,11,12,9,8,2] [13] [] t227050 = true := by
  decide +kernel
def t227049 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227049_ok : checkTreeNode 11 72 16 [1,5,0,4,3,11,12,9,8,2] [15,13] [] t227049 = true := by
  decide +kernel
def t223030 : CertTree := (.conflictDup 5 7 7 10)
theorem t223030_ok : checkTreeNode 11 72 15 [1,9,0,4,3,5,14,6,11,2] [] [] t223030 = true := by
  decide +kernel
def t223029 : CertTree := (.branch false t227051 [(6,t227052)])
theorem t223029_ok : checkTreeNode 11 72 15 [1,9,14,4,3,5,0,6,11,2] [] [] t223029 = true := by
  dsimp only [t223029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227051_ok,t227052_ok]
  decide +kernel
def t223028 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t223028_ok : checkTreeNode 11 72 15 [1,9,0,4,3,5,0,6,11,2] [14] [] t223028 = true := by
  decide +kernel
def t223027 : CertTree := (.conflictDup 1 3 7 10)
theorem t223027_ok : checkTreeNode 11 72 15 [1,14,5,4,3,13,10,11,6,2] [] [] t223027 = true := by
  decide +kernel
def t223026 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t223026_ok : checkTreeNode 11 72 15 [1,0,5,4,3,13,10,11,6,2] [14] [] t223026 = true := by
  decide +kernel
def t223025 : CertTree := (.branch false t227049 [(2,t227050)])
theorem t223025_ok : checkTreeNode 11 72 15 [1,5,0,4,3,11,12,9,8,2] [13] [] t223025 = true := by
  dsimp only [t223025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227049_ok,t227050_ok]
  decide +kernel
def t223024 : CertTree := (.conflictDup 2 5 7 10)
theorem t223024_ok : checkTreeNode 11 72 15 [1,5,14,4,3,9,13,11,8,2] [] [] t223024 = true := by
  decide +kernel
def t223023 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t223023_ok : checkTreeNode 11 72 15 [1,5,0,4,3,9,13,11,8,2] [14] [] t223023 = true := by
  decide +kernel
def t223022 : CertTree := (.conflictDup 1 4 7 10)
theorem t223022_ok : checkTreeNode 11 72 15 [1,5,14,4,3,9,8,10,11,2] [] [] t223022 = true := by
  decide +kernel
def t223021 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t223021_ok : checkTreeNode 11 72 15 [1,5,0,4,3,9,8,10,11,2] [14] [] t223021 = true := by
  decide +kernel
def t223020 : CertTree := (.conflictDup 1 4 7 9)
theorem t223020_ok : checkTreeNode 11 72 15 [1,5,14,4,3,8,9,13,10,2] [] [] t223020 = true := by
  decide +kernel
def t223019 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223019_ok : checkTreeNode 11 72 15 [1,5,0,4,3,8,9,13,10,2] [14] [] t223019 = true := by
  decide +kernel
def t213621 : CertTree := (.conflictDup 3 7 7 10)
theorem t213621_ok : checkTreeNode 11 72 14 [1,10,0,4,3,9,5,13,6,2] [] [] t213621 = true := by
  decide +kernel
def t213620 : CertTree := (.conflictDup 2 4 4 7)
theorem t213620_ok : checkTreeNode 11 72 14 [1,10,13,4,3,9,5,0,6,2] [] [] t213620 = true := by
  decide +kernel
def t213619 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t213619_ok : checkTreeNode 11 72 14 [1,10,0,4,3,9,5,0,6,2] [13] [] t213619 = true := by
  decide +kernel
def t213618 : CertTree := (.conflictDup 5 7 7 10)
theorem t213618_ok : checkTreeNode 11 72 14 [1,8,0,4,3,13,5,6,10,2] [] [] t213618 = true := by
  decide +kernel
def t213617 : CertTree := (.conflictDup 1 3 6 9)
theorem t213617_ok : checkTreeNode 11 72 14 [1,8,13,4,3,0,5,6,10,2] [] [] t213617 = true := by
  decide +kernel
def t213616 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t213616_ok : checkTreeNode 11 72 14 [1,8,0,4,3,0,5,6,10,2] [13] [] t213616 = true := by
  decide +kernel
def t213615 : CertTree := (.branch false t223028 [(2,t223029),(6,t223030)])
theorem t213615_ok : checkTreeNode 11 72 14 [1,9,0,4,3,5,0,6,11,2] [] [] t213615 = true := by
  dsimp only [t213615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223028_ok,t223029_ok,t223030_ok]
  decide +kernel
def t213614 : CertTree := (.conflictDup 4 6 7 9)
theorem t213614_ok : checkTreeNode 11 72 14 [1,0,5,4,3,13,11,10,6,2] [] [] t213614 = true := by
  decide +kernel
def t213613 : CertTree := (.conflictDup 1 3 7 10)
theorem t213613_ok : checkTreeNode 11 72 14 [1,13,5,4,3,0,11,10,6,2] [] [] t213613 = true := by
  decide +kernel
def t213612 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t213612_ok : checkTreeNode 11 72 14 [1,0,5,4,3,0,11,10,6,2] [13] [] t213612 = true := by
  decide +kernel
def t213611 : CertTree := (.branch false t223026 [(1,t223027)])
theorem t213611_ok : checkTreeNode 11 72 14 [1,0,5,4,3,13,10,11,6,2] [] [] t213611 = true := by
  dsimp only [t213611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223026_ok,t223027_ok]
  decide +kernel
def t213610 : CertTree := (.conflictDup 0 3 7 10)
theorem t213610_ok : checkTreeNode 11 72 14 [1,13,5,4,3,0,10,11,6,2] [] [] t213610 = true := by
  decide +kernel
def t213609 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t213609_ok : checkTreeNode 11 72 14 [1,0,5,4,3,0,10,11,6,2] [13] [] t213609 = true := by
  decide +kernel
def t213608 : CertTree := (.conflictDup 4 6 7 10)
theorem t213608_ok : checkTreeNode 11 72 14 [1,0,5,4,3,13,11,6,8,2] [] [] t213608 = true := by
  decide +kernel
def t213607 : CertTree := (.conflictDup 0 2 7 9)
theorem t213607_ok : checkTreeNode 11 72 14 [1,13,5,4,3,0,11,6,8,2] [] [] t213607 = true := by
  decide +kernel
def t213606 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t213606_ok : checkTreeNode 11 72 14 [1,0,5,4,3,0,11,6,8,2] [13] [] t213606 = true := by
  decide +kernel
def t213605 : CertTree := (.conflictDup 0 3 7 10)
theorem t213605_ok : checkTreeNode 11 72 14 [1,5,13,4,3,11,12,9,8,2] [] [] t213605 = true := by
  decide +kernel
def t213604 : CertTree := (.advance 4 6 t223025)
theorem t213604_ok : checkTreeNode 11 72 14 [1,5,0,4,3,11,12,9,8,2] [13] [] t213604 = true := by
  dsimp only [t213604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223025_ok]
  decide +kernel
def t213603 : CertTree := (.branch false t223023 [(2,t223024)])
theorem t213603_ok : checkTreeNode 11 72 14 [1,5,0,4,3,9,13,11,8,2] [] [] t213603 = true := by
  dsimp only [t213603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223023_ok,t223024_ok]
  decide +kernel
def t213602 : CertTree := (.conflictDup 0 3 7 9)
theorem t213602_ok : checkTreeNode 11 72 14 [1,5,13,4,3,9,0,11,8,2] [] [] t213602 = true := by
  decide +kernel
def t213601 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t213601_ok : checkTreeNode 11 72 14 [1,5,0,4,3,9,0,11,8,2] [13] [] t213601 = true := by
  decide +kernel
def t213600 : CertTree := (.conflictDup 4 7 7 10)
theorem t213600_ok : checkTreeNode 11 72 14 [1,5,0,4,3,9,11,13,8,2] [] [] t213600 = true := by
  decide +kernel
def t213599 : CertTree := (.conflictDup 2 5 5 7)
theorem t213599_ok : checkTreeNode 11 72 14 [1,5,13,4,3,9,11,0,8,2] [] [] t213599 = true := by
  decide +kernel
def t213598 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t213598_ok : checkTreeNode 11 72 14 [1,5,0,4,3,9,11,0,8,2] [13] [] t213598 = true := by
  decide +kernel
def t213597 : CertTree := (.branch false t223021 [(2,t223022)])
theorem t213597_ok : checkTreeNode 11 72 14 [1,5,0,4,3,9,8,10,11,2] [] [] t213597 = true := by
  dsimp only [t213597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223021_ok,t223022_ok]
  decide +kernel
def t213596 : CertTree := (.conflictDup 5 7 7 10)
theorem t213596_ok : checkTreeNode 11 72 14 [1,5,0,4,3,8,13,9,10,2] [] [] t213596 = true := by
  decide +kernel
def t213595 : CertTree := (.conflictDup 0 3 7 9)
theorem t213595_ok : checkTreeNode 11 72 14 [1,5,13,4,3,8,0,9,10,2] [] [] t213595 = true := by
  decide +kernel
def t213594 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t213594_ok : checkTreeNode 11 72 14 [1,5,0,4,3,8,0,9,10,2] [13] [] t213594 = true := by
  decide +kernel
def t213593 : CertTree := (.branch false t223019 [(2,t223020)])
theorem t213593_ok : checkTreeNode 11 72 14 [1,5,0,4,3,8,9,13,10,2] [] [] t213593 = true := by
  dsimp only [t213593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223019_ok,t223020_ok]
  decide +kernel
def t213592 : CertTree := (.conflictDup 2 4 5 7)
theorem t213592_ok : checkTreeNode 11 72 14 [1,5,13,4,3,8,9,0,10,2] [] [] t213592 = true := by
  decide +kernel
def t213591 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t213591_ok : checkTreeNode 11 72 14 [1,5,0,4,3,8,9,0,10,2] [13] [] t213591 = true := by
  decide +kernel
def t194822 : CertTree := (.conflictDup 5 7 7 10)
theorem t194822_ok : checkTreeNode 11 72 13 [1,10,0,4,3,12,5,9,6,2] [] [] t194822 = true := by
  decide +kernel
def t194821 : CertTree := (.conflictDup 1 3 6 10)
theorem t194821_ok : checkTreeNode 11 72 13 [1,10,12,4,3,0,5,9,6,2] [] [] t194821 = true := by
  decide +kernel
def t194820 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t194820_ok : checkTreeNode 11 72 13 [1,10,0,4,3,0,5,9,6,2] [12] [] t194820 = true := by
  decide +kernel
def t194819 : CertTree := (.branch false t213619 [(2,t213620),(7,t213621)])
theorem t194819_ok : checkTreeNode 11 72 13 [1,10,0,4,3,9,5,0,6,2] [] [] t194819 = true := by
  dsimp only [t194819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213619_ok,t213620_ok,t213621_ok]
  decide +kernel
def t194818 : CertTree := (.conflictDup 0 3 7 10)
theorem t194818_ok : checkTreeNode 11 72 13 [1,10,9,4,3,0,5,12,6,2] [] [] t194818 = true := by
  decide +kernel
def t194817 : CertTree := (.conflictDup 0 3 4 7)
theorem t194817_ok : checkTreeNode 11 72 13 [1,10,9,4,3,12,5,0,6,2] [] [] t194817 = true := by
  decide +kernel
def t194816 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t194816_ok : checkTreeNode 11 72 13 [1,10,9,4,3,0,5,0,6,2] [12] [] t194816 = true := by
  decide +kernel
def t194815 : CertTree := (.conflictDup 3 6 7 10)
theorem t194815_ok : checkTreeNode 11 72 13 [1,9,0,4,3,12,5,11,6,2] [] [] t194815 = true := by
  decide +kernel
def t194814 : CertTree := (.conflictDup 2 5 7 10)
theorem t194814_ok : checkTreeNode 11 72 13 [1,9,12,4,3,0,5,11,6,2] [] [] t194814 = true := by
  decide +kernel
def t194813 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t194813_ok : checkTreeNode 11 72 13 [1,9,0,4,3,0,5,11,6,2] [12] [] t194813 = true := by
  decide +kernel
def t194812 : CertTree := (.conflictDup 3 6 7 9)
theorem t194812_ok : checkTreeNode 11 72 13 [1,9,0,4,3,11,5,12,6,2] [] [] t194812 = true := by
  decide +kernel
def t194811 : CertTree := (.conflictDup 2 4 5 7)
theorem t194811_ok : checkTreeNode 11 72 13 [1,9,12,4,3,11,5,0,6,2] [] [] t194811 = true := by
  decide +kernel
def t194810 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t194810_ok : checkTreeNode 11 72 13 [1,9,0,4,3,11,5,0,6,2] [12] [] t194810 = true := by
  decide +kernel
def t194809 : CertTree := (.conflictDup 1 3 7 10)
theorem t194809_ok : checkTreeNode 11 72 13 [1,9,11,4,3,0,5,12,6,2] [] [] t194809 = true := by
  decide +kernel
def t194808 : CertTree := (.conflictDup 1 3 4 7)
theorem t194808_ok : checkTreeNode 11 72 13 [1,9,11,4,3,12,5,0,6,2] [] [] t194808 = true := by
  decide +kernel
def t194807 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t194807_ok : checkTreeNode 11 72 13 [1,9,11,4,3,0,5,0,6,2] [12] [] t194807 = true := by
  decide +kernel
def t194806 : CertTree := (.branch false t213616 [(2,t213617),(5,t213618)])
theorem t194806_ok : checkTreeNode 11 72 13 [1,8,0,4,3,0,5,6,10,2] [] [] t194806 = true := by
  dsimp only [t194806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213616_ok,t213617_ok,t213618_ok]
  decide +kernel
def t194805 : CertTree := (.conflictDup 2 4 8 10)
theorem t194805_ok : checkTreeNode 11 72 13 [1,8,10,4,3,0,5,6,12,2] [] [] t194805 = true := by
  decide +kernel
def t194804 : CertTree := (.conflictDup 0 4 5 8)
theorem t194804_ok : checkTreeNode 11 72 13 [1,8,10,4,3,12,5,6,0,2] [] [] t194804 = true := by
  decide +kernel
def t194803 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t194803_ok : checkTreeNode 11 72 13 [1,8,10,4,3,0,5,6,0,2] [12] [] t194803 = true := by
  decide +kernel
def t194802 : CertTree := (.advance 8 10 t213615)
theorem t194802_ok : checkTreeNode 11 72 13 [1,9,0,4,3,5,0,6,11,2] [] [] t194802 = true := by
  dsimp only [t194802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213615_ok]
  decide +kernel
def t194801 : CertTree := (.branch false t213612 [(1,t213613),(5,t213614)])
theorem t194801_ok : checkTreeNode 11 72 13 [1,0,5,4,3,0,11,10,6,2] [] [] t194801 = true := by
  dsimp only [t194801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213612_ok,t213613_ok,t213614_ok]
  decide +kernel
def t194800 : CertTree := (.branch false t213609 [(1,t213610),(5,t213611)])
theorem t194800_ok : checkTreeNode 11 72 13 [1,0,5,4,3,0,10,11,6,2] [] [] t194800 = true := by
  dsimp only [t194800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213609_ok,t213610_ok,t213611_ok]
  decide +kernel
def t194799 : CertTree := (.branch false t213606 [(1,t213607),(5,t213608)])
theorem t194799_ok : checkTreeNode 11 72 13 [1,0,5,4,3,0,11,6,8,2] [] [] t194799 = true := by
  dsimp only [t194799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213606_ok,t213607_ok,t213608_ok]
  decide +kernel
def t194798 : CertTree := (.conflictDup 3 6 7 10)
theorem t194798_ok : checkTreeNode 11 72 13 [1,5,0,4,3,12,11,9,8,2] [] [] t194798 = true := by
  decide +kernel
def t194797 : CertTree := (.conflictDup 2 5 7 10)
theorem t194797_ok : checkTreeNode 11 72 13 [1,5,12,4,3,0,11,9,8,2] [] [] t194797 = true := by
  decide +kernel
def t194796 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194796_ok : checkTreeNode 11 72 13 [1,5,0,4,3,0,11,9,8,2] [12] [] t194796 = true := by
  decide +kernel
def t194795 : CertTree := (.branch false t213604 [(2,t213605)])
theorem t194795_ok : checkTreeNode 11 72 13 [1,5,0,4,3,11,12,9,8,2] [] [] t194795 = true := by
  dsimp only [t194795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213604_ok,t213605_ok]
  decide +kernel
def t194794 : CertTree := (.conflictDup 2 5 7 10)
theorem t194794_ok : checkTreeNode 11 72 13 [1,5,12,4,3,11,0,9,8,2] [] [] t194794 = true := by
  decide +kernel
def t194793 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t194793_ok : checkTreeNode 11 72 13 [1,5,0,4,3,11,0,9,8,2] [12] [] t194793 = true := by
  decide +kernel
def t194792 : CertTree := (.conflictDup 5 7 7 10)
theorem t194792_ok : checkTreeNode 11 72 13 [1,5,0,4,3,12,9,11,8,2] [] [] t194792 = true := by
  decide +kernel
def t194791 : CertTree := (.conflictDup 1 4 7 10)
theorem t194791_ok : checkTreeNode 11 72 13 [1,5,12,4,3,0,9,11,8,2] [] [] t194791 = true := by
  decide +kernel
def t194790 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194790_ok : checkTreeNode 11 72 13 [1,5,0,4,3,0,9,11,8,2] [12] [] t194790 = true := by
  decide +kernel
def t194789 : CertTree := (.conflictDup 5 7 7 9)
theorem t194789_ok : checkTreeNode 11 72 13 [1,5,0,4,3,11,9,12,8,2] [] [] t194789 = true := by
  decide +kernel
def t194788 : CertTree := (.conflictDup 0 3 3 6)
theorem t194788_ok : checkTreeNode 11 72 13 [1,5,12,4,3,11,9,0,8,2] [] [] t194788 = true := by
  decide +kernel
def t194787 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t194787_ok : checkTreeNode 11 72 13 [1,5,0,4,3,11,9,0,8,2] [12] [] t194787 = true := by
  decide +kernel
def t194786 : CertTree := (.conflictDup 1 4 7 9)
theorem t194786_ok : checkTreeNode 11 72 13 [1,5,11,4,3,0,9,12,8,2] [] [] t194786 = true := by
  decide +kernel
def t194785 : CertTree := (.conflictDup 0 4 5 7)
theorem t194785_ok : checkTreeNode 11 72 13 [1,5,11,4,3,12,9,0,8,2] [] [] t194785 = true := by
  decide +kernel
def t194784 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t194784_ok : checkTreeNode 11 72 13 [1,5,11,4,3,0,9,0,8,2] [12] [] t194784 = true := by
  decide +kernel
def t194783 : CertTree := (.branch false t213601 [(2,t213602),(6,t213603)])
theorem t194783_ok : checkTreeNode 11 72 13 [1,5,0,4,3,9,0,11,8,2] [] [] t194783 = true := by
  dsimp only [t194783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213601_ok,t213602_ok,t213603_ok]
  decide +kernel
def t194782 : CertTree := (.branch false t213598 [(2,t213599),(7,t213600)])
theorem t194782_ok : checkTreeNode 11 72 13 [1,5,0,4,3,9,11,0,8,2] [] [] t194782 = true := by
  dsimp only [t194782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213598_ok,t213599_ok,t213600_ok]
  decide +kernel
def t194781 : CertTree := (.conflictDup 3 6 7 10)
theorem t194781_ok : checkTreeNode 11 72 13 [1,5,0,4,3,12,10,8,9,2] [] [] t194781 = true := by
  decide +kernel
def t194780 : CertTree := (.conflictDup 2 5 7 10)
theorem t194780_ok : checkTreeNode 11 72 13 [1,5,12,4,3,0,10,8,9,2] [] [] t194780 = true := by
  decide +kernel
def t194779 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194779_ok : checkTreeNode 11 72 13 [1,5,0,4,3,0,10,8,9,2] [12] [] t194779 = true := by
  decide +kernel
def t194778 : CertTree := (.conflictDup 3 6 7 9)
theorem t194778_ok : checkTreeNode 11 72 13 [1,5,0,4,3,12,8,10,9,2] [] [] t194778 = true := by
  decide +kernel
def t194777 : CertTree := (.conflictDup 1 4 7 10)
theorem t194777_ok : checkTreeNode 11 72 13 [1,5,12,4,3,0,8,10,9,2] [] [] t194777 = true := by
  decide +kernel
def t194776 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t194776_ok : checkTreeNode 11 72 13 [1,5,0,4,3,0,8,10,9,2] [12] [] t194776 = true := by
  decide +kernel
def t194775 : CertTree := (.conflictDup 4 7 7 9)
theorem t194775_ok : checkTreeNode 11 72 13 [1,5,0,4,3,10,8,12,9,2] [] [] t194775 = true := by
  decide +kernel
def t194774 : CertTree := (.conflictDup 0 3 5 7)
theorem t194774_ok : checkTreeNode 11 72 13 [1,5,12,4,3,10,8,0,9,2] [] [] t194774 = true := by
  decide +kernel
def t194773 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t194773_ok : checkTreeNode 11 72 13 [1,5,0,4,3,10,8,0,9,2] [12] [] t194773 = true := by
  decide +kernel
def t194772 : CertTree := (.advance 8 10 t213597)
theorem t194772_ok : checkTreeNode 11 72 13 [1,5,0,4,3,9,8,10,11,2] [] [] t194772 = true := by
  dsimp only [t194772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213597_ok]
  decide +kernel
def t194771 : CertTree := (.branch false t213594 [(2,t213595),(6,t213596)])
theorem t194771_ok : checkTreeNode 11 72 13 [1,5,0,4,3,8,0,9,10,2] [] [] t194771 = true := by
  dsimp only [t194771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213594_ok,t213595_ok,t213596_ok]
  decide +kernel
def t194770 : CertTree := (.conflictDup 4 7 7 9)
theorem t194770_ok : checkTreeNode 11 72 13 [1,5,0,4,3,8,10,9,12,2] [] [] t194770 = true := by
  decide +kernel
def t194769 : CertTree := (.conflictDup 2 5 6 8)
theorem t194769_ok : checkTreeNode 11 72 13 [1,5,12,4,3,8,10,9,0,2] [] [] t194769 = true := by
  decide +kernel
def t194768 : CertTree := (.dual 13 [(1,p 0x15292814938a498524a3c618830c2)] [])
theorem t194768_ok : checkTreeNode 11 72 13 [1,5,0,4,3,8,10,9,0,2] [12] [] t194768 = true := by
  decide +kernel
def t194767 : CertTree := (.branch false t213591 [(2,t213592),(7,t213593)])
theorem t194767_ok : checkTreeNode 11 72 13 [1,5,0,4,3,8,9,0,10,2] [] [] t194767 = true := by
  dsimp only [t194767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213591_ok,t213592_ok,t213593_ok]
  decide +kernel
def t194766 : CertTree := (.conflictDup 3 7 7 10)
theorem t194766_ok : checkTreeNode 11 72 13 [1,5,0,4,3,8,9,10,12,2] [] [] t194766 = true := by
  decide +kernel
def t194765 : CertTree := (.conflictDup 2 5 6 8)
theorem t194765_ok : checkTreeNode 11 72 13 [1,5,12,4,3,8,9,10,0,2] [] [] t194765 = true := by
  decide +kernel
def t194764 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194764_ok : checkTreeNode 11 72 13 [1,5,0,4,3,8,9,10,0,2] [12] [] t194764 = true := by
  decide +kernel
def t166006 : CertTree := (.branch false t194820 [(2,t194821),(5,t194822)])
theorem t166006_ok : checkTreeNode 11 72 12 [1,10,0,4,3,0,5,9,6,2] [] [] t166006 = true := by
  dsimp only [t166006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194820_ok,t194821_ok,t194822_ok]
  decide +kernel
def t166005 : CertTree := (.advance 4 6 t194819)
theorem t166005_ok : checkTreeNode 11 72 12 [1,10,0,4,3,9,5,0,6,2] [] [] t166005 = true := by
  dsimp only [t166005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194819_ok]
  decide +kernel
def t166004 : CertTree := (.branch false t194816 [(5,t194817),(7,t194818)])
theorem t166004_ok : checkTreeNode 11 72 12 [1,10,9,4,3,0,5,0,6,2] [] [] t166004 = true := by
  dsimp only [t166004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194816_ok,t194817_ok,t194818_ok]
  decide +kernel
def t166003 : CertTree := (.branch false t194813 [(2,t194814),(5,t194815)])
theorem t166003_ok : checkTreeNode 11 72 12 [1,9,0,4,3,0,5,11,6,2] [] [] t166003 = true := by
  dsimp only [t166003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194813_ok,t194814_ok,t194815_ok]
  decide +kernel
def t166002 : CertTree := (.branch false t194810 [(2,t194811),(7,t194812)])
theorem t166002_ok : checkTreeNode 11 72 12 [1,9,0,4,3,11,5,0,6,2] [] [] t166002 = true := by
  dsimp only [t166002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194810_ok,t194811_ok,t194812_ok]
  decide +kernel
def t166001 : CertTree := (.branch false t194807 [(5,t194808),(7,t194809)])
theorem t166001_ok : checkTreeNode 11 72 12 [1,9,11,4,3,0,5,0,6,2] [] [] t166001 = true := by
  dsimp only [t166001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194807_ok,t194808_ok,t194809_ok]
  decide +kernel
def t166000 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t166000_ok : checkTreeNode 11 72 12 [1,9,0,4,3,0,5,0,6,2] [11] [] t166000 = true := by
  decide +kernel
def t165999 : CertTree := (.advance 8 10 t194806)
theorem t165999_ok : checkTreeNode 11 72 12 [1,8,0,4,3,0,5,6,10,2] [] [] t165999 = true := by
  dsimp only [t165999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194806_ok]
  decide +kernel
def t165998 : CertTree := (.branch false t194803 [(5,t194804),(8,t194805)])
theorem t165998_ok : checkTreeNode 11 72 12 [1,8,10,4,3,0,5,6,0,2] [] [] t165998 = true := by
  dsimp only [t165998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194803_ok,t194804_ok,t194805_ok]
  decide +kernel
def t165997 : CertTree := (.advance 3 6 t194802)
theorem t165997_ok : checkTreeNode 11 72 12 [1,9,0,4,3,5,0,6,11,2] [] [] t165997 = true := by
  dsimp only [t165997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194802_ok]
  decide +kernel
def t165996 : CertTree := (.dual 13 [(1,p 0x2a5250292714930a49452483c618830c2),(1,p 0x4a52)] [])
theorem t165996_ok : checkTreeNode 11 72 12 [1,9,0,4,3,5,11,6,0,2] [] [] t165996 = true := by
  decide +kernel
def t165995 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t165995_ok : checkTreeNode 11 72 12 [1,9,11,4,3,5,0,6,0,2] [] [] t165995 = true := by
  decide +kernel
def t165994 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t165994_ok : checkTreeNode 11 72 12 [1,9,0,4,3,5,0,6,0,2] [11] [] t165994 = true := by
  decide +kernel
def t165993 : CertTree := (.advance 2 5 t194801)
theorem t165993_ok : checkTreeNode 11 72 12 [1,0,5,4,3,0,11,10,6,2] [] [] t165993 = true := by
  dsimp only [t165993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194801_ok]
  decide +kernel
def t165992 : CertTree := (.conflictDup 3 6 7 10)
theorem t165992_ok : checkTreeNode 11 72 12 [1,0,5,4,3,11,0,10,6,2] [] [] t165992 = true := by
  decide +kernel
def t165991 : CertTree := (.conflictDup 1 3 7 9)
theorem t165991_ok : checkTreeNode 11 72 12 [1,11,5,4,3,0,0,10,6,2] [] [] t165991 = true := by
  decide +kernel
def t165990 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t165990_ok : checkTreeNode 11 72 12 [1,0,5,4,3,0,0,10,6,2] [11] [] t165990 = true := by
  decide +kernel
def t165989 : CertTree := (.advance 2 5 t194800)
theorem t165989_ok : checkTreeNode 11 72 12 [1,0,5,4,3,0,10,11,6,2] [] [] t165989 = true := by
  dsimp only [t165989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194800_ok]
  decide +kernel
def t165988 : CertTree := (.dual 8 [(1,p 0x2a520e2106162882),(1,p 0x4210)] [])
theorem t165988_ok : checkTreeNode 11 72 12 [1,0,5,4,3,11,10,0,6,2] [] [] t165988 = true := by
  decide +kernel
def t165987 : CertTree := (.conflictDup 0 2 2 5)
theorem t165987_ok : checkTreeNode 11 72 12 [1,11,5,4,3,0,10,0,6,2] [] [] t165987 = true := by
  decide +kernel
def t165986 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t165986_ok : checkTreeNode 11 72 12 [1,0,5,4,3,0,10,0,6,2] [11] [] t165986 = true := by
  decide +kernel
def t165985 : CertTree := (.advance 2 5 t194799)
theorem t165985_ok : checkTreeNode 11 72 12 [1,0,5,4,3,0,11,6,8,2] [] [] t165985 = true := by
  dsimp only [t165985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194799_ok]
  decide +kernel
def t165984 : CertTree := (.conflictDup 4 6 7 9)
theorem t165984_ok : checkTreeNode 11 72 12 [1,0,5,4,3,11,0,6,8,2] [] [] t165984 = true := by
  decide +kernel
def t165983 : CertTree := (.conflictDup 1 3 7 10)
theorem t165983_ok : checkTreeNode 11 72 12 [1,11,5,4,3,0,0,6,8,2] [] [] t165983 = true := by
  decide +kernel
def t165982 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t165982_ok : checkTreeNode 11 72 12 [1,0,5,4,3,0,0,6,8,2] [11] [] t165982 = true := by
  decide +kernel
def t165981 : CertTree := (.branch false t194796 [(2,t194797),(5,t194798)])
theorem t165981_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,11,9,8,2] [] [] t165981 = true := by
  dsimp only [t165981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194796_ok,t194797_ok,t194798_ok]
  decide +kernel
def t165980 : CertTree := (.branch false t194793 [(2,t194794),(6,t194795)])
theorem t165980_ok : checkTreeNode 11 72 12 [1,5,0,4,3,11,0,9,8,2] [] [] t165980 = true := by
  dsimp only [t165980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194793_ok,t194794_ok,t194795_ok]
  decide +kernel
def t165979 : CertTree := (.conflictDup 0 3 7 9)
theorem t165979_ok : checkTreeNode 11 72 12 [1,5,11,4,3,0,0,9,8,2] [] [] t165979 = true := by
  decide +kernel
def t165978 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t165978_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,0,9,8,2] [11] [] t165978 = true := by
  decide +kernel
def t165977 : CertTree := (.branch false t194790 [(2,t194791),(5,t194792)])
theorem t165977_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,9,11,8,2] [] [] t165977 = true := by
  dsimp only [t165977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194790_ok,t194791_ok,t194792_ok]
  decide +kernel
def t165976 : CertTree := (.branch false t194787 [(2,t194788),(7,t194789)])
theorem t165976_ok : checkTreeNode 11 72 12 [1,5,0,4,3,11,9,0,8,2] [] [] t165976 = true := by
  dsimp only [t165976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194787_ok,t194788_ok,t194789_ok]
  decide +kernel
def t165975 : CertTree := (.branch false t194784 [(5,t194785),(7,t194786)])
theorem t165975_ok : checkTreeNode 11 72 12 [1,5,11,4,3,0,9,0,8,2] [] [] t165975 = true := by
  dsimp only [t165975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194784_ok,t194785_ok,t194786_ok]
  decide +kernel
def t165974 : CertTree := (.dual 9998 [(833,p 0x2a520e3c731439882c518828c2),(2500,p 0x421034631418c6)] [])
theorem t165974_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,9,0,8,2] [11] [] t165974 = true := by
  decide +kernel
def t165973 : CertTree := (.advance 4 6 t194783)
theorem t165973_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,0,11,8,2] [] [] t165973 = true := by
  dsimp only [t165973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194783_ok]
  decide +kernel
def t165972 : CertTree := (.advance 4 6 t194782)
theorem t165972_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,11,0,8,2] [] [] t165972 = true := by
  dsimp only [t165972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194782_ok]
  decide +kernel
def t165971 : CertTree := (.conflictDup 1 3 3 6)
theorem t165971_ok : checkTreeNode 11 72 12 [1,5,11,4,3,9,0,0,8,2] [] [] t165971 = true := by
  decide +kernel
def t165970 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t165970_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,0,0,8,2] [11] [] t165970 = true := by
  decide +kernel
def t165969 : CertTree := (.branch false t194779 [(2,t194780),(5,t194781)])
theorem t165969_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,10,8,9,2] [] [] t165969 = true := by
  dsimp only [t165969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194779_ok,t194780_ok,t194781_ok]
  decide +kernel
def t165968 : CertTree := (.conflictDup 5 7 7 10)
theorem t165968_ok : checkTreeNode 11 72 12 [1,5,0,4,3,11,9,8,10,2] [] [] t165968 = true := by
  decide +kernel
def t165967 : CertTree := (.conflictDup 1 4 7 10)
theorem t165967_ok : checkTreeNode 11 72 12 [1,5,11,4,3,0,9,8,10,2] [] [] t165967 = true := by
  decide +kernel
def t165966 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t165966_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,9,8,10,2] [11] [] t165966 = true := by
  decide +kernel
def t165965 : CertTree := (.conflictDup 5 7 7 9)
theorem t165965_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,10,8,11,2] [] [] t165965 = true := by
  decide +kernel
def t165964 : CertTree := (.conflictDup 2 5 6 8)
theorem t165964_ok : checkTreeNode 11 72 12 [1,5,11,4,3,9,10,8,0,2] [] [] t165964 = true := by
  decide +kernel
def t165963 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t165963_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,10,8,0,2] [11] [] t165963 = true := by
  decide +kernel
def t165962 : CertTree := (.branch false t194776 [(2,t194777),(5,t194778)])
theorem t165962_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,8,10,9,2] [] [] t165962 = true := by
  dsimp only [t165962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194776_ok,t194777_ok,t194778_ok]
  decide +kernel
def t165961 : CertTree := (.branch false t194773 [(2,t194774),(7,t194775)])
theorem t165961_ok : checkTreeNode 11 72 12 [1,5,0,4,3,10,8,0,9,2] [] [] t165961 = true := by
  dsimp only [t165961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194773_ok,t194774_ok,t194775_ok]
  decide +kernel
def t165960 : CertTree := (.conflictDup 5 7 7 9)
theorem t165960_ok : checkTreeNode 11 72 12 [1,5,0,4,3,11,8,9,10,2] [] [] t165960 = true := by
  decide +kernel
def t165959 : CertTree := (.conflictDup 0 4 7 10)
theorem t165959_ok : checkTreeNode 11 72 12 [1,5,11,4,3,0,8,9,10,2] [] [] t165959 = true := by
  decide +kernel
def t165958 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t165958_ok : checkTreeNode 11 72 12 [1,5,0,4,3,0,8,9,10,2] [11] [] t165958 = true := by
  decide +kernel
def t165957 : CertTree := (.advance 4 6 t194772)
theorem t165957_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,8,10,11,2] [] [] t165957 = true := by
  dsimp only [t165957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194772_ok]
  decide +kernel
def t165956 : CertTree := (.conflictDup 2 5 6 8)
theorem t165956_ok : checkTreeNode 11 72 12 [1,5,11,4,3,9,8,10,0,2] [] [] t165956 = true := by
  decide +kernel
def t165955 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165955_ok : checkTreeNode 11 72 12 [1,5,0,4,3,9,8,10,0,2] [11] [] t165955 = true := by
  decide +kernel
def t165954 : CertTree := (.advance 8 10 t194771)
theorem t165954_ok : checkTreeNode 11 72 12 [1,5,0,4,3,8,0,9,10,2] [] [] t165954 = true := by
  dsimp only [t165954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194771_ok]
  decide +kernel
def t165953 : CertTree := (.branch false t194768 [(2,t194769),(8,t194770)])
theorem t165953_ok : checkTreeNode 11 72 12 [1,5,0,4,3,8,10,9,0,2] [] [] t165953 = true := by
  dsimp only [t165953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194768_ok,t194769_ok,t194770_ok]
  decide +kernel
def t165952 : CertTree := (.advance 8 10 t194767)
theorem t165952_ok : checkTreeNode 11 72 12 [1,5,0,4,3,8,9,0,10,2] [] [] t165952 = true := by
  dsimp only [t165952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194767_ok]
  decide +kernel
def t165951 : CertTree := (.branch false t194764 [(2,t194765),(8,t194766)])
theorem t165951_ok : checkTreeNode 11 72 12 [1,5,0,4,3,8,9,10,0,2] [] [] t165951 = true := by
  dsimp only [t165951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194764_ok,t194765_ok,t194766_ok]
  decide +kernel
def t129388 : CertTree := (.conflictDup 3 6 7 10)
theorem t129388_ok : checkTreeNode 11 72 11 [1,0,0,4,3,10,5,9,6,2] [] [] t129388 = true := by
  decide +kernel
def t129387 : CertTree := (.conflictDup 2 5 7 10)
theorem t129387_ok : checkTreeNode 11 72 11 [1,0,10,4,3,0,5,9,6,2] [] [] t129387 = true := by
  decide +kernel
def t129386 : CertTree := (.advance 0 2 t166006)
theorem t129386_ok : checkTreeNode 11 72 11 [1,10,0,4,3,0,5,9,6,2] [] [] t129386 = true := by
  dsimp only [t129386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166006_ok]
  decide +kernel
def t129385 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t129385_ok : checkTreeNode 11 72 11 [1,0,0,4,3,0,5,9,6,2] [10] [] t129385 = true := by
  decide +kernel
def t129384 : CertTree := (.conflictDup 3 6 7 9)
theorem t129384_ok : checkTreeNode 11 72 11 [1,0,0,4,3,9,5,10,6,2] [] [] t129384 = true := by
  decide +kernel
def t129383 : CertTree := (.conflictDup 2 4 5 7)
theorem t129383_ok : checkTreeNode 11 72 11 [1,0,10,4,3,9,5,0,6,2] [] [] t129383 = true := by
  decide +kernel
def t129382 : CertTree := (.advance 0 2 t166005)
theorem t129382_ok : checkTreeNode 11 72 11 [1,10,0,4,3,9,5,0,6,2] [] [] t129382 = true := by
  dsimp only [t129382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166005_ok]
  decide +kernel
def t129381 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t129381_ok : checkTreeNode 11 72 11 [1,0,0,4,3,9,5,0,6,2] [10] [] t129381 = true := by
  decide +kernel
def t129380 : CertTree := (.conflictDup 2 5 7 9)
theorem t129380_ok : checkTreeNode 11 72 11 [1,0,9,4,3,0,5,10,6,2] [] [] t129380 = true := by
  decide +kernel
def t129379 : CertTree := (.conflictDup 2 4 4 6)
theorem t129379_ok : checkTreeNode 11 72 11 [1,0,9,4,3,10,5,0,6,2] [] [] t129379 = true := by
  decide +kernel
def t129378 : CertTree := (.advance 0 2 t166004)
theorem t129378_ok : checkTreeNode 11 72 11 [1,10,9,4,3,0,5,0,6,2] [] [] t129378 = true := by
  dsimp only [t129378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166004_ok]
  decide +kernel
def t129377 : CertTree := (.dual 9999 [(667,p 0x15290726398a1cc4162082),(666,p 0x15290722398a1cc4122082),(1334,p 0x1084)] [])
theorem t129377_ok : checkTreeNode 11 72 11 [1,0,9,4,3,0,5,0,6,2] [10] [] t129377 = true := by
  decide +kernel
def t129376 : CertTree := (.branch false t166000 [(2,t166001),(5,t166002),(7,t166003)])
theorem t129376_ok : checkTreeNode 11 72 11 [1,9,0,4,3,0,5,0,6,2] [] [] t129376 = true := by
  dsimp only [t129376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166000_ok,t166001_ok,t166002_ok,t166003_ok]
  decide +kernel
def t129375 : CertTree := (.advance 6 8 t165999)
theorem t129375_ok : checkTreeNode 11 72 11 [1,8,0,4,3,0,5,6,10,2] [] [] t129375 = true := by
  dsimp only [t129375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165999_ok]
  decide +kernel
def t129374 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t129374_ok : checkTreeNode 11 72 11 [1,8,0,4,3,10,5,6,0,2] [] [] t129374 = true := by
  decide +kernel
def t129373 : CertTree := (.advance 6 8 t165998)
theorem t129373_ok : checkTreeNode 11 72 11 [1,8,10,4,3,0,5,6,0,2] [] [] t129373 = true := by
  dsimp only [t129373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165998_ok]
  decide +kernel
def t129372 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t129372_ok : checkTreeNode 11 72 11 [1,8,0,4,3,0,5,6,0,2] [10] [] t129372 = true := by
  decide +kernel
def t129371 : CertTree := (.conflictDup 5 7 7 9)
theorem t129371_ok : checkTreeNode 11 72 11 [1,0,0,4,3,5,10,6,9,2] [] [] t129371 = true := by
  decide +kernel
def t129370 : CertTree := (.conflictDup 2 5 7 10)
theorem t129370_ok : checkTreeNode 11 72 11 [1,0,10,4,3,5,0,6,9,2] [] [] t129370 = true := by
  decide +kernel
def t129369 : CertTree := (.conflictDup 0 2 8 10)
theorem t129369_ok : checkTreeNode 11 72 11 [1,10,0,4,3,5,0,6,9,2] [] [] t129369 = true := by
  decide +kernel
def t129368 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t129368_ok : checkTreeNode 11 72 11 [1,0,0,4,3,5,0,6,9,2] [10] [] t129368 = true := by
  decide +kernel
def t129367 : CertTree := (.branch false t165994 [(2,t165995),(6,t165996),(8,t165997)])
theorem t129367_ok : checkTreeNode 11 72 11 [1,9,0,4,3,5,0,6,0,2] [] [] t129367 = true := by
  dsimp only [t129367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165994_ok,t165995_ok,t165996_ok,t165997_ok]
  decide +kernel
def t129366 : CertTree := (.branch false t165990 [(1,t165991),(5,t165992),(6,t165993)])
theorem t129366_ok : checkTreeNode 11 72 11 [1,0,5,4,3,0,0,10,6,2] [] [] t129366 = true := by
  dsimp only [t129366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165990_ok,t165991_ok,t165992_ok,t165993_ok]
  decide +kernel
def t129365 : CertTree := (.branch false t165986 [(1,t165987),(5,t165988),(7,t165989)])
theorem t129365_ok : checkTreeNode 11 72 11 [1,0,5,4,3,0,10,0,6,2] [] [] t129365 = true := by
  dsimp only [t129365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165986_ok,t165987_ok,t165988_ok,t165989_ok]
  decide +kernel
def t129364 : CertTree := (.dual 10002 [(714,p 0x1554739839ca1ce4162882),(715,p 0x5511ce6122082),(2857,p 0x2239ce)] [])
theorem t129364_ok : checkTreeNode 11 72 11 [1,0,5,4,3,10,0,0,6,2] [] [] t129364 = true := by
  decide +kernel
def t129363 : CertTree := (.dual 10000 [(294,p 0x2aa9e398a),(1471,p 0x2a89e398a),(588,p 0x2a79e318a),(294,p 0x99e318c),(882,p 0x1e318c)] [])
theorem t129363_ok : checkTreeNode 11 72 11 [1,10,5,4,3,0,0,0,6,2] [] [] t129363 = true := by
  decide +kernel
def t129362 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t129362_ok : checkTreeNode 11 72 11 [1,0,5,4,3,0,0,0,6,2] [10] [] t129362 = true := by
  decide +kernel
def t129361 : CertTree := (.branch false t165982 [(1,t165983),(5,t165984),(6,t165985)])
theorem t129361_ok : checkTreeNode 11 72 11 [1,0,5,4,3,0,0,6,8,2] [] [] t129361 = true := by
  dsimp only [t129361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165982_ok,t165983_ok,t165984_ok,t165985_ok]
  decide +kernel
def t129360 : CertTree := (.branch false t165978 [(2,t165979),(5,t165980),(6,t165981)])
theorem t129360_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,0,9,8,2] [] [] t129360 = true := by
  dsimp only [t129360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165978_ok,t165979_ok,t165980_ok,t165981_ok]
  decide +kernel
def t129359 : CertTree := (.branch false t165974 [(2,t165975),(5,t165976),(7,t165977)])
theorem t129359_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,9,0,8,2] [] [] t129359 = true := by
  dsimp only [t129359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165974_ok,t165975_ok,t165976_ok,t165977_ok]
  decide +kernel
def t129358 : CertTree := (.branch false t165970 [(2,t165971),(6,t165972),(7,t165973)])
theorem t129358_ok : checkTreeNode 11 72 11 [1,5,0,4,3,9,0,0,8,2] [] [] t129358 = true := by
  dsimp only [t129358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165970_ok,t165971_ok,t165972_ok,t165973_ok]
  decide +kernel
def t129357 : CertTree := (.advance 8 10 t165969)
theorem t129357_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,10,8,9,2] [] [] t129357 = true := by
  dsimp only [t129357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165969_ok]
  decide +kernel
def t129356 : CertTree := (.conflictDup 3 6 7 9)
theorem t129356_ok : checkTreeNode 11 72 11 [1,5,0,4,3,10,0,8,9,2] [] [] t129356 = true := by
  decide +kernel
def t129355 : CertTree := (.conflictDup 1 4 7 10)
theorem t129355_ok : checkTreeNode 11 72 11 [1,5,10,4,3,0,0,8,9,2] [] [] t129355 = true := by
  decide +kernel
def t129354 : CertTree := (.dual 16 [(1,p 0x153c731431882c518828c2),(1,p 0x113c631431882c418820c2),(7,p 0x1e318c)] [])
theorem t129354_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,0,8,9,2] [10] [] t129354 = true := by
  decide +kernel
def t129353 : CertTree := (.branch false t165966 [(2,t165967),(5,t165968)])
theorem t129353_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,9,8,10,2] [] [] t129353 = true := by
  dsimp only [t129353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165966_ok,t165967_ok,t165968_ok]
  decide +kernel
def t129352 : CertTree := (.conflictDup 3 6 6 8)
theorem t129352_ok : checkTreeNode 11 72 11 [1,5,0,4,3,10,9,8,0,2] [] [] t129352 = true := by
  decide +kernel
def t129351 : CertTree := (.conflictDup 2 5 6 8)
theorem t129351_ok : checkTreeNode 11 72 11 [1,5,10,4,3,0,9,8,0,2] [] [] t129351 = true := by
  decide +kernel
def t129350 : CertTree := (.dual 10002 [(370,p 0x54a4a0524e4c8314418834618830c2),(618,p 0x54a4a0524e44731439882c518828c2),(61,p 0x2a4a503463143188),(247,p 0x5494a0318c),(432,p 0xa4a4318c),(309,p 0x5252),(1296,p 0x4a52)] [])
theorem t129350_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,9,8,0,2] [10] [] t129350 = true := by
  decide +kernel
def t129349 : CertTree := (.conflictDup 4 6 8 10)
theorem t129349_ok : checkTreeNode 11 72 11 [1,5,0,4,3,9,0,8,10,2] [] [] t129349 = true := by
  decide +kernel
def t129348 : CertTree := (.branch false t165963 [(2,t165964),(8,t165965)])
theorem t129348_ok : checkTreeNode 11 72 11 [1,5,0,4,3,9,10,8,0,2] [] [] t129348 = true := by
  dsimp only [t129348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165963_ok,t165964_ok,t165965_ok]
  decide +kernel
def t129347 : CertTree := (.conflictDup 0 3 3 6)
theorem t129347_ok : checkTreeNode 11 72 11 [1,5,10,4,3,9,0,8,0,2] [] [] t129347 = true := by
  decide +kernel
def t129346 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t129346_ok : checkTreeNode 11 72 11 [1,5,0,4,3,9,0,8,0,2] [10] [] t129346 = true := by
  decide +kernel
def t129345 : CertTree := (.advance 8 10 t165962)
theorem t129345_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,8,10,9,2] [] [] t129345 = true := by
  dsimp only [t129345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165962_ok]
  decide +kernel
def t129344 : CertTree := (.advance 8 10 t165961)
theorem t129344_ok : checkTreeNode 11 72 11 [1,5,0,4,3,10,8,0,9,2] [] [] t129344 = true := by
  dsimp only [t129344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165961_ok]
  decide +kernel
def t129343 : CertTree := (.dual 10002 [(1111,p 0x54a41c78e62873103186),(556,p 0x2a520e3c63143188)] [])
theorem t129343_ok : checkTreeNode 11 72 11 [1,5,10,4,3,0,8,0,9,2] [] [] t129343 = true := by
  decide +kernel
def t129342 : CertTree := (.dual 10002 [(370,p 0x2a520e4c8314418834618830c2),(618,p 0x2a520e44731439882c518828c2),(61,p 0x4a103463143188),(247,p 0x9420318c),(432,p 0x8420318c),(926,p 0x4210)] [])
theorem t129342_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,8,0,9,2] [10] [] t129342 = true := by
  decide +kernel
def t129341 : CertTree := (.branch false t165958 [(2,t165959),(5,t165960)])
theorem t129341_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,8,9,10,2] [] [] t129341 = true := by
  dsimp only [t129341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165958_ok,t165959_ok,t165960_ok]
  decide +kernel
def t129340 : CertTree := (.conflictDup 3 6 6 8)
theorem t129340_ok : checkTreeNode 11 72 11 [1,5,0,4,3,10,8,9,0,2] [] [] t129340 = true := by
  decide +kernel
def t129339 : CertTree := (.conflictDup 2 5 6 8)
theorem t129339_ok : checkTreeNode 11 72 11 [1,5,10,4,3,0,8,9,0,2] [] [] t129339 = true := by
  decide +kernel
def t129338 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e4c731439882c518820c2),(666,p 0x54a4a0524e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t129338_ok : checkTreeNode 11 72 11 [1,5,0,4,3,0,8,9,0,2] [10] [] t129338 = true := by
  decide +kernel
def t129337 : CertTree := (.conflictDup 4 6 8 10)
theorem t129337_ok : checkTreeNode 11 72 11 [1,5,0,4,3,9,8,0,10,2] [] [] t129337 = true := by
  decide +kernel
def t129336 : CertTree := (.branch false t165955 [(2,t165956),(8,t165957)])
theorem t129336_ok : checkTreeNode 11 72 11 [1,5,0,4,3,9,8,10,0,2] [] [] t129336 = true := by
  dsimp only [t129336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165955_ok,t165956_ok,t165957_ok]
  decide +kernel
def t129335 : CertTree := (.conflictDup 2 5 5 7)
theorem t129335_ok : checkTreeNode 11 72 11 [1,5,10,4,3,9,8,0,0,2] [] [] t129335 = true := by
  decide +kernel
def t129334 : CertTree := (.dual 10005 [(556,p 0x555290714830841442083c618830c2),(2777,p 0x54842018c6)] [])
theorem t129334_ok : checkTreeNode 11 72 11 [1,5,0,4,3,9,8,0,0,2] [10] [] t129334 = true := by
  decide +kernel
def t129333 : CertTree := (.advance 4 6 t165954)
theorem t129333_ok : checkTreeNode 11 72 11 [1,5,0,4,3,8,0,9,10,2] [] [] t129333 = true := by
  dsimp only [t129333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165954_ok]
  decide +kernel
def t129332 : CertTree := (.advance 4 6 t165953)
theorem t129332_ok : checkTreeNode 11 72 11 [1,5,0,4,3,8,10,9,0,2] [] [] t129332 = true := by
  dsimp only [t129332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165953_ok]
  decide +kernel
def t129331 : CertTree := (.conflictDup 1 3 3 6)
theorem t129331_ok : checkTreeNode 11 72 11 [1,5,10,4,3,8,0,9,0,2] [] [] t129331 = true := by
  decide +kernel
def t129330 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t129330_ok : checkTreeNode 11 72 11 [1,5,0,4,3,8,0,9,0,2] [10] [] t129330 = true := by
  decide +kernel
def t129329 : CertTree := (.advance 4 6 t165952)
theorem t129329_ok : checkTreeNode 11 72 11 [1,5,0,4,3,8,9,0,10,2] [] [] t129329 = true := by
  dsimp only [t129329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165952_ok]
  decide +kernel
def t129328 : CertTree := (.advance 4 6 t165951)
theorem t129328_ok : checkTreeNode 11 72 11 [1,5,0,4,3,8,9,10,0,2] [] [] t129328 = true := by
  dsimp only [t129328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165951_ok]
  decide +kernel
def t129327 : CertTree := (.conflictDup 2 5 5 7)
theorem t129327_ok : checkTreeNode 11 72 11 [1,5,10,4,3,8,9,0,0,2] [] [] t129327 = true := by
  decide +kernel
def t129326 : CertTree := (.dual 10005 [(556,p 0x555290714830841442083c618830c2),(2777,p 0x54842018c6)] [])
theorem t129326_ok : checkTreeNode 11 72 11 [1,5,0,4,3,8,9,0,0,2] [10] [] t129326 = true := by
  decide +kernel
def t89825 : CertTree := (.branch false t129385 [(1,t129386),(2,t129387),(5,t129388)])
theorem t89825_ok : checkTreeNode 11 72 10 [1,0,0,4,3,0,5,9,6,2] [] [] t89825 = true := by
  dsimp only [t89825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129385_ok,t129386_ok,t129387_ok,t129388_ok]
  decide +kernel
def t89824 : CertTree := (.branch false t129381 [(1,t129382),(2,t129383),(7,t129384)])
theorem t89824_ok : checkTreeNode 11 72 10 [1,0,0,4,3,9,5,0,6,2] [] [] t89824 = true := by
  dsimp only [t89824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129381_ok,t129382_ok,t129383_ok,t129384_ok]
  decide +kernel
def t89823 : CertTree := (.branch false t129377 [(1,t129378),(5,t129379),(7,t129380)])
theorem t89823_ok : checkTreeNode 11 72 10 [1,0,9,4,3,0,5,0,6,2] [] [] t89823 = true := by
  dsimp only [t89823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129377_ok,t129378_ok,t129379_ok,t129380_ok]
  decide +kernel
def t89822 : CertTree := (.advance 0 2 t129376)
theorem t89822_ok : checkTreeNode 11 72 10 [1,9,0,4,3,0,5,0,6,2] [] [] t89822 = true := by
  dsimp only [t89822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129376_ok]
  decide +kernel
def t89821 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t89821_ok : checkTreeNode 11 72 10 [1,0,0,4,3,0,5,0,6,2] [9] [] t89821 = true := by
  decide +kernel
def t89820 : CertTree := (.conflictDup 3 6 7 10)
theorem t89820_ok : checkTreeNode 11 72 10 [1,0,0,4,3,9,5,6,8,2] [] [] t89820 = true := by
  decide +kernel
def t89819 : CertTree := (.conflictDup 2 5 7 10)
theorem t89819_ok : checkTreeNode 11 72 10 [1,0,9,4,3,0,5,6,8,2] [] [] t89819 = true := by
  decide +kernel
def t89818 : CertTree := (.conflictDup 0 2 8 10)
theorem t89818_ok : checkTreeNode 11 72 10 [1,9,0,4,3,0,5,6,8,2] [] [] t89818 = true := by
  decide +kernel
def t89817 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t89817_ok : checkTreeNode 11 72 10 [1,0,0,4,3,0,5,6,8,2] [9] [] t89817 = true := by
  decide +kernel
def t89816 : CertTree := (.conflictDup 6 8 8 10)
theorem t89816_ok : checkTreeNode 11 72 10 [1,0,8,4,3,0,5,6,9,2] [] [] t89816 = true := by
  decide +kernel
def t89815 : CertTree := (.conflictDup 2 4 4 6)
theorem t89815_ok : checkTreeNode 11 72 10 [1,0,8,4,3,9,5,6,0,2] [] [] t89815 = true := by
  decide +kernel
def t89814 : CertTree := (.dual 10001 [(833,p 0x54a4a0524e4473143988),(834,p 0x54a4a04a4e3c73143188)] [])
theorem t89814_ok : checkTreeNode 11 72 10 [1,9,8,4,3,0,5,6,0,2] [] [] t89814 = true := by
  decide +kernel
def t89813 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t89813_ok : checkTreeNode 11 72 10 [1,0,8,4,3,0,5,6,0,2] [9] [] t89813 = true := by
  decide +kernel
def t89812 : CertTree := (.branch false t129372 [(2,t129373),(5,t129374),(8,t129375)])
theorem t89812_ok : checkTreeNode 11 72 10 [1,8,0,4,3,0,5,6,0,2] [] [] t89812 = true := by
  dsimp only [t89812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129372_ok,t129373_ok,t129374_ok,t129375_ok]
  decide +kernel
def t89811 : CertTree := (.branch false t129368 [(1,t129369),(2,t129370),(6,t129371)])
theorem t89811_ok : checkTreeNode 11 72 10 [1,0,0,4,3,5,0,6,9,2] [] [] t89811 = true := by
  dsimp only [t89811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129368_ok,t129369_ok,t129370_ok,t129371_ok]
  decide +kernel
def t89810 : CertTree := (.dual 10001 [(263,p 0x15292814938a4986962882),(1053,p 0xa94940a49c5922082),(789,p 0x29290a1082)] [])
theorem t89810_ok : checkTreeNode 11 72 10 [1,0,0,4,3,5,9,6,0,2] [] [] t89810 = true := by
  decide +kernel
def t89809 : CertTree := (.dual 10001 [(273,p 0x54a4a0a94730939441c81ce31a3082),(636,p 0x2a52504c839841ca1ce4162882),(1091,p 0x2a52501ce70a1082)] [])
theorem t89809_ok : checkTreeNode 11 72 10 [1,0,9,4,3,5,0,6,0,2] [] [] t89809 = true := by
  decide +kernel
def t89808 : CertTree := (.advance 0 2 t129367)
theorem t89808_ok : checkTreeNode 11 72 10 [1,9,0,4,3,5,0,6,0,2] [] [] t89808 = true := by
  dsimp only [t89808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129367_ok]
  decide +kernel
def t89807 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t89807_ok : checkTreeNode 11 72 10 [1,0,0,4,3,5,0,6,0,2] [9] [] t89807 = true := by
  decide +kernel
def t89806 : CertTree := (.branch false t129362 [(1,t129363),(5,t129364),(6,t129365),(7,t129366)])
theorem t89806_ok : checkTreeNode 11 72 10 [1,0,5,4,3,0,0,0,6,2] [] [] t89806 = true := by
  dsimp only [t89806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129362_ok,t129363_ok,t129364_ok,t129365_ok,t129366_ok]
  decide +kernel
def t89805 : CertTree := (.advance 8 10 t129361)
theorem t89805_ok : checkTreeNode 11 72 10 [1,0,5,4,3,0,0,6,8,2] [] [] t89805 = true := by
  dsimp only [t89805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129361_ok]
  decide +kernel
def t89804 : CertTree := (.advance 8 10 t129360)
theorem t89804_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,0,9,8,2] [] [] t89804 = true := by
  dsimp only [t89804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129360_ok]
  decide +kernel
def t89803 : CertTree := (.advance 8 10 t129359)
theorem t89803_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,9,0,8,2] [] [] t89803 = true := by
  dsimp only [t89803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129359_ok]
  decide +kernel
def t89802 : CertTree := (.advance 8 10 t129358)
theorem t89802_ok : checkTreeNode 11 72 10 [1,5,0,4,3,9,0,0,8,2] [] [] t89802 = true := by
  dsimp only [t89802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129358_ok]
  decide +kernel
def t89801 : CertTree := (.dual 4 [(1,p 0x5513c63143188),(1,p 0x39ce)] [])
theorem t89801_ok : checkTreeNode 11 72 10 [1,5,9,4,3,0,0,0,8,2] [] [] t89801 = true := by
  decide +kernel
def t89800 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t89800_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,0,0,8,2] [9] [] t89800 = true := by
  decide +kernel
def t89799 : CertTree := (.branch false t129354 [(2,t129355),(5,t129356),(6,t129357)])
theorem t89799_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,0,8,9,2] [] [] t89799 = true := by
  dsimp only [t89799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129354_ok,t129355_ok,t129356_ok,t129357_ok]
  decide +kernel
def t89798 : CertTree := (.branch false t129350 [(2,t129351),(5,t129352),(8,t129353)])
theorem t89798_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,9,8,0,2] [] [] t89798 = true := by
  dsimp only [t89798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129350_ok,t129351_ok,t129352_ok,t129353_ok]
  decide +kernel
def t89797 : CertTree := (.branch false t129346 [(2,t129347),(6,t129348),(8,t129349)])
theorem t89797_ok : checkTreeNode 11 72 10 [1,5,0,4,3,9,0,8,0,2] [] [] t89797 = true := by
  dsimp only [t89797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129346_ok,t129347_ok,t129348_ok,t129349_ok]
  decide +kernel
def t89796 : CertTree := (.dual 10000 [(588,p 0x1529282a88e62863103186),(588,p 0xa9494154473143188),(589,p 0xa9494113c63143188)] [])
theorem t89796_ok : checkTreeNode 11 72 10 [1,5,9,4,3,0,0,8,0,2] [] [] t89796 = true := by
  decide +kernel
def t89795 : CertTree := (.dual 10 [(1,p 0xa949415448314398834518828c2),(1,p 0x29291e318c)] [])
theorem t89795_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,0,8,0,2] [9] [] t89795 = true := by
  decide +kernel
def t89794 : CertTree := (.branch false t129342 [(2,t129343),(5,t129344),(7,t129345)])
theorem t89794_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,8,0,9,2] [] [] t89794 = true := by
  dsimp only [t89794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129342_ok,t129343_ok,t129344_ok,t129345_ok]
  decide +kernel
def t89793 : CertTree := (.branch false t129338 [(2,t129339),(5,t129340),(8,t129341)])
theorem t89793_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,8,9,0,2] [] [] t89793 = true := by
  dsimp only [t89793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129338_ok,t129339_ok,t129340_ok,t129341_ok]
  decide +kernel
def t89792 : CertTree := (.branch false t129334 [(2,t129335),(7,t129336),(8,t129337)])
theorem t89792_ok : checkTreeNode 11 72 10 [1,5,0,4,3,9,8,0,0,2] [] [] t89792 = true := by
  dsimp only [t89792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129334_ok,t129335_ok,t129336_ok,t129337_ok]
  decide +kernel
def t89791 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t89791_ok : checkTreeNode 11 72 10 [1,5,9,4,3,0,8,0,0,2] [] [] t89791 = true := by
  decide +kernel
def t89790 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t89790_ok : checkTreeNode 11 72 10 [1,5,0,4,3,0,8,0,0,2] [9] [] t89790 = true := by
  decide +kernel
def t89789 : CertTree := (.conflictDup 4 6 8 10)
theorem t89789_ok : checkTreeNode 11 72 10 [1,5,0,4,3,8,0,0,9,2] [] [] t89789 = true := by
  decide +kernel
def t89788 : CertTree := (.branch false t129330 [(2,t129331),(6,t129332),(8,t129333)])
theorem t89788_ok : checkTreeNode 11 72 10 [1,5,0,4,3,8,0,9,0,2] [] [] t89788 = true := by
  dsimp only [t89788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129330_ok,t129331_ok,t129332_ok,t129333_ok]
  decide +kernel
def t89787 : CertTree := (.branch false t129326 [(2,t129327),(7,t129328),(8,t129329)])
theorem t89787_ok : checkTreeNode 11 72 10 [1,5,0,4,3,8,9,0,0,2] [] [] t89787 = true := by
  dsimp only [t89787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129326_ok,t129327_ok,t129328_ok,t129329_ok]
  decide +kernel
def t89786 : CertTree := (.conflictDup 0 3 3 6)
theorem t89786_ok : checkTreeNode 11 72 10 [1,5,9,4,3,8,0,0,0,2] [] [] t89786 = true := by
  decide +kernel
def t89785 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t89785_ok : checkTreeNode 11 72 10 [1,5,0,4,3,8,0,0,0,2] [9] [] t89785 = true := by
  decide +kernel
def t54069 : CertTree := (.branch false t89821 [(1,t89822),(2,t89823),(5,t89824),(7,t89825)])
theorem t54069_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,5,0,6,2] [] [] t54069 = true := by
  dsimp only [t54069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89821_ok,t89822_ok,t89823_ok,t89824_ok,t89825_ok]
  decide +kernel
def t54068 : CertTree := (.branch false t89817 [(1,t89818),(2,t89819),(5,t89820)])
theorem t54068_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,5,6,8,2] [] [] t54068 = true := by
  dsimp only [t54068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89817_ok,t89818_ok,t89819_ok,t89820_ok]
  decide +kernel
def t54067 : CertTree := (.conflictDup 4 6 6 8)
theorem t54067_ok : checkTreeNode 11 72 9 [1,0,0,4,3,8,5,6,0,2] [] [] t54067 = true := by
  decide +kernel
def t54066 : CertTree := (.branch false t89813 [(1,t89814),(5,t89815),(8,t89816)])
theorem t54066_ok : checkTreeNode 11 72 9 [1,0,8,4,3,0,5,6,0,2] [] [] t54066 = true := by
  dsimp only [t54066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89813_ok,t89814_ok,t89815_ok,t89816_ok]
  decide +kernel
def t54065 : CertTree := (.advance 0 2 t89812)
theorem t54065_ok : checkTreeNode 11 72 9 [1,8,0,4,3,0,5,6,0,2] [] [] t54065 = true := by
  dsimp only [t54065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89812_ok]
  decide +kernel
def t54064 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t54064_ok : checkTreeNode 11 72 9 [1,0,0,4,3,0,5,6,0,2] [8] [] t54064 = true := by
  decide +kernel
def t54063 : CertTree := (.conflictDup 2 4 8 10)
theorem t54063_ok : checkTreeNode 11 72 9 [1,0,6,4,3,0,5,0,8,2] [] [] t54063 = true := by
  decide +kernel
def t54062 : CertTree := (.conflictDup 2 5 6 8)
theorem t54062_ok : checkTreeNode 11 72 9 [1,0,6,4,3,0,5,8,0,2] [] [] t54062 = true := by
  decide +kernel
def t54061 : CertTree := (.conflictDup 2 5 5 7)
theorem t54061_ok : checkTreeNode 11 72 9 [1,0,6,4,3,8,5,0,0,2] [] [] t54061 = true := by
  decide +kernel
def t54060 : CertTree := (.dual 10001 [(909,p 0xaaa520e4483143188),(455,p 0x55121071e398a),(909,p 0x55121071a318a)] [])
theorem t54060_ok : checkTreeNode 11 72 9 [1,8,6,4,3,0,5,0,0,2] [] [] t54060 = true := by
  decide +kernel
def t54059 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t54059_ok : checkTreeNode 11 72 9 [1,0,6,4,3,0,5,0,0,2] [8] [] t54059 = true := by
  decide +kernel
def t54058 : CertTree := (.branch false t89807 [(1,t89808),(2,t89809),(6,t89810),(8,t89811)])
theorem t54058_ok : checkTreeNode 11 72 9 [1,0,0,4,3,5,0,6,0,2] [] [] t54058 = true := by
  dsimp only [t54058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89807_ok,t89808_ok,t89809_ok,t89810_ok,t89811_ok]
  decide +kernel
def t54057 : CertTree := (.advance 2 4 t89806)
theorem t54057_ok : checkTreeNode 11 72 9 [1,0,5,4,3,0,0,0,6,2] [] [] t54057 = true := by
  dsimp only [t54057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89806_ok]
  decide +kernel
def t54056 : CertTree := (.advance 2 4 t89805)
theorem t54056_ok : checkTreeNode 11 72 9 [1,0,5,4,3,0,0,6,8,2] [] [] t54056 = true := by
  dsimp only [t54056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89805_ok]
  decide +kernel
def t54055 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882),(2,p 0x4a52)] [])
theorem t54055_ok : checkTreeNode 11 72 9 [1,0,5,4,3,0,8,6,0,2] [] [] t54055 = true := by
  decide +kernel
def t54054 : CertTree := (.dual 10 [(1,p 0x2a525054839841ca1ce4162882),(1,p 0x2a52501ce70a1082)] [])
theorem t54054_ok : checkTreeNode 11 72 9 [1,0,5,4,3,8,0,6,0,2] [] [] t54054 = true := by
  decide +kernel
def t54053 : CertTree := (.conflictDup 0 2 2 4)
theorem t54053_ok : checkTreeNode 11 72 9 [1,8,5,4,3,0,0,6,0,2] [] [] t54053 = true := by
  decide +kernel
def t54052 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t54052_ok : checkTreeNode 11 72 9 [1,0,5,4,3,0,0,6,0,2] [8] [] t54052 = true := by
  decide +kernel
def t54051 : CertTree := (.branch false t89800 [(2,t89801),(5,t89802),(6,t89803),(7,t89804)])
theorem t54051_ok : checkTreeNode 11 72 9 [1,5,0,4,3,0,0,0,8,2] [] [] t54051 = true := by
  dsimp only [t54051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89800_ok,t89801_ok,t89802_ok,t89803_ok,t89804_ok]
  decide +kernel
def t54050 : CertTree := (.branch false t89795 [(2,t89796),(5,t89797),(6,t89798),(8,t89799)])
theorem t54050_ok : checkTreeNode 11 72 9 [1,5,0,4,3,0,0,8,0,2] [] [] t54050 = true := by
  dsimp only [t54050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89795_ok,t89796_ok,t89797_ok,t89798_ok,t89799_ok]
  decide +kernel
def t54049 : CertTree := (.branch false t89790 [(2,t89791),(5,t89792),(7,t89793),(8,t89794)])
theorem t54049_ok : checkTreeNode 11 72 9 [1,5,0,4,3,0,8,0,0,2] [] [] t54049 = true := by
  dsimp only [t54049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89790_ok,t89791_ok,t89792_ok,t89793_ok,t89794_ok]
  decide +kernel
def t54048 : CertTree := (.branch false t89785 [(2,t89786),(6,t89787),(7,t89788),(8,t89789)])
theorem t54048_ok : checkTreeNode 11 72 9 [1,5,0,4,3,8,0,0,0,2] [] [] t54048 = true := by
  dsimp only [t54048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89785_ok,t89786_ok,t89787_ok,t89788_ok,t89789_ok]
  decide +kernel
def t54047 : CertTree := (.dual 10001 [(667,p 0x155554483143188),(666,p 0xaaa99e398a),(1334,p 0xaa279a318a)] [])
theorem t54047_ok : checkTreeNode 11 72 9 [1,5,8,4,3,0,0,0,0,2] [] [] t54047 = true := by
  decide +kernel
def t54046 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t54046_ok : checkTreeNode 11 72 9 [1,5,0,4,3,0,0,0,0,2] [8] [] t54046 = true := by
  decide +kernel
def t27772 : CertTree := (.advance 8 10 t54069)
theorem t27772_ok : checkTreeNode 11 72 8 [1,0,0,4,3,0,5,0,6,2] [] [] t27772 = true := by
  dsimp only [t27772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54069_ok]
  decide +kernel
def t27771 : CertTree := (.branch false t54064 [(1,t54065),(2,t54066),(5,t54067),(8,t54068)])
theorem t27771_ok : checkTreeNode 11 72 8 [1,0,0,4,3,0,5,6,0,2] [] [] t27771 = true := by
  dsimp only [t27771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54064_ok,t54065_ok,t54066_ok,t54067_ok,t54068_ok]
  decide +kernel
def t27770 : CertTree := (.branch false t54059 [(1,t54060),(5,t54061),(7,t54062),(8,t54063)])
theorem t27770_ok : checkTreeNode 11 72 8 [1,0,6,4,3,0,5,0,0,2] [] [] t27770 = true := by
  dsimp only [t27770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54059_ok,t54060_ok,t54061_ok,t54062_ok,t54063_ok]
  decide +kernel
def t27769 : CertTree := (.advance 4 6 t54058)
theorem t27769_ok : checkTreeNode 11 72 8 [1,0,0,4,3,5,0,6,0,2] [] [] t27769 = true := by
  dsimp only [t27769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54058_ok]
  decide +kernel
def t27768 : CertTree := (.advance 8 10 t54057)
theorem t27768_ok : checkTreeNode 11 72 8 [1,0,5,4,3,0,0,0,6,2] [] [] t27768 = true := by
  dsimp only [t27768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54057_ok]
  decide +kernel
def t27767 : CertTree := (.branch false t54052 [(1,t54053),(5,t54054),(6,t54055),(8,t54056)])
theorem t27767_ok : checkTreeNode 11 72 8 [1,0,5,4,3,0,0,6,0,2] [] [] t27767 = true := by
  dsimp only [t27767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54052_ok,t54053_ok,t54054_ok,t54055_ok,t54056_ok]
  decide +kernel
def t27766 : CertTree := (.branch false t54046 [(2,t54047),(5,t54048),(6,t54049),(7,t54050),(8,t54051)])
theorem t27766_ok : checkTreeNode 11 72 8 [1,5,0,4,3,0,0,0,0,2] [] [] t27766 = true := by
  dsimp only [t27766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54046_ok,t54047_ok,t54048_ok,t54049_ok,t54050_ok,t54051_ok]
  decide +kernel
def t11478 : CertTree := (.advance 3 5 t27772)
theorem t11478_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,5,0,6,2] [] [] t11478 = true := by
  dsimp only [t11478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27772_ok]
  decide +kernel
def t11477 : CertTree := (.advance 3 5 t27771)
theorem t11477_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,5,6,0,2] [] [] t11477 = true := by
  dsimp only [t11477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27771_ok]
  decide +kernel
def t11476 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11476_ok : checkTreeNode 11 72 7 [1,0,0,4,3,6,5,0,0,2] [] [] t11476 = true := by
  decide +kernel
def t11475 : CertTree := (.advance 3 5 t27770)
theorem t11475_ok : checkTreeNode 11 72 7 [1,0,6,4,3,0,5,0,0,2] [] [] t11475 = true := by
  dsimp only [t11475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27770_ok]
  decide +kernel
def t11474 : CertTree := (.conflictDup 0 2 3 5)
theorem t11474_ok : checkTreeNode 11 72 7 [1,6,0,4,3,0,5,0,0,2] [] [] t11474 = true := by
  decide +kernel
def t11473 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t11473_ok : checkTreeNode 11 72 7 [1,0,0,4,3,0,5,0,0,2] [6] [] t11473 = true := by
  decide +kernel
def t11472 : CertTree := (.conflictDup 4 6 8 10)
theorem t11472_ok : checkTreeNode 11 72 7 [1,0,0,4,3,5,0,0,6,2] [] [] t11472 = true := by
  decide +kernel
def t11471 : CertTree := (.advance 3 5 t27769)
theorem t11471_ok : checkTreeNode 11 72 7 [1,0,0,4,3,5,0,6,0,2] [] [] t11471 = true := by
  dsimp only [t11471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27769_ok]
  decide +kernel
def t11470 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11470_ok : checkTreeNode 11 72 7 [1,0,0,4,3,5,6,0,0,2] [] [] t11470 = true := by
  decide +kernel
def t11469 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11469_ok : checkTreeNode 11 72 7 [1,0,6,4,3,5,0,0,0,2] [] [] t11469 = true := by
  decide +kernel
def t11468 : CertTree := (.conflictDup 0 2 3 5)
theorem t11468_ok : checkTreeNode 11 72 7 [1,6,0,4,3,5,0,0,0,2] [] [] t11468 = true := by
  decide +kernel
def t11467 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t11467_ok : checkTreeNode 11 72 7 [1,0,0,4,3,5,0,0,0,2] [6] [] t11467 = true := by
  decide +kernel
def t11466 : CertTree := (.advance 3 5 t27768)
theorem t11466_ok : checkTreeNode 11 72 7 [1,0,5,4,3,0,0,0,6,2] [] [] t11466 = true := by
  dsimp only [t11466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27768_ok]
  decide +kernel
def t11465 : CertTree := (.advance 3 5 t27767)
theorem t11465_ok : checkTreeNode 11 72 7 [1,0,5,4,3,0,0,6,0,2] [] [] t11465 = true := by
  dsimp only [t11465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27767_ok]
  decide +kernel
def t11464 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x2a4210)] [])
theorem t11464_ok : checkTreeNode 11 72 7 [1,0,5,4,3,0,6,0,0,2] [] [] t11464 = true := by
  decide +kernel
def t11463 : CertTree := (.conflictDup 2 4 4 6)
theorem t11463_ok : checkTreeNode 11 72 7 [1,0,5,4,3,6,0,0,0,2] [] [] t11463 = true := by
  decide +kernel
def t11462 : CertTree := (.conflictDup 0 2 3 5)
theorem t11462_ok : checkTreeNode 11 72 7 [1,6,5,4,3,0,0,0,0,2] [] [] t11462 = true := by
  decide +kernel
def t11461 : CertTree := (.dual 30 [(1,p 0x15555548314398818c3162882),(2,p 0xaaaaa2398a18c4122082),(2,p 0x5553cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t11461_ok : checkTreeNode 11 72 7 [1,0,5,4,3,0,0,0,0,2] [6] [] t11461 = true := by
  decide +kernel
def t11460 : CertTree := (.advance 3 5 t27766)
theorem t11460_ok : checkTreeNode 11 72 7 [1,5,0,4,3,0,0,0,0,2] [] [] t11460 = true := by
  dsimp only [t11460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27766_ok]
  decide +kernel
def t3636 : CertTree := (.branch false t11473 [(1,t11474),(2,t11475),(5,t11476),(7,t11477),(8,t11478)])
theorem t3636_ok : checkTreeNode 11 72 6 [1,0,0,4,3,0,5,0,0,2] [] [] t3636 = true := by
  dsimp only [t3636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11473_ok,t11474_ok,t11475_ok,t11476_ok,t11477_ok,t11478_ok]
  decide +kernel
def t3635 : CertTree := (.branch false t11467 [(1,t11468),(2,t11469),(6,t11470),(7,t11471),(8,t11472)])
theorem t3635_ok : checkTreeNode 11 72 6 [1,0,0,4,3,5,0,0,0,2] [] [] t3635 = true := by
  dsimp only [t3635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11467_ok,t11468_ok,t11469_ok,t11470_ok,t11471_ok,t11472_ok]
  decide +kernel
def t3634 : CertTree := (.branch false t11461 [(1,t11462),(5,t11463),(6,t11464),(7,t11465),(8,t11466)])
theorem t3634_ok : checkTreeNode 11 72 6 [1,0,5,4,3,0,0,0,0,2] [] [] t3634 = true := by
  dsimp only [t3634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11461_ok,t11462_ok,t11463_ok,t11464_ok,t11465_ok,t11466_ok]
  decide +kernel
def t3633 : CertTree := (.advance 0 2 t11460)
theorem t3633_ok : checkTreeNode 11 72 6 [1,5,0,4,3,0,0,0,0,2] [] [] t3633 = true := by
  dsimp only [t3633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11460_ok]
  decide +kernel
end Pure11L72
