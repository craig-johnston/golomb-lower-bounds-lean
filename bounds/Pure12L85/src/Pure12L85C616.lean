import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210774 : CertTree := (.conflictDup 2 4 6 8)
theorem t210774_ok : checkTreeNode 12 85 17 [1,12,7,16,4,10,8,15,6,3,2] [] [] t210774 = true := by
  decide +kernel
def t210773 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210773_ok : checkTreeNode 12 85 17 [1,12,7,0,4,10,8,15,6,3,2] [16] [] t210773 = true := by
  decide +kernel
def t209859 : CertTree := (.conflictDup 0 3 7 9)
theorem t209859_ok : checkTreeNode 12 85 16 [1,12,8,10,4,0,7,15,6,3,2] [] [] t209859 = true := by
  decide +kernel
def t209858 : CertTree := (.conflictDup 2 5 5 7)
theorem t209858_ok : checkTreeNode 12 85 16 [1,12,8,10,4,15,7,0,6,3,2] [] [] t209858 = true := by
  decide +kernel
def t209857 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209857_ok : checkTreeNode 12 85 16 [1,12,8,10,4,0,7,0,6,3,2] [15] [] t209857 = true := by
  decide +kernel
def t209856 : CertTree := (.branch false t210773 [(3,t210774)])
theorem t209856_ok : checkTreeNode 12 85 16 [1,12,7,0,4,10,8,15,6,3,2] [] [] t209856 = true := by
  dsimp only [t209856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210773_ok,t210774_ok]
  decide +kernel
def t209855 : CertTree := (.conflictDup 2 4 4 7)
theorem t209855_ok : checkTreeNode 12 85 16 [1,12,7,15,4,10,8,0,6,3,2] [] [] t209855 = true := by
  decide +kernel
def t209854 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t209854_ok : checkTreeNode 12 85 16 [1,12,7,0,4,10,8,0,6,3,2] [15] [] t209854 = true := by
  decide +kernel
def t209853 : CertTree := (.conflictDup 2 5 7 9)
theorem t209853_ok : checkTreeNode 12 85 16 [1,12,7,10,4,0,8,15,6,3,2] [] [] t209853 = true := by
  decide +kernel
def t209852 : CertTree := (.conflictDup 1 3 4 6)
theorem t209852_ok : checkTreeNode 12 85 16 [1,12,7,10,4,15,8,0,6,3,2] [] [] t209852 = true := by
  decide +kernel
def t209851 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209851_ok : checkTreeNode 12 85 16 [1,12,7,10,4,0,8,0,6,3,2] [15] [] t209851 = true := by
  decide +kernel
def t206692 : CertTree := (.conflictDup 3 6 7 11)
theorem t206692_ok : checkTreeNode 12 85 15 [1,0,10,8,4,13,7,14,6,3,2] [] [] t206692 = true := by
  decide +kernel
def t206691 : CertTree := (.conflictDup 1 3 4 7)
theorem t206691_ok : checkTreeNode 12 85 15 [1,14,10,8,4,13,7,0,6,3,2] [] [] t206691 = true := by
  decide +kernel
def t206690 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206690_ok : checkTreeNode 12 85 15 [1,0,10,8,4,13,7,0,6,3,2] [14] [] t206690 = true := by
  decide +kernel
def t206689 : CertTree := (.branch false t209857 [(5,t209858),(7,t209859)])
theorem t206689_ok : checkTreeNode 12 85 15 [1,12,8,10,4,0,7,0,6,3,2] [] [] t206689 = true := by
  dsimp only [t206689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209857_ok,t209858_ok,t209859_ok]
  decide +kernel
def t206688 : CertTree := (.branch false t209854 [(3,t209855),(7,t209856)])
theorem t206688_ok : checkTreeNode 12 85 15 [1,12,7,0,4,10,8,0,6,3,2] [] [] t206688 = true := by
  dsimp only [t206688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209854_ok,t209855_ok,t209856_ok]
  decide +kernel
def t206687 : CertTree := (.branch false t209851 [(5,t209852),(7,t209853)])
theorem t206687_ok : checkTreeNode 12 85 15 [1,12,7,10,4,0,8,0,6,3,2] [] [] t206687 = true := by
  dsimp only [t206687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209851_ok,t209852_ok,t209853_ok]
  decide +kernel
def t197621 : CertTree := (.conflictDup 2 5 7 10)
theorem t197621_ok : checkTreeNode 12 85 14 [1,0,10,8,4,0,7,13,6,3,2] [] [] t197621 = true := by
  decide +kernel
def t197620 : CertTree := (.branch false t206690 [(1,t206691),(7,t206692)])
theorem t197620_ok : checkTreeNode 12 85 14 [1,0,10,8,4,13,7,0,6,3,2] [] [] t197620 = true := by
  dsimp only [t197620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206690_ok,t206691_ok,t206692_ok]
  decide +kernel
def t197619 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t197619_ok : checkTreeNode 12 85 14 [1,13,10,8,4,0,7,0,6,3,2] [] [] t197619 = true := by
  decide +kernel
def t197618 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t197618_ok : checkTreeNode 12 85 14 [1,0,10,8,4,0,7,0,6,3,2] [13] [] t197618 = true := by
  decide +kernel
def t197617 : CertTree := (.conflictDup 2 5 7 11)
theorem t197617_ok : checkTreeNode 12 85 14 [1,0,8,12,4,10,7,13,6,3,2] [] [] t197617 = true := by
  decide +kernel
def t197616 : CertTree := (.conflictDup 1 3 4 7)
theorem t197616_ok : checkTreeNode 12 85 14 [1,13,8,12,4,10,7,0,6,3,2] [] [] t197616 = true := by
  decide +kernel
def t197615 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197615_ok : checkTreeNode 12 85 14 [1,0,8,12,4,10,7,0,6,3,2] [13] [] t197615 = true := by
  decide +kernel
def t197614 : CertTree := (.conflictDup 2 5 7 10)
theorem t197614_ok : checkTreeNode 12 85 14 [1,0,8,10,4,12,7,13,6,3,2] [] [] t197614 = true := by
  decide +kernel
def t197613 : CertTree := (.conflictDup 0 2 3 5)
theorem t197613_ok : checkTreeNode 12 85 14 [1,13,8,10,4,12,7,0,6,3,2] [] [] t197613 = true := by
  decide +kernel
def t197612 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197612_ok : checkTreeNode 12 85 14 [1,0,8,10,4,12,7,0,6,3,2] [13] [] t197612 = true := by
  decide +kernel
def t197611 : CertTree := (.advance 3 5 t206689)
theorem t197611_ok : checkTreeNode 12 85 14 [1,12,8,10,4,0,7,0,6,3,2] [] [] t197611 = true := by
  dsimp only [t197611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206689_ok]
  decide +kernel
def t197610 : CertTree := (.conflictDup 4 7 7 10)
theorem t197610_ok : checkTreeNode 12 85 14 [1,0,7,12,4,10,8,13,6,3,2] [] [] t197610 = true := by
  decide +kernel
def t197609 : CertTree := (.conflictDup 0 2 4 6)
theorem t197609_ok : checkTreeNode 12 85 14 [1,13,7,12,4,10,8,0,6,3,2] [] [] t197609 = true := by
  decide +kernel
def t197608 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197608_ok : checkTreeNode 12 85 14 [1,0,7,12,4,10,8,0,6,3,2] [13] [] t197608 = true := by
  decide +kernel
def t197607 : CertTree := (.advance 4 6 t206688)
theorem t197607_ok : checkTreeNode 12 85 14 [1,12,7,0,4,10,8,0,6,3,2] [] [] t197607 = true := by
  dsimp only [t197607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206688_ok]
  decide +kernel
def t197606 : CertTree := (.conflictDup 4 7 7 11)
theorem t197606_ok : checkTreeNode 12 85 14 [1,0,7,10,4,12,8,13,6,3,2] [] [] t197606 = true := by
  decide +kernel
def t197605 : CertTree := (.conflictDup 1 3 5 7)
theorem t197605_ok : checkTreeNode 12 85 14 [1,13,7,10,4,12,8,0,6,3,2] [] [] t197605 = true := by
  decide +kernel
def t197604 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197604_ok : checkTreeNode 12 85 14 [1,0,7,10,4,12,8,0,6,3,2] [13] [] t197604 = true := by
  decide +kernel
def t197603 : CertTree := (.advance 3 5 t206687)
theorem t197603_ok : checkTreeNode 12 85 14 [1,12,7,10,4,0,8,0,6,3,2] [] [] t197603 = true := by
  dsimp only [t197603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206687_ok]
  decide +kernel
def t178049 : CertTree := (.branch false t197618 [(1,t197619),(5,t197620),(7,t197621)])
theorem t178049_ok : checkTreeNode 12 85 13 [1,0,10,8,4,0,7,0,6,3,2] [] [] t178049 = true := by
  dsimp only [t178049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197618_ok,t197619_ok,t197620_ok,t197621_ok]
  decide +kernel
def t178048 : CertTree := (.conflictDup 4 7 7 10)
theorem t178048_ok : checkTreeNode 12 85 13 [1,0,8,0,4,10,7,12,6,3,2] [] [] t178048 = true := by
  decide +kernel
def t178047 : CertTree := (.branch false t197615 [(1,t197616),(7,t197617)])
theorem t178047_ok : checkTreeNode 12 85 13 [1,0,8,12,4,10,7,0,6,3,2] [] [] t178047 = true := by
  dsimp only [t178047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197615_ok,t197616_ok,t197617_ok]
  decide +kernel
def t178046 : CertTree := (.conflictDup 0 3 4 7)
theorem t178046_ok : checkTreeNode 12 85 13 [1,12,8,0,4,10,7,0,6,3,2] [] [] t178046 = true := by
  decide +kernel
def t178045 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t178045_ok : checkTreeNode 12 85 13 [1,0,8,0,4,10,7,0,6,3,2] [12] [] t178045 = true := by
  decide +kernel
def t178044 : CertTree := (.conflictDup 2 4 7 9)
theorem t178044_ok : checkTreeNode 12 85 13 [1,0,8,10,4,0,7,12,6,3,2] [] [] t178044 = true := by
  decide +kernel
def t178043 : CertTree := (.branch false t197612 [(1,t197613),(7,t197614)])
theorem t178043_ok : checkTreeNode 12 85 13 [1,0,8,10,4,12,7,0,6,3,2] [] [] t178043 = true := by
  dsimp only [t178043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197612_ok,t197613_ok,t197614_ok]
  decide +kernel
def t178042 : CertTree := (.advance 0 2 t197611)
theorem t178042_ok : checkTreeNode 12 85 13 [1,12,8,10,4,0,7,0,6,3,2] [] [] t178042 = true := by
  dsimp only [t178042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197611_ok]
  decide +kernel
def t178041 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t178041_ok : checkTreeNode 12 85 13 [1,0,8,10,4,0,7,0,6,3,2] [12] [] t178041 = true := by
  decide +kernel
def t178040 : CertTree := (.conflictDup 5 7 7 9)
theorem t178040_ok : checkTreeNode 12 85 13 [1,0,7,0,4,10,8,12,6,3,2] [] [] t178040 = true := by
  decide +kernel
def t178039 : CertTree := (.branch false t197608 [(1,t197609),(7,t197610)])
theorem t178039_ok : checkTreeNode 12 85 13 [1,0,7,12,4,10,8,0,6,3,2] [] [] t178039 = true := by
  dsimp only [t178039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197608_ok,t197609_ok,t197610_ok]
  decide +kernel
def t178038 : CertTree := (.advance 0 2 t197607)
theorem t178038_ok : checkTreeNode 12 85 13 [1,12,7,0,4,10,8,0,6,3,2] [] [] t178038 = true := by
  dsimp only [t178038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197607_ok]
  decide +kernel
def t178037 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t178037_ok : checkTreeNode 12 85 13 [1,0,7,0,4,10,8,0,6,3,2] [12] [] t178037 = true := by
  decide +kernel
def t178036 : CertTree := (.conflictDup 2 5 7 10)
theorem t178036_ok : checkTreeNode 12 85 13 [1,0,7,10,4,0,8,12,6,3,2] [] [] t178036 = true := by
  decide +kernel
def t178035 : CertTree := (.branch false t197604 [(1,t197605),(7,t197606)])
theorem t178035_ok : checkTreeNode 12 85 13 [1,0,7,10,4,12,8,0,6,3,2] [] [] t178035 = true := by
  dsimp only [t178035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197604_ok,t197605_ok,t197606_ok]
  decide +kernel
def t178034 : CertTree := (.advance 0 2 t197603)
theorem t178034_ok : checkTreeNode 12 85 13 [1,12,7,10,4,0,8,0,6,3,2] [] [] t178034 = true := by
  dsimp only [t178034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197603_ok]
  decide +kernel
def t178033 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t178033_ok : checkTreeNode 12 85 13 [1,0,7,10,4,0,8,0,6,3,2] [12] [] t178033 = true := by
  decide +kernel
def t145163 : CertTree := (.advance 3 5 t178049)
theorem t145163_ok : checkTreeNode 12 85 12 [1,0,10,8,4,0,7,0,6,3,2] [] [] t145163 = true := by
  dsimp only [t145163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178049_ok]
  decide +kernel
def t145162 : CertTree := (.branch false t178045 [(1,t178046),(3,t178047),(7,t178048)])
theorem t145162_ok : checkTreeNode 12 85 12 [1,0,8,0,4,10,7,0,6,3,2] [] [] t145162 = true := by
  dsimp only [t145162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178045_ok,t178046_ok,t178047_ok,t178048_ok]
  decide +kernel
def t145161 : CertTree := (.branch false t178041 [(1,t178042),(5,t178043),(7,t178044)])
theorem t145161_ok : checkTreeNode 12 85 12 [1,0,8,10,4,0,7,0,6,3,2] [] [] t145161 = true := by
  dsimp only [t145161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178041_ok,t178042_ok,t178043_ok,t178044_ok]
  decide +kernel
def t145160 : CertTree := (.branch false t178037 [(1,t178038),(3,t178039),(7,t178040)])
theorem t145160_ok : checkTreeNode 12 85 12 [1,0,7,0,4,10,8,0,6,3,2] [] [] t145160 = true := by
  dsimp only [t145160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178037_ok,t178038_ok,t178039_ok,t178040_ok]
  decide +kernel
def t145159 : CertTree := (.branch false t178033 [(1,t178034),(5,t178035),(7,t178036)])
theorem t145159_ok : checkTreeNode 12 85 12 [1,0,7,10,4,0,8,0,6,3,2] [] [] t145159 = true := by
  dsimp only [t145159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178033_ok,t178034_ok,t178035_ok,t178036_ok]
  decide +kernel
def t105836 : CertTree := (.dual 10001 [(234,p 0xb8e62873106922082),(351,p 0x78e62863105922082),(351,p 0x78e628631058e1882),(204,p 0x78e628631048e1882),(410,p 0x3c631448e1882),(146,p 0x3c631448a1082),(29,p 0x3c631438a1082),(1140,p 0x631838a1082)] [])
theorem t105836_ok : checkTreeNode 12 85 11 [1,0,0,8,4,0,7,10,6,3,2] [] [] t105836 = true := by
  decide +kernel
def t105835 : CertTree := (.dual 9998 [(833,p 0xb9683884185922082),(1667,p 0x842048a1082),(833,p 0x842038a1082)] [])
theorem t105835_ok : checkTreeNode 12 85 11 [1,0,0,8,4,10,7,0,6,3,2] [] [] t105835 = true := by
  decide +kernel
def t105834 : CertTree := (.advance 8 11 t145163)
theorem t105834_ok : checkTreeNode 12 85 11 [1,0,10,8,4,0,7,0,6,3,2] [] [] t105834 = true := by
  dsimp only [t105834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145163_ok]
  decide +kernel
def t105833 : CertTree := (.conflictDup 0 2 8 11)
theorem t105833_ok : checkTreeNode 12 85 11 [1,10,0,8,4,0,7,0,6,3,2] [] [] t105833 = true := by
  decide +kernel
def t105832 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t105832_ok : checkTreeNode 12 85 11 [1,0,0,8,4,0,7,0,6,3,2] [10] [] t105832 = true := by
  decide +kernel
def t105831 : CertTree := (.dual 10000 [(234,p 0xb8e628f1883122082),(351,p 0x78e628d1483122082),(351,p 0x78e628d14830e1882),(204,p 0x78e628d10830e1882),(410,p 0x78c628b10830e1882),(146,p 0x78c628b10830a1082),(29,p 0x1e318a14840a1082),(1140,p 0x318c10840a1082)] [])
theorem t105831_ok : checkTreeNode 12 85 11 [1,0,8,0,4,0,7,10,6,3,2] [] [] t105831 = true := by
  decide +kernel
def t105830 : CertTree := (.advance 8 11 t145162)
theorem t105830_ok : checkTreeNode 12 85 11 [1,0,8,0,4,10,7,0,6,3,2] [] [] t105830 = true := by
  dsimp only [t105830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145162_ok]
  decide +kernel
def t105829 : CertTree := (.advance 8 11 t145161)
theorem t105829_ok : checkTreeNode 12 85 11 [1,0,8,10,4,0,7,0,6,3,2] [] [] t105829 = true := by
  dsimp only [t105829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145161_ok]
  decide +kernel
def t105828 : CertTree := (.conflictDup 0 2 8 11)
theorem t105828_ok : checkTreeNode 12 85 11 [1,10,8,0,4,0,7,0,6,3,2] [] [] t105828 = true := by
  decide +kernel
def t105827 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t105827_ok : checkTreeNode 12 85 11 [1,0,8,0,4,0,7,0,6,3,2] [10] [] t105827 = true := by
  decide +kernel
def t105826 : CertTree := (.dual 16 [(2,p 0x88e628d1483122082),(1,p 0x1e318a14840e1882)] [])
theorem t105826_ok : checkTreeNode 12 85 11 [1,0,7,0,4,0,8,10,6,3,2] [] [] t105826 = true := by
  decide +kernel
def t105825 : CertTree := (.advance 8 11 t145160)
theorem t105825_ok : checkTreeNode 12 85 11 [1,0,7,0,4,10,8,0,6,3,2] [] [] t105825 = true := by
  dsimp only [t105825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145160_ok]
  decide +kernel
def t105824 : CertTree := (.advance 8 11 t145159)
theorem t105824_ok : checkTreeNode 12 85 11 [1,0,7,10,4,0,8,0,6,3,2] [] [] t105824 = true := by
  dsimp only [t105824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145159_ok]
  decide +kernel
def t105823 : CertTree := (.conflictDup 0 2 8 11)
theorem t105823_ok : checkTreeNode 12 85 11 [1,10,7,0,4,0,8,0,6,3,2] [] [] t105823 = true := by
  decide +kernel
def t105822 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t105822_ok : checkTreeNode 12 85 11 [1,0,7,0,4,0,8,0,6,3,2] [10] [] t105822 = true := by
  decide +kernel
def t67979 : CertTree := (.branch false t105832 [(1,t105833),(2,t105834),(5,t105835),(7,t105836)])
theorem t67979_ok : checkTreeNode 12 85 10 [1,0,0,8,4,0,7,0,6,3,2] [] [] t67979 = true := by
  dsimp only [t67979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105832_ok,t105833_ok,t105834_ok,t105835_ok,t105836_ok]
  decide +kernel
def t67978 : CertTree := (.branch false t105827 [(1,t105828),(3,t105829),(5,t105830),(7,t105831)])
theorem t67978_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,7,0,6,3,2] [] [] t67978 = true := by
  dsimp only [t67978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105827_ok,t105828_ok,t105829_ok,t105830_ok,t105831_ok]
  decide +kernel
def t67977 : CertTree := (.branch false t105822 [(1,t105823),(3,t105824),(5,t105825),(7,t105826)])
theorem t67977_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,8,0,6,3,2] [] [] t67977 = true := by
  dsimp only [t67977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105822_ok,t105823_ok,t105824_ok,t105825_ok,t105826_ok]
  decide +kernel
def t36531 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t36531_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,7,8,6,3,2] [] [] t36531 = true := by
  decide +kernel
def t36530 : CertTree := (.dual 20 [(1,p 0x5cb41c5a0c2d051e7962882),(2,p 0x21081638a1082),(2,p 0x21081238a1082),(2,p 0x1238a1082)] [])
theorem t36530_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,7,0,6,3,2] [] [] t36530 = true := by
  decide +kernel
def t36529 : CertTree := (.advance 8 10 t67979)
theorem t36529_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,7,0,6,3,2] [] [] t36529 = true := by
  dsimp only [t36529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67979_ok]
  decide +kernel
def t36528 : CertTree := (.advance 8 10 t67978)
theorem t36528_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,7,0,6,3,2] [] [] t36528 = true := by
  dsimp only [t36528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67978_ok]
  decide +kernel
def t36527 : CertTree := (.conflictDup 0 2 8 10)
theorem t36527_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,7,0,6,3,2] [] [] t36527 = true := by
  decide +kernel
def t36526 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36526_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,7,0,6,3,2] [8] [] t36526 = true := by
  decide +kernel
def t36525 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36525_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,0,8,6,3,2] [] [] t36525 = true := by
  decide +kernel
def t36524 : CertTree := (.advance 8 10 t67977)
theorem t36524_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,8,0,6,3,2] [] [] t36524 = true := by
  dsimp only [t36524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67977_ok]
  decide +kernel
def t36523 : CertTree := (.dual 10001 [(1667,p 0x5d11ce60e728d14830e1882),(1666,p 0x2239ce10840a1082),(1667,p 0x39ce)] [])
theorem t36523_ok : checkTreeNode 12 85 9 [1,0,7,0,4,8,0,0,6,3,2] [] [] t36523 = true := by
  decide +kernel
def t36522 : CertTree := (.dual 10001 [(714,p 0x5d7447314398818c3162882),(715,p 0x2a89e398a18c40e1882),(714,p 0x44f18c60a1082)] [])
theorem t36522_ok : checkTreeNode 12 85 9 [1,0,7,8,4,0,0,0,6,3,2] [] [] t36522 = true := by
  decide +kernel
def t36521 : CertTree := (.conflictDup 0 2 8 10)
theorem t36521_ok : checkTreeNode 12 85 9 [1,8,7,0,4,0,0,0,6,3,2] [] [] t36521 = true := by
  decide +kernel
def t36520 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t36520_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,0,0,6,3,2] [8] [] t36520 = true := by
  decide +kernel
def t18493 : CertTree := (.dual 2 [(1,p 0x44d18c51638a1082)] [])
theorem t18493_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,0,7,6,3,2] [] [] t18493 = true := by
  decide +kernel
def t18492 : CertTree := (.branch false t36526 [(1,t36527),(2,t36528),(3,t36529),(5,t36530),(7,t36531)])
theorem t18492_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,7,0,6,3,2] [] [] t18492 = true := by
  dsimp only [t18492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36526_ok,t36527_ok,t36528_ok,t36529_ok,t36530_ok,t36531_ok]
  decide +kernel
def t18491 : CertTree := (.conflictDup 4 6 8 11)
theorem t18491_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,0,0,6,3,2] [] [] t18491 = true := by
  decide +kernel
def t18490 : CertTree := (.conflictDup 3 5 8 11)
theorem t18490_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,0,0,6,3,2] [] [] t18490 = true := by
  decide +kernel
def t18489 : CertTree := (.branch false t36520 [(1,t36521),(3,t36522),(5,t36523),(6,t36524),(7,t36525)])
theorem t18489_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,0,0,6,3,2] [] [] t18489 = true := by
  dsimp only [t18489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36520_ok,t36521_ok,t36522_ok,t36523_ok,t36524_ok,t36525_ok]
  decide +kernel
def t18488 : CertTree := (.dual 4 [(1,p 0x4cf34631458e18c4),(1,p 0x113cd18c51618c6),(1,p 0x44739c18c6),(1,p 0x39ce)] [])
theorem t18488_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,0,0,6,3,2] [] [] t18488 = true := by
  decide +kernel
def t18487 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t18487_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,0,0,6,3,2] [7] [] t18487 = true := by
  decide +kernel
def t8628 : CertTree := (.dual 48 [(2,p 0x5d75c939889e6962882),(1,p 0x5d74c839879a5922082),(2,p 0x5d744839879a4922082),(3,p 0x5d144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t8628_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,0,0,3,2] [6] [] t8628 = true := by
  decide +kernel
def t8627 : CertTree := (.branch false t18487 [(1,t18488),(2,t18489),(3,t18490),(5,t18491),(6,t18492),(7,t18493)])
theorem t8627_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,0,0,6,3,2] [] [] t8627 = true := by
  dsimp only [t8627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18487_ok,t18488_ok,t18489_ok,t18490_ok,t18491_ok,t18492_ok,t18493_ok]
  decide +kernel
end Pure12L85
