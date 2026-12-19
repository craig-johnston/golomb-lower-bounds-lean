import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230574 : CertTree := (.conflictDup 0 4 7 10)
theorem t230574_ok : checkTreeNode 11 72 20 [1,6,11,9,4,10,2,19,5,3] [15] [] t230574 = true := by
  decide +kernel
def t230573 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230573_ok : checkTreeNode 11 72 20 [1,6,11,9,4,10,2,0,5,3] [19,15] [] t230573 = true := by
  decide +kernel
def t230401 : CertTree := (.branch false t230573 [(7,t230574)])
theorem t230401_ok : checkTreeNode 11 72 19 [1,6,11,9,4,10,2,0,5,3] [15] [] t230401 = true := by
  dsimp only [t230401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230573_ok,t230574_ok]
  decide +kernel
def t229939 : CertTree := (.conflictDup 3 7 7 10)
theorem t229939_ok : checkTreeNode 11 72 18 [1,6,12,10,4,9,2,17,5,3] [16] [] t229939 = true := by
  decide +kernel
def t229938 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229938_ok : checkTreeNode 11 72 18 [1,6,12,10,4,9,2,0,5,3] [17,16] [] t229938 = true := by
  decide +kernel
def t229937 : CertTree := (.advance 0 3 t230401)
theorem t229937_ok : checkTreeNode 11 72 18 [1,6,11,9,4,10,2,0,5,3] [15] [] t229937 = true := by
  dsimp only [t229937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230401_ok]
  decide +kernel
def t229936 : CertTree := (.conflictDup 0 5 5 10)
theorem t229936_ok : checkTreeNode 11 72 18 [1,11,14,5,4,17,2,6,7,3] [] [] t229936 = true := by
  decide +kernel
def t229935 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t229935_ok : checkTreeNode 11 72 18 [1,11,14,5,4,0,2,6,7,3] [17] [] t229935 = true := by
  decide +kernel
def t228813 : CertTree := (.conflictDup 2 5 6 10)
theorem t228813_ok : checkTreeNode 11 72 17 [1,6,12,10,4,9,2,16,5,3] [] [] t228813 = true := by
  decide +kernel
def t228812 : CertTree := (.branch false t229938 [(7,t229939)])
theorem t228812_ok : checkTreeNode 11 72 17 [1,6,12,10,4,9,2,0,5,3] [16] [] t228812 = true := by
  dsimp only [t228812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229938_ok,t229939_ok]
  decide +kernel
def t228811 : CertTree := (.advance 1 3 t229937)
theorem t228811_ok : checkTreeNode 11 72 17 [1,6,11,9,4,10,2,0,5,3] [15] [] t228811 = true := by
  dsimp only [t228811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229937_ok]
  decide +kernel
def t228810 : CertTree := (.branch false t229935 [(5,t229936)])
theorem t228810_ok : checkTreeNode 11 72 17 [1,11,14,5,4,0,2,6,7,3] [] [] t228810 = true := by
  dsimp only [t228810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229935_ok,t229936_ok]
  decide +kernel
def t226386 : CertTree := (.branch false t228812 [(7,t228813)])
theorem t226386_ok : checkTreeNode 11 72 16 [1,6,12,10,4,9,2,0,5,3] [] [] t226386 = true := by
  dsimp only [t226386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228812_ok,t228813_ok]
  decide +kernel
def t226385 : CertTree := (.conflictDup 3 6 7 10)
theorem t226385_ok : checkTreeNode 11 72 16 [1,6,11,9,4,10,2,15,5,3] [] [] t226385 = true := by
  decide +kernel
def t226384 : CertTree := (.advance 4 7 t228811)
theorem t226384_ok : checkTreeNode 11 72 16 [1,6,11,9,4,10,2,0,5,3] [15] [] t226384 = true := by
  dsimp only [t226384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228811_ok]
  decide +kernel
def t226383 : CertTree := (.advance 7 10 t228810)
theorem t226383_ok : checkTreeNode 11 72 16 [1,11,14,5,4,0,2,6,7,3] [] [] t226383 = true := by
  dsimp only [t226383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228810_ok]
  decide +kernel
def t221544 : CertTree := (.advance 4 7 t226386)
theorem t221544_ok : checkTreeNode 11 72 15 [1,6,12,10,4,9,2,0,5,3] [] [] t221544 = true := by
  dsimp only [t221544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226386_ok]
  decide +kernel
def t221543 : CertTree := (.branch false t226384 [(7,t226385)])
theorem t221543_ok : checkTreeNode 11 72 15 [1,6,11,9,4,10,2,0,5,3] [] [] t221543 = true := by
  dsimp only [t221543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226384_ok,t226385_ok]
  decide +kernel
def t221542 : CertTree := (.conflictDup 5 7 7 10)
theorem t221542_ok : checkTreeNode 11 72 15 [1,11,0,5,4,14,2,6,7,3] [] [] t221542 = true := by
  decide +kernel
def t221541 : CertTree := (.advance 6 9 t226383)
theorem t221541_ok : checkTreeNode 11 72 15 [1,11,14,5,4,0,2,6,7,3] [] [] t221541 = true := by
  dsimp only [t221541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226383_ok]
  decide +kernel
def t221540 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221540_ok : checkTreeNode 11 72 15 [1,11,0,5,4,0,2,6,7,3] [14] [] t221540 = true := by
  decide +kernel
def t221539 : CertTree := (.conflictDup 0 3 7 10)
theorem t221539_ok : checkTreeNode 11 72 15 [1,6,14,5,4,13,2,10,8,3] [] [] t221539 = true := by
  decide +kernel
def t221538 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221538_ok : checkTreeNode 11 72 15 [1,6,0,5,4,13,2,10,8,3] [14] [] t221538 = true := by
  decide +kernel
def t210454 : CertTree := (.advance 3 5 t221544)
theorem t210454_ok : checkTreeNode 11 72 14 [1,6,12,10,4,9,2,0,5,3] [] [] t210454 = true := by
  dsimp only [t210454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221544_ok]
  decide +kernel
def t210453 : CertTree := (.advance 4 6 t221543)
theorem t210453_ok : checkTreeNode 11 72 14 [1,6,11,9,4,10,2,0,5,3] [] [] t210453 = true := by
  dsimp only [t210453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221543_ok]
  decide +kernel
def t210452 : CertTree := (.branch false t221540 [(2,t221541),(5,t221542)])
theorem t210452_ok : checkTreeNode 11 72 14 [1,11,0,5,4,0,2,6,7,3] [] [] t210452 = true := by
  dsimp only [t210452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221540_ok,t221541_ok,t221542_ok]
  decide +kernel
def t210451 : CertTree := (.branch false t221538 [(2,t221539)])
theorem t210451_ok : checkTreeNode 11 72 14 [1,6,0,5,4,13,2,10,8,3] [] [] t210451 = true := by
  dsimp only [t210451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221538_ok,t221539_ok]
  decide +kernel
def t210450 : CertTree := (.conflictDup 2 4 7 9)
theorem t210450_ok : checkTreeNode 11 72 14 [1,6,13,5,4,0,2,10,8,3] [] [] t210450 = true := by
  decide +kernel
def t210449 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t210449_ok : checkTreeNode 11 72 14 [1,6,0,5,4,0,2,10,8,3] [13] [] t210449 = true := by
  decide +kernel
def t210448 : CertTree := (.conflictDup 3 7 7 9)
theorem t210448_ok : checkTreeNode 11 72 14 [1,6,0,5,4,10,2,13,8,3] [] [] t210448 = true := by
  decide +kernel
def t210447 : CertTree := (.conflictDup 1 3 3 6)
theorem t210447_ok : checkTreeNode 11 72 14 [1,6,13,5,4,10,2,0,8,3] [] [] t210447 = true := by
  decide +kernel
def t210446 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t210446_ok : checkTreeNode 11 72 14 [1,6,0,5,4,10,2,0,8,3] [13] [] t210446 = true := by
  decide +kernel
def t188804 : CertTree := (.conflictDup 2 5 7 10)
theorem t188804_ok : checkTreeNode 11 72 13 [1,0,6,10,4,7,2,12,5,3] [] [] t188804 = true := by
  decide +kernel
def t188803 : CertTree := (.conflictDup 0 2 4 7)
theorem t188803_ok : checkTreeNode 11 72 13 [1,12,6,10,4,7,2,0,5,3] [] [] t188803 = true := by
  decide +kernel
def t188802 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188802_ok : checkTreeNode 11 72 13 [1,0,6,10,4,7,2,0,5,3] [12] [] t188802 = true := by
  decide +kernel
def t188801 : CertTree := (.conflictDup 2 5 7 9)
theorem t188801_ok : checkTreeNode 11 72 13 [1,9,6,7,4,0,2,12,5,3] [] [] t188801 = true := by
  decide +kernel
def t188800 : CertTree := (.conflictDup 0 3 4 6)
theorem t188800_ok : checkTreeNode 11 72 13 [1,9,6,7,4,12,2,0,5,3] [] [] t188800 = true := by
  decide +kernel
def t188799 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188799_ok : checkTreeNode 11 72 13 [1,9,6,7,4,0,2,0,5,3] [12] [] t188799 = true := by
  decide +kernel
def t188798 : CertTree := (.conflictDup 3 5 6 8)
theorem t188798_ok : checkTreeNode 11 72 13 [1,6,0,10,4,9,2,12,5,3] [] [] t188798 = true := by
  decide +kernel
def t188797 : CertTree := (.advance 4 6 t210454)
theorem t188797_ok : checkTreeNode 11 72 13 [1,6,12,10,4,9,2,0,5,3] [] [] t188797 = true := by
  dsimp only [t188797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210454_ok]
  decide +kernel
def t188796 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t188796_ok : checkTreeNode 11 72 13 [1,6,0,10,4,9,2,0,5,3] [12] [] t188796 = true := by
  decide +kernel
def t188795 : CertTree := (.conflictDup 0 3 7 9)
theorem t188795_ok : checkTreeNode 11 72 13 [1,6,10,0,4,9,2,12,5,3] [] [] t188795 = true := by
  decide +kernel
def t188794 : CertTree := (.conflictDup 1 3 3 5)
theorem t188794_ok : checkTreeNode 11 72 13 [1,6,10,12,4,9,2,0,5,3] [] [] t188794 = true := by
  decide +kernel
def t188793 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t188793_ok : checkTreeNode 11 72 13 [1,6,10,0,4,9,2,0,5,3] [12] [] t188793 = true := by
  decide +kernel
def t188792 : CertTree := (.advance 3 5 t210453)
theorem t188792_ok : checkTreeNode 11 72 13 [1,6,11,9,4,10,2,0,5,3] [] [] t188792 = true := by
  dsimp only [t188792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210453_ok]
  decide +kernel
def t188791 : CertTree := (.conflictDup 5 7 8 10)
theorem t188791_ok : checkTreeNode 11 72 13 [1,8,0,6,4,12,2,5,11,3] [] [] t188791 = true := by
  decide +kernel
def t188790 : CertTree := (.conflictDup 0 3 6 10)
theorem t188790_ok : checkTreeNode 11 72 13 [1,8,12,6,4,0,2,5,11,3] [] [] t188790 = true := by
  decide +kernel
def t188789 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188789_ok : checkTreeNode 11 72 13 [1,8,0,6,4,0,2,5,11,3] [12] [] t188789 = true := by
  decide +kernel
def t188788 : CertTree := (.conflictDup 0 3 7 10)
theorem t188788_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,2,5,12,3] [] [] t188788 = true := by
  decide +kernel
def t188787 : CertTree := (.conflictDup 1 3 5 8)
theorem t188787_ok : checkTreeNode 11 72 13 [1,8,11,6,4,12,2,5,0,3] [] [] t188787 = true := by
  decide +kernel
def t188786 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t188786_ok : checkTreeNode 11 72 13 [1,8,11,6,4,0,2,5,0,3] [12] [] t188786 = true := by
  decide +kernel
def t188785 : CertTree := (.advance 7 9 t210452)
theorem t188785_ok : checkTreeNode 11 72 13 [1,11,0,5,4,0,2,6,7,3] [] [] t188785 = true := by
  dsimp only [t188785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210452_ok]
  decide +kernel
def t188784 : CertTree := (.branch false t210449 [(2,t210450),(5,t210451)])
theorem t188784_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,2,10,8,3] [] [] t188784 = true := by
  dsimp only [t188784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210449_ok,t210450_ok,t210451_ok]
  decide +kernel
def t188783 : CertTree := (.branch false t210446 [(2,t210447),(7,t210448)])
theorem t188783_ok : checkTreeNode 11 72 13 [1,6,0,5,4,10,2,0,8,3] [] [] t188783 = true := by
  dsimp only [t188783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210446_ok,t210447_ok,t210448_ok]
  decide +kernel
def t188782 : CertTree := (.conflictDup 5 7 8 10)
theorem t188782_ok : checkTreeNode 11 72 13 [1,6,0,5,4,12,2,8,11,3] [] [] t188782 = true := by
  decide +kernel
def t188781 : CertTree := (.conflictDup 0 3 7 9)
theorem t188781_ok : checkTreeNode 11 72 13 [1,6,12,5,4,0,2,8,11,3] [] [] t188781 = true := by
  decide +kernel
def t188780 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t188780_ok : checkTreeNode 11 72 13 [1,6,0,5,4,0,2,8,11,3] [12] [] t188780 = true := by
  decide +kernel
def t188779 : CertTree := (.conflictDup 4 6 8 10)
theorem t188779_ok : checkTreeNode 11 72 13 [1,6,0,5,4,11,2,8,12,3] [] [] t188779 = true := by
  decide +kernel
def t188778 : CertTree := (.conflictDup 2 5 5 8)
theorem t188778_ok : checkTreeNode 11 72 13 [1,6,12,5,4,11,2,8,0,3] [] [] t188778 = true := by
  decide +kernel
def t188777 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188777_ok : checkTreeNode 11 72 13 [1,6,0,5,4,11,2,8,0,3] [12] [] t188777 = true := by
  decide +kernel
def t158445 : CertTree := (.branch false t188802 [(1,t188803),(7,t188804)])
theorem t158445_ok : checkTreeNode 11 72 12 [1,0,6,10,4,7,2,0,5,3] [] [] t158445 = true := by
  dsimp only [t158445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188802_ok,t188803_ok,t188804_ok]
  decide +kernel
def t158444 : CertTree := (.branch false t188799 [(5,t188800),(7,t188801)])
theorem t158444_ok : checkTreeNode 11 72 12 [1,9,6,7,4,0,2,0,5,3] [] [] t158444 = true := by
  dsimp only [t158444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188799_ok,t188800_ok,t188801_ok]
  decide +kernel
def t158443 : CertTree := (.branch false t188796 [(2,t188797),(7,t188798)])
theorem t158443_ok : checkTreeNode 11 72 12 [1,6,0,10,4,9,2,0,5,3] [] [] t158443 = true := by
  dsimp only [t158443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188796_ok,t188797_ok,t188798_ok]
  decide +kernel
def t158442 : CertTree := (.branch false t188793 [(3,t188794),(7,t188795)])
theorem t158442_ok : checkTreeNode 11 72 12 [1,6,10,0,4,9,2,0,5,3] [] [] t158442 = true := by
  dsimp only [t158442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188793_ok,t188794_ok,t188795_ok]
  decide +kernel
def t158441 : CertTree := (.conflictDup 4 6 7 9)
theorem t158441_ok : checkTreeNode 11 72 12 [1,6,0,9,4,11,2,10,5,3] [] [] t158441 = true := by
  decide +kernel
def t158440 : CertTree := (.conflictDup 0 3 7 10)
theorem t158440_ok : checkTreeNode 11 72 12 [1,6,11,9,4,0,2,10,5,3] [] [] t158440 = true := by
  decide +kernel
def t158439 : CertTree := (.dual 9 [(1,p 0x3c731431882c318818c2),(1,p 0xf1cc51618c4)] [])
theorem t158439_ok : checkTreeNode 11 72 12 [1,6,0,9,4,0,2,10,5,3] [11] [] t158439 = true := by
  decide +kernel
def t158438 : CertTree := (.conflictDup 4 7 7 9)
theorem t158438_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,2,11,5,3] [] [] t158438 = true := by
  decide +kernel
def t158437 : CertTree := (.advance 5 7 t188792)
theorem t158437_ok : checkTreeNode 11 72 12 [1,6,11,9,4,10,2,0,5,3] [] [] t158437 = true := by
  dsimp only [t158437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188792_ok]
  decide +kernel
def t158436 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c418820c2),(1,p 0x842018c6)] [])
theorem t158436_ok : checkTreeNode 11 72 12 [1,6,0,9,4,10,2,0,5,3] [11] [] t158436 = true := by
  decide +kernel
def t158435 : CertTree := (.conflictDup 2 4 7 10)
theorem t158435_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,2,11,5,3] [] [] t158435 = true := by
  decide +kernel
def t158434 : CertTree := (.conflictDup 3 5 5 7)
theorem t158434_ok : checkTreeNode 11 72 12 [1,6,10,9,4,11,2,0,5,3] [] [] t158434 = true := by
  decide +kernel
def t158433 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t158433_ok : checkTreeNode 11 72 12 [1,6,10,9,4,0,2,0,5,3] [11] [] t158433 = true := by
  decide +kernel
def t158432 : CertTree := (.conflictDup 2 4 7 10)
theorem t158432_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,2,11,5,3] [] [] t158432 = true := by
  decide +kernel
def t158431 : CertTree := (.conflictDup 1 3 4 6)
theorem t158431_ok : checkTreeNode 11 72 12 [1,6,9,10,4,11,2,0,5,3] [] [] t158431 = true := by
  decide +kernel
def t158430 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t158430_ok : checkTreeNode 11 72 12 [1,6,9,10,4,0,2,0,5,3] [11] [] t158430 = true := by
  decide +kernel
def t158429 : CertTree := (.conflictDup 0 3 7 9)
theorem t158429_ok : checkTreeNode 11 72 12 [1,6,9,0,4,0,2,11,5,3] [10] [] t158429 = true := by
  decide +kernel
def t158428 : CertTree := (.conflictDup 1 3 4 6)
theorem t158428_ok : checkTreeNode 11 72 12 [1,6,9,0,4,11,2,0,5,3] [10] [] t158428 = true := by
  decide +kernel
def t158427 : CertTree := (.conflictDup 1 3 3 5)
theorem t158427_ok : checkTreeNode 11 72 12 [1,6,9,11,4,0,2,0,5,3] [10] [] t158427 = true := by
  decide +kernel
def t158426 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t158426_ok : checkTreeNode 11 72 12 [1,6,9,0,4,0,2,0,5,3] [11,10] [] t158426 = true := by
  decide +kernel
def t158425 : CertTree := (.conflictDup 1 3 7 9)
theorem t158425_ok : checkTreeNode 11 72 12 [1,6,10,0,4,0,2,11,5,3] [9] [] t158425 = true := by
  decide +kernel
def t158424 : CertTree := (.conflictDup 0 3 4 7)
theorem t158424_ok : checkTreeNode 11 72 12 [1,6,10,0,4,11,2,0,5,3] [9] [] t158424 = true := by
  decide +kernel
def t158423 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t158423_ok : checkTreeNode 11 72 12 [1,6,10,11,4,0,2,0,5,3] [9] [] t158423 = true := by
  decide +kernel
def t158422 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t158422_ok : checkTreeNode 11 72 12 [1,6,10,0,4,0,2,0,5,3] [11,9] [] t158422 = true := by
  decide +kernel
def t158421 : CertTree := (.branch false t188789 [(2,t188790),(5,t188791)])
theorem t158421_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,2,5,11,3] [] [] t158421 = true := by
  dsimp only [t158421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188789_ok,t188790_ok,t188791_ok]
  decide +kernel
def t158420 : CertTree := (.dual 10002 [(1333,p 0x54a4a0524e2c418820c2),(334,p 0x2a525029270e18c4)] [])
theorem t158420_ok : checkTreeNode 11 72 12 [1,8,0,6,4,11,2,5,0,3] [] [] t158420 = true := by
  decide +kernel
def t158419 : CertTree := (.branch false t188786 [(5,t188787),(8,t188788)])
theorem t158419_ok : checkTreeNode 11 72 12 [1,8,11,6,4,0,2,5,0,3] [] [] t158419 = true := by
  dsimp only [t158419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188786_ok,t188787_ok,t188788_ok]
  decide +kernel
def t158418 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t158418_ok : checkTreeNode 11 72 12 [1,8,0,6,4,0,2,5,0,3] [11] [] t158418 = true := by
  decide +kernel
def t158417 : CertTree := (.conflictDup 5 7 7 9)
theorem t158417_ok : checkTreeNode 11 72 12 [1,0,0,5,4,11,2,6,7,3] [] [] t158417 = true := by
  decide +kernel
def t158416 : CertTree := (.conflictDup 2 4 7 10)
theorem t158416_ok : checkTreeNode 11 72 12 [1,0,11,5,4,0,2,6,7,3] [] [] t158416 = true := by
  decide +kernel
def t158415 : CertTree := (.advance 0 2 t188785)
theorem t158415_ok : checkTreeNode 11 72 12 [1,11,0,5,4,0,2,6,7,3] [] [] t158415 = true := by
  dsimp only [t158415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188785_ok]
  decide +kernel
def t158414 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t158414_ok : checkTreeNode 11 72 12 [1,0,0,5,4,0,2,6,7,3] [11] [] t158414 = true := by
  decide +kernel
def t158413 : CertTree := (.advance 6 8 t188784)
theorem t158413_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,2,10,8,3] [] [] t158413 = true := by
  dsimp only [t158413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188784_ok]
  decide +kernel
def t158412 : CertTree := (.advance 5 7 t188783)
theorem t158412_ok : checkTreeNode 11 72 12 [1,6,0,5,4,10,2,0,8,3] [] [] t158412 = true := by
  dsimp only [t158412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188783_ok]
  decide +kernel
def t158411 : CertTree := (.branch false t188780 [(2,t188781),(5,t188782)])
theorem t158411_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,2,8,11,3] [] [] t158411 = true := by
  dsimp only [t158411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188780_ok,t188781_ok,t188782_ok]
  decide +kernel
def t158410 : CertTree := (.branch false t188777 [(2,t188778),(8,t188779)])
theorem t158410_ok : checkTreeNode 11 72 12 [1,6,0,5,4,11,2,8,0,3] [] [] t158410 = true := by
  dsimp only [t158410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188777_ok,t188778_ok,t188779_ok]
  decide +kernel
def t158409 : CertTree := (.dual 8 [(1,p 0x54a4a0524e4483143988)] [])
theorem t158409_ok : checkTreeNode 11 72 12 [1,6,11,5,4,0,2,8,0,3] [] [] t158409 = true := by
  decide +kernel
def t158408 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t158408_ok : checkTreeNode 11 72 12 [1,6,0,5,4,0,2,8,0,3] [11] [] t158408 = true := by
  decide +kernel
def t121489 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t121489_ok : checkTreeNode 11 72 11 [1,0,6,0,4,7,2,10,5,3] [] [] t121489 = true := by
  decide +kernel
def t121488 : CertTree := (.advance 4 6 t158445)
theorem t121488_ok : checkTreeNode 11 72 11 [1,0,6,10,4,7,2,0,5,3] [] [] t121488 = true := by
  dsimp only [t121488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158445_ok]
  decide +kernel
def t121487 : CertTree := (.conflictDup 0 2 4 6)
theorem t121487_ok : checkTreeNode 11 72 11 [1,10,6,0,4,7,2,0,5,3] [] [] t121487 = true := by
  decide +kernel
def t121486 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t121486_ok : checkTreeNode 11 72 11 [1,0,6,0,4,7,2,0,5,3] [10] [] t121486 = true := by
  decide +kernel
def t121485 : CertTree := (.advance 3 5 t158444)
theorem t121485_ok : checkTreeNode 11 72 11 [1,9,6,7,4,0,2,0,5,3] [] [] t121485 = true := by
  dsimp only [t121485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158444_ok]
  decide +kernel
def t121484 : CertTree := (.conflictDup 4 6 7 9)
theorem t121484_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,2,9,5,3] [] [] t121484 = true := by
  decide +kernel
def t121483 : CertTree := (.conflictDup 3 5 7 9)
theorem t121483_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,2,9,5,3] [] [] t121483 = true := by
  decide +kernel
def t121482 : CertTree := (.conflictDup 0 3 7 10)
theorem t121482_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,2,9,5,3] [] [] t121482 = true := by
  decide +kernel
def t121481 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121481_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,2,9,5,3] [10] [] t121481 = true := by
  decide +kernel
def t121480 : CertTree := (.conflictDup 4 7 7 9)
theorem t121480_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,2,10,5,3] [] [] t121480 = true := by
  decide +kernel
def t121479 : CertTree := (.advance 5 7 t158443)
theorem t121479_ok : checkTreeNode 11 72 11 [1,6,0,10,4,9,2,0,5,3] [] [] t121479 = true := by
  dsimp only [t121479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158443_ok]
  decide +kernel
def t121478 : CertTree := (.advance 5 7 t158442)
theorem t121478_ok : checkTreeNode 11 72 11 [1,6,10,0,4,9,2,0,5,3] [] [] t121478 = true := by
  dsimp only [t121478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158442_ok]
  decide +kernel
def t121477 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t121477_ok : checkTreeNode 11 72 11 [1,6,0,0,4,9,2,0,5,3] [10] [] t121477 = true := by
  decide +kernel
def t121476 : CertTree := (.branch false t158439 [(2,t158440),(5,t158441)])
theorem t121476_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,2,10,5,3] [] [] t121476 = true := by
  dsimp only [t121476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158439_ok,t158440_ok,t158441_ok]
  decide +kernel
def t121475 : CertTree := (.branch false t158436 [(2,t158437),(7,t158438)])
theorem t121475_ok : checkTreeNode 11 72 11 [1,6,0,9,4,10,2,0,5,3] [] [] t121475 = true := by
  dsimp only [t121475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158436_ok,t158437_ok,t158438_ok]
  decide +kernel
def t121474 : CertTree := (.branch false t158433 [(5,t158434),(7,t158435)])
theorem t121474_ok : checkTreeNode 11 72 11 [1,6,10,9,4,0,2,0,5,3] [] [] t121474 = true := by
  dsimp only [t121474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158433_ok,t158434_ok,t158435_ok]
  decide +kernel
def t121473 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t121473_ok : checkTreeNode 11 72 11 [1,6,0,9,4,0,2,0,5,3] [10] [] t121473 = true := by
  decide +kernel
def t121472 : CertTree := (.conflictDup 1 3 7 9)
theorem t121472_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,2,10,5,3] [] [] t121472 = true := by
  decide +kernel
def t121471 : CertTree := (.conflictDup 0 3 4 7)
theorem t121471_ok : checkTreeNode 11 72 11 [1,6,9,0,4,10,2,0,5,3] [] [] t121471 = true := by
  decide +kernel
def t121470 : CertTree := (.branch false t158430 [(5,t158431),(7,t158432)])
theorem t121470_ok : checkTreeNode 11 72 11 [1,6,9,10,4,0,2,0,5,3] [] [] t121470 = true := by
  dsimp only [t121470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158430_ok,t158431_ok,t158432_ok]
  decide +kernel
def t121469 : CertTree := (.branch false t158426 [(3,t158427),(5,t158428),(7,t158429)])
theorem t121469_ok : checkTreeNode 11 72 11 [1,6,9,0,4,0,2,0,5,3] [10] [] t121469 = true := by
  dsimp only [t121469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158426_ok,t158427_ok,t158428_ok,t158429_ok]
  decide +kernel
def t121468 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121468_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,2,10,5,3] [9] [] t121468 = true := by
  decide +kernel
def t121467 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t121467_ok : checkTreeNode 11 72 11 [1,6,0,0,4,10,2,0,5,3] [9] [] t121467 = true := by
  decide +kernel
def t121466 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t121466_ok : checkTreeNode 11 72 11 [1,6,0,10,4,0,2,0,5,3] [9] [] t121466 = true := by
  decide +kernel
def t121465 : CertTree := (.branch false t158422 [(3,t158423),(5,t158424),(7,t158425)])
theorem t121465_ok : checkTreeNode 11 72 11 [1,6,10,0,4,0,2,0,5,3] [9] [] t121465 = true := by
  dsimp only [t121465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158422_ok,t158423_ok,t158424_ok,t158425_ok]
  decide +kernel
def t121464 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121464_ok : checkTreeNode 11 72 11 [1,6,0,0,4,0,2,0,5,3] [10,9] [] t121464 = true := by
  decide +kernel
def t121463 : CertTree := (.branch false t158418 [(2,t158419),(5,t158420),(8,t158421)])
theorem t121463_ok : checkTreeNode 11 72 11 [1,8,0,6,4,0,2,5,0,3] [] [] t121463 = true := by
  dsimp only [t121463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158418_ok,t158419_ok,t158420_ok,t158421_ok]
  decide +kernel
def t121462 : CertTree := (.conflictDup 0 3 7 9)
theorem t121462_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,2,5,10,3] [] [] t121462 = true := by
  decide +kernel
def t121461 : CertTree := (.conflictDup 1 3 4 6)
theorem t121461_ok : checkTreeNode 11 72 11 [1,8,6,0,4,10,2,5,0,3] [] [] t121461 = true := by
  decide +kernel
def t121460 : CertTree := (.conflictDup 1 3 3 5)
theorem t121460_ok : checkTreeNode 11 72 11 [1,8,6,10,4,0,2,5,0,3] [] [] t121460 = true := by
  decide +kernel
def t121459 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121459_ok : checkTreeNode 11 72 11 [1,8,6,0,4,0,2,5,0,3] [10] [] t121459 = true := by
  decide +kernel
def t121458 : CertTree := (.branch false t158414 [(1,t158415),(2,t158416),(5,t158417)])
theorem t121458_ok : checkTreeNode 11 72 11 [1,0,0,5,4,0,2,6,7,3] [] [] t121458 = true := by
  dsimp only [t121458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158414_ok,t158415_ok,t158416_ok,t158417_ok]
  decide +kernel
def t121457 : CertTree := (.advance 8 10 t158413)
theorem t121457_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,2,10,8,3] [] [] t121457 = true := by
  dsimp only [t121457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158413_ok]
  decide +kernel
def t121456 : CertTree := (.advance 8 10 t158412)
theorem t121456_ok : checkTreeNode 11 72 11 [1,6,0,5,4,10,2,0,8,3] [] [] t121456 = true := by
  dsimp only [t121456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158412_ok]
  decide +kernel
def t121455 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t121455_ok : checkTreeNode 11 72 11 [1,6,10,5,4,0,2,0,8,3] [] [] t121455 = true := by
  decide +kernel
def t121454 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t121454_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,2,0,8,3] [10] [] t121454 = true := by
  decide +kernel
def t121453 : CertTree := (.branch false t158408 [(2,t158409),(5,t158410),(8,t158411)])
theorem t121453_ok : checkTreeNode 11 72 11 [1,6,0,5,4,0,2,8,0,3] [] [] t121453 = true := by
  dsimp only [t121453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158408_ok,t158409_ok,t158410_ok,t158411_ok]
  decide +kernel
def t82865 : CertTree := (.conflictDup 2 5 7 10)
theorem t82865_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,2,9,5,3] [] [] t82865 = true := by
  decide +kernel
def t82864 : CertTree := (.conflictDup 2 4 4 6)
theorem t82864_ok : checkTreeNode 11 72 10 [1,0,7,6,4,9,2,0,5,3] [] [] t82864 = true := by
  decide +kernel
def t82863 : CertTree := (.conflictDup 0 2 3 5)
theorem t82863_ok : checkTreeNode 11 72 10 [1,9,7,6,4,0,2,0,5,3] [] [] t82863 = true := by
  decide +kernel
def t82862 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82862_ok : checkTreeNode 11 72 10 [1,0,7,6,4,0,2,0,5,3] [9] [] t82862 = true := by
  decide +kernel
def t82861 : CertTree := (.branch false t121486 [(1,t121487),(3,t121488),(7,t121489)])
theorem t82861_ok : checkTreeNode 11 72 10 [1,0,6,0,4,7,2,0,5,3] [] [] t82861 = true := by
  dsimp only [t82861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121486_ok,t121487_ok,t121488_ok,t121489_ok]
  decide +kernel
def t82860 : CertTree := (.conflictDup 2 5 7 10)
theorem t82860_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,2,9,5,3] [] [] t82860 = true := by
  decide +kernel
def t82859 : CertTree := (.conflictDup 3 5 5 7)
theorem t82859_ok : checkTreeNode 11 72 10 [1,0,6,7,4,9,2,0,5,3] [] [] t82859 = true := by
  decide +kernel
def t82858 : CertTree := (.advance 0 2 t121485)
theorem t82858_ok : checkTreeNode 11 72 10 [1,9,6,7,4,0,2,0,5,3] [] [] t82858 = true := by
  dsimp only [t82858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121485_ok]
  decide +kernel
def t82857 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82857_ok : checkTreeNode 11 72 10 [1,0,6,7,4,0,2,0,5,3] [9] [] t82857 = true := by
  decide +kernel
def t82856 : CertTree := (.branch false t121481 [(2,t121482),(3,t121483),(5,t121484)])
theorem t82856_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,2,9,5,3] [] [] t82856 = true := by
  dsimp only [t82856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121481_ok,t121482_ok,t121483_ok,t121484_ok]
  decide +kernel
def t82855 : CertTree := (.branch false t121477 [(2,t121478),(3,t121479),(7,t121480)])
theorem t82855_ok : checkTreeNode 11 72 10 [1,6,0,0,4,9,2,0,5,3] [] [] t82855 = true := by
  dsimp only [t82855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121477_ok,t121478_ok,t121479_ok,t121480_ok]
  decide +kernel
def t82854 : CertTree := (.branch false t121473 [(2,t121474),(5,t121475),(7,t121476)])
theorem t82854_ok : checkTreeNode 11 72 10 [1,6,0,9,4,0,2,0,5,3] [] [] t82854 = true := by
  dsimp only [t82854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121473_ok,t121474_ok,t121475_ok,t121476_ok]
  decide +kernel
def t82853 : CertTree := (.branch false t121469 [(3,t121470),(5,t121471),(7,t121472)])
theorem t82853_ok : checkTreeNode 11 72 10 [1,6,9,0,4,0,2,0,5,3] [] [] t82853 = true := by
  dsimp only [t82853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121469_ok,t121470_ok,t121471_ok,t121472_ok]
  decide +kernel
def t82852 : CertTree := (.branch false t121464 [(2,t121465),(3,t121466),(5,t121467),(7,t121468)])
theorem t82852_ok : checkTreeNode 11 72 10 [1,6,0,0,4,0,2,0,5,3] [9] [] t82852 = true := by
  dsimp only [t82852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121464_ok,t121465_ok,t121466_ok,t121467_ok,t121468_ok]
  decide +kernel
def t82851 : CertTree := (.conflictDup 5 7 8 10)
theorem t82851_ok : checkTreeNode 11 72 10 [1,0,0,6,4,9,2,5,8,3] [] [] t82851 = true := by
  decide +kernel
def t82850 : CertTree := (.conflictDup 2 4 6 9)
theorem t82850_ok : checkTreeNode 11 72 10 [1,0,9,6,4,0,2,5,8,3] [] [] t82850 = true := by
  decide +kernel
def t82849 : CertTree := (.conflictDup 0 2 3 5)
theorem t82849_ok : checkTreeNode 11 72 10 [1,9,0,6,4,0,2,5,8,3] [] [] t82849 = true := by
  decide +kernel
def t82848 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t82848_ok : checkTreeNode 11 72 10 [1,0,0,6,4,0,2,5,8,3] [9] [] t82848 = true := by
  decide +kernel
def t82847 : CertTree := (.conflictDup 2 4 7 9)
theorem t82847_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,2,5,9,3] [] [] t82847 = true := by
  decide +kernel
def t82846 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t82846_ok : checkTreeNode 11 72 10 [1,0,8,6,4,9,2,5,0,3] [] [] t82846 = true := by
  decide +kernel
def t82845 : CertTree := (.conflictDup 0 2 3 5)
theorem t82845_ok : checkTreeNode 11 72 10 [1,9,8,6,4,0,2,5,0,3] [] [] t82845 = true := by
  decide +kernel
def t82844 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82844_ok : checkTreeNode 11 72 10 [1,0,8,6,4,0,2,5,0,3] [9] [] t82844 = true := by
  decide +kernel
def t82843 : CertTree := (.advance 3 5 t121463)
theorem t82843_ok : checkTreeNode 11 72 10 [1,8,0,6,4,0,2,5,0,3] [] [] t82843 = true := by
  dsimp only [t82843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121463_ok]
  decide +kernel
def t82842 : CertTree := (.conflictDup 3 5 8 10)
theorem t82842_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,2,5,9,3] [] [] t82842 = true := by
  decide +kernel
def t82841 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t82841_ok : checkTreeNode 11 72 10 [1,0,6,8,4,9,2,5,0,3] [] [] t82841 = true := by
  decide +kernel
def t82840 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t82840_ok : checkTreeNode 11 72 10 [1,9,6,8,4,0,2,5,0,3] [] [] t82840 = true := by
  decide +kernel
def t82839 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t82839_ok : checkTreeNode 11 72 10 [1,0,6,8,4,0,2,5,0,3] [9] [] t82839 = true := by
  decide +kernel
def t82838 : CertTree := (.branch false t121459 [(3,t121460),(5,t121461),(8,t121462)])
theorem t82838_ok : checkTreeNode 11 72 10 [1,8,6,0,4,0,2,5,0,3] [] [] t82838 = true := by
  dsimp only [t82838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121459_ok,t121460_ok,t121461_ok,t121462_ok]
  decide +kernel
def t82837 : CertTree := (.advance 8 10 t121458)
theorem t82837_ok : checkTreeNode 11 72 10 [1,0,0,5,4,0,2,6,7,3] [] [] t82837 = true := by
  dsimp only [t82837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121458_ok]
  decide +kernel
def t82836 : CertTree := (.branch false t121454 [(2,t121455),(5,t121456),(7,t121457)])
theorem t82836_ok : checkTreeNode 11 72 10 [1,6,0,5,4,0,2,0,8,3] [] [] t82836 = true := by
  dsimp only [t82836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121454_ok,t121455_ok,t121456_ok,t121457_ok]
  decide +kernel
def t82835 : CertTree := (.advance 6 8 t121453)
theorem t82835_ok : checkTreeNode 11 72 10 [1,6,0,5,4,0,2,8,0,3] [] [] t82835 = true := by
  dsimp only [t82835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121453_ok]
  decide +kernel
def t48930 : CertTree := (.branch false t82862 [(1,t82863),(5,t82864),(7,t82865)])
theorem t48930_ok : checkTreeNode 11 72 9 [1,0,7,6,4,0,2,0,5,3] [] [] t48930 = true := by
  dsimp only [t48930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82862_ok,t82863_ok,t82864_ok,t82865_ok]
  decide +kernel
def t48929 : CertTree := (.advance 5 7 t82861)
theorem t48929_ok : checkTreeNode 11 72 9 [1,0,6,0,4,7,2,0,5,3] [] [] t48929 = true := by
  dsimp only [t48929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82861_ok]
  decide +kernel
def t48928 : CertTree := (.branch false t82857 [(1,t82858),(5,t82859),(7,t82860)])
theorem t48928_ok : checkTreeNode 11 72 9 [1,0,6,7,4,0,2,0,5,3] [] [] t48928 = true := by
  dsimp only [t48928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82857_ok,t82858_ok,t82859_ok,t82860_ok]
  decide +kernel
def t48927 : CertTree := (.branch false t82852 [(2,t82853),(3,t82854),(5,t82855),(7,t82856)])
theorem t48927_ok : checkTreeNode 11 72 9 [1,6,0,0,4,0,2,0,5,3] [] [] t48927 = true := by
  dsimp only [t48927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82852_ok,t82853_ok,t82854_ok,t82855_ok,t82856_ok]
  decide +kernel
def t48926 : CertTree := (.branch false t82848 [(1,t82849),(2,t82850),(5,t82851)])
theorem t48926_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,2,5,8,3] [] [] t48926 = true := by
  dsimp only [t48926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82848_ok,t82849_ok,t82850_ok,t82851_ok]
  decide +kernel
def t48925 : CertTree := (.conflictDup 3 5 5 7)
theorem t48925_ok : checkTreeNode 11 72 9 [1,0,0,6,4,8,2,5,0,3] [] [] t48925 = true := by
  decide +kernel
def t48924 : CertTree := (.branch false t82844 [(1,t82845),(5,t82846),(8,t82847)])
theorem t48924_ok : checkTreeNode 11 72 9 [1,0,8,6,4,0,2,5,0,3] [] [] t48924 = true := by
  dsimp only [t48924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82844_ok,t82845_ok,t82846_ok,t82847_ok]
  decide +kernel
def t48923 : CertTree := (.advance 0 2 t82843)
theorem t48923_ok : checkTreeNode 11 72 9 [1,8,0,6,4,0,2,5,0,3] [] [] t48923 = true := by
  dsimp only [t48923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82843_ok]
  decide +kernel
def t48922 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t48922_ok : checkTreeNode 11 72 9 [1,0,0,6,4,0,2,5,0,3] [8] [] t48922 = true := by
  decide +kernel
def t48921 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t48921_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,2,5,8,3] [] [] t48921 = true := by
  decide +kernel
def t48920 : CertTree := (.dual 10002 [(476,p 0x54a4a0524e29261292911c83162882),(953,p 0x15292814938b14830e1882),(1190,p 0xa1082)] [])
theorem t48920_ok : checkTreeNode 11 72 9 [1,0,6,0,4,8,2,5,0,3] [] [] t48920 = true := by
  decide +kernel
def t48919 : CertTree := (.branch false t82839 [(1,t82840),(5,t82841),(8,t82842)])
theorem t48919_ok : checkTreeNode 11 72 9 [1,0,6,8,4,0,2,5,0,3] [] [] t48919 = true := by
  dsimp only [t48919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82839_ok,t82840_ok,t82841_ok,t82842_ok]
  decide +kernel
def t48918 : CertTree := (.advance 0 2 t82838)
theorem t48918_ok : checkTreeNode 11 72 9 [1,8,6,0,4,0,2,5,0,3] [] [] t48918 = true := by
  dsimp only [t48918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82838_ok]
  decide +kernel
def t48917 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t48917_ok : checkTreeNode 11 72 9 [1,0,6,0,4,0,2,5,0,3] [8] [] t48917 = true := by
  decide +kernel
def t48916 : CertTree := (.conflictDup 4 7 8 10)
theorem t48916_ok : checkTreeNode 11 72 9 [1,0,6,0,4,5,2,0,8,3] [] [] t48916 = true := by
  decide +kernel
def t48915 : CertTree := (.dual 10002 [(476,p 0x54a4a0524e29261292911c83162882),(953,p 0x15292814938b14830e1882),(1190,p 0xa1082)] [])
theorem t48915_ok : checkTreeNode 11 72 9 [1,0,6,0,4,5,2,8,0,3] [] [] t48915 = true := by
  decide +kernel
def t48914 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t48914_ok : checkTreeNode 11 72 9 [1,0,6,8,4,5,2,0,0,3] [] [] t48914 = true := by
  decide +kernel
def t48913 : CertTree := (.conflictDup 0 2 4 6)
theorem t48913_ok : checkTreeNode 11 72 9 [1,8,6,0,4,5,2,0,0,3] [] [] t48913 = true := by
  decide +kernel
def t48912 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t48912_ok : checkTreeNode 11 72 9 [1,0,6,0,4,5,2,0,0,3] [8] [] t48912 = true := by
  decide +kernel
def t48911 : CertTree := (.advance 3 5 t82837)
theorem t48911_ok : checkTreeNode 11 72 9 [1,0,0,5,4,0,2,6,7,3] [] [] t48911 = true := by
  dsimp only [t48911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82837_ok]
  decide +kernel
def t48910 : CertTree := (.conflictDup 6 8 8 10)
theorem t48910_ok : checkTreeNode 11 72 9 [1,0,6,5,4,0,2,8,7,3] [] [] t48910 = true := by
  decide +kernel
def t48909 : CertTree := (.conflictDup 5 7 8 10)
theorem t48909_ok : checkTreeNode 11 72 9 [1,0,6,5,4,8,2,0,7,3] [] [] t48909 = true := by
  decide +kernel
def t48908 : CertTree := (.conflictDup 0 2 3 5)
theorem t48908_ok : checkTreeNode 11 72 9 [1,8,6,5,4,0,2,0,7,3] [] [] t48908 = true := by
  decide +kernel
def t48907 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t48907_ok : checkTreeNode 11 72 9 [1,0,6,5,4,0,2,0,7,3] [8] [] t48907 = true := by
  decide +kernel
def t48906 : CertTree := (.advance 3 5 t82836)
theorem t48906_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,2,0,8,3] [] [] t48906 = true := by
  dsimp only [t48906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82836_ok]
  decide +kernel
def t48905 : CertTree := (.advance 3 5 t82835)
theorem t48905_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,2,8,0,3] [] [] t48905 = true := by
  dsimp only [t48905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82835_ok]
  decide +kernel
def t48904 : CertTree := (.dual 16 [(1,p 0x555290714830a4144a083c718838c2),(1,p 0x1544841c18c6),(3,p 0x4a52)] [])
theorem t48904_ok : checkTreeNode 11 72 9 [1,6,0,5,4,8,2,0,0,3] [] [] t48904 = true := by
  decide +kernel
def t48903 : CertTree := (.dual 6 [(1,p 0xaaa520e3c73143988)] [])
theorem t48903_ok : checkTreeNode 11 72 9 [1,6,8,5,4,0,2,0,0,3] [] [] t48903 = true := by
  decide +kernel
def t48902 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t48902_ok : checkTreeNode 11 72 9 [1,6,0,5,4,0,2,0,0,3] [8] [] t48902 = true := by
  decide +kernel
def t24790 : CertTree := (.dual 4 [(1,p 0x3c731458a1082),(1,p 0x38a1082)] [])
theorem t24790_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,2,7,5,3] [] [] t24790 = true := by
  decide +kernel
def t24789 : CertTree := (.dual 9998 [(833,p 0x15290714830a4147922082),(2500,p 0x38a1082)] [])
theorem t24789_ok : checkTreeNode 11 72 8 [1,0,0,6,4,7,2,0,5,3] [] [] t24789 = true := by
  decide +kernel
def t24788 : CertTree := (.advance 8 10 t48930)
theorem t24788_ok : checkTreeNode 11 72 8 [1,0,7,6,4,0,2,0,5,3] [] [] t24788 = true := by
  dsimp only [t24788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48930_ok]
  decide +kernel
def t24787 : CertTree := (.conflictDup 0 2 8 10)
theorem t24787_ok : checkTreeNode 11 72 8 [1,7,0,6,4,0,2,0,5,3] [] [] t24787 = true := by
  decide +kernel
def t24786 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t24786_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,2,0,5,3] [7] [] t24786 = true := by
  decide +kernel
def t24785 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t24785_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,2,7,5,3] [] [] t24785 = true := by
  decide +kernel
def t24784 : CertTree := (.advance 8 10 t48929)
theorem t24784_ok : checkTreeNode 11 72 8 [1,0,6,0,4,7,2,0,5,3] [] [] t24784 = true := by
  dsimp only [t24784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48929_ok]
  decide +kernel
def t24783 : CertTree := (.advance 8 10 t48928)
theorem t24783_ok : checkTreeNode 11 72 8 [1,0,6,7,4,0,2,0,5,3] [] [] t24783 = true := by
  dsimp only [t24783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48928_ok]
  decide +kernel
def t24782 : CertTree := (.conflictDup 0 2 8 10)
theorem t24782_ok : checkTreeNode 11 72 8 [1,7,6,0,4,0,2,0,5,3] [] [] t24782 = true := by
  decide +kernel
def t24781 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t24781_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,2,0,5,3] [7] [] t24781 = true := by
  decide +kernel
def t24780 : CertTree := (.advance 8 10 t48927)
theorem t24780_ok : checkTreeNode 11 72 8 [1,6,0,0,4,0,2,0,5,3] [] [] t24780 = true := by
  dsimp only [t24780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48927_ok]
  decide +kernel
def t24779 : CertTree := (.branch false t48922 [(1,t48923),(2,t48924),(5,t48925),(8,t48926)])
theorem t24779_ok : checkTreeNode 11 72 8 [1,0,0,6,4,0,2,5,0,3] [] [] t24779 = true := by
  dsimp only [t24779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48922_ok,t48923_ok,t48924_ok,t48925_ok,t48926_ok]
  decide +kernel
def t24778 : CertTree := (.branch false t48917 [(1,t48918),(3,t48919),(5,t48920),(8,t48921)])
theorem t24778_ok : checkTreeNode 11 72 8 [1,0,6,0,4,0,2,5,0,3] [] [] t24778 = true := by
  dsimp only [t24778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48917_ok,t48918_ok,t48919_ok,t48920_ok,t48921_ok]
  decide +kernel
def t24777 : CertTree := (.branch false t48912 [(1,t48913),(3,t48914),(7,t48915),(8,t48916)])
theorem t24777_ok : checkTreeNode 11 72 8 [1,0,6,0,4,5,2,0,0,3] [] [] t24777 = true := by
  dsimp only [t24777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48912_ok,t48913_ok,t48914_ok,t48915_ok,t48916_ok]
  decide +kernel
def t24776 : CertTree := (.advance 6 8 t48911)
theorem t24776_ok : checkTreeNode 11 72 8 [1,0,0,5,4,0,2,6,7,3] [] [] t24776 = true := by
  dsimp only [t24776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48911_ok]
  decide +kernel
def t24775 : CertTree := (.conflictDup 3 5 5 7)
theorem t24775_ok : checkTreeNode 11 72 8 [1,0,0,5,4,7,2,6,0,3] [] [] t24775 = true := by
  decide +kernel
def t24774 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t24774_ok : checkTreeNode 11 72 8 [1,0,7,5,4,0,2,6,0,3] [] [] t24774 = true := by
  decide +kernel
def t24773 : CertTree := (.conflictDup 0 2 6 8)
theorem t24773_ok : checkTreeNode 11 72 8 [1,7,0,5,4,0,2,6,0,3] [] [] t24773 = true := by
  decide +kernel
def t24772 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t24772_ok : checkTreeNode 11 72 8 [1,0,0,5,4,0,2,6,0,3] [7] [] t24772 = true := by
  decide +kernel
def t24771 : CertTree := (.branch false t48907 [(1,t48908),(5,t48909),(7,t48910)])
theorem t24771_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,2,0,7,3] [] [] t24771 = true := by
  dsimp only [t24771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48907_ok,t48908_ok,t48909_ok,t48910_ok]
  decide +kernel
def t24770 : CertTree := (.conflictDup 3 5 6 8)
theorem t24770_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,2,7,0,3] [] [] t24770 = true := by
  decide +kernel
def t24769 : CertTree := (.conflictDup 3 5 5 7)
theorem t24769_ok : checkTreeNode 11 72 8 [1,0,6,5,4,7,2,0,0,3] [] [] t24769 = true := by
  decide +kernel
def t24768 : CertTree := (.dual 10000 [(323,p 0x555250722318a),(322,p 0x55525071e318a),(323,p 0x55325071e318a),(1613,p 0x55121071e318a),(967,p 0x1544841c398c)] [])
theorem t24768_ok : checkTreeNode 11 72 8 [1,7,6,5,4,0,2,0,0,3] [] [] t24768 = true := by
  decide +kernel
def t24767 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t24767_ok : checkTreeNode 11 72 8 [1,0,6,5,4,0,2,0,0,3] [7] [] t24767 = true := by
  decide +kernel
def t24766 : CertTree := (.branch false t48902 [(2,t48903),(5,t48904),(7,t48905),(8,t48906)])
theorem t24766_ok : checkTreeNode 11 72 8 [1,6,0,5,4,0,2,0,0,3] [] [] t24766 = true := by
  dsimp only [t24766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48902_ok,t48903_ok,t48904_ok,t48905_ok,t48906_ok]
  decide +kernel
def t9984 : CertTree := (.conflictDup 6 8 8 10)
theorem t9984_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,2,6,5,3] [] [] t9984 = true := by
  decide +kernel
def t9983 : CertTree := (.conflictDup 5 7 8 10)
theorem t9983_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,2,0,5,3] [] [] t9983 = true := by
  decide +kernel
def t9982 : CertTree := (.branch false t24786 [(1,t24787),(2,t24788),(5,t24789),(7,t24790)])
theorem t9982_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,2,0,5,3] [] [] t9982 = true := by
  dsimp only [t9982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24786_ok,t24787_ok,t24788_ok,t24789_ok,t24790_ok]
  decide +kernel
def t9981 : CertTree := (.branch false t24781 [(1,t24782),(3,t24783),(5,t24784),(7,t24785)])
theorem t9981_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,2,0,5,3] [] [] t9981 = true := by
  dsimp only [t9981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24781_ok,t24782_ok,t24783_ok,t24784_ok,t24785_ok]
  decide +kernel
def t9980 : CertTree := (.advance 0 2 t24780)
theorem t9980_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,2,0,5,3] [] [] t9980 = true := by
  dsimp only [t9980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24780_ok]
  decide +kernel
def t9979 : CertTree := (.dual 10000 [(333,p 0xa94839520c51e6962882),(1334,p 0xa92838f1cc51658e1882),(1000,p 0x318c10840a1082)] [])
theorem t9979_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,2,0,5,3] [6] [] t9979 = true := by
  decide +kernel
def t9978 : CertTree := (.dual 10000 [(833,p 0x111cc51658e1882),(834,p 0xf18c51648e1882),(833,p 0x1cc61648a1082),(833,p 0x1cc61638a1082)] [])
theorem t9978_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,2,5,6,3] [] [] t9978 = true := by
  decide +kernel
def t9977 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t9977_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,2,5,0,3] [] [] t9977 = true := by
  decide +kernel
def t9976 : CertTree := (.advance 6 8 t24779)
theorem t9976_ok : checkTreeNode 11 72 7 [1,0,0,6,4,0,2,5,0,3] [] [] t9976 = true := by
  dsimp only [t9976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24779_ok]
  decide +kernel
def t9975 : CertTree := (.advance 6 8 t24778)
theorem t9975_ok : checkTreeNode 11 72 7 [1,0,6,0,4,0,2,5,0,3] [] [] t9975 = true := by
  dsimp only [t9975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24778_ok]
  decide +kernel
def t9974 : CertTree := (.conflictDup 0 2 6 8)
theorem t9974_ok : checkTreeNode 11 72 7 [1,6,0,0,4,0,2,5,0,3] [] [] t9974 = true := by
  decide +kernel
def t9973 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t9973_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,2,5,0,3] [6] [] t9973 = true := by
  decide +kernel
def t9972 : CertTree := (.conflictDup 4 6 8 10)
theorem t9972_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,2,0,6,3] [] [] t9972 = true := by
  decide +kernel
def t9971 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t9971_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,2,6,0,3] [] [] t9971 = true := by
  decide +kernel
def t9970 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t9970_ok : checkTreeNode 11 72 7 [1,0,0,6,4,5,2,0,0,3] [] [] t9970 = true := by
  decide +kernel
def t9969 : CertTree := (.advance 5 7 t24777)
theorem t9969_ok : checkTreeNode 11 72 7 [1,0,6,0,4,5,2,0,0,3] [] [] t9969 = true := by
  dsimp only [t9969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24777_ok]
  decide +kernel
def t9968 : CertTree := (.conflictDup 0 2 5 7)
theorem t9968_ok : checkTreeNode 11 72 7 [1,6,0,0,4,5,2,0,0,3] [] [] t9968 = true := by
  decide +kernel
def t9967 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e6962882),(2,p 0xaaa520e21061a5922082),(2,p 0x1529081638e1882),(1,p 0x525210840a1082)] [])
theorem t9967_ok : checkTreeNode 11 72 7 [1,0,0,0,4,5,2,0,0,3] [6] [] t9967 = true := by
  decide +kernel
def t9966 : CertTree := (.conflictDup 3 5 8 10)
theorem t9966_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,2,0,6,3] [] [] t9966 = true := by
  decide +kernel
def t9965 : CertTree := (.branch false t24772 [(1,t24773),(2,t24774),(5,t24775),(8,t24776)])
theorem t9965_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,2,6,0,3] [] [] t9965 = true := by
  dsimp only [t9965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24772_ok,t24773_ok,t24774_ok,t24775_ok,t24776_ok]
  decide +kernel
def t9964 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t9964_ok : checkTreeNode 11 72 7 [1,0,0,5,4,6,2,0,0,3] [] [] t9964 = true := by
  decide +kernel
def t9963 : CertTree := (.branch false t24767 [(1,t24768),(5,t24769),(7,t24770),(8,t24771)])
theorem t9963_ok : checkTreeNode 11 72 7 [1,0,6,5,4,0,2,0,0,3] [] [] t9963 = true := by
  dsimp only [t9963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24767_ok,t24768_ok,t24769_ok,t24770_ok,t24771_ok]
  decide +kernel
def t9962 : CertTree := (.advance 0 2 t24766)
theorem t9962_ok : checkTreeNode 11 72 7 [1,6,0,5,4,0,2,0,0,3] [] [] t9962 = true := by
  dsimp only [t9962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24766_ok]
  decide +kernel
def t9961 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t9961_ok : checkTreeNode 11 72 7 [1,0,0,5,4,0,2,0,0,3] [6] [] t9961 = true := by
  decide +kernel
def t3097 : CertTree := (.dual 10001 [(833,p 0x1529072279a5922082),(834,p 0x1521071e79a48e1882),(833,p 0x21081a59238a1082)] [])
theorem t3097_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,2,0,4,3] [5] [] t3097 = true := by
  decide +kernel
def t3082 : CertTree := (.branch false t9979 [(1,t9980),(2,t9981),(3,t9982),(5,t9983),(7,t9984)])
theorem t3082_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,2,0,5,3] [] [] t3082 = true := by
  dsimp only [t3082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9979_ok,t9980_ok,t9981_ok,t9982_ok,t9983_ok,t9984_ok]
  decide +kernel
def t3081 : CertTree := (.branch false t9973 [(1,t9974),(2,t9975),(3,t9976),(5,t9977),(8,t9978)])
theorem t3081_ok : checkTreeNode 11 72 6 [1,0,0,0,4,0,2,5,0,3] [] [] t3081 = true := by
  dsimp only [t3081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9973_ok,t9974_ok,t9975_ok,t9976_ok,t9977_ok,t9978_ok]
  decide +kernel
def t3080 : CertTree := (.branch false t9967 [(1,t9968),(2,t9969),(3,t9970),(7,t9971),(8,t9972)])
theorem t3080_ok : checkTreeNode 11 72 6 [1,0,0,0,4,5,2,0,0,3] [] [] t3080 = true := by
  dsimp only [t3080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9967_ok,t9968_ok,t9969_ok,t9970_ok,t9971_ok,t9972_ok]
  decide +kernel
def t3079 : CertTree := (.branch false t9961 [(1,t9962),(2,t9963),(5,t9964),(7,t9965),(8,t9966)])
theorem t3079_ok : checkTreeNode 11 72 6 [1,0,0,5,4,0,2,0,0,3] [] [] t3079 = true := by
  dsimp only [t3079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9961_ok,t9962_ok,t9963_ok,t9964_ok,t9965_ok,t9966_ok]
  decide +kernel
end Pure11L72
