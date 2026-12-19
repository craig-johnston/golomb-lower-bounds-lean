import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t219624 : CertTree := (.conflictDup 3 7 7 10)
theorem t219624_ok : checkTreeNode 11 72 14 [5,2,0,8,1,11,3,13,6,4] [] [] t219624 = true := by
  decide +kernel
def t219623 : CertTree := (.conflictDup 1 3 4 7)
theorem t219623_ok : checkTreeNode 11 72 14 [5,2,13,8,1,11,3,0,6,4] [] [] t219623 = true := by
  decide +kernel
def t219622 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219622_ok : checkTreeNode 11 72 14 [5,2,0,8,1,11,3,0,6,4] [13] [] t219622 = true := by
  decide +kernel
def t219621 : CertTree := (.conflictDup 4 6 7 9)
theorem t219621_ok : checkTreeNode 11 72 14 [5,2,0,10,1,13,3,6,8,4] [] [] t219621 = true := by
  decide +kernel
def t219620 : CertTree := (.dual 8 [(1,p 0x4483143988)] [])
theorem t219620_ok : checkTreeNode 11 72 14 [5,2,13,10,1,0,3,6,8,4] [] [] t219620 = true := by
  decide +kernel
def t219619 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219619_ok : checkTreeNode 11 72 14 [5,2,0,10,1,0,3,6,8,4] [13] [] t219619 = true := by
  decide +kernel
def t219618 : CertTree := (.conflictDup 3 6 6 10)
theorem t219618_ok : checkTreeNode 11 72 14 [4,2,0,9,1,13,3,8,7,5] [] [] t219618 = true := by
  decide +kernel
def t219617 : CertTree := (.conflictDup 1 3 7 9)
theorem t219617_ok : checkTreeNode 11 72 14 [4,2,13,9,1,0,3,8,7,5] [] [] t219617 = true := by
  decide +kernel
def t219616 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219616_ok : checkTreeNode 11 72 14 [4,2,0,9,1,0,3,8,7,5] [13] [] t219616 = true := by
  decide +kernel
def t206529 : CertTree := (.conflictDup 3 6 7 10)
theorem t206529_ok : checkTreeNode 11 72 13 [5,2,0,8,1,12,3,11,6,4] [] [] t206529 = true := by
  decide +kernel
def t206528 : CertTree := (.conflictDup 2 5 7 10)
theorem t206528_ok : checkTreeNode 11 72 13 [5,2,12,8,1,0,3,11,6,4] [] [] t206528 = true := by
  decide +kernel
def t206527 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206527_ok : checkTreeNode 11 72 13 [5,2,0,8,1,0,3,11,6,4] [12] [] t206527 = true := by
  decide +kernel
def t206526 : CertTree := (.branch false t219622 [(2,t219623),(7,t219624)])
theorem t206526_ok : checkTreeNode 11 72 13 [5,2,0,8,1,11,3,0,6,4] [] [] t206526 = true := by
  dsimp only [t206526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219622_ok,t219623_ok,t219624_ok]
  decide +kernel
def t206525 : CertTree := (.branch false t219619 [(2,t219620),(5,t219621)])
theorem t206525_ok : checkTreeNode 11 72 13 [5,2,0,10,1,0,3,6,8,4] [] [] t206525 = true := by
  dsimp only [t206525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219619_ok,t219620_ok,t219621_ok]
  decide +kernel
def t206524 : CertTree := (.branch false t219616 [(2,t219617),(5,t219618)])
theorem t206524_ok : checkTreeNode 11 72 13 [4,2,0,9,1,0,3,8,7,5] [] [] t206524 = true := by
  dsimp only [t206524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219616_ok,t219617_ok,t219618_ok]
  decide +kernel
def t181847 : CertTree := (.branch false t206527 [(2,t206528),(5,t206529)])
theorem t181847_ok : checkTreeNode 11 72 12 [5,2,0,8,1,0,3,11,6,4] [] [] t181847 = true := by
  dsimp only [t181847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206527_ok,t206528_ok,t206529_ok]
  decide +kernel
def t181846 : CertTree := (.advance 4 6 t206526)
theorem t181846_ok : checkTreeNode 11 72 12 [5,2,0,8,1,11,3,0,6,4] [] [] t181846 = true := by
  dsimp only [t181846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206526_ok]
  decide +kernel
def t181845 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181845_ok : checkTreeNode 11 72 12 [5,2,11,8,1,0,3,0,6,4] [] [] t181845 = true := by
  decide +kernel
def t181844 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t181844_ok : checkTreeNode 11 72 12 [5,2,0,8,1,0,3,0,6,4] [11] [] t181844 = true := by
  decide +kernel
def t181843 : CertTree := (.advance 8 10 t206525)
theorem t181843_ok : checkTreeNode 11 72 12 [5,2,0,10,1,0,3,6,8,4] [] [] t181843 = true := by
  dsimp only [t181843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206525_ok]
  decide +kernel
def t181842 : CertTree := (.advance 8 10 t206524)
theorem t181842_ok : checkTreeNode 11 72 12 [4,2,0,9,1,0,3,8,7,5] [] [] t181842 = true := by
  dsimp only [t181842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206524_ok]
  decide +kernel
def t148493 : CertTree := (.branch false t181844 [(2,t181845),(5,t181846),(7,t181847)])
theorem t148493_ok : checkTreeNode 11 72 11 [5,2,0,8,1,0,3,0,6,4] [] [] t148493 = true := by
  dsimp only [t148493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181844_ok,t181845_ok,t181846_ok,t181847_ok]
  decide +kernel
def t148492 : CertTree := (.conflictDup 4 7 7 9)
theorem t148492_ok : checkTreeNode 11 72 11 [5,2,0,0,1,10,3,6,8,4] [] [] t148492 = true := by
  decide +kernel
def t148491 : CertTree := (.advance 3 5 t181843)
theorem t148491_ok : checkTreeNode 11 72 11 [5,2,0,10,1,0,3,6,8,4] [] [] t148491 = true := by
  dsimp only [t148491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181843_ok]
  decide +kernel
def t148490 : CertTree := (.conflictDup 1 3 8 10)
theorem t148490_ok : checkTreeNode 11 72 11 [5,2,10,0,1,0,3,6,8,4] [] [] t148490 = true := by
  decide +kernel
def t148489 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148489_ok : checkTreeNode 11 72 11 [5,2,0,0,1,0,3,6,8,4] [10] [] t148489 = true := by
  decide +kernel
def t148488 : CertTree := (.advance 6 8 t181842)
theorem t148488_ok : checkTreeNode 11 72 11 [4,2,0,9,1,0,3,8,7,5] [] [] t148488 = true := by
  dsimp only [t148488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181842_ok]
  decide +kernel
def t109168 : CertTree := (.conflictDup 4 6 8 10)
theorem t109168_ok : checkTreeNode 11 72 10 [5,2,0,0,1,9,3,8,6,4] [] [] t109168 = true := by
  decide +kernel
def t109167 : CertTree := (.conflictDup 3 5 8 10)
theorem t109167_ok : checkTreeNode 11 72 10 [5,2,0,9,1,0,3,8,6,4] [] [] t109167 = true := by
  decide +kernel
def t109166 : CertTree := (.conflictDup 1 3 6 8)
theorem t109166_ok : checkTreeNode 11 72 10 [5,2,9,0,1,0,3,8,6,4] [] [] t109166 = true := by
  decide +kernel
def t109165 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109165_ok : checkTreeNode 11 72 10 [5,2,0,0,1,0,3,8,6,4] [9] [] t109165 = true := by
  decide +kernel
def t109164 : CertTree := (.advance 8 10 t148493)
theorem t109164_ok : checkTreeNode 11 72 10 [5,2,0,8,1,0,3,0,6,4] [] [] t109164 = true := by
  dsimp only [t109164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148493_ok]
  decide +kernel
def t109163 : CertTree := (.branch false t148489 [(2,t148490),(3,t148491),(5,t148492)])
theorem t109163_ok : checkTreeNode 11 72 10 [5,2,0,0,1,0,3,6,8,4] [] [] t109163 = true := by
  dsimp only [t109163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148489_ok,t148490_ok,t148491_ok,t148492_ok]
  decide +kernel
def t109162 : CertTree := (.conflictDup 0 3 8 10)
theorem t109162_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,3,0,9,4] [] [] t109162 = true := by
  decide +kernel
def t109161 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t109161_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,3,9,0,4] [] [] t109161 = true := by
  decide +kernel
def t109160 : CertTree := (.conflictDup 0 3 4 7)
theorem t109160_ok : checkTreeNode 11 72 10 [5,2,6,0,1,9,3,0,0,4] [] [] t109160 = true := by
  decide +kernel
def t109159 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t109159_ok : checkTreeNode 11 72 10 [5,2,6,9,1,0,3,0,0,4] [] [] t109159 = true := by
  decide +kernel
def t109158 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t109158_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,3,0,0,4] [9] [] t109158 = true := by
  decide +kernel
def t109157 : CertTree := (.conflictDup 5 7 8 10)
theorem t109157_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,3,8,7,5] [] [] t109157 = true := by
  decide +kernel
def t109156 : CertTree := (.advance 3 5 t148488)
theorem t109156_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,3,8,7,5] [] [] t109156 = true := by
  dsimp only [t109156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148488_ok]
  decide +kernel
def t109155 : CertTree := (.conflictDup 0 3 7 9)
theorem t109155_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,3,8,7,5] [] [] t109155 = true := by
  decide +kernel
def t109154 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109154_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,3,8,7,5] [9] [] t109154 = true := by
  decide +kernel
def t109153 : CertTree := (.conflictDup 6 8 8 10)
theorem t109153_ok : checkTreeNode 11 72 10 [4,2,8,0,1,0,3,9,7,5] [] [] t109153 = true := by
  decide +kernel
def t109152 : CertTree := (.conflictDup 5 7 8 10)
theorem t109152_ok : checkTreeNode 11 72 10 [4,2,8,0,1,9,3,0,7,5] [] [] t109152 = true := by
  decide +kernel
def t109151 : CertTree := (.conflictDup 1 3 3 5)
theorem t109151_ok : checkTreeNode 11 72 10 [4,2,8,9,1,0,3,0,7,5] [] [] t109151 = true := by
  decide +kernel
def t109150 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109150_ok : checkTreeNode 11 72 10 [4,2,8,0,1,0,3,0,7,5] [9] [] t109150 = true := by
  decide +kernel
def t109149 : CertTree := (.conflictDup 4 7 8 10)
theorem t109149_ok : checkTreeNode 11 72 10 [4,2,0,0,1,9,3,7,8,5] [] [] t109149 = true := by
  decide +kernel
def t109148 : CertTree := (.conflictDup 3 5 6 8)
theorem t109148_ok : checkTreeNode 11 72 10 [4,2,0,9,1,0,3,7,8,5] [] [] t109148 = true := by
  decide +kernel
def t109147 : CertTree := (.conflictDup 0 3 7 9)
theorem t109147_ok : checkTreeNode 11 72 10 [4,2,9,0,1,0,3,7,8,5] [] [] t109147 = true := by
  decide +kernel
def t109146 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109146_ok : checkTreeNode 11 72 10 [4,2,0,0,1,0,3,7,8,5] [9] [] t109146 = true := by
  decide +kernel
def t109145 : CertTree := (.conflictDup 6 8 8 10)
theorem t109145_ok : checkTreeNode 11 72 10 [4,2,8,0,1,0,3,9,5,7] [] [] t109145 = true := by
  decide +kernel
def t109144 : CertTree := (.conflictDup 5 7 8 10)
theorem t109144_ok : checkTreeNode 11 72 10 [4,2,8,0,1,9,3,0,5,7] [] [] t109144 = true := by
  decide +kernel
def t109143 : CertTree := (.conflictDup 1 3 3 5)
theorem t109143_ok : checkTreeNode 11 72 10 [4,2,8,9,1,0,3,0,5,7] [] [] t109143 = true := by
  decide +kernel
def t109142 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109142_ok : checkTreeNode 11 72 10 [4,2,8,0,1,0,3,0,5,7] [9] [] t109142 = true := by
  decide +kernel
def t69574 : CertTree := (.branch false t109165 [(2,t109166),(3,t109167),(5,t109168)])
theorem t69574_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,3,8,6,4] [] [] t69574 = true := by
  dsimp only [t69574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109165_ok,t109166_ok,t109167_ok,t109168_ok]
  decide +kernel
def t69573 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t69573_ok : checkTreeNode 11 72 9 [5,2,0,0,1,8,3,0,6,4] [] [] t69573 = true := by
  decide +kernel
def t69572 : CertTree := (.advance 3 5 t109164)
theorem t69572_ok : checkTreeNode 11 72 9 [5,2,0,8,1,0,3,0,6,4] [] [] t69572 = true := by
  dsimp only [t69572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109164_ok]
  decide +kernel
def t69571 : CertTree := (.conflictDup 1 3 8 10)
theorem t69571_ok : checkTreeNode 11 72 9 [5,2,8,0,1,0,3,0,6,4] [] [] t69571 = true := by
  decide +kernel
def t69570 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69570_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,3,0,6,4] [8] [] t69570 = true := by
  decide +kernel
def t69569 : CertTree := (.advance 6 8 t109163)
theorem t69569_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,3,6,8,4] [] [] t69569 = true := by
  dsimp only [t69569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109163_ok]
  decide +kernel
def t69568 : CertTree := (.conflictDup 4 6 6 8)
theorem t69568_ok : checkTreeNode 11 72 9 [5,2,0,0,1,8,3,6,0,4] [] [] t69568 = true := by
  decide +kernel
def t69567 : CertTree := (.conflictDup 3 5 6 8)
theorem t69567_ok : checkTreeNode 11 72 9 [5,2,0,8,1,0,3,6,0,4] [] [] t69567 = true := by
  decide +kernel
def t69566 : CertTree := (.dual 11 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x54a4a04a4e3c73142908)] [])
theorem t69566_ok : checkTreeNode 11 72 9 [5,2,8,0,1,0,3,6,0,4] [] [] t69566 = true := by
  decide +kernel
def t69565 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69565_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,3,6,0,4] [8] [] t69565 = true := by
  decide +kernel
def t69564 : CertTree := (.branch false t109158 [(3,t109159),(5,t109160),(7,t109161),(8,t109162)])
theorem t69564_ok : checkTreeNode 11 72 9 [5,2,6,0,1,0,3,0,0,4] [] [] t69564 = true := by
  dsimp only [t69564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109158_ok,t109159_ok,t109160_ok,t109161_ok,t109162_ok]
  decide +kernel
def t69563 : CertTree := (.dual 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] [])
theorem t69563_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,3,8,4,6] [] [] t69563 = true := by
  decide +kernel
def t69562 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t69562_ok : checkTreeNode 11 72 9 [5,2,0,0,1,8,3,0,4,6] [] [] t69562 = true := by
  decide +kernel
def t69561 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t69561_ok : checkTreeNode 11 72 9 [5,2,0,8,1,0,3,0,4,6] [] [] t69561 = true := by
  decide +kernel
def t69560 : CertTree := (.conflictDup 1 3 8 10)
theorem t69560_ok : checkTreeNode 11 72 9 [5,2,8,0,1,0,3,0,4,6] [] [] t69560 = true := by
  decide +kernel
def t69559 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69559_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,3,0,4,6] [8] [] t69559 = true := by
  decide +kernel
def t69558 : CertTree := (.branch false t109154 [(2,t109155),(3,t109156),(5,t109157)])
theorem t69558_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,3,8,7,5] [] [] t69558 = true := by
  dsimp only [t69558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109154_ok,t109155_ok,t109156_ok,t109157_ok]
  decide +kernel
def t69557 : CertTree := (.conflictDup 4 7 8 10)
theorem t69557_ok : checkTreeNode 11 72 9 [4,2,0,0,1,8,3,0,7,5] [] [] t69557 = true := by
  decide +kernel
def t69556 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t69556_ok : checkTreeNode 11 72 9 [4,2,0,8,1,0,3,0,7,5] [] [] t69556 = true := by
  decide +kernel
def t69555 : CertTree := (.branch false t109150 [(3,t109151),(5,t109152),(7,t109153)])
theorem t69555_ok : checkTreeNode 11 72 9 [4,2,8,0,1,0,3,0,7,5] [] [] t69555 = true := by
  dsimp only [t69555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109150_ok,t109151_ok,t109152_ok,t109153_ok]
  decide +kernel
def t69554 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69554_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,3,0,7,5] [8] [] t69554 = true := by
  decide +kernel
def t69553 : CertTree := (.branch false t109146 [(2,t109147),(3,t109148),(5,t109149)])
theorem t69553_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,3,7,8,5] [] [] t69553 = true := by
  dsimp only [t69553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109146_ok,t109147_ok,t109148_ok,t109149_ok]
  decide +kernel
def t69552 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t69552_ok : checkTreeNode 11 72 9 [4,2,0,0,1,8,3,7,0,5] [] [] t69552 = true := by
  decide +kernel
def t69551 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69551_ok : checkTreeNode 11 72 9 [4,2,0,8,1,0,3,7,0,5] [] [] t69551 = true := by
  decide +kernel
def t69550 : CertTree := (.conflictDup 1 3 6 8)
theorem t69550_ok : checkTreeNode 11 72 9 [4,2,8,0,1,0,3,7,0,5] [] [] t69550 = true := by
  decide +kernel
def t69549 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69549_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,3,7,0,5] [8] [] t69549 = true := by
  decide +kernel
def t69548 : CertTree := (.conflictDup 0 3 8 10)
theorem t69548_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,3,0,8,5] [] [] t69548 = true := by
  decide +kernel
def t69547 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t69547_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,3,8,0,5] [] [] t69547 = true := by
  decide +kernel
def t69546 : CertTree := (.conflictDup 1 3 4 6)
theorem t69546_ok : checkTreeNode 11 72 9 [4,2,7,0,1,8,3,0,0,5] [] [] t69546 = true := by
  decide +kernel
def t69545 : CertTree := (.conflictDup 1 3 3 5)
theorem t69545_ok : checkTreeNode 11 72 9 [4,2,7,8,1,0,3,0,0,5] [] [] t69545 = true := by
  decide +kernel
def t69544 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69544_ok : checkTreeNode 11 72 9 [4,2,7,0,1,0,3,0,0,5] [8] [] t69544 = true := by
  decide +kernel
def t69543 : CertTree := (.dual 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] [])
theorem t69543_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,3,8,5,7] [] [] t69543 = true := by
  decide +kernel
def t69542 : CertTree := (.conflictDup 4 7 8 10)
theorem t69542_ok : checkTreeNode 11 72 9 [4,2,0,0,1,8,3,0,5,7] [] [] t69542 = true := by
  decide +kernel
def t69541 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t69541_ok : checkTreeNode 11 72 9 [4,2,0,8,1,0,3,0,5,7] [] [] t69541 = true := by
  decide +kernel
def t69540 : CertTree := (.branch false t109142 [(3,t109143),(5,t109144),(7,t109145)])
theorem t69540_ok : checkTreeNode 11 72 9 [4,2,8,0,1,0,3,0,5,7] [] [] t69540 = true := by
  dsimp only [t69540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109142_ok,t109143_ok,t109144_ok,t109145_ok]
  decide +kernel
def t69539 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69539_ok : checkTreeNode 11 72 9 [4,2,0,0,1,0,3,0,5,7] [8] [] t69539 = true := by
  decide +kernel
def t37695 : CertTree := (.dual 30 [(1,p 0xa90628f18830a410b),(2,p 0x88e628d1483084109),(2,p 0xf18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t37695_ok : checkTreeNode 11 72 8 [0,2,6,0,1,0,3,7,5,4] [] [] t37695 = true := by
  decide +kernel
def t37694 : CertTree := (.conflictDup 1 3 4 6)
theorem t37694_ok : checkTreeNode 11 72 8 [0,2,6,0,1,7,3,0,5,4] [] [] t37694 = true := by
  decide +kernel
def t37693 : CertTree := (.conflictDup 1 3 3 5)
theorem t37693_ok : checkTreeNode 11 72 8 [0,2,6,7,1,0,3,0,5,4] [] [] t37693 = true := by
  decide +kernel
def t37692 : CertTree := (.conflictDup 0 2 8 10)
theorem t37692_ok : checkTreeNode 11 72 8 [7,2,6,0,1,0,3,0,5,4] [] [] t37692 = true := by
  decide +kernel
def t37691 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t37691_ok : checkTreeNode 11 72 8 [0,2,6,0,1,0,3,0,5,4] [7] [] t37691 = true := by
  decide +kernel
def t37690 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t37690_ok : checkTreeNode 11 72 8 [6,2,0,0,1,0,3,7,5,4] [] [] t37690 = true := by
  decide +kernel
def t37689 : CertTree := (.conflictDup 0 2 4 6)
theorem t37689_ok : checkTreeNode 11 72 8 [6,2,0,0,1,7,3,0,5,4] [] [] t37689 = true := by
  decide +kernel
def t37688 : CertTree := (.conflictDup 0 2 3 5)
theorem t37688_ok : checkTreeNode 11 72 8 [6,2,0,7,1,0,3,0,5,4] [] [] t37688 = true := by
  decide +kernel
def t37687 : CertTree := (.conflictDup 1 3 8 10)
theorem t37687_ok : checkTreeNode 11 72 8 [6,2,7,0,1,0,3,0,5,4] [] [] t37687 = true := by
  decide +kernel
def t37686 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t37686_ok : checkTreeNode 11 72 8 [6,2,0,0,1,0,3,0,5,4] [7] [] t37686 = true := by
  decide +kernel
def t37685 : CertTree := (.branch false t69570 [(2,t69571),(3,t69572),(5,t69573),(7,t69574)])
theorem t37685_ok : checkTreeNode 11 72 8 [5,2,0,0,1,0,3,0,6,4] [] [] t37685 = true := by
  dsimp only [t37685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69570_ok,t69571_ok,t69572_ok,t69573_ok,t69574_ok]
  decide +kernel
def t37684 : CertTree := (.branch false t69565 [(2,t69566),(3,t69567),(5,t69568),(8,t69569)])
theorem t37684_ok : checkTreeNode 11 72 8 [5,2,0,0,1,0,3,6,0,4] [] [] t37684 = true := by
  dsimp only [t37684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69565_ok,t69566_ok,t69567_ok,t69568_ok,t69569_ok]
  decide +kernel
def t37683 : CertTree := (.advance 1 3 t69564)
theorem t37683_ok : checkTreeNode 11 72 8 [5,2,6,0,1,0,3,0,0,4] [] [] t37683 = true := by
  dsimp only [t37683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69564_ok]
  decide +kernel
def t37682 : CertTree := (.dual 11 [(1,p 0x88e628d2c418820c2),(1,p 0x78c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t37682_ok : checkTreeNode 11 72 8 [6,2,0,0,1,0,3,7,4,5] [] [] t37682 = true := by
  decide +kernel
def t37681 : CertTree := (.conflictDup 0 2 4 6)
theorem t37681_ok : checkTreeNode 11 72 8 [6,2,0,0,1,7,3,0,4,5] [] [] t37681 = true := by
  decide +kernel
def t37680 : CertTree := (.conflictDup 0 2 3 5)
theorem t37680_ok : checkTreeNode 11 72 8 [6,2,0,7,1,0,3,0,4,5] [] [] t37680 = true := by
  decide +kernel
def t37679 : CertTree := (.conflictDup 1 3 8 10)
theorem t37679_ok : checkTreeNode 11 72 8 [6,2,7,0,1,0,3,0,4,5] [] [] t37679 = true := by
  decide +kernel
def t37678 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t37678_ok : checkTreeNode 11 72 8 [6,2,0,0,1,0,3,0,4,5] [7] [] t37678 = true := by
  decide +kernel
def t37677 : CertTree := (.branch false t69559 [(2,t69560),(3,t69561),(5,t69562),(7,t69563)])
theorem t37677_ok : checkTreeNode 11 72 8 [5,2,0,0,1,0,3,0,4,6] [] [] t37677 = true := by
  dsimp only [t37677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69559_ok,t69560_ok,t69561_ok,t69562_ok,t69563_ok]
  decide +kernel
def t37676 : CertTree := (.branch false t69554 [(2,t69555),(3,t69556),(5,t69557),(7,t69558)])
theorem t37676_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,3,0,7,5] [] [] t37676 = true := by
  dsimp only [t37676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69554_ok,t69555_ok,t69556_ok,t69557_ok,t69558_ok]
  decide +kernel
def t37675 : CertTree := (.branch false t69549 [(2,t69550),(3,t69551),(5,t69552),(8,t69553)])
theorem t37675_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,3,7,0,5] [] [] t37675 = true := by
  dsimp only [t37675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69549_ok,t69550_ok,t69551_ok,t69552_ok,t69553_ok]
  decide +kernel
def t37674 : CertTree := (.dual 9998 [(526,p 0xaaa520e29061482913c618830c2),(1053,p 0x2a990838b1c318818c2),(1579,p 0x4a52)] [])
theorem t37674_ok : checkTreeNode 11 72 8 [4,2,0,0,1,7,3,0,0,5] [] [] t37674 = true := by
  decide +kernel
def t37673 : CertTree := (.dual 9999 [(370,p 0xaaa520e4c931441882c518828c2),(741,p 0xaaa520e44831439882c518828c2),(2593,p 0x4a52)] [])
theorem t37673_ok : checkTreeNode 11 72 8 [4,2,0,7,1,0,3,0,0,5] [] [] t37673 = true := by
  decide +kernel
def t37672 : CertTree := (.branch false t69544 [(3,t69545),(5,t69546),(7,t69547),(8,t69548)])
theorem t37672_ok : checkTreeNode 11 72 8 [4,2,7,0,1,0,3,0,0,5] [] [] t37672 = true := by
  dsimp only [t37672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69544_ok,t69545_ok,t69546_ok,t69547_ok,t69548_ok]
  decide +kernel
def t37671 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t37671_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,3,0,0,5] [7] [] t37671 = true := by
  decide +kernel
def t37670 : CertTree := (.branch false t69539 [(2,t69540),(3,t69541),(5,t69542),(7,t69543)])
theorem t37670_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,3,0,5,7] [] [] t37670 = true := by
  dsimp only [t37670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69539_ok,t69540_ok,t69541_ok,t69542_ok,t69543_ok]
  decide +kernel
def t37669 : CertTree := (.dual 10001 [(714,p 0x15294914a40a51c992628f2c518828c2),(715,p 0x15294914a40a51c78e628b2c318818c2)] [])
theorem t37669_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,3,7,5,0] [] [] t37669 = true := by
  decide +kernel
def t37668 : CertTree := (.dual 10000 [(909,p 0x1529492a520e250612828f34518828c2),(303,p 0x15294926420e1c318818c2),(5758,p 0x5294)] [])
theorem t37668_ok : checkTreeNode 11 72 8 [4,2,0,0,1,7,3,0,5,0] [] [] t37668 = true := by
  decide +kernel
def t37667 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2),(5778,p 0x5294)] [])
theorem t37667_ok : checkTreeNode 11 72 8 [4,2,0,7,1,0,3,0,5,0] [] [] t37667 = true := by
  decide +kernel
def t37666 : CertTree := (.dual 11 [(1,p 0x1529492a520e44831468a41852082902),(1,p 0x15294926420e3c73142908)] [])
theorem t37666_ok : checkTreeNode 11 72 8 [4,2,7,0,1,0,3,0,5,0] [] [] t37666 = true := by
  decide +kernel
def t37665 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37665_ok : checkTreeNode 11 72 8 [4,2,0,0,1,0,3,0,5,0] [7] [] t37665 = true := by
  decide +kernel
def t17700 : CertTree := (.conflictDup 6 8 8 10)
theorem t17700_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,3,6,5,4] [] [] t17700 = true := by
  decide +kernel
def t17699 : CertTree := (.conflictDup 5 7 8 10)
theorem t17699_ok : checkTreeNode 11 72 7 [0,2,0,0,1,6,3,0,5,4] [] [] t17699 = true := by
  decide +kernel
def t17698 : CertTree := (.dual 10004 [(581,p 0x54a41ca90628731068a310b),(466,p 0x54a41c88e628731058a310b),(348,p 0x21080c6305),(582,p 0x108405),(349,p 0x5)] [])
theorem t17698_ok : checkTreeNode 11 72 7 [0,2,0,6,1,0,3,0,5,4] [] [] t17698 = true := by
  decide +kernel
def t17697 : CertTree := (.branch false t37691 [(0,t37692),(3,t37693),(5,t37694),(7,t37695)])
theorem t17697_ok : checkTreeNode 11 72 7 [0,2,6,0,1,0,3,0,5,4] [] [] t17697 = true := by
  dsimp only [t17697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37691_ok,t37692_ok,t37693_ok,t37694_ok,t37695_ok]
  decide +kernel
def t17696 : CertTree := (.branch false t37686 [(2,t37687),(3,t37688),(5,t37689),(7,t37690)])
theorem t17696_ok : checkTreeNode 11 72 7 [6,2,0,0,1,0,3,0,5,4] [] [] t17696 = true := by
  dsimp only [t17696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37686_ok,t37687_ok,t37688_ok,t37689_ok,t37690_ok]
  decide +kernel
def t17695 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t17695_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,3,0,5,4] [6] [] t17695 = true := by
  decide +kernel
def t17694 : CertTree := (.dual 10004 [(385,p 0x54a41ca94628f1c830e410b),(384,p 0x54a41c890628b14830a4107),(385,p 0x54a41c78e628b14830a4107),(2884,p 0x5)] [])
theorem t17694_ok : checkTreeNode 11 72 7 [0,2,5,0,1,0,3,0,6,4] [] [] t17694 = true := by
  decide +kernel
def t17693 : CertTree := (.dual 10002 [(333,p 0xa94940a49c890628d1483084109),(1000,p 0xa94940a49c88e628d1483084109),(334,p 0x1529281493911cc50a4205),(3333,p 0x3)] [])
theorem t17693_ok : checkTreeNode 11 72 7 [0,2,5,0,1,0,3,6,0,4] [] [] t17693 = true := by
  decide +kernel
def t17692 : CertTree := (.conflictDup 1 3 4 6)
theorem t17692_ok : checkTreeNode 11 72 7 [0,2,5,0,1,6,3,0,0,4] [] [] t17692 = true := by
  decide +kernel
def t17691 : CertTree := (.conflictDup 1 3 3 5)
theorem t17691_ok : checkTreeNode 11 72 7 [0,2,5,6,1,0,3,0,0,4] [] [] t17691 = true := by
  decide +kernel
def t17690 : CertTree := (.dual 11 [(1,p 0xaaa520e44831468a41852082902),(1,p 0xaa6420e3c73142908),(2,p 0x4a52)] [])
theorem t17690_ok : checkTreeNode 11 72 7 [6,2,5,0,1,0,3,0,0,4] [] [] t17690 = true := by
  decide +kernel
def t17689 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t17689_ok : checkTreeNode 11 72 7 [0,2,5,0,1,0,3,0,0,4] [6] [] t17689 = true := by
  decide +kernel
def t17688 : CertTree := (.advance 0 2 t37685)
theorem t17688_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,3,0,6,4] [] [] t17688 = true := by
  dsimp only [t17688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37685_ok]
  decide +kernel
def t17687 : CertTree := (.advance 0 2 t37684)
theorem t17687_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,3,6,0,4] [] [] t17687 = true := by
  dsimp only [t17687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37684_ok]
  decide +kernel
def t17686 : CertTree := (.conflictDup 0 2 4 6)
theorem t17686_ok : checkTreeNode 11 72 7 [5,2,0,0,1,6,3,0,0,4] [] [] t17686 = true := by
  decide +kernel
def t17685 : CertTree := (.conflictDup 0 2 3 5)
theorem t17685_ok : checkTreeNode 11 72 7 [5,2,0,6,1,0,3,0,0,4] [] [] t17685 = true := by
  decide +kernel
def t17684 : CertTree := (.advance 0 2 t37683)
theorem t17684_ok : checkTreeNode 11 72 7 [5,2,6,0,1,0,3,0,0,4] [] [] t17684 = true := by
  dsimp only [t17684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37683_ok]
  decide +kernel
def t17683 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t17683_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,3,0,0,4] [6] [] t17683 = true := by
  decide +kernel
def t17682 : CertTree := (.conflictDup 6 8 8 10)
theorem t17682_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,3,6,4,5] [] [] t17682 = true := by
  decide +kernel
def t17681 : CertTree := (.conflictDup 5 7 8 10)
theorem t17681_ok : checkTreeNode 11 72 7 [0,2,0,0,1,6,3,0,4,5] [] [] t17681 = true := by
  decide +kernel
def t17680 : CertTree := (.dual 10 [(1,p 0x54a41c890628831068a310b),(1,p 0x108403)] [])
theorem t17680_ok : checkTreeNode 11 72 7 [0,2,0,6,1,0,3,0,4,5] [] [] t17680 = true := by
  decide +kernel
def t17679 : CertTree := (.dual 10004 [(385,p 0x54a41ca94628f1c830e410b),(384,p 0x54a41c890628b14830a4107),(385,p 0x54a41c78e628b14830a4107),(2884,p 0x5)] [])
theorem t17679_ok : checkTreeNode 11 72 7 [0,2,6,0,1,0,3,0,4,5] [] [] t17679 = true := by
  decide +kernel
def t17678 : CertTree := (.branch false t37678 [(2,t37679),(3,t37680),(5,t37681),(7,t37682)])
theorem t17678_ok : checkTreeNode 11 72 7 [6,2,0,0,1,0,3,0,4,5] [] [] t17678 = true := by
  dsimp only [t17678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37678_ok,t37679_ok,t37680_ok,t37681_ok,t37682_ok]
  decide +kernel
def t17677 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t17677_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,3,0,4,5] [6] [] t17677 = true := by
  decide +kernel
def t17676 : CertTree := (.advance 0 2 t37677)
theorem t17676_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,3,0,4,6] [] [] t17676 = true := by
  dsimp only [t17676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37677_ok]
  decide +kernel
def t17675 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t17675_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,3,6,4,0] [] [] t17675 = true := by
  decide +kernel
def t17674 : CertTree := (.conflictDup 0 2 4 6)
theorem t17674_ok : checkTreeNode 11 72 7 [5,2,0,0,1,6,3,0,4,0] [] [] t17674 = true := by
  decide +kernel
def t17673 : CertTree := (.conflictDup 0 2 3 5)
theorem t17673_ok : checkTreeNode 11 72 7 [5,2,0,6,1,0,3,0,4,0] [] [] t17673 = true := by
  decide +kernel
def t17672 : CertTree := (.dual 11 [(1,p 0x1529492a520e44831468a41852082902),(1,p 0x15294926420e3c73142908),(2,p 0x5294)] [])
theorem t17672_ok : checkTreeNode 11 72 7 [5,2,6,0,1,0,3,0,4,0] [] [] t17672 = true := by
  decide +kernel
def t17671 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t17671_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,3,0,4,0] [6] [] t17671 = true := by
  decide +kernel
def t17670 : CertTree := (.branch false t37671 [(2,t37672),(3,t37673),(5,t37674),(7,t37675),(8,t37676)])
theorem t17670_ok : checkTreeNode 11 72 7 [4,2,0,0,1,0,3,0,0,5] [] [] t17670 = true := by
  dsimp only [t17670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37671_ok,t37672_ok,t37673_ok,t37674_ok,t37675_ok,t37676_ok]
  decide +kernel
def t17669 : CertTree := (.branch false t37665 [(2,t37666),(3,t37667),(5,t37668),(7,t37669),(9,t37670)])
theorem t17669_ok : checkTreeNode 11 72 7 [4,2,0,0,1,0,3,0,5,0] [] [] t17669 = true := by
  dsimp only [t17669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37665_ok,t37666_ok,t37667_ok,t37668_ok,t37669_ok,t37670_ok]
  decide +kernel
def t6278 : CertTree := (.branch false t17695 [(0,t17696),(2,t17697),(3,t17698),(5,t17699),(7,t17700)])
theorem t6278_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,3,0,5,4] [] [] t6278 = true := by
  dsimp only [t6278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17695_ok,t17696_ok,t17697_ok,t17698_ok,t17699_ok,t17700_ok]
  decide +kernel
def t6277 : CertTree := (.dual 10000 [(667,p 0x15292814939320c51e58a3109),(666,p 0x15292814939120c51658a3107),(1334,p 0x129485),(1333,p 0x5)] [])
theorem t6277_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,3,5,0,4] [] [] t6277 = true := by
  decide +kernel
def t6276 : CertTree := (.dual 9998 [(431,p 0x1554a41c520c29052278e310d),(86,p 0x1554a41c520c29051e58a3107),(1681,p 0x5512107123863105),(733,p 0x2929084205)] [])
theorem t6276_ok : checkTreeNode 11 72 6 [0,2,0,0,1,5,3,0,0,4] [] [] t6276 = true := by
  decide +kernel
def t6275 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t6275_ok : checkTreeNode 11 72 6 [0,2,0,5,1,0,3,0,0,4] [] [] t6275 = true := by
  decide +kernel
def t6274 : CertTree := (.branch false t17689 [(0,t17690),(3,t17691),(5,t17692),(7,t17693),(8,t17694)])
theorem t6274_ok : checkTreeNode 11 72 6 [0,2,5,0,1,0,3,0,0,4] [] [] t6274 = true := by
  dsimp only [t6274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17689_ok,t17690_ok,t17691_ok,t17692_ok,t17693_ok,t17694_ok]
  decide +kernel
def t6273 : CertTree := (.branch false t17683 [(2,t17684),(3,t17685),(5,t17686),(7,t17687),(8,t17688)])
theorem t6273_ok : checkTreeNode 11 72 6 [5,2,0,0,1,0,3,0,0,4] [] [] t6273 = true := by
  dsimp only [t6273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17683_ok,t17684_ok,t17685_ok,t17686_ok,t17687_ok,t17688_ok]
  decide +kernel
def t6272 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t6272_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,3,0,0,4] [5] [] t6272 = true := by
  decide +kernel
def t6271 : CertTree := (.branch false t17677 [(0,t17678),(2,t17679),(3,t17680),(5,t17681),(7,t17682)])
theorem t6271_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,3,0,4,5] [] [] t6271 = true := by
  dsimp only [t6271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17677_ok,t17678_ok,t17679_ok,t17680_ok,t17681_ok,t17682_ok]
  decide +kernel
def t6270 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6270_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,3,5,4,0] [] [] t6270 = true := by
  decide +kernel
def t6269 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c21051e68a310b),(2,p 0x1529492a520e21061a5883109),(2,p 0x2a52922908163863107),(1,p 0x152949084205),(9,p 0x14a503)] [])
theorem t6269_ok : checkTreeNode 11 72 6 [0,2,0,0,1,5,3,0,4,0] [] [] t6269 = true := by
  decide +kernel
def t6268 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t6268_ok : checkTreeNode 11 72 6 [0,2,0,5,1,0,3,0,4,0] [] [] t6268 = true := by
  decide +kernel
def t6267 : CertTree := (.dual 10001 [(667,p 0x2a529254a41c890628d14830a410b),(666,p 0x2a529254941c78e628b14830a4107),(1334,p 0xa94a48842068c6287),(666,p 0x14a503)] [])
theorem t6267_ok : checkTreeNode 11 72 6 [0,2,5,0,1,0,3,0,4,0] [] [] t6267 = true := by
  decide +kernel
def t6266 : CertTree := (.branch false t17671 [(2,t17672),(3,t17673),(5,t17674),(7,t17675),(9,t17676)])
theorem t6266_ok : checkTreeNode 11 72 6 [5,2,0,0,1,0,3,0,4,0] [] [] t6266 = true := by
  dsimp only [t6266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17671_ok,t17672_ok,t17673_ok,t17674_ok,t17675_ok,t17676_ok]
  decide +kernel
def t6265 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6265_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,3,0,4,0] [5] [] t6265 = true := by
  decide +kernel
def t6264 : CertTree := (.advance 0 2 t17670)
theorem t6264_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,3,0,0,5] [] [] t6264 = true := by
  dsimp only [t6264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17670_ok]
  decide +kernel
def t6263 : CertTree := (.advance 0 2 t17669)
theorem t6263_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,3,0,5,0] [] [] t6263 = true := by
  dsimp only [t6263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17669_ok]
  decide +kernel
def t6262 : CertTree := (.dual 10000 [(667,p 0x2aa94940a49c992628f2c518828c2),(333,p 0x2aa94940a49c890628b2c518828c2),(333,p 0x2aa94940949c78e628b1c318818c2),(1000,p 0x2a4a52),(4000,p 0x5294)] [])
theorem t6262_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,3,5,0,0] [] [] t6262 = true := by
  decide +kernel
def t6261 : CertTree := (.conflictDup 0 2 4 6)
theorem t6261_ok : checkTreeNode 11 72 6 [4,2,0,0,1,5,3,0,0,0] [] [] t6261 = true := by
  decide +kernel
def t6260 : CertTree := (.conflictDup 0 2 3 5)
theorem t6260_ok : checkTreeNode 11 72 6 [4,2,0,5,1,0,3,0,0,0] [] [] t6260 = true := by
  decide +kernel
def t6259 : CertTree := (.dual 10001 [(667,p 0x2aaaa520e44831468a41852082902),(666,p 0x1555525071e398a2c520c2904),(1334,p 0x55521081a318a),(666,p 0x5294)] [])
theorem t6259_ok : checkTreeNode 11 72 6 [4,2,5,0,1,0,3,0,0,0] [] [] t6259 = true := by
  decide +kernel
def t6258 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t6258_ok : checkTreeNode 11 72 6 [4,2,0,0,1,0,3,0,0,0] [5] [] t6258 = true := by
  decide +kernel
def t1748 : CertTree := (.branch false t6272 [(0,t6273),(2,t6274),(3,t6275),(5,t6276),(7,t6277),(8,t6278)])
theorem t1748_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,3,0,0,4] [] [] t1748 = true := by
  dsimp only [t1748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6272_ok,t6273_ok,t6274_ok,t6275_ok,t6276_ok,t6277_ok,t6278_ok]
  decide +kernel
def t1747 : CertTree := (.branch false t6265 [(0,t6266),(2,t6267),(3,t6268),(5,t6269),(7,t6270),(9,t6271)])
theorem t1747_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,3,0,4,0] [] [] t1747 = true := by
  dsimp only [t1747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6265_ok,t6266_ok,t6267_ok,t6268_ok,t6269_ok,t6270_ok,t6271_ok]
  decide +kernel
def t1746 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a5883109),(1000,p 0x55529281493911cc51a5883109),(334,p 0x55529281493911cc5163863105),(3333,p 0x14a503)] [])
theorem t1746_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,3,4,0,0] [] [] t1746 = true := by
  decide +kernel
def t1745 : CertTree := (.dual 30 [(1,p 0x55554a41c520c21051e68a310b),(2,p 0x2aaaa520e21061a5883109),(2,p 0x5552908163863107),(1,p 0x152929084205),(9,p 0x14a503)] [])
theorem t1745_ok : checkTreeNode 11 72 5 [0,2,0,0,1,4,3,0,0,0] [] [] t1745 = true := by
  decide +kernel
def t1744 : CertTree := (.dual 9999 [(667,p 0x55554a41c98e628731058a3109),(666,p 0x55554a41c88e62873105883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t1744_ok : checkTreeNode 11 72 5 [0,2,0,4,1,0,3,0,0,0] [] [] t1744 = true := by
  decide +kernel
def t1743 : CertTree := (.dual 10001 [(667,p 0x55554a41c890628d14830a410b),(666,p 0x55554941c78e628b14830a4107),(1334,p 0x1554842068c6287),(666,p 0x14a503)] [])
theorem t1743_ok : checkTreeNode 11 72 5 [0,2,4,0,1,0,3,0,0,0] [] [] t1743 = true := by
  decide +kernel
def t1742 : CertTree := (.branch false t6258 [(2,t6259),(3,t6260),(5,t6261),(7,t6262),(8,t6263),(9,t6264)])
theorem t1742_ok : checkTreeNode 11 72 5 [4,2,0,0,1,0,3,0,0,0] [] [] t1742 = true := by
  dsimp only [t1742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6258_ok,t6259_ok,t6260_ok,t6261_ok,t6262_ok,t6263_ok,t6264_ok]
  decide +kernel
def t1741 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e68a310b),(2,p 0xaaaa9483911cc51a5883109),(2,p 0x2aa94840f18c5163863107),(1,p 0x2a525218c6084205),(9,p 0x14a503)] [])
theorem t1741_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,3,0,0,0] [4] [] t1741 = true := by
  decide +kernel
def t334 : CertTree := (.branch false t1741 [(0,t1742),(2,t1743),(3,t1744),(5,t1745),(7,t1746),(8,t1747),(9,t1748)])
theorem t334_ok : checkTreeNode 11 72 4 [0,2,0,0,1,0,3,0,0,0] [] [] t334 = true := by
  dsimp only [t334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1741_ok,t1742_ok,t1743_ok,t1744_ok,t1745_ok,t1746_ok,t1747_ok,t1748_ok]
  decide +kernel
end Pure11L72
