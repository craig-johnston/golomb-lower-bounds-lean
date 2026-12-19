import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229676 : CertTree := (.conflictDup 2 4 7 10)
theorem t229676_ok : checkTreeNode 11 72 17 [3,7,16,1,4,8,14,6,9,2] [] [] t229676 = true := by
  decide +kernel
def t229675 : CertTree := (.dual 11 [(1,p 0x3c518828c2)] [])
theorem t229675_ok : checkTreeNode 11 72 17 [3,7,0,1,4,8,14,6,9,2] [16] [] t229675 = true := by
  decide +kernel
def t228251 : CertTree := (.conflictDup 0 3 6 9)
theorem t228251_ok : checkTreeNode 11 72 16 [4,6,15,1,7,11,13,9,3,2] [] [] t228251 = true := by
  decide +kernel
def t228250 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228250_ok : checkTreeNode 11 72 16 [4,6,0,1,7,11,13,9,3,2] [15] [] t228250 = true := by
  decide +kernel
def t228197 : CertTree := (.conflictDup 2 6 6 9)
theorem t228197_ok : checkTreeNode 11 72 16 [3,7,15,1,4,9,12,11,6,2] [] [] t228197 = true := by
  decide +kernel
def t228196 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t228196_ok : checkTreeNode 11 72 16 [3,7,0,1,4,9,12,11,6,2] [15] [] t228196 = true := by
  decide +kernel
def t228195 : CertTree := (.branch false t229675 [(2,t229676)])
theorem t228195_ok : checkTreeNode 11 72 16 [3,7,0,1,4,8,14,6,9,2] [] [] t228195 = true := by
  dsimp only [t228195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229675_ok,t229676_ok]
  decide +kernel
def t225300 : CertTree := (.branch false t228250 [(2,t228251)])
theorem t225300_ok : checkTreeNode 11 72 15 [4,6,0,1,7,11,13,9,3,2] [] [] t225300 = true := by
  dsimp only [t225300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228250_ok,t228251_ok]
  decide +kernel
def t225211 : CertTree := (.branch false t228196 [(2,t228197)])
theorem t225211_ok : checkTreeNode 11 72 15 [3,7,0,1,4,9,12,11,6,2] [] [] t225211 = true := by
  dsimp only [t225211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228196_ok,t228197_ok]
  decide +kernel
def t225210 : CertTree := (.advance 7 9 t228195)
theorem t225210_ok : checkTreeNode 11 72 15 [3,7,0,1,4,8,14,6,9,2] [] [] t225210 = true := by
  dsimp only [t225210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228195_ok]
  decide +kernel
def t225209 : CertTree := (.conflictDup 2 4 7 9)
theorem t225209_ok : checkTreeNode 11 72 15 [3,7,14,1,4,8,0,6,9,2] [] [] t225209 = true := by
  decide +kernel
def t225208 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t225208_ok : checkTreeNode 11 72 15 [3,7,0,1,4,8,0,6,9,2] [14] [] t225208 = true := by
  decide +kernel
def t219150 : CertTree := (.conflictDup 1 4 7 10)
theorem t219150_ok : checkTreeNode 11 72 14 [4,6,11,1,8,0,7,13,3,2] [] [] t219150 = true := by
  decide +kernel
def t219149 : CertTree := (.conflictDup 2 5 5 7)
theorem t219149_ok : checkTreeNode 11 72 14 [4,6,11,1,8,13,7,0,3,2] [] [] t219149 = true := by
  decide +kernel
def t219148 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t219148_ok : checkTreeNode 11 72 14 [4,6,11,1,8,0,7,0,3,2] [13] [] t219148 = true := by
  decide +kernel
def t219147 : CertTree := (.conflictDup 4 6 6 8)
theorem t219147_ok : checkTreeNode 11 72 14 [4,6,0,1,7,13,11,9,3,2] [] [] t219147 = true := by
  decide +kernel
def t219146 : CertTree := (.conflictDup 2 4 7 10)
theorem t219146_ok : checkTreeNode 11 72 14 [4,6,13,1,7,0,11,9,3,2] [] [] t219146 = true := by
  decide +kernel
def t219145 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t219145_ok : checkTreeNode 11 72 14 [4,6,0,1,7,0,11,9,3,2] [13] [] t219145 = true := by
  decide +kernel
def t219144 : CertTree := (.advance 7 10 t225300)
theorem t219144_ok : checkTreeNode 11 72 14 [4,6,0,1,7,11,13,9,3,2] [] [] t219144 = true := by
  dsimp only [t219144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225300_ok]
  decide +kernel
def t219143 : CertTree := (.conflictDup 2 4 7 10)
theorem t219143_ok : checkTreeNode 11 72 14 [4,6,13,1,7,11,0,9,3,2] [] [] t219143 = true := by
  decide +kernel
def t219142 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t219142_ok : checkTreeNode 11 72 14 [4,6,0,1,7,11,0,9,3,2] [13] [] t219142 = true := by
  decide +kernel
def t219141 : CertTree := (.conflictDup 0 4 6 9)
theorem t219141_ok : checkTreeNode 11 72 14 [4,6,13,1,7,11,9,12,3,2] [] [] t219141 = true := by
  decide +kernel
def t219140 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t219140_ok : checkTreeNode 11 72 14 [4,6,0,1,7,11,9,12,3,2] [13] [] t219140 = true := by
  decide +kernel
def t219139 : CertTree := (.conflictDup 1 4 7 10)
theorem t219139_ok : checkTreeNode 11 72 14 [4,6,11,1,7,0,9,13,3,2] [] [] t219139 = true := by
  decide +kernel
def t219138 : CertTree := (.conflictDup 0 4 5 7)
theorem t219138_ok : checkTreeNode 11 72 14 [4,6,11,1,7,13,9,0,3,2] [] [] t219138 = true := by
  decide +kernel
def t219137 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t219137_ok : checkTreeNode 11 72 14 [4,6,11,1,7,0,9,0,3,2] [13] [] t219137 = true := by
  decide +kernel
def t218890 : CertTree := (.advance 3 6 t225211)
theorem t218890_ok : checkTreeNode 11 72 14 [3,7,0,1,4,9,12,11,6,2] [] [] t218890 = true := by
  dsimp only [t218890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225211_ok]
  decide +kernel
def t218889 : CertTree := (.branch false t225208 [(2,t225209),(6,t225210)])
theorem t218889_ok : checkTreeNode 11 72 14 [3,7,0,1,4,8,0,6,9,2] [] [] t218889 = true := by
  dsimp only [t218889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225208_ok,t225209_ok,t225210_ok]
  decide +kernel
def t205585 : CertTree := (.conflictDup 3 5 7 10)
theorem t205585_ok : checkTreeNode 11 72 13 [4,6,0,1,12,9,7,8,3,2] [] [] t205585 = true := by
  decide +kernel
def t205584 : CertTree := (.conflictDup 2 4 7 10)
theorem t205584_ok : checkTreeNode 11 72 13 [4,6,12,1,0,9,7,8,3,2] [] [] t205584 = true := by
  decide +kernel
def t205583 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205583_ok : checkTreeNode 11 72 13 [4,6,0,1,0,9,7,8,3,2] [12] [] t205583 = true := by
  decide +kernel
def t205582 : CertTree := (.conflictDup 3 6 6 9)
theorem t205582_ok : checkTreeNode 11 72 13 [4,6,0,1,8,12,7,11,3,2] [] [] t205582 = true := by
  decide +kernel
def t205581 : CertTree := (.conflictDup 0 4 6 10)
theorem t205581_ok : checkTreeNode 11 72 13 [4,6,12,1,8,0,7,11,3,2] [] [] t205581 = true := by
  decide +kernel
def t205580 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205580_ok : checkTreeNode 11 72 13 [4,6,0,1,8,0,7,11,3,2] [12] [] t205580 = true := by
  decide +kernel
def t205579 : CertTree := (.conflictDup 4 6 6 8)
theorem t205579_ok : checkTreeNode 11 72 13 [4,6,0,1,8,11,7,12,3,2] [] [] t205579 = true := by
  decide +kernel
def t205578 : CertTree := (.conflictDup 1 3 5 7)
theorem t205578_ok : checkTreeNode 11 72 13 [4,6,12,1,8,11,7,0,3,2] [] [] t205578 = true := by
  decide +kernel
def t205577 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t205577_ok : checkTreeNode 11 72 13 [4,6,0,1,8,11,7,0,3,2] [12] [] t205577 = true := by
  decide +kernel
def t205576 : CertTree := (.branch false t219148 [(5,t219149),(7,t219150)])
theorem t205576_ok : checkTreeNode 11 72 13 [4,6,11,1,8,0,7,0,3,2] [] [] t205576 = true := by
  dsimp only [t205576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219148_ok,t219149_ok,t219150_ok]
  decide +kernel
def t205575 : CertTree := (.conflictDup 3 5 7 10)
theorem t205575_ok : checkTreeNode 11 72 13 [4,6,0,1,12,7,9,8,3,2] [] [] t205575 = true := by
  decide +kernel
def t205574 : CertTree := (.conflictDup 2 4 7 10)
theorem t205574_ok : checkTreeNode 11 72 13 [4,6,12,1,0,7,9,8,3,2] [] [] t205574 = true := by
  decide +kernel
def t205573 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205573_ok : checkTreeNode 11 72 13 [4,6,0,1,0,7,9,8,3,2] [12] [] t205573 = true := by
  decide +kernel
def t205572 : CertTree := (.conflictDup 4 6 7 9)
theorem t205572_ok : checkTreeNode 11 72 13 [4,6,0,1,8,7,11,12,3,2] [] [] t205572 = true := by
  decide +kernel
def t205571 : CertTree := (.conflictDup 1 3 5 7)
theorem t205571_ok : checkTreeNode 11 72 13 [4,6,12,1,8,7,11,0,3,2] [] [] t205571 = true := by
  decide +kernel
def t205570 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205570_ok : checkTreeNode 11 72 13 [4,6,0,1,8,7,11,0,3,2] [12] [] t205570 = true := by
  decide +kernel
def t205569 : CertTree := (.branch false t219145 [(2,t219146),(5,t219147)])
theorem t205569_ok : checkTreeNode 11 72 13 [4,6,0,1,7,0,11,9,3,2] [] [] t205569 = true := by
  dsimp only [t205569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219145_ok,t219146_ok,t219147_ok]
  decide +kernel
def t205568 : CertTree := (.branch false t219142 [(2,t219143),(6,t219144)])
theorem t205568_ok : checkTreeNode 11 72 13 [4,6,0,1,7,11,0,9,3,2] [] [] t205568 = true := by
  dsimp only [t205568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219142_ok,t219143_ok,t219144_ok]
  decide +kernel
def t205567 : CertTree := (.conflictDup 3 6 6 8)
theorem t205567_ok : checkTreeNode 11 72 13 [4,6,0,1,7,12,9,11,3,2] [] [] t205567 = true := by
  decide +kernel
def t205566 : CertTree := (.conflictDup 0 4 6 9)
theorem t205566_ok : checkTreeNode 11 72 13 [4,6,12,1,7,0,9,11,3,2] [] [] t205566 = true := by
  decide +kernel
def t205565 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205565_ok : checkTreeNode 11 72 13 [4,6,0,1,7,0,9,11,3,2] [12] [] t205565 = true := by
  decide +kernel
def t205564 : CertTree := (.branch false t219140 [(2,t219141)])
theorem t205564_ok : checkTreeNode 11 72 13 [4,6,0,1,7,11,9,12,3,2] [] [] t205564 = true := by
  dsimp only [t205564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219140_ok,t219141_ok]
  decide +kernel
def t205563 : CertTree := (.conflictDup 2 5 5 7)
theorem t205563_ok : checkTreeNode 11 72 13 [4,6,12,1,7,11,9,0,3,2] [] [] t205563 = true := by
  decide +kernel
def t205562 : CertTree := (.dual 10002 [(833,p 0x2a520e2c418820c2),(834,p 0x2a520e2c318818c2)] [])
theorem t205562_ok : checkTreeNode 11 72 13 [4,6,0,1,7,11,9,0,3,2] [12] [] t205562 = true := by
  decide +kernel
def t205561 : CertTree := (.branch false t219137 [(5,t219138),(7,t219139)])
theorem t205561_ok : checkTreeNode 11 72 13 [4,6,11,1,7,0,9,0,3,2] [] [] t205561 = true := by
  dsimp only [t205561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219137_ok,t219138_ok,t219139_ok]
  decide +kernel
def t205560 : CertTree := (.conflictDup 3 6 7 10)
theorem t205560_ok : checkTreeNode 11 72 13 [4,6,0,1,7,9,11,12,3,2] [] [] t205560 = true := by
  decide +kernel
def t205559 : CertTree := (.conflictDup 2 5 5 7)
theorem t205559_ok : checkTreeNode 11 72 13 [4,6,12,1,7,9,11,0,3,2] [] [] t205559 = true := by
  decide +kernel
def t205558 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205558_ok : checkTreeNode 11 72 13 [4,6,0,1,7,9,11,0,3,2] [12] [] t205558 = true := by
  decide +kernel
def t205145 : CertTree := (.conflictDup 3 6 7 10)
theorem t205145_ok : checkTreeNode 11 72 13 [3,7,0,1,4,12,11,9,6,2] [] [] t205145 = true := by
  decide +kernel
def t205144 : CertTree := (.conflictDup 2 5 7 10)
theorem t205144_ok : checkTreeNode 11 72 13 [3,7,12,1,4,0,11,9,6,2] [] [] t205144 = true := by
  decide +kernel
def t205143 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205143_ok : checkTreeNode 11 72 13 [3,7,0,1,4,0,11,9,6,2] [12] [] t205143 = true := by
  decide +kernel
def t205142 : CertTree := (.conflictDup 3 6 7 9)
theorem t205142_ok : checkTreeNode 11 72 13 [3,7,0,1,4,12,9,11,6,2] [] [] t205142 = true := by
  decide +kernel
def t205141 : CertTree := (.conflictDup 1 3 7 10)
theorem t205141_ok : checkTreeNode 11 72 13 [3,7,12,1,4,0,9,11,6,2] [] [] t205141 = true := by
  decide +kernel
def t205140 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205140_ok : checkTreeNode 11 72 13 [3,7,0,1,4,0,9,11,6,2] [12] [] t205140 = true := by
  decide +kernel
def t205139 : CertTree := (.conflictDup 5 7 7 10)
theorem t205139_ok : checkTreeNode 11 72 13 [3,7,0,1,4,11,9,12,6,2] [] [] t205139 = true := by
  decide +kernel
def t205138 : CertTree := (.conflictDup 1 4 5 7)
theorem t205138_ok : checkTreeNode 11 72 13 [3,7,12,1,4,11,9,0,6,2] [] [] t205138 = true := by
  decide +kernel
def t205137 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205137_ok : checkTreeNode 11 72 13 [3,7,0,1,4,11,9,0,6,2] [12] [] t205137 = true := by
  decide +kernel
def t205136 : CertTree := (.advance 4 6 t218890)
theorem t205136_ok : checkTreeNode 11 72 13 [3,7,0,1,4,9,12,11,6,2] [] [] t205136 = true := by
  dsimp only [t205136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218890_ok]
  decide +kernel
def t205135 : CertTree := (.conflictDup 1 3 7 10)
theorem t205135_ok : checkTreeNode 11 72 13 [3,7,12,1,4,9,0,11,6,2] [] [] t205135 = true := by
  decide +kernel
def t205134 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t205134_ok : checkTreeNode 11 72 13 [3,7,0,1,4,9,0,11,6,2] [12] [] t205134 = true := by
  decide +kernel
def t205133 : CertTree := (.conflictDup 5 7 7 10)
theorem t205133_ok : checkTreeNode 11 72 13 [3,7,0,1,4,9,11,12,6,2] [] [] t205133 = true := by
  decide +kernel
def t205132 : CertTree := (.conflictDup 1 4 5 7)
theorem t205132_ok : checkTreeNode 11 72 13 [3,7,12,1,4,9,11,0,6,2] [] [] t205132 = true := by
  decide +kernel
def t205131 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205131_ok : checkTreeNode 11 72 13 [3,7,0,1,4,9,11,0,6,2] [12] [] t205131 = true := by
  decide +kernel
def t205130 : CertTree := (.conflictDup 4 6 6 8)
theorem t205130_ok : checkTreeNode 11 72 13 [3,8,0,1,4,12,10,6,7,2] [] [] t205130 = true := by
  decide +kernel
def t205129 : CertTree := (.conflictDup 2 4 7 9)
theorem t205129_ok : checkTreeNode 11 72 13 [3,8,12,1,4,0,10,6,7,2] [] [] t205129 = true := by
  decide +kernel
def t205128 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205128_ok : checkTreeNode 11 72 13 [3,8,0,1,4,0,10,6,7,2] [12] [] t205128 = true := by
  decide +kernel
def t205127 : CertTree := (.conflictDup 3 6 7 10)
theorem t205127_ok : checkTreeNode 11 72 13 [3,7,0,1,4,12,8,6,9,2] [] [] t205127 = true := by
  decide +kernel
def t205126 : CertTree := (.conflictDup 2 5 7 10)
theorem t205126_ok : checkTreeNode 11 72 13 [3,7,12,1,4,0,8,6,9,2] [] [] t205126 = true := by
  decide +kernel
def t205125 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205125_ok : checkTreeNode 11 72 13 [3,7,0,1,4,0,8,6,9,2] [12] [] t205125 = true := by
  decide +kernel
def t205124 : CertTree := (.advance 3 6 t218889)
theorem t205124_ok : checkTreeNode 11 72 13 [3,7,0,1,4,8,0,6,9,2] [] [] t205124 = true := by
  dsimp only [t205124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218889_ok]
  decide +kernel
def t180615 : CertTree := (.branch false t205583 [(2,t205584),(4,t205585)])
theorem t180615_ok : checkTreeNode 11 72 12 [4,6,0,1,0,9,7,8,3,2] [] [] t180615 = true := by
  dsimp only [t180615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205583_ok,t205584_ok,t205585_ok]
  decide +kernel
def t180614 : CertTree := (.conflictDup 3 5 7 9)
theorem t180614_ok : checkTreeNode 11 72 12 [4,6,0,1,11,8,7,9,3,2] [] [] t180614 = true := by
  decide +kernel
def t180613 : CertTree := (.conflictDup 2 4 7 9)
theorem t180613_ok : checkTreeNode 11 72 12 [4,6,11,1,0,8,7,9,3,2] [] [] t180613 = true := by
  decide +kernel
def t180612 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180612_ok : checkTreeNode 11 72 12 [4,6,0,1,0,8,7,9,3,2] [11] [] t180612 = true := by
  decide +kernel
def t180611 : CertTree := (.branch false t205580 [(2,t205581),(5,t205582)])
theorem t180611_ok : checkTreeNode 11 72 12 [4,6,0,1,8,0,7,11,3,2] [] [] t180611 = true := by
  dsimp only [t180611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205580_ok,t205581_ok,t205582_ok]
  decide +kernel
def t180610 : CertTree := (.branch false t205577 [(2,t205578),(7,t205579)])
theorem t180610_ok : checkTreeNode 11 72 12 [4,6,0,1,8,11,7,0,3,2] [] [] t180610 = true := by
  dsimp only [t180610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205577_ok,t205578_ok,t205579_ok]
  decide +kernel
def t180609 : CertTree := (.advance 2 4 t205576)
theorem t180609_ok : checkTreeNode 11 72 12 [4,6,11,1,8,0,7,0,3,2] [] [] t180609 = true := by
  dsimp only [t180609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205576_ok]
  decide +kernel
def t180608 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180608_ok : checkTreeNode 11 72 12 [4,6,0,1,8,0,7,0,3,2] [11] [] t180608 = true := by
  decide +kernel
def t180607 : CertTree := (.conflictDup 1 3 7 9)
theorem t180607_ok : checkTreeNode 11 72 12 [4,6,8,1,0,0,7,11,3,2] [] [] t180607 = true := by
  decide +kernel
def t180606 : CertTree := (.conflictDup 0 3 5 7)
theorem t180606_ok : checkTreeNode 11 72 12 [4,6,8,1,0,11,7,0,3,2] [] [] t180606 = true := by
  decide +kernel
def t180605 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c63143188),(3333,p 0x318c)] [])
theorem t180605_ok : checkTreeNode 11 72 12 [4,6,8,1,11,0,7,0,3,2] [] [] t180605 = true := by
  decide +kernel
def t180604 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t180604_ok : checkTreeNode 11 72 12 [4,6,8,1,0,0,7,0,3,2] [11] [] t180604 = true := by
  decide +kernel
def t180603 : CertTree := (.branch false t205573 [(2,t205574),(4,t205575)])
theorem t180603_ok : checkTreeNode 11 72 12 [4,6,0,1,0,7,9,8,3,2] [] [] t180603 = true := by
  dsimp only [t180603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205573_ok,t205574_ok,t205575_ok]
  decide +kernel
def t180602 : CertTree := (.conflictDup 3 5 7 9)
theorem t180602_ok : checkTreeNode 11 72 12 [4,6,0,1,11,7,8,9,3,2] [] [] t180602 = true := by
  decide +kernel
def t180601 : CertTree := (.conflictDup 2 4 7 9)
theorem t180601_ok : checkTreeNode 11 72 12 [4,6,11,1,0,7,8,9,3,2] [] [] t180601 = true := by
  decide +kernel
def t180600 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180600_ok : checkTreeNode 11 72 12 [4,6,0,1,0,7,8,9,3,2] [11] [] t180600 = true := by
  decide +kernel
def t180599 : CertTree := (.conflictDup 3 6 7 10)
theorem t180599_ok : checkTreeNode 11 72 12 [4,6,0,1,8,7,0,11,3,2] [] [] t180599 = true := by
  decide +kernel
def t180598 : CertTree := (.branch false t205570 [(2,t205571),(7,t205572)])
theorem t180598_ok : checkTreeNode 11 72 12 [4,6,0,1,8,7,11,0,3,2] [] [] t180598 = true := by
  dsimp only [t180598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205570_ok,t205571_ok,t205572_ok]
  decide +kernel
def t180597 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t180597_ok : checkTreeNode 11 72 12 [4,6,11,1,8,7,0,0,3,2] [] [] t180597 = true := by
  decide +kernel
def t180596 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t180596_ok : checkTreeNode 11 72 12 [4,6,0,1,8,7,0,0,3,2] [11] [] t180596 = true := by
  decide +kernel
def t180595 : CertTree := (.conflictDup 1 3 7 9)
theorem t180595_ok : checkTreeNode 11 72 12 [4,6,8,1,0,7,0,11,3,2] [] [] t180595 = true := by
  decide +kernel
def t180594 : CertTree := (.conflictDup 0 3 5 7)
theorem t180594_ok : checkTreeNode 11 72 12 [4,6,8,1,0,7,11,0,3,2] [] [] t180594 = true := by
  decide +kernel
def t180593 : CertTree := (.conflictDup 0 3 4 6)
theorem t180593_ok : checkTreeNode 11 72 12 [4,6,8,1,11,7,0,0,3,2] [] [] t180593 = true := by
  decide +kernel
def t180592 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t180592_ok : checkTreeNode 11 72 12 [4,6,8,1,0,7,0,0,3,2] [11] [] t180592 = true := by
  decide +kernel
def t180591 : CertTree := (.advance 7 9 t205569)
theorem t180591_ok : checkTreeNode 11 72 12 [4,6,0,1,7,0,11,9,3,2] [] [] t180591 = true := by
  dsimp only [t180591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205569_ok]
  decide +kernel
def t180590 : CertTree := (.advance 7 9 t205568)
theorem t180590_ok : checkTreeNode 11 72 12 [4,6,0,1,7,11,0,9,3,2] [] [] t180590 = true := by
  dsimp only [t180590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205568_ok]
  decide +kernel
def t180589 : CertTree := (.conflictDup 2 4 7 9)
theorem t180589_ok : checkTreeNode 11 72 12 [4,6,11,1,7,0,0,9,3,2] [] [] t180589 = true := by
  decide +kernel
def t180588 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t180588_ok : checkTreeNode 11 72 12 [4,6,0,1,7,0,0,9,3,2] [11] [] t180588 = true := by
  decide +kernel
def t180587 : CertTree := (.branch false t205565 [(2,t205566),(5,t205567)])
theorem t180587_ok : checkTreeNode 11 72 12 [4,6,0,1,7,0,9,11,3,2] [] [] t180587 = true := by
  dsimp only [t180587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205565_ok,t205566_ok,t205567_ok]
  decide +kernel
def t180586 : CertTree := (.branch false t205562 [(2,t205563),(7,t205564)])
theorem t180586_ok : checkTreeNode 11 72 12 [4,6,0,1,7,11,9,0,3,2] [] [] t180586 = true := by
  dsimp only [t180586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205562_ok,t205563_ok,t205564_ok]
  decide +kernel
def t180585 : CertTree := (.advance 2 4 t205561)
theorem t180585_ok : checkTreeNode 11 72 12 [4,6,11,1,7,0,9,0,3,2] [] [] t180585 = true := by
  dsimp only [t180585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205561_ok]
  decide +kernel
def t180584 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180584_ok : checkTreeNode 11 72 12 [4,6,0,1,7,0,9,0,3,2] [11] [] t180584 = true := by
  decide +kernel
def t180583 : CertTree := (.conflictDup 4 6 7 10)
theorem t180583_ok : checkTreeNode 11 72 12 [4,6,0,1,7,9,0,11,3,2] [] [] t180583 = true := by
  decide +kernel
def t180582 : CertTree := (.branch false t205558 [(2,t205559),(7,t205560)])
theorem t180582_ok : checkTreeNode 11 72 12 [4,6,0,1,7,9,11,0,3,2] [] [] t180582 = true := by
  dsimp only [t180582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205558_ok,t205559_ok,t205560_ok]
  decide +kernel
def t180581 : CertTree := (.conflictDup 1 3 3 6)
theorem t180581_ok : checkTreeNode 11 72 12 [4,6,11,1,7,9,0,0,3,2] [] [] t180581 = true := by
  decide +kernel
def t180580 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t180580_ok : checkTreeNode 11 72 12 [4,6,0,1,7,9,0,0,3,2] [11] [] t180580 = true := by
  decide +kernel
def t180066 : CertTree := (.conflictDup 4 6 7 10)
theorem t180066_ok : checkTreeNode 11 72 12 [3,9,0,1,4,11,10,7,6,2] [] [] t180066 = true := by
  decide +kernel
def t180065 : CertTree := (.conflictDup 1 5 6 10)
theorem t180065_ok : checkTreeNode 11 72 12 [3,9,11,1,4,0,10,7,6,2] [] [] t180065 = true := by
  decide +kernel
def t180064 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180064_ok : checkTreeNode 11 72 12 [3,9,0,1,4,0,10,7,6,2] [11] [] t180064 = true := by
  decide +kernel
def t180063 : CertTree := (.conflictDup 4 6 7 9)
theorem t180063_ok : checkTreeNode 11 72 12 [3,10,0,1,4,11,7,9,6,2] [] [] t180063 = true := by
  decide +kernel
def t180062 : CertTree := (.conflictDup 0 3 6 10)
theorem t180062_ok : checkTreeNode 11 72 12 [3,10,11,1,4,0,7,9,6,2] [] [] t180062 = true := by
  decide +kernel
def t180061 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180061_ok : checkTreeNode 11 72 12 [3,10,0,1,4,0,7,9,6,2] [11] [] t180061 = true := by
  decide +kernel
def t180060 : CertTree := (.conflictDup 5 7 7 10)
theorem t180060_ok : checkTreeNode 11 72 12 [3,9,0,1,4,11,7,10,6,2] [] [] t180060 = true := by
  decide +kernel
def t180059 : CertTree := (.conflictDup 2 5 7 9)
theorem t180059_ok : checkTreeNode 11 72 12 [3,9,11,1,4,0,7,10,6,2] [] [] t180059 = true := by
  decide +kernel
def t180058 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180058_ok : checkTreeNode 11 72 12 [3,9,0,1,4,0,7,10,6,2] [11] [] t180058 = true := by
  decide +kernel
def t180057 : CertTree := (.conflictDup 5 7 7 9)
theorem t180057_ok : checkTreeNode 11 72 12 [3,9,0,1,4,10,7,11,6,2] [] [] t180057 = true := by
  decide +kernel
def t180056 : CertTree := (.conflictDup 1 4 4 7)
theorem t180056_ok : checkTreeNode 11 72 12 [3,9,11,1,4,10,7,0,6,2] [] [] t180056 = true := by
  decide +kernel
def t180055 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180055_ok : checkTreeNode 11 72 12 [3,9,0,1,4,10,7,0,6,2] [11] [] t180055 = true := by
  decide +kernel
def t180054 : CertTree := (.branch false t205143 [(2,t205144),(5,t205145)])
theorem t180054_ok : checkTreeNode 11 72 12 [3,7,0,1,4,0,11,9,6,2] [] [] t180054 = true := by
  dsimp only [t180054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205143_ok,t205144_ok,t205145_ok]
  decide +kernel
def t180053 : CertTree := (.conflictDup 4 6 7 9)
theorem t180053_ok : checkTreeNode 11 72 12 [3,7,0,1,4,11,0,9,6,2] [] [] t180053 = true := by
  decide +kernel
def t180052 : CertTree := (.dual 3 [(1,p 0x113463143188)] [])
theorem t180052_ok : checkTreeNode 11 72 12 [3,7,11,1,4,0,0,9,6,2] [] [] t180052 = true := by
  decide +kernel
def t180051 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t180051_ok : checkTreeNode 11 72 12 [3,7,0,1,4,0,0,9,6,2] [11] [] t180051 = true := by
  decide +kernel
def t180050 : CertTree := (.branch false t205140 [(2,t205141),(5,t205142)])
theorem t180050_ok : checkTreeNode 11 72 12 [3,7,0,1,4,0,9,11,6,2] [] [] t180050 = true := by
  dsimp only [t180050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205140_ok,t205141_ok,t205142_ok]
  decide +kernel
def t180049 : CertTree := (.branch false t205137 [(2,t205138),(7,t205139)])
theorem t180049_ok : checkTreeNode 11 72 12 [3,7,0,1,4,11,9,0,6,2] [] [] t180049 = true := by
  dsimp only [t180049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205137_ok,t205138_ok,t205139_ok]
  decide +kernel
def t180048 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t180048_ok : checkTreeNode 11 72 12 [3,7,11,1,4,0,9,0,6,2] [] [] t180048 = true := by
  decide +kernel
def t180047 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180047_ok : checkTreeNode 11 72 12 [3,7,0,1,4,0,9,0,6,2] [11] [] t180047 = true := by
  decide +kernel
def t180046 : CertTree := (.branch false t205134 [(2,t205135),(6,t205136)])
theorem t180046_ok : checkTreeNode 11 72 12 [3,7,0,1,4,9,0,11,6,2] [] [] t180046 = true := by
  dsimp only [t180046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205134_ok,t205135_ok,t205136_ok]
  decide +kernel
def t180045 : CertTree := (.branch false t205131 [(2,t205132),(7,t205133)])
theorem t180045_ok : checkTreeNode 11 72 12 [3,7,0,1,4,9,11,0,6,2] [] [] t180045 = true := by
  dsimp only [t180045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205131_ok,t205132_ok,t205133_ok]
  decide +kernel
def t180044 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t180044_ok : checkTreeNode 11 72 12 [3,7,11,1,4,9,0,0,6,2] [] [] t180044 = true := by
  decide +kernel
def t180043 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t180043_ok : checkTreeNode 11 72 12 [3,7,0,1,4,9,0,0,6,2] [11] [] t180043 = true := by
  decide +kernel
def t180042 : CertTree := (.branch false t205128 [(2,t205129),(5,t205130)])
theorem t180042_ok : checkTreeNode 11 72 12 [3,8,0,1,4,0,10,6,7,2] [] [] t180042 = true := by
  dsimp only [t180042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205128_ok,t205129_ok,t205130_ok]
  decide +kernel
def t180041 : CertTree := (.conflictDup 3 6 7 10)
theorem t180041_ok : checkTreeNode 11 72 12 [3,9,0,1,4,11,7,6,8,2] [] [] t180041 = true := by
  decide +kernel
def t180040 : CertTree := (.conflictDup 2 5 7 10)
theorem t180040_ok : checkTreeNode 11 72 12 [3,9,11,1,4,0,7,6,8,2] [] [] t180040 = true := by
  decide +kernel
def t180039 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180039_ok : checkTreeNode 11 72 12 [3,9,0,1,4,0,7,6,8,2] [11] [] t180039 = true := by
  decide +kernel
def t180038 : CertTree := (.branch false t205125 [(2,t205126),(5,t205127)])
theorem t180038_ok : checkTreeNode 11 72 12 [3,7,0,1,4,0,8,6,9,2] [] [] t180038 = true := by
  dsimp only [t180038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205125_ok,t205126_ok,t205127_ok]
  decide +kernel
def t180037 : CertTree := (.advance 4 6 t205124)
theorem t180037_ok : checkTreeNode 11 72 12 [3,7,0,1,4,8,0,6,9,2] [] [] t180037 = true := by
  dsimp only [t180037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205124_ok]
  decide +kernel
def t146945 : CertTree := (.advance 7 9 t180615)
theorem t146945_ok : checkTreeNode 11 72 11 [4,6,0,1,0,9,7,8,3,2] [] [] t146945 = true := by
  dsimp only [t146945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180615_ok]
  decide +kernel
def t146944 : CertTree := (.branch false t180612 [(2,t180613),(4,t180614)])
theorem t146944_ok : checkTreeNode 11 72 11 [4,6,0,1,0,8,7,9,3,2] [] [] t146944 = true := by
  dsimp only [t146944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180612_ok,t180613_ok,t180614_ok]
  decide +kernel
def t146943 : CertTree := (.branch false t180608 [(2,t180609),(5,t180610),(7,t180611)])
theorem t146943_ok : checkTreeNode 11 72 11 [4,6,0,1,8,0,7,0,3,2] [] [] t146943 = true := by
  dsimp only [t146943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180608_ok,t180609_ok,t180610_ok,t180611_ok]
  decide +kernel
def t146942 : CertTree := (.branch false t180604 [(4,t180605),(5,t180606),(7,t180607)])
theorem t146942_ok : checkTreeNode 11 72 11 [4,6,8,1,0,0,7,0,3,2] [] [] t146942 = true := by
  dsimp only [t146942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180604_ok,t180605_ok,t180606_ok,t180607_ok]
  decide +kernel
def t146941 : CertTree := (.advance 7 9 t180603)
theorem t146941_ok : checkTreeNode 11 72 11 [4,6,0,1,0,7,9,8,3,2] [] [] t146941 = true := by
  dsimp only [t146941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180603_ok]
  decide +kernel
def t146940 : CertTree := (.branch false t180600 [(2,t180601),(4,t180602)])
theorem t146940_ok : checkTreeNode 11 72 11 [4,6,0,1,0,7,8,9,3,2] [] [] t146940 = true := by
  dsimp only [t146940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180600_ok,t180601_ok,t180602_ok]
  decide +kernel
def t146939 : CertTree := (.branch false t180596 [(2,t180597),(6,t180598),(7,t180599)])
theorem t146939_ok : checkTreeNode 11 72 11 [4,6,0,1,8,7,0,0,3,2] [] [] t146939 = true := by
  dsimp only [t146939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180596_ok,t180597_ok,t180598_ok,t180599_ok]
  decide +kernel
def t146938 : CertTree := (.branch false t180592 [(4,t180593),(6,t180594),(7,t180595)])
theorem t146938_ok : checkTreeNode 11 72 11 [4,6,8,1,0,7,0,0,3,2] [] [] t146938 = true := by
  dsimp only [t146938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180592_ok,t180593_ok,t180594_ok,t180595_ok]
  decide +kernel
def t146937 : CertTree := (.branch false t180588 [(2,t180589),(5,t180590),(6,t180591)])
theorem t146937_ok : checkTreeNode 11 72 11 [4,6,0,1,7,0,0,9,3,2] [] [] t146937 = true := by
  dsimp only [t146937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180588_ok,t180589_ok,t180590_ok,t180591_ok]
  decide +kernel
def t146936 : CertTree := (.branch false t180584 [(2,t180585),(5,t180586),(7,t180587)])
theorem t146936_ok : checkTreeNode 11 72 11 [4,6,0,1,7,0,9,0,3,2] [] [] t146936 = true := by
  dsimp only [t146936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180584_ok,t180585_ok,t180586_ok,t180587_ok]
  decide +kernel
def t146935 : CertTree := (.branch false t180580 [(2,t180581),(6,t180582),(7,t180583)])
theorem t146935_ok : checkTreeNode 11 72 11 [4,6,0,1,7,9,0,0,3,2] [] [] t146935 = true := by
  dsimp only [t146935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180580_ok,t180581_ok,t180582_ok,t180583_ok]
  decide +kernel
def t146373 : CertTree := (.conflictDup 3 6 7 10)
theorem t146373_ok : checkTreeNode 11 72 11 [3,0,0,1,4,10,9,7,6,2] [] [] t146373 = true := by
  decide +kernel
def t146372 : CertTree := (.conflictDup 2 5 7 10)
theorem t146372_ok : checkTreeNode 11 72 11 [3,0,10,1,4,0,9,7,6,2] [] [] t146372 = true := by
  decide +kernel
def t146371 : CertTree := (.conflictDup 0 2 7 9)
theorem t146371_ok : checkTreeNode 11 72 11 [3,10,0,1,4,0,9,7,6,2] [] [] t146371 = true := by
  decide +kernel
def t146370 : CertTree := (.dual 10001 [(333,p 0x89062863105922082),(1000,p 0x88e62863105922082),(334,p 0x44731438e1082)] [])
theorem t146370_ok : checkTreeNode 11 72 11 [3,0,0,1,4,0,9,7,6,2] [10] [] t146370 = true := by
  decide +kernel
def t146369 : CertTree := (.branch false t180064 [(2,t180065),(5,t180066)])
theorem t146369_ok : checkTreeNode 11 72 11 [3,9,0,1,4,0,10,7,6,2] [] [] t146369 = true := by
  dsimp only [t146369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180064_ok,t180065_ok,t180066_ok]
  decide +kernel
def t146368 : CertTree := (.conflictDup 3 6 7 10)
theorem t146368_ok : checkTreeNode 11 72 11 [3,9,0,1,4,10,0,7,6,2] [] [] t146368 = true := by
  decide +kernel
def t146367 : CertTree := (.conflictDup 2 5 7 10)
theorem t146367_ok : checkTreeNode 11 72 11 [3,9,10,1,4,0,0,7,6,2] [] [] t146367 = true := by
  decide +kernel
def t146366 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t146366_ok : checkTreeNode 11 72 11 [3,9,0,1,4,0,0,7,6,2] [10] [] t146366 = true := by
  decide +kernel
def t146365 : CertTree := (.conflictDup 5 7 7 10)
theorem t146365_ok : checkTreeNode 11 72 11 [3,0,0,1,4,10,7,9,6,2] [] [] t146365 = true := by
  decide +kernel
def t146364 : CertTree := (.conflictDup 2 5 7 9)
theorem t146364_ok : checkTreeNode 11 72 11 [3,0,10,1,4,0,7,9,6,2] [] [] t146364 = true := by
  decide +kernel
def t146363 : CertTree := (.branch false t180061 [(2,t180062),(5,t180063)])
theorem t146363_ok : checkTreeNode 11 72 11 [3,10,0,1,4,0,7,9,6,2] [] [] t146363 = true := by
  dsimp only [t146363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180061_ok,t180062_ok,t180063_ok]
  decide +kernel
def t146362 : CertTree := (.dual 10001 [(333,p 0x89062863105922082),(1000,p 0x88e62863105922082),(334,p 0x44731438e1082)] [])
theorem t146362_ok : checkTreeNode 11 72 11 [3,0,0,1,4,0,7,9,6,2] [10] [] t146362 = true := by
  decide +kernel
def t146361 : CertTree := (.conflictDup 5 7 7 9)
theorem t146361_ok : checkTreeNode 11 72 11 [3,0,0,1,4,9,7,10,6,2] [] [] t146361 = true := by
  decide +kernel
def t146360 : CertTree := (.dual 10000 [(1111,p 0x152907162882),(556,p 0x29080a1082),(1666,p 0x4210)] [])
theorem t146360_ok : checkTreeNode 11 72 11 [3,0,10,1,4,9,7,0,6,2] [] [] t146360 = true := by
  decide +kernel
def t146359 : CertTree := (.conflictDup 0 2 4 6)
theorem t146359_ok : checkTreeNode 11 72 11 [3,10,0,1,4,9,7,0,6,2] [] [] t146359 = true := by
  decide +kernel
def t146358 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t146358_ok : checkTreeNode 11 72 11 [3,0,0,1,4,9,7,0,6,2] [10] [] t146358 = true := by
  decide +kernel
def t146357 : CertTree := (.branch false t180058 [(2,t180059),(5,t180060)])
theorem t146357_ok : checkTreeNode 11 72 11 [3,9,0,1,4,0,7,10,6,2] [] [] t146357 = true := by
  dsimp only [t146357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180058_ok,t180059_ok,t180060_ok]
  decide +kernel
def t146356 : CertTree := (.branch false t180055 [(2,t180056),(7,t180057)])
theorem t146356_ok : checkTreeNode 11 72 11 [3,9,0,1,4,10,7,0,6,2] [] [] t146356 = true := by
  dsimp only [t146356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180055_ok,t180056_ok,t180057_ok]
  decide +kernel
def t146355 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t146355_ok : checkTreeNode 11 72 11 [3,9,10,1,4,0,7,0,6,2] [] [] t146355 = true := by
  decide +kernel
def t146354 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146354_ok : checkTreeNode 11 72 11 [3,9,0,1,4,0,7,0,6,2] [10] [] t146354 = true := by
  decide +kernel
def t146353 : CertTree := (.branch false t180051 [(2,t180052),(5,t180053),(6,t180054)])
theorem t146353_ok : checkTreeNode 11 72 11 [3,7,0,1,4,0,0,9,6,2] [] [] t146353 = true := by
  dsimp only [t146353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180051_ok,t180052_ok,t180053_ok,t180054_ok]
  decide +kernel
def t146352 : CertTree := (.branch false t180047 [(2,t180048),(5,t180049),(7,t180050)])
theorem t146352_ok : checkTreeNode 11 72 11 [3,7,0,1,4,0,9,0,6,2] [] [] t146352 = true := by
  dsimp only [t146352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180047_ok,t180048_ok,t180049_ok,t180050_ok]
  decide +kernel
def t146351 : CertTree := (.branch false t180043 [(2,t180044),(6,t180045),(7,t180046)])
theorem t146351_ok : checkTreeNode 11 72 11 [3,7,0,1,4,9,0,0,6,2] [] [] t146351 = true := by
  dsimp only [t146351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180043_ok,t180044_ok,t180045_ok,t180046_ok]
  decide +kernel
def t146350 : CertTree := (.conflictDup 3 6 7 10)
theorem t146350_ok : checkTreeNode 11 72 11 [3,0,0,1,4,10,8,6,7,2] [] [] t146350 = true := by
  decide +kernel
def t146349 : CertTree := (.conflictDup 2 5 7 10)
theorem t146349_ok : checkTreeNode 11 72 11 [3,0,10,1,4,0,8,6,7,2] [] [] t146349 = true := by
  decide +kernel
def t146348 : CertTree := (.conflictDup 0 2 7 9)
theorem t146348_ok : checkTreeNode 11 72 11 [3,10,0,1,4,0,8,6,7,2] [] [] t146348 = true := by
  decide +kernel
def t146347 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t146347_ok : checkTreeNode 11 72 11 [3,0,0,1,4,0,8,6,7,2] [10] [] t146347 = true := by
  decide +kernel
def t146346 : CertTree := (.advance 0 2 t180042)
theorem t146346_ok : checkTreeNode 11 72 11 [3,8,0,1,4,0,10,6,7,2] [] [] t146346 = true := by
  dsimp only [t146346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180042_ok]
  decide +kernel
def t146345 : CertTree := (.conflictDup 3 6 7 10)
theorem t146345_ok : checkTreeNode 11 72 11 [3,8,0,1,4,10,0,6,7,2] [] [] t146345 = true := by
  decide +kernel
def t146344 : CertTree := (.conflictDup 2 5 7 10)
theorem t146344_ok : checkTreeNode 11 72 11 [3,8,10,1,4,0,0,6,7,2] [] [] t146344 = true := by
  decide +kernel
def t146343 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t146343_ok : checkTreeNode 11 72 11 [3,8,0,1,4,0,0,6,7,2] [10] [] t146343 = true := by
  decide +kernel
def t146342 : CertTree := (.branch false t180039 [(2,t180040),(5,t180041)])
theorem t146342_ok : checkTreeNode 11 72 11 [3,9,0,1,4,0,7,6,8,2] [] [] t146342 = true := by
  dsimp only [t146342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180039_ok,t180040_ok,t180041_ok]
  decide +kernel
def t146341 : CertTree := (.advance 8 10 t180038)
theorem t146341_ok : checkTreeNode 11 72 11 [3,7,0,1,4,0,8,6,9,2] [] [] t146341 = true := by
  dsimp only [t146341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180038_ok]
  decide +kernel
def t146340 : CertTree := (.advance 8 10 t180037)
theorem t146340_ok : checkTreeNode 11 72 11 [3,7,0,1,4,8,0,6,9,2] [] [] t146340 = true := by
  dsimp only [t146340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180037_ok]
  decide +kernel
def t107733 : CertTree := (.advance 0 2 t146945)
theorem t107733_ok : checkTreeNode 11 72 10 [4,6,0,1,0,9,7,8,3,2] [] [] t107733 = true := by
  dsimp only [t107733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146945_ok]
  decide +kernel
def t107732 : CertTree := (.conflictDup 0 2 3 5)
theorem t107732_ok : checkTreeNode 11 72 10 [4,6,0,1,9,0,7,8,3,2] [] [] t107732 = true := by
  decide +kernel
def t107731 : CertTree := (.conflictDup 0 4 6 10)
theorem t107731_ok : checkTreeNode 11 72 10 [4,6,9,1,0,0,7,8,3,2] [] [] t107731 = true := by
  decide +kernel
def t107730 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t107730_ok : checkTreeNode 11 72 10 [4,6,0,1,0,0,7,8,3,2] [9] [] t107730 = true := by
  decide +kernel
def t107729 : CertTree := (.advance 0 2 t146944)
theorem t107729_ok : checkTreeNode 11 72 10 [4,6,0,1,0,8,7,9,3,2] [] [] t107729 = true := by
  dsimp only [t107729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146944_ok]
  decide +kernel
def t107728 : CertTree := (.conflictDup 0 2 3 5)
theorem t107728_ok : checkTreeNode 11 72 10 [4,6,0,1,9,8,7,0,3,2] [] [] t107728 = true := by
  decide +kernel
def t107727 : CertTree := (.conflictDup 1 3 5 7)
theorem t107727_ok : checkTreeNode 11 72 10 [4,6,9,1,0,8,7,0,3,2] [] [] t107727 = true := by
  decide +kernel
def t107726 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107726_ok : checkTreeNode 11 72 10 [4,6,0,1,0,8,7,0,3,2] [9] [] t107726 = true := by
  decide +kernel
def t107725 : CertTree := (.advance 0 2 t146943)
theorem t107725_ok : checkTreeNode 11 72 10 [4,6,0,1,8,0,7,0,3,2] [] [] t107725 = true := by
  dsimp only [t107725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146943_ok]
  decide +kernel
def t107724 : CertTree := (.advance 0 2 t146942)
theorem t107724_ok : checkTreeNode 11 72 10 [4,6,8,1,0,0,7,0,3,2] [] [] t107724 = true := by
  dsimp only [t107724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146942_ok]
  decide +kernel
def t107723 : CertTree := (.advance 0 2 t146941)
theorem t107723_ok : checkTreeNode 11 72 10 [4,6,0,1,0,7,9,8,3,2] [] [] t107723 = true := by
  dsimp only [t107723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146941_ok]
  decide +kernel
def t107722 : CertTree := (.conflictDup 0 2 3 5)
theorem t107722_ok : checkTreeNode 11 72 10 [4,6,0,1,9,7,0,8,3,2] [] [] t107722 = true := by
  decide +kernel
def t107721 : CertTree := (.conflictDup 0 2 2 4)
theorem t107721_ok : checkTreeNode 11 72 10 [4,6,9,1,0,7,0,8,3,2] [] [] t107721 = true := by
  decide +kernel
def t107720 : CertTree := (.dual 9998 [(1034,p 0x1520e61e39482c418820c2),(345,p 0x111ce61a314824418820c2),(345,p 0x1e39cc34629020c6)] [])
theorem t107720_ok : checkTreeNode 11 72 10 [4,6,0,1,0,7,0,8,3,2] [9] [] t107720 = true := by
  decide +kernel
def t107719 : CertTree := (.advance 0 2 t146940)
theorem t107719_ok : checkTreeNode 11 72 10 [4,6,0,1,0,7,8,9,3,2] [] [] t107719 = true := by
  dsimp only [t107719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146940_ok]
  decide +kernel
def t107718 : CertTree := (.conflictDup 0 2 3 5)
theorem t107718_ok : checkTreeNode 11 72 10 [4,6,0,1,9,7,8,0,3,2] [] [] t107718 = true := by
  decide +kernel
def t107717 : CertTree := (.conflictDup 1 3 5 7)
theorem t107717_ok : checkTreeNode 11 72 10 [4,6,9,1,0,7,8,0,3,2] [] [] t107717 = true := by
  decide +kernel
def t107716 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107716_ok : checkTreeNode 11 72 10 [4,6,0,1,0,7,8,0,3,2] [9] [] t107716 = true := by
  decide +kernel
def t107715 : CertTree := (.advance 0 2 t146939)
theorem t107715_ok : checkTreeNode 11 72 10 [4,6,0,1,8,7,0,0,3,2] [] [] t107715 = true := by
  dsimp only [t107715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146939_ok]
  decide +kernel
def t107714 : CertTree := (.advance 0 2 t146938)
theorem t107714_ok : checkTreeNode 11 72 10 [4,6,8,1,0,7,0,0,3,2] [] [] t107714 = true := by
  dsimp only [t107714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146938_ok]
  decide +kernel
def t107713 : CertTree := (.advance 0 2 t146937)
theorem t107713_ok : checkTreeNode 11 72 10 [4,6,0,1,7,0,0,9,3,2] [] [] t107713 = true := by
  dsimp only [t107713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146937_ok]
  decide +kernel
def t107712 : CertTree := (.advance 0 2 t146936)
theorem t107712_ok : checkTreeNode 11 72 10 [4,6,0,1,7,0,9,0,3,2] [] [] t107712 = true := by
  dsimp only [t107712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146936_ok]
  decide +kernel
def t107711 : CertTree := (.advance 0 2 t146935)
theorem t107711_ok : checkTreeNode 11 72 10 [4,6,0,1,7,9,0,0,3,2] [] [] t107711 = true := by
  dsimp only [t107711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146935_ok]
  decide +kernel
def t107710 : CertTree := (.conflictDup 0 2 2 4)
theorem t107710_ok : checkTreeNode 11 72 10 [4,6,9,1,7,0,0,0,3,2] [] [] t107710 = true := by
  decide +kernel
def t107709 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t107709_ok : checkTreeNode 11 72 10 [4,6,0,1,7,0,0,0,3,2] [9] [] t107709 = true := by
  decide +kernel
def t107204 : CertTree := (.branch false t146370 [(1,t146371),(2,t146372),(5,t146373)])
theorem t107204_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,9,7,6,2] [] [] t107204 = true := by
  dsimp only [t107204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146370_ok,t146371_ok,t146372_ok,t146373_ok]
  decide +kernel
def t107203 : CertTree := (.conflictDup 4 6 7 9)
theorem t107203_ok : checkTreeNode 11 72 10 [3,0,0,1,4,9,0,7,6,2] [] [] t107203 = true := by
  decide +kernel
def t107202 : CertTree := (.dual 4 [(1,p 0x89a318a18c40a1082),(1,p 0xf18c60a1082),(1,p 0x39ce)] [])
theorem t107202_ok : checkTreeNode 11 72 10 [3,0,9,1,4,0,0,7,6,2] [] [] t107202 = true := by
  decide +kernel
def t107201 : CertTree := (.branch false t146366 [(2,t146367),(5,t146368),(6,t146369)])
theorem t107201_ok : checkTreeNode 11 72 10 [3,9,0,1,4,0,0,7,6,2] [] [] t107201 = true := by
  dsimp only [t107201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146366_ok,t146367_ok,t146368_ok,t146369_ok]
  decide +kernel
def t107200 : CertTree := (.dual 10004 [(78,p 0x2aa92628931069a2882),(310,p 0x2a98e62863105922082),(620,p 0x2a98c62863105922082),(310,p 0x2a88c62863105922082),(232,p 0x1e68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t107200_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,0,7,6,2] [9] [] t107200 = true := by
  decide +kernel
def t107199 : CertTree := (.branch false t146362 [(1,t146363),(2,t146364),(5,t146365)])
theorem t107199_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,7,9,6,2] [] [] t107199 = true := by
  dsimp only [t107199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146362_ok,t146363_ok,t146364_ok,t146365_ok]
  decide +kernel
def t107198 : CertTree := (.branch false t146358 [(1,t146359),(2,t146360),(7,t146361)])
theorem t107198_ok : checkTreeNode 11 72 10 [3,0,0,1,4,9,7,0,6,2] [] [] t107198 = true := by
  dsimp only [t107198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146358_ok,t146359_ok,t146360_ok,t146361_ok]
  decide +kernel
def t107197 : CertTree := (.dual 8 [(1,p 0x2a520e447314398818c3162882),(1,p 0x4210)] [])
theorem t107197_ok : checkTreeNode 11 72 10 [3,0,9,1,4,0,7,0,6,2] [] [] t107197 = true := by
  decide +kernel
def t107196 : CertTree := (.branch false t146354 [(2,t146355),(5,t146356),(7,t146357)])
theorem t107196_ok : checkTreeNode 11 72 10 [3,9,0,1,4,0,7,0,6,2] [] [] t107196 = true := by
  dsimp only [t107196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146354_ok,t146355_ok,t146356_ok,t146357_ok]
  decide +kernel
def t107195 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t107195_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,7,0,6,2] [9] [] t107195 = true := by
  decide +kernel
def t107194 : CertTree := (.dual 4 [(1,p 0x44739848a1082),(1,p 0x739c48a1082)] [])
theorem t107194_ok : checkTreeNode 11 72 10 [3,0,0,1,4,7,0,9,6,2] [] [] t107194 = true := by
  decide +kernel
def t107193 : CertTree := (.dual 16 [(1,p 0x2a520e290614828a41079e3082),(1,p 0x842048a1082)] [])
theorem t107193_ok : checkTreeNode 11 72 10 [3,0,0,1,4,7,9,0,6,2] [] [] t107193 = true := by
  decide +kernel
def t107192 : CertTree := (.dual 33 [(1,p 0x1554839839ca1ce4162882),(2,p 0x1554839839ca1ce4162082),(1,p 0x1554739839ca1ce4162082),(2,p 0x151ce70a1082)] [])
theorem t107192_ok : checkTreeNode 11 72 10 [3,0,9,1,4,7,0,0,6,2] [] [] t107192 = true := by
  decide +kernel
def t107191 : CertTree := (.conflictDup 0 2 3 6)
theorem t107191_ok : checkTreeNode 11 72 10 [3,9,0,1,4,7,0,0,6,2] [] [] t107191 = true := by
  decide +kernel
def t107190 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t107190_ok : checkTreeNode 11 72 10 [3,0,0,1,4,7,0,0,6,2] [9] [] t107190 = true := by
  decide +kernel
def t107189 : CertTree := (.advance 0 2 t146353)
theorem t107189_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,0,9,6,2] [] [] t107189 = true := by
  dsimp only [t107189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146353_ok]
  decide +kernel
def t107188 : CertTree := (.advance 0 2 t146352)
theorem t107188_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,9,0,6,2] [] [] t107188 = true := by
  dsimp only [t107188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146352_ok]
  decide +kernel
def t107187 : CertTree := (.advance 0 2 t146351)
theorem t107187_ok : checkTreeNode 11 72 10 [3,7,0,1,4,9,0,0,6,2] [] [] t107187 = true := by
  dsimp only [t107187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146351_ok]
  decide +kernel
def t107186 : CertTree := (.conflictDup 0 2 2 4)
theorem t107186_ok : checkTreeNode 11 72 10 [3,7,9,1,4,0,0,0,6,2] [] [] t107186 = true := by
  decide +kernel
def t107185 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t107185_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,0,0,6,2] [9] [] t107185 = true := by
  decide +kernel
def t107184 : CertTree := (.branch false t146347 [(1,t146348),(2,t146349),(5,t146350)])
theorem t107184_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,8,6,7,2] [] [] t107184 = true := by
  dsimp only [t107184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146347_ok,t146348_ok,t146349_ok,t146350_ok]
  decide +kernel
def t107183 : CertTree := (.branch false t146343 [(2,t146344),(5,t146345),(6,t146346)])
theorem t107183_ok : checkTreeNode 11 72 10 [3,8,0,1,4,0,0,6,7,2] [] [] t107183 = true := by
  dsimp only [t107183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146343_ok,t146344_ok,t146345_ok,t146346_ok]
  decide +kernel
def t107182 : CertTree := (.conflictDup 5 7 7 10)
theorem t107182_ok : checkTreeNode 11 72 10 [3,0,0,1,4,9,7,6,8,2] [] [] t107182 = true := by
  decide +kernel
def t107181 : CertTree := (.conflictDup 2 4 8 10)
theorem t107181_ok : checkTreeNode 11 72 10 [3,0,9,1,4,0,7,6,8,2] [] [] t107181 = true := by
  decide +kernel
def t107180 : CertTree := (.advance 8 10 t146342)
theorem t107180_ok : checkTreeNode 11 72 10 [3,9,0,1,4,0,7,6,8,2] [] [] t107180 = true := by
  dsimp only [t107180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146342_ok]
  decide +kernel
def t107179 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t107179_ok : checkTreeNode 11 72 10 [3,0,0,1,4,0,7,6,8,2] [9] [] t107179 = true := by
  decide +kernel
def t107178 : CertTree := (.conflictDup 0 2 8 10)
theorem t107178_ok : checkTreeNode 11 72 10 [3,8,0,1,4,0,7,6,9,2] [] [] t107178 = true := by
  decide +kernel
def t107177 : CertTree := (.conflictDup 4 6 6 8)
theorem t107177_ok : checkTreeNode 11 72 10 [3,8,0,1,4,9,7,6,0,2] [] [] t107177 = true := by
  decide +kernel
def t107176 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t107176_ok : checkTreeNode 11 72 10 [3,8,9,1,4,0,7,6,0,2] [] [] t107176 = true := by
  decide +kernel
def t107175 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t107175_ok : checkTreeNode 11 72 10 [3,8,0,1,4,0,7,6,0,2] [9] [] t107175 = true := by
  decide +kernel
def t107174 : CertTree := (.advance 0 2 t146341)
theorem t107174_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,8,6,9,2] [] [] t107174 = true := by
  dsimp only [t107174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146341_ok]
  decide +kernel
def t107173 : CertTree := (.conflictDup 3 6 6 8)
theorem t107173_ok : checkTreeNode 11 72 10 [3,7,0,1,4,9,8,6,0,2] [] [] t107173 = true := by
  decide +kernel
def t107172 : CertTree := (.conflictDup 2 5 6 8)
theorem t107172_ok : checkTreeNode 11 72 10 [3,7,9,1,4,0,8,6,0,2] [] [] t107172 = true := by
  decide +kernel
def t107171 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t107171_ok : checkTreeNode 11 72 10 [3,7,0,1,4,0,8,6,0,2] [9] [] t107171 = true := by
  decide +kernel
def t107170 : CertTree := (.advance 0 2 t146340)
theorem t107170_ok : checkTreeNode 11 72 10 [3,7,0,1,4,8,0,6,9,2] [] [] t107170 = true := by
  dsimp only [t107170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146340_ok]
  decide +kernel
def t107169 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t107169_ok : checkTreeNode 11 72 10 [3,7,0,1,4,8,9,6,0,2] [] [] t107169 = true := by
  decide +kernel
def t107168 : CertTree := (.conflictDup 0 2 2 4)
theorem t107168_ok : checkTreeNode 11 72 10 [3,7,9,1,4,8,0,6,0,2] [] [] t107168 = true := by
  decide +kernel
def t107167 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t107167_ok : checkTreeNode 11 72 10 [3,7,0,1,4,8,0,6,0,2] [9] [] t107167 = true := by
  decide +kernel
def t68331 : CertTree := (.branch false t107730 [(2,t107731),(4,t107732),(5,t107733)])
theorem t68331_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,7,8,3,2] [] [] t68331 = true := by
  dsimp only [t68331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107730_ok,t107731_ok,t107732_ok,t107733_ok]
  decide +kernel
def t68330 : CertTree := (.branch false t107726 [(2,t107727),(4,t107728),(7,t107729)])
theorem t68330_ok : checkTreeNode 11 72 9 [4,6,0,1,0,8,7,0,3,2] [] [] t68330 = true := by
  dsimp only [t68330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107726_ok,t107727_ok,t107728_ok,t107729_ok]
  decide +kernel
def t68329 : CertTree := (.advance 3 5 t107725)
theorem t68329_ok : checkTreeNode 11 72 9 [4,6,0,1,8,0,7,0,3,2] [] [] t68329 = true := by
  dsimp only [t68329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107725_ok]
  decide +kernel
def t68328 : CertTree := (.advance 2 4 t107724)
theorem t68328_ok : checkTreeNode 11 72 9 [4,6,8,1,0,0,7,0,3,2] [] [] t68328 = true := by
  dsimp only [t68328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107724_ok]
  decide +kernel
def t68327 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t68327_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,7,0,3,2] [8] [] t68327 = true := by
  decide +kernel
def t68326 : CertTree := (.branch false t107720 [(2,t107721),(4,t107722),(6,t107723)])
theorem t68326_ok : checkTreeNode 11 72 9 [4,6,0,1,0,7,0,8,3,2] [] [] t68326 = true := by
  dsimp only [t68326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107720_ok,t107721_ok,t107722_ok,t107723_ok]
  decide +kernel
def t68325 : CertTree := (.branch false t107716 [(2,t107717),(4,t107718),(7,t107719)])
theorem t68325_ok : checkTreeNode 11 72 9 [4,6,0,1,0,7,8,0,3,2] [] [] t68325 = true := by
  dsimp only [t68325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107716_ok,t107717_ok,t107718_ok,t107719_ok]
  decide +kernel
def t68324 : CertTree := (.advance 3 5 t107715)
theorem t68324_ok : checkTreeNode 11 72 9 [4,6,0,1,8,7,0,0,3,2] [] [] t68324 = true := by
  dsimp only [t68324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107715_ok]
  decide +kernel
def t68323 : CertTree := (.advance 2 4 t107714)
theorem t68323_ok : checkTreeNode 11 72 9 [4,6,8,1,0,7,0,0,3,2] [] [] t68323 = true := by
  dsimp only [t68323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107714_ok]
  decide +kernel
def t68322 : CertTree := (.dual 10002 [(373,p 0x55528e622394834518828c2),(821,p 0x55520e61e31482c418820c2),(75,p 0x54f1ce61a31482c418820c2),(298,p 0x2108162948)] [])
theorem t68322_ok : checkTreeNode 11 72 9 [4,6,0,1,0,7,0,0,3,2] [8] [] t68322 = true := by
  decide +kernel
def t68321 : CertTree := (.branch false t107709 [(2,t107710),(5,t107711),(6,t107712),(7,t107713)])
theorem t68321_ok : checkTreeNode 11 72 9 [4,6,0,1,7,0,0,0,3,2] [] [] t68321 = true := by
  dsimp only [t68321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107709_ok,t107710_ok,t107711_ok,t107712_ok,t107713_ok]
  decide +kernel
def t67792 : CertTree := (.branch false t107200 [(1,t107201),(2,t107202),(5,t107203),(6,t107204)])
theorem t67792_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,0,7,6,2] [] [] t67792 = true := by
  dsimp only [t67792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107200_ok,t107201_ok,t107202_ok,t107203_ok,t107204_ok]
  decide +kernel
def t67791 : CertTree := (.branch false t107195 [(1,t107196),(2,t107197),(5,t107198),(7,t107199)])
theorem t67791_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,7,0,6,2] [] [] t67791 = true := by
  dsimp only [t67791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107195_ok,t107196_ok,t107197_ok,t107198_ok,t107199_ok]
  decide +kernel
def t67790 : CertTree := (.branch false t107190 [(1,t107191),(2,t107192),(6,t107193),(7,t107194)])
theorem t67790_ok : checkTreeNode 11 72 9 [3,0,0,1,4,7,0,0,6,2] [] [] t67790 = true := by
  dsimp only [t67790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107190_ok,t107191_ok,t107192_ok,t107193_ok,t107194_ok]
  decide +kernel
def t67789 : CertTree := (.branch false t107185 [(2,t107186),(5,t107187),(6,t107188),(7,t107189)])
theorem t67789_ok : checkTreeNode 11 72 9 [3,7,0,1,4,0,0,0,6,2] [] [] t67789 = true := by
  dsimp only [t67789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107185_ok,t107186_ok,t107187_ok,t107188_ok,t107189_ok]
  decide +kernel
def t67788 : CertTree := (.advance 8 10 t107184)
theorem t67788_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,8,6,7,2] [] [] t67788 = true := by
  dsimp only [t67788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107184_ok]
  decide +kernel
def t67787 : CertTree := (.conflictDup 3 6 7 9)
theorem t67787_ok : checkTreeNode 11 72 9 [3,0,0,1,4,8,0,6,7,2] [] [] t67787 = true := by
  decide +kernel
def t67786 : CertTree := (.conflictDup 2 4 8 10)
theorem t67786_ok : checkTreeNode 11 72 9 [3,0,8,1,4,0,0,6,7,2] [] [] t67786 = true := by
  decide +kernel
def t67785 : CertTree := (.advance 8 10 t107183)
theorem t67785_ok : checkTreeNode 11 72 9 [3,8,0,1,4,0,0,6,7,2] [] [] t67785 = true := by
  dsimp only [t67785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107183_ok]
  decide +kernel
def t67784 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t67784_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,0,6,7,2] [8] [] t67784 = true := by
  decide +kernel
def t67783 : CertTree := (.branch false t107179 [(1,t107180),(2,t107181),(5,t107182)])
theorem t67783_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,7,6,8,2] [] [] t67783 = true := by
  dsimp only [t67783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107179_ok,t107180_ok,t107181_ok,t107182_ok]
  decide +kernel
def t67782 : CertTree := (.conflictDup 3 6 6 8)
theorem t67782_ok : checkTreeNode 11 72 9 [3,0,0,1,4,8,7,6,0,2] [] [] t67782 = true := by
  decide +kernel
def t67781 : CertTree := (.conflictDup 2 5 6 8)
theorem t67781_ok : checkTreeNode 11 72 9 [3,0,8,1,4,0,7,6,0,2] [] [] t67781 = true := by
  decide +kernel
def t67780 : CertTree := (.branch false t107175 [(2,t107176),(5,t107177),(8,t107178)])
theorem t67780_ok : checkTreeNode 11 72 9 [3,8,0,1,4,0,7,6,0,2] [] [] t67780 = true := by
  dsimp only [t67780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107175_ok,t107176_ok,t107177_ok,t107178_ok]
  decide +kernel
def t67779 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t67779_ok : checkTreeNode 11 72 9 [3,0,0,1,4,0,7,6,0,2] [8] [] t67779 = true := by
  decide +kernel
def t67778 : CertTree := (.dual 10005 [(417,p 0x1528e614728a39079a3082),(2291,p 0x739c48a1082),(625,p 0x1ce70a1082)] [])
theorem t67778_ok : checkTreeNode 11 72 9 [3,0,0,1,4,7,0,6,8,2] [] [] t67778 = true := by
  decide +kernel
def t67777 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t67777_ok : checkTreeNode 11 72 9 [3,0,0,1,4,7,8,6,0,2] [] [] t67777 = true := by
  decide +kernel
def t67776 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t67776_ok : checkTreeNode 11 72 9 [3,0,8,1,4,7,0,6,0,2] [] [] t67776 = true := by
  decide +kernel
def t67775 : CertTree := (.conflictDup 0 2 4 6)
theorem t67775_ok : checkTreeNode 11 72 9 [3,8,0,1,4,7,0,6,0,2] [] [] t67775 = true := by
  decide +kernel
def t67774 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t67774_ok : checkTreeNode 11 72 9 [3,0,0,1,4,7,0,6,0,2] [8] [] t67774 = true := by
  decide +kernel
def t67773 : CertTree := (.conflictDup 0 2 8 10)
theorem t67773_ok : checkTreeNode 11 72 9 [3,7,0,1,4,0,0,6,8,2] [] [] t67773 = true := by
  decide +kernel
def t67772 : CertTree := (.branch false t107171 [(2,t107172),(5,t107173),(8,t107174)])
theorem t67772_ok : checkTreeNode 11 72 9 [3,7,0,1,4,0,8,6,0,2] [] [] t67772 = true := by
  dsimp only [t67772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107171_ok,t107172_ok,t107173_ok,t107174_ok]
  decide +kernel
def t67771 : CertTree := (.branch false t107167 [(2,t107168),(6,t107169),(8,t107170)])
theorem t67771_ok : checkTreeNode 11 72 9 [3,7,0,1,4,8,0,6,0,2] [] [] t67771 = true := by
  dsimp only [t67771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107167_ok,t107168_ok,t107169_ok,t107170_ok]
  decide +kernel
def t67770 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t67770_ok : checkTreeNode 11 72 9 [3,7,8,1,4,0,0,6,0,2] [] [] t67770 = true := by
  decide +kernel
def t67769 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t67769_ok : checkTreeNode 11 72 9 [3,7,0,1,4,0,0,6,0,2] [8] [] t67769 = true := by
  decide +kernel
def t36754 : CertTree := (.conflictDup 0 2 7 9)
theorem t36754_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,0,7,3,2] [] [] t36754 = true := by
  decide +kernel
def t36753 : CertTree := (.branch false t68327 [(2,t68328),(4,t68329),(5,t68330),(7,t68331)])
theorem t36753_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,7,0,3,2] [] [] t36753 = true := by
  dsimp only [t36753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68327_ok,t68328_ok,t68329_ok,t68330_ok,t68331_ok]
  decide +kernel
def t36752 : CertTree := (.branch false t68322 [(2,t68323),(4,t68324),(6,t68325),(7,t68326)])
theorem t36752_ok : checkTreeNode 11 72 8 [4,6,0,1,0,7,0,0,3,2] [] [] t36752 = true := by
  dsimp only [t36752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68322_ok,t68323_ok,t68324_ok,t68325_ok,t68326_ok]
  decide +kernel
def t36751 : CertTree := (.advance 3 5 t68321)
theorem t36751_ok : checkTreeNode 11 72 8 [4,6,0,1,7,0,0,0,3,2] [] [] t36751 = true := by
  dsimp only [t36751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68321_ok]
  decide +kernel
def t36750 : CertTree := (.dual 2 [(1,p 0x99e7962948)] [])
theorem t36750_ok : checkTreeNode 11 72 8 [4,6,7,1,0,0,0,0,3,2] [] [] t36750 = true := by
  decide +kernel
def t36749 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t36749_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,0,0,3,2] [7] [] t36749 = true := by
  decide +kernel
def t36258 : CertTree := (.advance 8 10 t67792)
theorem t36258_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,0,7,6,2] [] [] t36258 = true := by
  dsimp only [t36258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67792_ok]
  decide +kernel
def t36257 : CertTree := (.advance 8 10 t67791)
theorem t36257_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,7,0,6,2] [] [] t36257 = true := by
  dsimp only [t36257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67791_ok]
  decide +kernel
def t36256 : CertTree := (.advance 8 10 t67790)
theorem t36256_ok : checkTreeNode 11 72 8 [3,0,0,1,4,7,0,0,6,2] [] [] t36256 = true := by
  dsimp only [t36256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67790_ok]
  decide +kernel
def t36255 : CertTree := (.conflictDup 2 4 8 10)
theorem t36255_ok : checkTreeNode 11 72 8 [3,0,7,1,4,0,0,0,6,2] [] [] t36255 = true := by
  decide +kernel
def t36254 : CertTree := (.advance 8 10 t67789)
theorem t36254_ok : checkTreeNode 11 72 8 [3,7,0,1,4,0,0,0,6,2] [] [] t36254 = true := by
  dsimp only [t36254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67789_ok]
  decide +kernel
def t36253 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t36253_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,0,0,6,2] [7] [] t36253 = true := by
  decide +kernel
def t36252 : CertTree := (.branch false t67784 [(1,t67785),(2,t67786),(5,t67787),(6,t67788)])
theorem t36252_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,0,6,7,2] [] [] t36252 = true := by
  dsimp only [t36252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67784_ok,t67785_ok,t67786_ok,t67787_ok,t67788_ok]
  decide +kernel
def t36251 : CertTree := (.branch false t67779 [(1,t67780),(2,t67781),(5,t67782),(8,t67783)])
theorem t36251_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,7,6,0,2] [] [] t36251 = true := by
  dsimp only [t36251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67779_ok,t67780_ok,t67781_ok,t67782_ok,t67783_ok]
  decide +kernel
def t36250 : CertTree := (.branch false t67774 [(1,t67775),(2,t67776),(6,t67777),(8,t67778)])
theorem t36250_ok : checkTreeNode 11 72 8 [3,0,0,1,4,7,0,6,0,2] [] [] t36250 = true := by
  dsimp only [t36250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67774_ok,t67775_ok,t67776_ok,t67777_ok,t67778_ok]
  decide +kernel
def t36249 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t36249_ok : checkTreeNode 11 72 8 [3,0,7,1,4,0,0,6,0,2] [] [] t36249 = true := by
  decide +kernel
def t36248 : CertTree := (.branch false t67769 [(2,t67770),(5,t67771),(6,t67772),(8,t67773)])
theorem t36248_ok : checkTreeNode 11 72 8 [3,7,0,1,4,0,0,6,0,2] [] [] t36248 = true := by
  dsimp only [t36248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67769_ok,t67770_ok,t67771_ok,t67772_ok,t67773_ok]
  decide +kernel
def t36247 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t36247_ok : checkTreeNode 11 72 8 [3,0,0,1,4,0,0,6,0,2] [7] [] t36247 = true := by
  decide +kernel
def t17131 : CertTree := (.branch false t36749 [(2,t36750),(4,t36751),(5,t36752),(6,t36753),(7,t36754)])
theorem t17131_ok : checkTreeNode 11 72 7 [4,6,0,1,0,0,0,0,3,2] [] [] t17131 = true := by
  dsimp only [t17131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36749_ok,t36750_ok,t36751_ok,t36752_ok,t36753_ok,t36754_ok]
  decide +kernel
def t17130 : CertTree := (.dual 30 [(1,p 0x155554472906962882),(2,p 0x155513c62905922082),(2,p 0x153cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t17130_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,0,0,3,2] [6] [] t17130 = true := by
  decide +kernel
def t16748 : CertTree := (.branch false t36253 [(1,t36254),(2,t36255),(5,t36256),(6,t36257),(7,t36258)])
theorem t16748_ok : checkTreeNode 11 72 7 [3,0,0,1,4,0,0,0,6,2] [] [] t16748 = true := by
  dsimp only [t16748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36253_ok,t36254_ok,t36255_ok,t36256_ok,t36257_ok,t36258_ok]
  decide +kernel
def t16747 : CertTree := (.branch false t36247 [(1,t36248),(2,t36249),(5,t36250),(6,t36251),(8,t36252)])
theorem t16747_ok : checkTreeNode 11 72 7 [3,0,0,1,4,0,0,6,0,2] [] [] t16747 = true := by
  dsimp only [t16747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36247_ok,t36248_ok,t36249_ok,t36250_ok,t36251_ok,t36252_ok]
  decide +kernel
end Pure11L72
