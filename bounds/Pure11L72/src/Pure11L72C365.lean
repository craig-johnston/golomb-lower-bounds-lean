import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228424 : CertTree := (.conflictDup 0 3 7 9)
theorem t228424_ok : checkTreeNode 11 72 16 [5,3,11,12,1,9,7,15,4,2] [] [] t228424 = true := by
  decide +kernel
def t228423 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t228423_ok : checkTreeNode 11 72 16 [5,3,11,12,1,9,7,0,4,2] [15] [] t228423 = true := by
  decide +kernel
def t225714 : CertTree := (.conflictDup 2 4 7 10)
theorem t225714_ok : checkTreeNode 11 72 15 [7,3,5,14,1,11,9,13,4,2] [] [] t225714 = true := by
  decide +kernel
def t225713 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225713_ok : checkTreeNode 11 72 15 [7,3,5,0,1,11,9,13,4,2] [14] [] t225713 = true := by
  decide +kernel
def t225712 : CertTree := (.branch false t228423 [(7,t228424)])
theorem t225712_ok : checkTreeNode 11 72 15 [5,3,11,12,1,9,7,0,4,2] [] [] t225712 = true := by
  dsimp only [t225712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228423_ok,t228424_ok]
  decide +kernel
def t225711 : CertTree := (.conflictDup 3 6 6 9)
theorem t225711_ok : checkTreeNode 11 72 15 [5,3,7,14,1,11,9,13,4,2] [] [] t225711 = true := by
  decide +kernel
def t225710 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t225710_ok : checkTreeNode 11 72 15 [5,3,7,0,1,11,9,13,4,2] [14] [] t225710 = true := by
  decide +kernel
def t220122 : CertTree := (.conflictDup 4 7 7 9)
theorem t220122_ok : checkTreeNode 11 72 14 [7,3,0,8,1,11,5,13,4,2] [] [] t220122 = true := by
  decide +kernel
def t220121 : CertTree := (.conflictDup 1 3 5 7)
theorem t220121_ok : checkTreeNode 11 72 14 [7,3,13,8,1,11,5,0,4,2] [] [] t220121 = true := by
  decide +kernel
def t220120 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220120_ok : checkTreeNode 11 72 14 [7,3,0,8,1,11,5,0,4,2] [13] [] t220120 = true := by
  decide +kernel
def t220119 : CertTree := (.branch false t225713 [(3,t225714)])
theorem t220119_ok : checkTreeNode 11 72 14 [7,3,5,0,1,11,9,13,4,2] [] [] t220119 = true := by
  dsimp only [t220119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225713_ok,t225714_ok]
  decide +kernel
def t220118 : CertTree := (.conflictDup 1 4 4 7)
theorem t220118_ok : checkTreeNode 11 72 14 [7,3,5,13,1,11,9,0,4,2] [] [] t220118 = true := by
  decide +kernel
def t220117 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t220117_ok : checkTreeNode 11 72 14 [7,3,5,0,1,11,9,0,4,2] [13] [] t220117 = true := by
  decide +kernel
def t220116 : CertTree := (.conflictDup 4 7 7 9)
theorem t220116_ok : checkTreeNode 11 72 14 [5,3,0,11,1,9,7,13,4,2] [] [] t220116 = true := by
  decide +kernel
def t220115 : CertTree := (.conflictDup 1 3 5 7)
theorem t220115_ok : checkTreeNode 11 72 14 [5,3,13,11,1,9,7,0,4,2] [] [] t220115 = true := by
  decide +kernel
def t220114 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t220114_ok : checkTreeNode 11 72 14 [5,3,0,11,1,9,7,0,4,2] [13] [] t220114 = true := by
  decide +kernel
def t220113 : CertTree := (.advance 1 3 t225712)
theorem t220113_ok : checkTreeNode 11 72 14 [5,3,11,12,1,9,7,0,4,2] [] [] t220113 = true := by
  dsimp only [t220113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225712_ok]
  decide +kernel
def t220112 : CertTree := (.conflictDup 4 7 7 10)
theorem t220112_ok : checkTreeNode 11 72 14 [5,3,0,9,1,11,7,13,4,2] [] [] t220112 = true := by
  decide +kernel
def t220111 : CertTree := (.conflictDup 0 3 3 6)
theorem t220111_ok : checkTreeNode 11 72 14 [5,3,13,9,1,11,7,0,4,2] [] [] t220111 = true := by
  decide +kernel
def t220110 : CertTree := (.dual 9 [(1,p 0xa948388418420a2c518828c2)] [])
theorem t220110_ok : checkTreeNode 11 72 14 [5,3,0,9,1,11,7,0,4,2] [13] [] t220110 = true := by
  decide +kernel
def t220109 : CertTree := (.conflictDup 2 4 7 10)
theorem t220109_ok : checkTreeNode 11 72 14 [5,3,9,10,1,0,7,13,4,2] [] [] t220109 = true := by
  decide +kernel
def t220108 : CertTree := (.conflictDup 2 5 5 7)
theorem t220108_ok : checkTreeNode 11 72 14 [5,3,9,10,1,13,7,0,4,2] [] [] t220108 = true := by
  decide +kernel
def t220107 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t220107_ok : checkTreeNode 11 72 14 [5,3,9,10,1,0,7,0,4,2] [13] [] t220107 = true := by
  decide +kernel
def t220106 : CertTree := (.branch false t225710 [(3,t225711)])
theorem t220106_ok : checkTreeNode 11 72 14 [5,3,7,0,1,11,9,13,4,2] [] [] t220106 = true := by
  dsimp only [t220106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225710_ok,t225711_ok]
  decide +kernel
def t220105 : CertTree := (.conflictDup 2 4 5 7)
theorem t220105_ok : checkTreeNode 11 72 14 [5,3,7,13,1,11,9,0,4,2] [] [] t220105 = true := by
  decide +kernel
def t220104 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220104_ok : checkTreeNode 11 72 14 [5,3,7,0,1,11,9,0,4,2] [13] [] t220104 = true := by
  decide +kernel
def t220103 : CertTree := (.conflictDup 2 5 7 10)
theorem t220103_ok : checkTreeNode 11 72 14 [5,3,7,11,1,0,9,13,4,2] [] [] t220103 = true := by
  decide +kernel
def t220102 : CertTree := (.conflictDup 1 5 5 7)
theorem t220102_ok : checkTreeNode 11 72 14 [5,3,7,11,1,13,9,0,4,2] [] [] t220102 = true := by
  decide +kernel
def t220101 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t220101_ok : checkTreeNode 11 72 14 [5,3,7,11,1,0,9,0,4,2] [13] [] t220101 = true := by
  decide +kernel
def t207309 : CertTree := (.conflictDup 5 7 7 10)
theorem t207309_ok : checkTreeNode 11 72 13 [7,3,0,8,1,12,5,11,4,2] [] [] t207309 = true := by
  decide +kernel
def t207308 : CertTree := (.conflictDup 1 3 7 9)
theorem t207308_ok : checkTreeNode 11 72 13 [7,3,12,8,1,0,5,11,4,2] [] [] t207308 = true := by
  decide +kernel
def t207307 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207307_ok : checkTreeNode 11 72 13 [7,3,0,8,1,0,5,11,4,2] [12] [] t207307 = true := by
  decide +kernel
def t207306 : CertTree := (.branch false t220120 [(2,t220121),(7,t220122)])
theorem t207306_ok : checkTreeNode 11 72 13 [7,3,0,8,1,11,5,0,4,2] [] [] t207306 = true := by
  dsimp only [t207306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220120_ok,t220121_ok,t220122_ok]
  decide +kernel
def t207305 : CertTree := (.branch false t220117 [(3,t220118),(7,t220119)])
theorem t207305_ok : checkTreeNode 11 72 13 [7,3,5,0,1,11,9,0,4,2] [] [] t207305 = true := by
  dsimp only [t207305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220117_ok,t220118_ok,t220119_ok]
  decide +kernel
def t207304 : CertTree := (.conflictDup 4 6 7 9)
theorem t207304_ok : checkTreeNode 11 72 13 [5,3,0,10,1,12,7,9,4,2] [] [] t207304 = true := by
  decide +kernel
def t207303 : CertTree := (.conflictDup 1 3 7 10)
theorem t207303_ok : checkTreeNode 11 72 13 [5,3,12,10,1,0,7,9,4,2] [] [] t207303 = true := by
  decide +kernel
def t207302 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207302_ok : checkTreeNode 11 72 13 [5,3,0,10,1,0,7,9,4,2] [12] [] t207302 = true := by
  decide +kernel
def t207301 : CertTree := (.branch false t220114 [(2,t220115),(7,t220116)])
theorem t207301_ok : checkTreeNode 11 72 13 [5,3,0,11,1,9,7,0,4,2] [] [] t207301 = true := by
  dsimp only [t207301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220114_ok,t220115_ok,t220116_ok]
  decide +kernel
def t207300 : CertTree := (.conflictDup 5 7 7 9)
theorem t207300_ok : checkTreeNode 11 72 13 [5,3,11,0,1,9,7,12,4,2] [] [] t207300 = true := by
  decide +kernel
def t207299 : CertTree := (.advance 3 5 t220113)
theorem t207299_ok : checkTreeNode 11 72 13 [5,3,11,12,1,9,7,0,4,2] [] [] t207299 = true := by
  dsimp only [t207299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220113_ok]
  decide +kernel
def t207298 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t207298_ok : checkTreeNode 11 72 13 [5,3,11,0,1,9,7,0,4,2] [12] [] t207298 = true := by
  decide +kernel
def t207297 : CertTree := (.conflictDup 3 6 6 9)
theorem t207297_ok : checkTreeNode 11 72 13 [5,3,0,9,1,12,7,11,4,2] [] [] t207297 = true := by
  decide +kernel
def t207296 : CertTree := (.conflictDup 1 3 7 9)
theorem t207296_ok : checkTreeNode 11 72 13 [5,3,12,9,1,0,7,11,4,2] [] [] t207296 = true := by
  decide +kernel
def t207295 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t207295_ok : checkTreeNode 11 72 13 [5,3,0,9,1,0,7,11,4,2] [12] [] t207295 = true := by
  decide +kernel
def t207294 : CertTree := (.branch false t220110 [(2,t220111),(7,t220112)])
theorem t207294_ok : checkTreeNode 11 72 13 [5,3,0,9,1,11,7,0,4,2] [] [] t207294 = true := by
  dsimp only [t207294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220110_ok,t220111_ok,t220112_ok]
  decide +kernel
def t207293 : CertTree := (.conflictDup 1 4 6 9)
theorem t207293_ok : checkTreeNode 11 72 13 [5,3,11,9,1,0,7,12,4,2] [] [] t207293 = true := by
  decide +kernel
def t207292 : CertTree := (.conflictDup 0 3 5 7)
theorem t207292_ok : checkTreeNode 11 72 13 [5,3,11,9,1,12,7,0,4,2] [] [] t207292 = true := by
  decide +kernel
def t207291 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207291_ok : checkTreeNode 11 72 13 [5,3,11,9,1,0,7,0,4,2] [12] [] t207291 = true := by
  decide +kernel
def t207290 : CertTree := (.branch false t220107 [(5,t220108),(7,t220109)])
theorem t207290_ok : checkTreeNode 11 72 13 [5,3,9,10,1,0,7,0,4,2] [] [] t207290 = true := by
  dsimp only [t207290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220107_ok,t220108_ok,t220109_ok]
  decide +kernel
def t207289 : CertTree := (.branch false t220104 [(3,t220105),(7,t220106)])
theorem t207289_ok : checkTreeNode 11 72 13 [5,3,7,0,1,11,9,0,4,2] [] [] t207289 = true := by
  dsimp only [t207289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220104_ok,t220105_ok,t220106_ok]
  decide +kernel
def t207288 : CertTree := (.branch false t220101 [(5,t220102),(7,t220103)])
theorem t207288_ok : checkTreeNode 11 72 13 [5,3,7,11,1,0,9,0,4,2] [] [] t207288 = true := by
  dsimp only [t207288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220101_ok,t220102_ok,t220103_ok]
  decide +kernel
def t182832 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t182832_ok : checkTreeNode 11 72 12 [7,3,0,0,1,8,5,11,4,2] [] [] t182832 = true := by
  decide +kernel
def t182831 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t182831_ok : checkTreeNode 11 72 12 [7,3,0,11,1,8,5,0,4,2] [] [] t182831 = true := by
  decide +kernel
def t182830 : CertTree := (.conflictDup 1 3 4 7)
theorem t182830_ok : checkTreeNode 11 72 12 [7,3,11,0,1,8,5,0,4,2] [] [] t182830 = true := by
  decide +kernel
def t182829 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t182829_ok : checkTreeNode 11 72 12 [7,3,0,0,1,8,5,0,4,2] [11] [] t182829 = true := by
  decide +kernel
def t182828 : CertTree := (.branch false t207307 [(2,t207308),(5,t207309)])
theorem t182828_ok : checkTreeNode 11 72 12 [7,3,0,8,1,0,5,11,4,2] [] [] t182828 = true := by
  dsimp only [t182828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207307_ok,t207308_ok,t207309_ok]
  decide +kernel
def t182827 : CertTree := (.advance 4 6 t207306)
theorem t182827_ok : checkTreeNode 11 72 12 [7,3,0,8,1,11,5,0,4,2] [] [] t182827 = true := by
  dsimp only [t182827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207306_ok]
  decide +kernel
def t182826 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t182826_ok : checkTreeNode 11 72 12 [7,3,11,8,1,0,5,0,4,2] [] [] t182826 = true := by
  decide +kernel
def t182825 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182825_ok : checkTreeNode 11 72 12 [7,3,0,8,1,0,5,0,4,2] [11] [] t182825 = true := by
  decide +kernel
def t182824 : CertTree := (.conflictDup 0 3 7 9)
theorem t182824_ok : checkTreeNode 11 72 12 [7,3,5,0,1,0,9,11,4,2] [] [] t182824 = true := by
  decide +kernel
def t182823 : CertTree := (.advance 4 6 t207305)
theorem t182823_ok : checkTreeNode 11 72 12 [7,3,5,0,1,11,9,0,4,2] [] [] t182823 = true := by
  dsimp only [t182823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207305_ok]
  decide +kernel
def t182822 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t182822_ok : checkTreeNode 11 72 12 [7,3,5,11,1,0,9,0,4,2] [] [] t182822 = true := by
  decide +kernel
def t182821 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t182821_ok : checkTreeNode 11 72 12 [7,3,5,0,1,0,9,0,4,2] [11] [] t182821 = true := by
  decide +kernel
def t182820 : CertTree := (.branch false t207302 [(2,t207303),(5,t207304)])
theorem t182820_ok : checkTreeNode 11 72 12 [5,3,0,10,1,0,7,9,4,2] [] [] t182820 = true := by
  dsimp only [t182820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207302_ok,t207303_ok,t207304_ok]
  decide +kernel
def t182819 : CertTree := (.conflictDup 4 7 7 10)
theorem t182819_ok : checkTreeNode 11 72 12 [5,3,0,0,1,9,7,11,4,2] [] [] t182819 = true := by
  decide +kernel
def t182818 : CertTree := (.advance 3 5 t207301)
theorem t182818_ok : checkTreeNode 11 72 12 [5,3,0,11,1,9,7,0,4,2] [] [] t182818 = true := by
  dsimp only [t182818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207301_ok]
  decide +kernel
def t182817 : CertTree := (.branch false t207298 [(3,t207299),(7,t207300)])
theorem t182817_ok : checkTreeNode 11 72 12 [5,3,11,0,1,9,7,0,4,2] [] [] t182817 = true := by
  dsimp only [t182817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207298_ok,t207299_ok,t207300_ok]
  decide +kernel
def t182816 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182816_ok : checkTreeNode 11 72 12 [5,3,0,0,1,9,7,0,4,2] [11] [] t182816 = true := by
  decide +kernel
def t182815 : CertTree := (.branch false t207295 [(2,t207296),(5,t207297)])
theorem t182815_ok : checkTreeNode 11 72 12 [5,3,0,9,1,0,7,11,4,2] [] [] t182815 = true := by
  dsimp only [t182815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207295_ok,t207296_ok,t207297_ok]
  decide +kernel
def t182814 : CertTree := (.advance 4 6 t207294)
theorem t182814_ok : checkTreeNode 11 72 12 [5,3,0,9,1,11,7,0,4,2] [] [] t182814 = true := by
  dsimp only [t182814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207294_ok]
  decide +kernel
def t182813 : CertTree := (.branch false t207291 [(5,t207292),(7,t207293)])
theorem t182813_ok : checkTreeNode 11 72 12 [5,3,11,9,1,0,7,0,4,2] [] [] t182813 = true := by
  dsimp only [t182813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207291_ok,t207292_ok,t207293_ok]
  decide +kernel
def t182812 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182812_ok : checkTreeNode 11 72 12 [5,3,0,9,1,0,7,0,4,2] [11] [] t182812 = true := by
  decide +kernel
def t182811 : CertTree := (.advance 1 3 t207290)
theorem t182811_ok : checkTreeNode 11 72 12 [5,3,9,10,1,0,7,0,4,2] [] [] t182811 = true := by
  dsimp only [t182811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207290_ok]
  decide +kernel
def t182810 : CertTree := (.conflictDup 0 3 7 9)
theorem t182810_ok : checkTreeNode 11 72 12 [5,3,7,0,1,0,9,11,4,2] [] [] t182810 = true := by
  decide +kernel
def t182809 : CertTree := (.advance 4 6 t207289)
theorem t182809_ok : checkTreeNode 11 72 12 [5,3,7,0,1,11,9,0,4,2] [] [] t182809 = true := by
  dsimp only [t182809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207289_ok]
  decide +kernel
def t182808 : CertTree := (.advance 3 5 t207288)
theorem t182808_ok : checkTreeNode 11 72 12 [5,3,7,11,1,0,9,0,4,2] [] [] t182808 = true := by
  dsimp only [t182808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207288_ok]
  decide +kernel
def t182807 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t182807_ok : checkTreeNode 11 72 12 [5,3,7,0,1,0,9,0,4,2] [11] [] t182807 = true := by
  decide +kernel
def t149850 : CertTree := (.branch false t182829 [(2,t182830),(3,t182831),(7,t182832)])
theorem t149850_ok : checkTreeNode 11 72 11 [7,3,0,0,1,8,5,0,4,2] [] [] t149850 = true := by
  dsimp only [t149850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182829_ok,t182830_ok,t182831_ok,t182832_ok]
  decide +kernel
def t149849 : CertTree := (.branch false t182825 [(2,t182826),(5,t182827),(7,t182828)])
theorem t149849_ok : checkTreeNode 11 72 11 [7,3,0,8,1,0,5,0,4,2] [] [] t149849 = true := by
  dsimp only [t149849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182825_ok,t182826_ok,t182827_ok,t182828_ok]
  decide +kernel
def t149848 : CertTree := (.conflictDup 0 3 6 8)
theorem t149848_ok : checkTreeNode 11 72 11 [9,3,5,0,1,0,7,10,4,2] [] [] t149848 = true := by
  decide +kernel
def t149847 : CertTree := (.conflictDup 0 3 5 7)
theorem t149847_ok : checkTreeNode 11 72 11 [9,3,5,0,1,10,7,0,4,2] [] [] t149847 = true := by
  decide +kernel
def t149846 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t149846_ok : checkTreeNode 11 72 11 [9,3,5,10,1,0,7,0,4,2] [] [] t149846 = true := by
  decide +kernel
def t149845 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149845_ok : checkTreeNode 11 72 11 [9,3,5,0,1,0,7,0,4,2] [10] [] t149845 = true := by
  decide +kernel
def t149844 : CertTree := (.branch false t182821 [(3,t182822),(5,t182823),(7,t182824)])
theorem t149844_ok : checkTreeNode 11 72 11 [7,3,5,0,1,0,9,0,4,2] [] [] t149844 = true := by
  dsimp only [t149844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182821_ok,t182822_ok,t182823_ok,t182824_ok]
  decide +kernel
def t149843 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t149843_ok : checkTreeNode 11 72 11 [5,3,0,0,1,10,7,9,4,2] [] [] t149843 = true := by
  decide +kernel
def t149842 : CertTree := (.advance 3 5 t182820)
theorem t149842_ok : checkTreeNode 11 72 11 [5,3,0,10,1,0,7,9,4,2] [] [] t149842 = true := by
  dsimp only [t149842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182820_ok]
  decide +kernel
def t149841 : CertTree := (.conflictDup 1 3 7 9)
theorem t149841_ok : checkTreeNode 11 72 11 [5,3,10,0,1,0,7,9,4,2] [] [] t149841 = true := by
  decide +kernel
def t149840 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149840_ok : checkTreeNode 11 72 11 [5,3,0,0,1,0,7,9,4,2] [10] [] t149840 = true := by
  decide +kernel
def t149839 : CertTree := (.branch false t182816 [(2,t182817),(3,t182818),(7,t182819)])
theorem t149839_ok : checkTreeNode 11 72 11 [5,3,0,0,1,9,7,0,4,2] [] [] t149839 = true := by
  dsimp only [t149839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182816_ok,t182817_ok,t182818_ok,t182819_ok]
  decide +kernel
def t149838 : CertTree := (.branch false t182812 [(2,t182813),(5,t182814),(7,t182815)])
theorem t149838_ok : checkTreeNode 11 72 11 [5,3,0,9,1,0,7,0,4,2] [] [] t149838 = true := by
  dsimp only [t149838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182812_ok,t182813_ok,t182814_ok,t182815_ok]
  decide +kernel
def t149837 : CertTree := (.conflictDup 0 3 6 8)
theorem t149837_ok : checkTreeNode 11 72 11 [5,3,9,0,1,0,7,10,4,2] [] [] t149837 = true := by
  decide +kernel
def t149836 : CertTree := (.conflictDup 0 3 5 7)
theorem t149836_ok : checkTreeNode 11 72 11 [5,3,9,0,1,10,7,0,4,2] [] [] t149836 = true := by
  decide +kernel
def t149835 : CertTree := (.advance 3 5 t182811)
theorem t149835_ok : checkTreeNode 11 72 11 [5,3,9,10,1,0,7,0,4,2] [] [] t149835 = true := by
  dsimp only [t149835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182811_ok]
  decide +kernel
def t149834 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t149834_ok : checkTreeNode 11 72 11 [5,3,9,0,1,0,7,0,4,2] [10] [] t149834 = true := by
  decide +kernel
def t149833 : CertTree := (.branch false t182807 [(3,t182808),(5,t182809),(7,t182810)])
theorem t149833_ok : checkTreeNode 11 72 11 [5,3,7,0,1,0,9,0,4,2] [] [] t149833 = true := by
  dsimp only [t149833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182807_ok,t182808_ok,t182809_ok,t182810_ok]
  decide +kernel
def t110619 : CertTree := (.conflictDup 0 3 6 9)
theorem t110619_ok : checkTreeNode 11 72 10 [8,3,7,0,1,0,5,9,4,2] [] [] t110619 = true := by
  decide +kernel
def t110618 : CertTree := (.conflictDup 1 3 4 6)
theorem t110618_ok : checkTreeNode 11 72 10 [8,3,7,0,1,9,5,0,4,2] [] [] t110618 = true := by
  decide +kernel
def t110617 : CertTree := (.conflictDup 1 3 3 5)
theorem t110617_ok : checkTreeNode 11 72 10 [8,3,7,9,1,0,5,0,4,2] [] [] t110617 = true := by
  decide +kernel
def t110616 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110616_ok : checkTreeNode 11 72 10 [8,3,7,0,1,0,5,0,4,2] [9] [] t110616 = true := by
  decide +kernel
def t110615 : CertTree := (.advance 0 2 t149850)
theorem t110615_ok : checkTreeNode 11 72 10 [7,3,0,0,1,8,5,0,4,2] [] [] t110615 = true := by
  dsimp only [t110615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149850_ok]
  decide +kernel
def t110614 : CertTree := (.advance 0 2 t149849)
theorem t110614_ok : checkTreeNode 11 72 10 [7,3,0,8,1,0,5,0,4,2] [] [] t110614 = true := by
  dsimp only [t110614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149849_ok]
  decide +kernel
def t110613 : CertTree := (.conflictDup 0 3 6 9)
theorem t110613_ok : checkTreeNode 11 72 10 [7,3,8,0,1,0,5,9,4,2] [] [] t110613 = true := by
  decide +kernel
def t110612 : CertTree := (.conflictDup 0 2 4 6)
theorem t110612_ok : checkTreeNode 11 72 10 [7,3,8,0,1,9,5,0,4,2] [] [] t110612 = true := by
  decide +kernel
def t110611 : CertTree := (.conflictDup 0 2 3 5)
theorem t110611_ok : checkTreeNode 11 72 10 [7,3,8,9,1,0,5,0,4,2] [] [] t110611 = true := by
  decide +kernel
def t110610 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t110610_ok : checkTreeNode 11 72 10 [7,3,8,0,1,0,5,0,4,2] [9] [] t110610 = true := by
  decide +kernel
def t110609 : CertTree := (.dual 10 [(1,p 0x78e628b14830a4107),(2,p 0xf18c50a4207)] [])
theorem t110609_ok : checkTreeNode 11 72 10 [0,3,5,0,1,0,7,9,4,2] [] [] t110609 = true := by
  decide +kernel
def t110608 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830c410d),(715,p 0x128407),(3571,p 0x3)] [])
theorem t110608_ok : checkTreeNode 11 72 10 [0,3,5,0,1,9,7,0,4,2] [] [] t110608 = true := by
  decide +kernel
def t110607 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t110607_ok : checkTreeNode 11 72 10 [0,3,5,9,1,0,7,0,4,2] [] [] t110607 = true := by
  decide +kernel
def t110606 : CertTree := (.branch false t149845 [(3,t149846),(5,t149847),(7,t149848)])
theorem t110606_ok : checkTreeNode 11 72 10 [9,3,5,0,1,0,7,0,4,2] [] [] t110606 = true := by
  dsimp only [t110606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149845_ok,t149846_ok,t149847_ok,t149848_ok]
  decide +kernel
def t110605 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t110605_ok : checkTreeNode 11 72 10 [0,3,5,0,1,0,7,0,4,2] [9] [] t110605 = true := by
  decide +kernel
def t110604 : CertTree := (.conflictDup 0 3 7 10)
theorem t110604_ok : checkTreeNode 11 72 10 [7,3,5,0,1,0,0,9,4,2] [] [] t110604 = true := by
  decide +kernel
def t110603 : CertTree := (.advance 0 2 t149844)
theorem t110603_ok : checkTreeNode 11 72 10 [7,3,5,0,1,0,9,0,4,2] [] [] t110603 = true := by
  dsimp only [t110603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149844_ok]
  decide +kernel
def t110602 : CertTree := (.conflictDup 0 2 4 6)
theorem t110602_ok : checkTreeNode 11 72 10 [7,3,5,0,1,9,0,0,4,2] [] [] t110602 = true := by
  decide +kernel
def t110601 : CertTree := (.conflictDup 0 2 3 5)
theorem t110601_ok : checkTreeNode 11 72 10 [7,3,5,9,1,0,0,0,4,2] [] [] t110601 = true := by
  decide +kernel
def t110600 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t110600_ok : checkTreeNode 11 72 10 [7,3,5,0,1,0,0,0,4,2] [9] [] t110600 = true := by
  decide +kernel
def t110599 : CertTree := (.branch false t149840 [(2,t149841),(3,t149842),(5,t149843)])
theorem t110599_ok : checkTreeNode 11 72 10 [5,3,0,0,1,0,7,9,4,2] [] [] t110599 = true := by
  dsimp only [t110599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149840_ok,t149841_ok,t149842_ok,t149843_ok]
  decide +kernel
def t110598 : CertTree := (.advance 4 6 t149839)
theorem t110598_ok : checkTreeNode 11 72 10 [5,3,0,0,1,9,7,0,4,2] [] [] t110598 = true := by
  dsimp only [t110598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149839_ok]
  decide +kernel
def t110597 : CertTree := (.advance 3 5 t149838)
theorem t110597_ok : checkTreeNode 11 72 10 [5,3,0,9,1,0,7,0,4,2] [] [] t110597 = true := by
  dsimp only [t110597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149838_ok]
  decide +kernel
def t110596 : CertTree := (.branch false t149834 [(3,t149835),(5,t149836),(7,t149837)])
theorem t110596_ok : checkTreeNode 11 72 10 [5,3,9,0,1,0,7,0,4,2] [] [] t110596 = true := by
  dsimp only [t110596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149834_ok,t149835_ok,t149836_ok,t149837_ok]
  decide +kernel
def t110595 : CertTree := (.dual 10002 [(1429,p 0x54a41c78e628d2c318818c2),(1428,p 0x421034631458e18c4)] [])
theorem t110595_ok : checkTreeNode 11 72 10 [5,3,0,0,1,0,7,0,4,2] [9] [] t110595 = true := by
  decide +kernel
def t110594 : CertTree := (.conflictDup 0 3 7 10)
theorem t110594_ok : checkTreeNode 11 72 10 [5,3,7,0,1,0,0,9,4,2] [] [] t110594 = true := by
  decide +kernel
def t110593 : CertTree := (.advance 1 3 t149833)
theorem t110593_ok : checkTreeNode 11 72 10 [5,3,7,0,1,0,9,0,4,2] [] [] t110593 = true := by
  dsimp only [t110593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149833_ok]
  decide +kernel
def t110592 : CertTree := (.conflictDup 1 3 4 6)
theorem t110592_ok : checkTreeNode 11 72 10 [5,3,7,0,1,9,0,0,4,2] [] [] t110592 = true := by
  decide +kernel
def t110591 : CertTree := (.conflictDup 1 3 3 5)
theorem t110591_ok : checkTreeNode 11 72 10 [5,3,7,9,1,0,0,0,4,2] [] [] t110591 = true := by
  decide +kernel
def t110590 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t110590_ok : checkTreeNode 11 72 10 [5,3,7,0,1,0,0,0,4,2] [9] [] t110590 = true := by
  decide +kernel
def t70880 : CertTree := (.dual 10000 [(294,p 0x78e628b14830a4109),(1471,p 0x78e628b1083084107),(588,p 0x78c62891083084107),(294,p 0x18c6084207),(882,p 0xc6305)] [])
theorem t70880_ok : checkTreeNode 11 72 9 [0,3,7,0,1,0,5,8,4,2] [] [] t70880 = true := by
  decide +kernel
def t70879 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c830c410d),(715,p 0x128407),(3571,p 0x3)] [])
theorem t70879_ok : checkTreeNode 11 72 9 [0,3,7,0,1,8,5,0,4,2] [] [] t70879 = true := by
  decide +kernel
def t70878 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t70878_ok : checkTreeNode 11 72 9 [0,3,7,8,1,0,5,0,4,2] [] [] t70878 = true := by
  decide +kernel
def t70877 : CertTree := (.branch false t110616 [(3,t110617),(5,t110618),(7,t110619)])
theorem t70877_ok : checkTreeNode 11 72 9 [8,3,7,0,1,0,5,0,4,2] [] [] t70877 = true := by
  dsimp only [t70877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110616_ok,t110617_ok,t110618_ok,t110619_ok]
  decide +kernel
def t70876 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t70876_ok : checkTreeNode 11 72 9 [0,3,7,0,1,0,5,0,4,2] [8] [] t70876 = true := by
  decide +kernel
def t70875 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t70875_ok : checkTreeNode 11 72 9 [7,3,0,0,1,0,5,8,4,2] [] [] t70875 = true := by
  decide +kernel
def t70874 : CertTree := (.advance 4 6 t110615)
theorem t70874_ok : checkTreeNode 11 72 9 [7,3,0,0,1,8,5,0,4,2] [] [] t70874 = true := by
  dsimp only [t70874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110615_ok]
  decide +kernel
def t70873 : CertTree := (.advance 3 5 t110614)
theorem t70873_ok : checkTreeNode 11 72 9 [7,3,0,8,1,0,5,0,4,2] [] [] t70873 = true := by
  dsimp only [t70873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110614_ok]
  decide +kernel
def t70872 : CertTree := (.branch false t110610 [(3,t110611),(5,t110612),(7,t110613)])
theorem t70872_ok : checkTreeNode 11 72 9 [7,3,8,0,1,0,5,0,4,2] [] [] t70872 = true := by
  dsimp only [t70872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110610_ok,t110611_ok,t110612_ok,t110613_ok]
  decide +kernel
def t70871 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70871_ok : checkTreeNode 11 72 9 [7,3,0,0,1,0,5,0,4,2] [8] [] t70871 = true := by
  decide +kernel
def t70870 : CertTree := (.branch false t110605 [(0,t110606),(3,t110607),(5,t110608),(7,t110609)])
theorem t70870_ok : checkTreeNode 11 72 9 [0,3,5,0,1,0,7,0,4,2] [] [] t70870 = true := by
  dsimp only [t70870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110605_ok,t110606_ok,t110607_ok,t110608_ok,t110609_ok]
  decide +kernel
def t70869 : CertTree := (.branch false t110600 [(3,t110601),(5,t110602),(6,t110603),(7,t110604)])
theorem t70869_ok : checkTreeNode 11 72 9 [7,3,5,0,1,0,0,0,4,2] [] [] t70869 = true := by
  dsimp only [t70869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110600_ok,t110601_ok,t110602_ok,t110603_ok,t110604_ok]
  decide +kernel
def t70868 : CertTree := (.branch false t110595 [(2,t110596),(3,t110597),(5,t110598),(7,t110599)])
theorem t70868_ok : checkTreeNode 11 72 9 [5,3,0,0,1,0,7,0,4,2] [] [] t70868 = true := by
  dsimp only [t70868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110595_ok,t110596_ok,t110597_ok,t110598_ok,t110599_ok]
  decide +kernel
def t70867 : CertTree := (.branch false t110590 [(3,t110591),(5,t110592),(6,t110593),(7,t110594)])
theorem t70867_ok : checkTreeNode 11 72 9 [5,3,7,0,1,0,0,0,4,2] [] [] t70867 = true := by
  dsimp only [t70867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110590_ok,t110591_ok,t110592_ok,t110593_ok,t110594_ok]
  decide +kernel
def t38925 : CertTree := (.dual 2 [(1,p 0xd18c5163863105)] [])
theorem t38925_ok : checkTreeNode 11 72 8 [0,3,0,0,1,0,5,7,4,2] [] [] t38925 = true := by
  decide +kernel
def t38924 : CertTree := (.dual 16 [(1,p 0x54a41c520c29051e78e310b),(1,p 0x152107163863107),(8,p 0x3)] [])
theorem t38924_ok : checkTreeNode 11 72 8 [0,3,0,0,1,7,5,0,4,2] [] [] t38924 = true := by
  decide +kernel
def t38923 : CertTree := (.dual 9999 [(196,p 0x54a41ca94628831068a310b),(392,p 0x54a41ca90628731068a310b),(588,p 0x54a41c78e628631058a3107),(5295,p 0x3)] [])
theorem t38923_ok : checkTreeNode 11 72 8 [0,3,0,7,1,0,5,0,4,2] [] [] t38923 = true := by
  decide +kernel
def t38922 : CertTree := (.branch false t70876 [(0,t70877),(3,t70878),(5,t70879),(7,t70880)])
theorem t38922_ok : checkTreeNode 11 72 8 [0,3,7,0,1,0,5,0,4,2] [] [] t38922 = true := by
  dsimp only [t38922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70876_ok,t70877_ok,t70878_ok,t70879_ok,t70880_ok]
  decide +kernel
def t38921 : CertTree := (.branch false t70871 [(2,t70872),(3,t70873),(5,t70874),(7,t70875)])
theorem t38921_ok : checkTreeNode 11 72 8 [7,3,0,0,1,0,5,0,4,2] [] [] t38921 = true := by
  dsimp only [t38921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70871_ok,t70872_ok,t70873_ok,t70874_ok,t70875_ok]
  decide +kernel
def t38920 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t38920_ok : checkTreeNode 11 72 8 [0,3,0,0,1,0,5,0,4,2] [7] [] t38920 = true := by
  decide +kernel
def t38919 : CertTree := (.dual 10 [(1,p 0x153c731458a4187),(1,p 0x1134631458a4187),(1,p 0x3cd18c50a4205),(1,p 0x1e68c6285)] [])
theorem t38919_ok : checkTreeNode 11 72 8 [0,3,5,0,1,0,0,7,4,2] [] [] t38919 = true := by
  decide +kernel
def t38918 : CertTree := (.advance 1 3 t70870)
theorem t38918_ok : checkTreeNode 11 72 8 [0,3,5,0,1,0,7,0,4,2] [] [] t38918 = true := by
  dsimp only [t38918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70870_ok]
  decide +kernel
def t38917 : CertTree := (.conflictDup 1 3 4 6)
theorem t38917_ok : checkTreeNode 11 72 8 [0,3,5,0,1,7,0,0,4,2] [] [] t38917 = true := by
  decide +kernel
def t38916 : CertTree := (.conflictDup 1 3 3 5)
theorem t38916_ok : checkTreeNode 11 72 8 [0,3,5,7,1,0,0,0,4,2] [] [] t38916 = true := by
  decide +kernel
def t38915 : CertTree := (.advance 1 3 t70869)
theorem t38915_ok : checkTreeNode 11 72 8 [7,3,5,0,1,0,0,0,4,2] [] [] t38915 = true := by
  dsimp only [t38915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70869_ok]
  decide +kernel
def t38914 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t38914_ok : checkTreeNode 11 72 8 [0,3,5,0,1,0,0,0,4,2] [7] [] t38914 = true := by
  decide +kernel
def t38913 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t38913_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,0,7,4,2] [] [] t38913 = true := by
  decide +kernel
def t38912 : CertTree := (.advance 0 2 t70868)
theorem t38912_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,7,0,4,2] [] [] t38912 = true := by
  dsimp only [t38912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70868_ok]
  decide +kernel
def t38911 : CertTree := (.conflictDup 0 2 4 6)
theorem t38911_ok : checkTreeNode 11 72 8 [5,3,0,0,1,7,0,0,4,2] [] [] t38911 = true := by
  decide +kernel
def t38910 : CertTree := (.conflictDup 0 2 3 5)
theorem t38910_ok : checkTreeNode 11 72 8 [5,3,0,7,1,0,0,0,4,2] [] [] t38910 = true := by
  decide +kernel
def t38909 : CertTree := (.advance 0 2 t70867)
theorem t38909_ok : checkTreeNode 11 72 8 [5,3,7,0,1,0,0,0,4,2] [] [] t38909 = true := by
  dsimp only [t38909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70867_ok]
  decide +kernel
def t38908 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38908_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,0,0,4,2] [7] [] t38908 = true := by
  decide +kernel
def t18721 : CertTree := (.branch false t38920 [(0,t38921),(2,t38922),(3,t38923),(5,t38924),(7,t38925)])
theorem t18721_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,5,0,4,2] [] [] t18721 = true := by
  dsimp only [t18721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38920_ok,t38921_ok,t38922_ok,t38923_ok,t38924_ok,t38925_ok]
  decide +kernel
def t18720 : CertTree := (.branch false t38914 [(0,t38915),(3,t38916),(5,t38917),(6,t38918),(7,t38919)])
theorem t18720_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,0,0,4,2] [] [] t18720 = true := by
  dsimp only [t18720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38914_ok,t38915_ok,t38916_ok,t38917_ok,t38918_ok,t38919_ok]
  decide +kernel
def t18719 : CertTree := (.branch false t38908 [(2,t38909),(3,t38910),(5,t38911),(6,t38912),(7,t38913)])
theorem t18719_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,0,0,4,2] [] [] t18719 = true := by
  dsimp only [t18719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38908_ok,t38909_ok,t38910_ok,t38911_ok,t38912_ok,t38913_ok]
  decide +kernel
def t6814 : CertTree := (.dual 10000 [(714,p 0x54f1cc5163863105),(715,p 0x4cd18c5163863105),(2857,p 0x3cd18c5163863105),(714,p 0x1ce7163863105)] [])
theorem t6814_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,0,5,4,2] [] [] t6814 = true := by
  decide +kernel
def t6813 : CertTree := (.advance 8 10 t18721)
theorem t6813_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,5,0,4,2] [] [] t6813 = true := by
  dsimp only [t6813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18721_ok]
  decide +kernel
def t6812 : CertTree := (.conflictDup 4 6 8 10)
theorem t6812_ok : checkTreeNode 11 72 6 [0,3,0,0,1,5,0,0,4,2] [] [] t6812 = true := by
  decide +kernel
def t6811 : CertTree := (.conflictDup 3 5 8 10)
theorem t6811_ok : checkTreeNode 11 72 6 [0,3,0,5,1,0,0,0,4,2] [] [] t6811 = true := by
  decide +kernel
def t6810 : CertTree := (.advance 8 10 t18720)
theorem t6810_ok : checkTreeNode 11 72 6 [0,3,5,0,1,0,0,0,4,2] [] [] t6810 = true := by
  dsimp only [t6810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18720_ok]
  decide +kernel
def t6809 : CertTree := (.advance 8 10 t18719)
theorem t6809_ok : checkTreeNode 11 72 6 [5,3,0,0,1,0,0,0,4,2] [] [] t6809 = true := by
  dsimp only [t6809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18719_ok]
  decide +kernel
def t6808 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t6808_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,0,0,4,2] [5] [] t6808 = true := by
  decide +kernel
def t1941 : CertTree := (.dual 30 [(1,p 0x55555520c51e31062cb),(2,p 0x5555511cc51a2906249),(2,p 0x1554f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t1941_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,0,0,0,2] [4] [] t1941 = true := by
  decide +kernel
def t1940 : CertTree := (.branch false t6808 [(0,t6809),(2,t6810),(3,t6811),(5,t6812),(6,t6813),(7,t6814)])
theorem t1940_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,0,0,4,2] [] [] t1940 = true := by
  dsimp only [t1940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6808_ok,t6809_ok,t6810_ok,t6811_ok,t6812_ok,t6813_ok,t6814_ok]
  decide +kernel
end Pure11L72
