import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228407 : CertTree := (.conflictDup 3 6 7 10)
theorem t228407_ok : checkTreeNode 11 72 16 [3,5,14,11,1,9,7,15,4,2] [13] [] t228407 = true := by
  decide +kernel
def t228406 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228406_ok : checkTreeNode 11 72 16 [3,5,14,11,1,9,7,0,4,2] [15,13] [] t228406 = true := by
  decide +kernel
def t225675 : CertTree := (.conflictDup 3 6 6 8)
theorem t225675_ok : checkTreeNode 11 72 15 [3,5,0,11,1,9,7,14,4,2] [13] [] t225675 = true := by
  decide +kernel
def t225674 : CertTree := (.branch false t228406 [(7,t228407)])
theorem t225674_ok : checkTreeNode 11 72 15 [3,5,14,11,1,9,7,0,4,2] [13] [] t225674 = true := by
  dsimp only [t225674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228406_ok,t228407_ok]
  decide +kernel
def t225673 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t225673_ok : checkTreeNode 11 72 15 [3,5,0,11,1,9,7,0,4,2] [14,13] [] t225673 = true := by
  decide +kernel
def t225672 : CertTree := (.conflictDup 5 7 7 9)
theorem t225672_ok : checkTreeNode 11 72 15 [3,5,0,9,1,11,7,14,4,2] [13] [] t225672 = true := by
  decide +kernel
def t225671 : CertTree := (.conflictDup 1 3 4 7)
theorem t225671_ok : checkTreeNode 11 72 15 [3,5,14,9,1,11,7,0,4,2] [13] [] t225671 = true := by
  decide +kernel
def t225670 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t225670_ok : checkTreeNode 11 72 15 [3,5,0,9,1,11,7,0,4,2] [14,13] [] t225670 = true := by
  decide +kernel
def t225669 : CertTree := (.conflictDup 0 5 6 10)
theorem t225669_ok : checkTreeNode 11 72 15 [3,5,7,14,1,9,11,13,4,2] [] [] t225669 = true := by
  decide +kernel
def t225668 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t225668_ok : checkTreeNode 11 72 15 [3,5,7,0,1,9,11,13,4,2] [14] [] t225668 = true := by
  decide +kernel
def t220015 : CertTree := (.conflictDup 5 7 7 10)
theorem t220015_ok : checkTreeNode 11 72 14 [3,7,5,0,1,8,11,13,4,2] [] [] t220015 = true := by
  decide +kernel
def t220014 : CertTree := (.conflictDup 2 5 5 7)
theorem t220014_ok : checkTreeNode 11 72 14 [3,7,5,13,1,8,11,0,4,2] [] [] t220014 = true := by
  decide +kernel
def t220013 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220013_ok : checkTreeNode 11 72 14 [3,7,5,0,1,8,11,0,4,2] [13] [] t220013 = true := by
  decide +kernel
def t220012 : CertTree := (.conflictDup 4 7 7 9)
theorem t220012_ok : checkTreeNode 11 72 14 [3,5,0,11,1,9,7,13,4,2] [] [] t220012 = true := by
  decide +kernel
def t220011 : CertTree := (.conflictDup 0 3 3 6)
theorem t220011_ok : checkTreeNode 11 72 14 [3,5,13,11,1,9,7,0,4,2] [] [] t220011 = true := by
  decide +kernel
def t220010 : CertTree := (.branch false t225673 [(2,t225674),(7,t225675)])
theorem t220010_ok : checkTreeNode 11 72 14 [3,5,0,11,1,9,7,0,4,2] [13] [] t220010 = true := by
  dsimp only [t220010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225673_ok,t225674_ok,t225675_ok]
  decide +kernel
def t220009 : CertTree := (.conflictDup 4 7 7 10)
theorem t220009_ok : checkTreeNode 11 72 14 [3,5,0,9,1,11,7,13,4,2] [] [] t220009 = true := by
  decide +kernel
def t220008 : CertTree := (.conflictDup 1 3 5 7)
theorem t220008_ok : checkTreeNode 11 72 14 [3,5,13,9,1,11,7,0,4,2] [] [] t220008 = true := by
  decide +kernel
def t220007 : CertTree := (.branch false t225670 [(2,t225671),(7,t225672)])
theorem t220007_ok : checkTreeNode 11 72 14 [3,5,0,9,1,11,7,0,4,2] [13] [] t220007 = true := by
  dsimp only [t220007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225670_ok,t225671_ok,t225672_ok]
  decide +kernel
def t220006 : CertTree := (.conflictDup 5 7 7 10)
theorem t220006_ok : checkTreeNode 11 72 14 [3,5,7,0,1,10,9,13,4,2] [] [] t220006 = true := by
  decide +kernel
def t220005 : CertTree := (.conflictDup 2 4 4 7)
theorem t220005_ok : checkTreeNode 11 72 14 [3,5,7,13,1,10,9,0,4,2] [] [] t220005 = true := by
  decide +kernel
def t220004 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220004_ok : checkTreeNode 11 72 14 [3,5,7,0,1,10,9,0,4,2] [13] [] t220004 = true := by
  decide +kernel
def t220003 : CertTree := (.conflictDup 2 4 7 9)
theorem t220003_ok : checkTreeNode 11 72 14 [3,5,7,10,1,0,9,13,4,2] [] [] t220003 = true := by
  decide +kernel
def t220002 : CertTree := (.conflictDup 1 4 5 7)
theorem t220002_ok : checkTreeNode 11 72 14 [3,5,7,10,1,13,9,0,4,2] [] [] t220002 = true := by
  decide +kernel
def t220001 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t220001_ok : checkTreeNode 11 72 14 [3,5,7,10,1,0,9,0,4,2] [13] [] t220001 = true := by
  decide +kernel
def t220000 : CertTree := (.branch false t225668 [(3,t225669)])
theorem t220000_ok : checkTreeNode 11 72 14 [3,5,7,0,1,9,11,13,4,2] [] [] t220000 = true := by
  dsimp only [t220000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225668_ok,t225669_ok]
  decide +kernel
def t219999 : CertTree := (.conflictDup 2 4 5 7)
theorem t219999_ok : checkTreeNode 11 72 14 [3,5,7,13,1,9,11,0,4,2] [] [] t219999 = true := by
  decide +kernel
def t219998 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t219998_ok : checkTreeNode 11 72 14 [3,5,7,0,1,9,11,0,4,2] [13] [] t219998 = true := by
  decide +kernel
def t207157 : CertTree := (.conflictDup 3 5 7 10)
theorem t207157_ok : checkTreeNode 11 72 13 [3,0,5,12,1,8,10,7,4,2] [] [] t207157 = true := by
  decide +kernel
def t207156 : CertTree := (.conflictDup 1 3 6 8)
theorem t207156_ok : checkTreeNode 11 72 13 [3,12,5,0,1,8,10,7,4,2] [] [] t207156 = true := by
  decide +kernel
def t207155 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t207155_ok : checkTreeNode 11 72 13 [3,0,5,0,1,8,10,7,4,2] [12] [] t207155 = true := by
  decide +kernel
def t207154 : CertTree := (.branch false t220013 [(3,t220014),(7,t220015)])
theorem t207154_ok : checkTreeNode 11 72 13 [3,7,5,0,1,8,11,0,4,2] [] [] t207154 = true := by
  dsimp only [t207154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220013_ok,t220014_ok,t220015_ok]
  decide +kernel
def t207153 : CertTree := (.conflictDup 4 6 7 10)
theorem t207153_ok : checkTreeNode 11 72 13 [3,5,10,0,1,12,9,7,4,2] [] [] t207153 = true := by
  decide +kernel
def t207152 : CertTree := (.conflictDup 3 5 7 10)
theorem t207152_ok : checkTreeNode 11 72 13 [3,5,10,12,1,0,9,7,4,2] [] [] t207152 = true := by
  decide +kernel
def t207151 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t207151_ok : checkTreeNode 11 72 13 [3,5,10,0,1,0,9,7,4,2] [12] [] t207151 = true := by
  decide +kernel
def t207150 : CertTree := (.conflictDup 3 5 7 9)
theorem t207150_ok : checkTreeNode 11 72 13 [3,5,0,12,1,10,7,9,4,2] [] [] t207150 = true := by
  decide +kernel
def t207149 : CertTree := (.conflictDup 0 3 6 9)
theorem t207149_ok : checkTreeNode 11 72 13 [3,5,12,0,1,10,7,9,4,2] [] [] t207149 = true := by
  decide +kernel
def t207148 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t207148_ok : checkTreeNode 11 72 13 [3,5,0,0,1,10,7,9,4,2] [12] [] t207148 = true := by
  decide +kernel
def t207147 : CertTree := (.conflictDup 4 6 7 9)
theorem t207147_ok : checkTreeNode 11 72 13 [3,5,0,10,1,12,7,9,4,2] [] [] t207147 = true := by
  decide +kernel
def t207146 : CertTree := (.conflictDup 2 4 6 10)
theorem t207146_ok : checkTreeNode 11 72 13 [3,5,12,10,1,0,7,9,4,2] [] [] t207146 = true := by
  decide +kernel
def t207145 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t207145_ok : checkTreeNode 11 72 13 [3,5,0,10,1,0,7,9,4,2] [12] [] t207145 = true := by
  decide +kernel
def t207144 : CertTree := (.branch false t220010 [(2,t220011),(7,t220012)])
theorem t207144_ok : checkTreeNode 11 72 13 [3,5,0,11,1,9,7,0,4,2] [] [] t207144 = true := by
  dsimp only [t207144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220010_ok,t220011_ok,t220012_ok]
  decide +kernel
def t207143 : CertTree := (.conflictDup 3 6 6 9)
theorem t207143_ok : checkTreeNode 11 72 13 [3,5,0,9,1,12,7,11,4,2] [] [] t207143 = true := by
  decide +kernel
def t207142 : CertTree := (.conflictDup 1 3 7 10)
theorem t207142_ok : checkTreeNode 11 72 13 [3,5,12,9,1,0,7,11,4,2] [] [] t207142 = true := by
  decide +kernel
def t207141 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t207141_ok : checkTreeNode 11 72 13 [3,5,0,9,1,0,7,11,4,2] [12] [] t207141 = true := by
  decide +kernel
def t207140 : CertTree := (.branch false t220007 [(2,t220008),(7,t220009)])
theorem t207140_ok : checkTreeNode 11 72 13 [3,5,0,9,1,11,7,0,4,2] [] [] t207140 = true := by
  dsimp only [t207140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220007_ok,t220008_ok,t220009_ok]
  decide +kernel
def t207139 : CertTree := (.conflictDup 1 3 7 9)
theorem t207139_ok : checkTreeNode 11 72 13 [3,5,11,9,1,0,7,12,4,2] [] [] t207139 = true := by
  decide +kernel
def t207138 : CertTree := (.conflictDup 0 3 5 7)
theorem t207138_ok : checkTreeNode 11 72 13 [3,5,11,9,1,12,7,0,4,2] [] [] t207138 = true := by
  decide +kernel
def t207137 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t207137_ok : checkTreeNode 11 72 13 [3,5,11,9,1,0,7,0,4,2] [12] [] t207137 = true := by
  decide +kernel
def t207136 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t207136_ok : checkTreeNode 11 72 13 [3,5,0,9,1,0,7,12,4,2] [11] [] t207136 = true := by
  decide +kernel
def t207135 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t207135_ok : checkTreeNode 11 72 13 [3,5,0,9,1,12,7,0,4,2] [11] [] t207135 = true := by
  decide +kernel
def t207134 : CertTree := (.dual 10000 [(1111,p 0x2a520e4483143988),(556,p 0x21081a318a)] [])
theorem t207134_ok : checkTreeNode 11 72 13 [3,5,12,9,1,0,7,0,4,2] [11] [] t207134 = true := by
  decide +kernel
def t207133 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t207133_ok : checkTreeNode 11 72 13 [3,5,0,9,1,0,7,0,4,2] [12,11] [] t207133 = true := by
  decide +kernel
def t207132 : CertTree := (.conflictDup 1 5 6 10)
theorem t207132_ok : checkTreeNode 11 72 13 [3,5,9,10,1,0,7,12,4,2] [] [] t207132 = true := by
  decide +kernel
def t207131 : CertTree := (.conflictDup 2 4 5 7)
theorem t207131_ok : checkTreeNode 11 72 13 [3,5,9,10,1,12,7,0,4,2] [] [] t207131 = true := by
  decide +kernel
def t207130 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t207130_ok : checkTreeNode 11 72 13 [3,5,9,10,1,0,7,0,4,2] [12] [] t207130 = true := by
  decide +kernel
def t207129 : CertTree := (.branch false t220004 [(3,t220005),(7,t220006)])
theorem t207129_ok : checkTreeNode 11 72 13 [3,5,7,0,1,10,9,0,4,2] [] [] t207129 = true := by
  dsimp only [t207129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220004_ok,t220005_ok,t220006_ok]
  decide +kernel
def t207128 : CertTree := (.branch false t220001 [(5,t220002),(7,t220003)])
theorem t207128_ok : checkTreeNode 11 72 13 [3,5,7,10,1,0,9,0,4,2] [] [] t207128 = true := by
  dsimp only [t207128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220001_ok,t220002_ok,t220003_ok]
  decide +kernel
def t207127 : CertTree := (.branch false t219998 [(3,t219999),(7,t220000)])
theorem t207127_ok : checkTreeNode 11 72 13 [3,5,7,0,1,9,11,0,4,2] [] [] t207127 = true := by
  dsimp only [t207127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219998_ok,t219999_ok,t220000_ok]
  decide +kernel
def t182647 : CertTree := (.branch false t207155 [(1,t207156),(3,t207157)])
theorem t182647_ok : checkTreeNode 11 72 12 [3,0,5,0,1,8,10,7,4,2] [] [] t182647 = true := by
  dsimp only [t182647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207155_ok,t207156_ok,t207157_ok]
  decide +kernel
def t182646 : CertTree := (.conflictDup 3 6 6 8)
theorem t182646_ok : checkTreeNode 11 72 12 [3,0,5,11,1,7,10,9,4,2] [] [] t182646 = true := by
  decide +kernel
def t182645 : CertTree := (.conflictDup 0 3 6 8)
theorem t182645_ok : checkTreeNode 11 72 12 [3,11,5,0,1,7,10,9,4,2] [] [] t182645 = true := by
  decide +kernel
def t182644 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t182644_ok : checkTreeNode 11 72 12 [3,0,5,0,1,7,10,9,4,2] [11] [] t182644 = true := by
  decide +kernel
def t182643 : CertTree := (.conflictDup 4 7 7 10)
theorem t182643_ok : checkTreeNode 11 72 12 [3,10,5,0,1,7,9,11,4,2] [] [] t182643 = true := by
  decide +kernel
def t182642 : CertTree := (.conflictDup 2 4 5 7)
theorem t182642_ok : checkTreeNode 11 72 12 [3,10,5,11,1,7,9,0,4,2] [] [] t182642 = true := by
  decide +kernel
def t182641 : CertTree := (.dual 13 [(1,p 0x15290714830a41478e41862082902)] [])
theorem t182641_ok : checkTreeNode 11 72 12 [3,10,5,0,1,7,9,0,4,2] [11] [] t182641 = true := by
  decide +kernel
def t182640 : CertTree := (.conflictDup 3 6 6 8)
theorem t182640_ok : checkTreeNode 11 72 12 [3,0,5,7,1,11,9,10,4,2] [] [] t182640 = true := by
  decide +kernel
def t182639 : CertTree := (.conflictDup 1 3 7 10)
theorem t182639_ok : checkTreeNode 11 72 12 [3,11,5,7,1,0,9,10,4,2] [] [] t182639 = true := by
  decide +kernel
def t182638 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t182638_ok : checkTreeNode 11 72 12 [3,0,5,7,1,0,9,10,4,2] [11] [] t182638 = true := by
  decide +kernel
def t182637 : CertTree := (.conflictDup 0 3 7 9)
theorem t182637_ok : checkTreeNode 11 72 12 [3,7,5,0,1,8,0,11,4,2] [] [] t182637 = true := by
  decide +kernel
def t182636 : CertTree := (.advance 1 3 t207154)
theorem t182636_ok : checkTreeNode 11 72 12 [3,7,5,0,1,8,11,0,4,2] [] [] t182636 = true := by
  dsimp only [t182636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207154_ok]
  decide +kernel
def t182635 : CertTree := (.conflictDup 1 3 3 5)
theorem t182635_ok : checkTreeNode 11 72 12 [3,7,5,11,1,8,0,0,4,2] [] [] t182635 = true := by
  decide +kernel
def t182634 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t182634_ok : checkTreeNode 11 72 12 [3,7,5,0,1,8,0,0,4,2] [11] [] t182634 = true := by
  decide +kernel
def t182633 : CertTree := (.branch false t207151 [(3,t207152),(5,t207153)])
theorem t182633_ok : checkTreeNode 11 72 12 [3,5,10,0,1,0,9,7,4,2] [] [] t182633 = true := by
  dsimp only [t182633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207151_ok,t207152_ok,t207153_ok]
  decide +kernel
def t182632 : CertTree := (.branch false t207148 [(2,t207149),(3,t207150)])
theorem t182632_ok : checkTreeNode 11 72 12 [3,5,0,0,1,10,7,9,4,2] [] [] t182632 = true := by
  dsimp only [t182632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207148_ok,t207149_ok,t207150_ok]
  decide +kernel
def t182631 : CertTree := (.branch false t207145 [(2,t207146),(5,t207147)])
theorem t182631_ok : checkTreeNode 11 72 12 [3,5,0,10,1,0,7,9,4,2] [] [] t182631 = true := by
  dsimp only [t182631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207145_ok,t207146_ok,t207147_ok]
  decide +kernel
def t182630 : CertTree := (.conflictDup 4 7 7 10)
theorem t182630_ok : checkTreeNode 11 72 12 [3,5,0,0,1,9,7,11,4,2] [] [] t182630 = true := by
  decide +kernel
def t182629 : CertTree := (.advance 3 5 t207144)
theorem t182629_ok : checkTreeNode 11 72 12 [3,5,0,11,1,9,7,0,4,2] [] [] t182629 = true := by
  dsimp only [t182629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207144_ok]
  decide +kernel
def t182628 : CertTree := (.conflictDup 1 3 5 7)
theorem t182628_ok : checkTreeNode 11 72 12 [3,5,11,0,1,9,7,0,4,2] [] [] t182628 = true := by
  decide +kernel
def t182627 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182627_ok : checkTreeNode 11 72 12 [3,5,0,0,1,9,7,0,4,2] [11] [] t182627 = true := by
  decide +kernel
def t182626 : CertTree := (.branch false t207141 [(2,t207142),(5,t207143)])
theorem t182626_ok : checkTreeNode 11 72 12 [3,5,0,9,1,0,7,11,4,2] [] [] t182626 = true := by
  dsimp only [t182626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207141_ok,t207142_ok,t207143_ok]
  decide +kernel
def t182625 : CertTree := (.advance 4 6 t207140)
theorem t182625_ok : checkTreeNode 11 72 12 [3,5,0,9,1,11,7,0,4,2] [] [] t182625 = true := by
  dsimp only [t182625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207140_ok]
  decide +kernel
def t182624 : CertTree := (.branch false t207137 [(5,t207138),(7,t207139)])
theorem t182624_ok : checkTreeNode 11 72 12 [3,5,11,9,1,0,7,0,4,2] [] [] t182624 = true := by
  dsimp only [t182624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207137_ok,t207138_ok,t207139_ok]
  decide +kernel
def t182623 : CertTree := (.branch false t207133 [(2,t207134),(5,t207135),(7,t207136)])
theorem t182623_ok : checkTreeNode 11 72 12 [3,5,0,9,1,0,7,0,4,2] [11] [] t182623 = true := by
  dsimp only [t182623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207133_ok,t207134_ok,t207135_ok,t207136_ok]
  decide +kernel
def t182622 : CertTree := (.branch false t207130 [(5,t207131),(7,t207132)])
theorem t182622_ok : checkTreeNode 11 72 12 [3,5,9,10,1,0,7,0,4,2] [] [] t182622 = true := by
  dsimp only [t182622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207130_ok,t207131_ok,t207132_ok]
  decide +kernel
def t182621 : CertTree := (.conflictDup 1 3 4 6)
theorem t182621_ok : checkTreeNode 11 72 12 [3,5,7,0,1,11,9,10,4,2] [] [] t182621 = true := by
  decide +kernel
def t182620 : CertTree := (.conflictDup 1 4 6 9)
theorem t182620_ok : checkTreeNode 11 72 12 [3,5,7,11,1,0,9,10,4,2] [] [] t182620 = true := by
  decide +kernel
def t182619 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t182619_ok : checkTreeNode 11 72 12 [3,5,7,0,1,0,9,10,4,2] [11] [] t182619 = true := by
  decide +kernel
def t182618 : CertTree := (.advance 1 3 t207129)
theorem t182618_ok : checkTreeNode 11 72 12 [3,5,7,0,1,10,9,0,4,2] [] [] t182618 = true := by
  dsimp only [t182618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207129_ok]
  decide +kernel
def t182617 : CertTree := (.advance 1 3 t207128)
theorem t182617_ok : checkTreeNode 11 72 12 [3,5,7,10,1,0,9,0,4,2] [] [] t182617 = true := by
  dsimp only [t182617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207128_ok]
  decide +kernel
def t182616 : CertTree := (.conflictDup 0 3 7 9)
theorem t182616_ok : checkTreeNode 11 72 12 [3,5,7,0,1,9,0,11,4,2] [] [] t182616 = true := by
  decide +kernel
def t182615 : CertTree := (.advance 1 3 t207127)
theorem t182615_ok : checkTreeNode 11 72 12 [3,5,7,0,1,9,11,0,4,2] [] [] t182615 = true := by
  dsimp only [t182615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207127_ok]
  decide +kernel
def t182614 : CertTree := (.conflictDup 1 3 3 5)
theorem t182614_ok : checkTreeNode 11 72 12 [3,5,7,11,1,9,0,0,4,2] [] [] t182614 = true := by
  decide +kernel
def t182613 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t182613_ok : checkTreeNode 11 72 12 [3,5,7,0,1,9,0,0,4,2] [11] [] t182613 = true := by
  decide +kernel
def t149644 : CertTree := (.conflictDup 4 6 7 9)
theorem t149644_ok : checkTreeNode 11 72 11 [3,9,5,0,1,10,8,7,4,2] [] [] t149644 = true := by
  decide +kernel
def t149643 : CertTree := (.conflictDup 3 5 7 9)
theorem t149643_ok : checkTreeNode 11 72 11 [3,9,5,10,1,0,8,7,4,2] [] [] t149643 = true := by
  decide +kernel
def t149642 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t149642_ok : checkTreeNode 11 72 11 [3,9,5,0,1,0,8,7,4,2] [10] [] t149642 = true := by
  decide +kernel
def t149641 : CertTree := (.advance 7 9 t182647)
theorem t149641_ok : checkTreeNode 11 72 11 [3,0,5,0,1,8,10,7,4,2] [] [] t149641 = true := by
  dsimp only [t149641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182647_ok]
  decide +kernel
def t149640 : CertTree := (.conflictDup 3 5 7 9)
theorem t149640_ok : checkTreeNode 11 72 11 [3,0,5,10,1,8,0,7,4,2] [] [] t149640 = true := by
  decide +kernel
def t149639 : CertTree := (.conflictDup 0 2 7 10)
theorem t149639_ok : checkTreeNode 11 72 11 [3,10,5,0,1,8,0,7,4,2] [] [] t149639 = true := by
  decide +kernel
def t149638 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18831a3082),(555,p 0x3c739839ca18840e1882),(556,p 0x1e39cc14840e1882)] [])
theorem t149638_ok : checkTreeNode 11 72 11 [3,0,5,0,1,8,0,7,4,2] [10] [] t149638 = true := by
  decide +kernel
def t149637 : CertTree := (.conflictDup 4 7 7 10)
theorem t149637_ok : checkTreeNode 11 72 11 [3,0,5,0,1,8,7,10,4,2] [] [] t149637 = true := by
  decide +kernel
def t149636 : CertTree := (.conflictDup 2 4 5 7)
theorem t149636_ok : checkTreeNode 11 72 11 [3,0,5,10,1,8,7,0,4,2] [] [] t149636 = true := by
  decide +kernel
def t149635 : CertTree := (.conflictDup 1 3 5 7)
theorem t149635_ok : checkTreeNode 11 72 11 [3,10,5,0,1,8,7,0,4,2] [] [] t149635 = true := by
  decide +kernel
def t149634 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t149634_ok : checkTreeNode 11 72 11 [3,0,5,0,1,8,7,0,4,2] [10] [] t149634 = true := by
  decide +kernel
def t149633 : CertTree := (.conflictDup 2 5 7 9)
theorem t149633_ok : checkTreeNode 11 72 11 [3,0,5,8,1,0,7,10,4,2] [] [] t149633 = true := by
  decide +kernel
def t149632 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t149632_ok : checkTreeNode 11 72 11 [3,0,5,8,1,10,7,0,4,2] [] [] t149632 = true := by
  decide +kernel
def t149631 : CertTree := (.conflictDup 0 2 2 4)
theorem t149631_ok : checkTreeNode 11 72 11 [3,10,5,8,1,0,7,0,4,2] [] [] t149631 = true := by
  decide +kernel
def t149630 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149630_ok : checkTreeNode 11 72 11 [3,0,5,8,1,0,7,0,4,2] [10] [] t149630 = true := by
  decide +kernel
def t149629 : CertTree := (.branch false t182644 [(1,t182645),(3,t182646)])
theorem t149629_ok : checkTreeNode 11 72 11 [3,0,5,0,1,7,10,9,4,2] [] [] t149629 = true := by
  dsimp only [t149629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182644_ok,t182645_ok,t182646_ok]
  decide +kernel
def t149628 : CertTree := (.conflictDup 2 4 7 10)
theorem t149628_ok : checkTreeNode 11 72 11 [3,0,5,10,1,7,0,9,4,2] [] [] t149628 = true := by
  decide +kernel
def t149627 : CertTree := (.conflictDup 1 3 7 10)
theorem t149627_ok : checkTreeNode 11 72 11 [3,10,5,0,1,7,0,9,4,2] [] [] t149627 = true := by
  decide +kernel
def t149626 : CertTree := (.dual 10005 [(556,p 0x1528e614728f18831a3082),(555,p 0x3c739839ca18840e1882),(556,p 0x1e39cc14840e1882)] [])
theorem t149626_ok : checkTreeNode 11 72 11 [3,0,5,0,1,7,0,9,4,2] [10] [] t149626 = true := by
  decide +kernel
def t149625 : CertTree := (.conflictDup 5 7 7 10)
theorem t149625_ok : checkTreeNode 11 72 11 [3,0,5,0,1,7,9,10,4,2] [] [] t149625 = true := by
  decide +kernel
def t149624 : CertTree := (.conflictDup 2 5 5 7)
theorem t149624_ok : checkTreeNode 11 72 11 [3,0,5,10,1,7,9,0,4,2] [] [] t149624 = true := by
  decide +kernel
def t149623 : CertTree := (.branch false t182641 [(3,t182642),(7,t182643)])
theorem t149623_ok : checkTreeNode 11 72 11 [3,10,5,0,1,7,9,0,4,2] [] [] t149623 = true := by
  dsimp only [t149623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182641_ok,t182642_ok,t182643_ok]
  decide +kernel
def t149622 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t149622_ok : checkTreeNode 11 72 11 [3,0,5,0,1,7,9,0,4,2] [10] [] t149622 = true := by
  decide +kernel
def t149621 : CertTree := (.conflictDup 1 3 7 9)
theorem t149621_ok : checkTreeNode 11 72 11 [3,9,5,0,1,7,0,10,4,2] [] [] t149621 = true := by
  decide +kernel
def t149620 : CertTree := (.conflictDup 0 3 5 7)
theorem t149620_ok : checkTreeNode 11 72 11 [3,9,5,0,1,7,10,0,4,2] [] [] t149620 = true := by
  decide +kernel
def t149619 : CertTree := (.dual 10000 [(1111,p 0x2aa8e730739439c8),(556,p 0x2a39ce),(1666,p 0x2239ce)] [])
theorem t149619_ok : checkTreeNode 11 72 11 [3,9,5,10,1,7,0,0,4,2] [] [] t149619 = true := by
  decide +kernel
def t149618 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39478c41862083102),(858,p 0x2a78e73073943108),(571,p 0x4210)] [])
theorem t149618_ok : checkTreeNode 11 72 11 [3,9,5,0,1,7,0,0,4,2] [10] [] t149618 = true := by
  decide +kernel
def t149617 : CertTree := (.branch false t182638 [(1,t182639),(5,t182640)])
theorem t149617_ok : checkTreeNode 11 72 11 [3,0,5,7,1,0,9,10,4,2] [] [] t149617 = true := by
  dsimp only [t149617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182638_ok,t182639_ok,t182640_ok]
  decide +kernel
def t149616 : CertTree := (.dual 8 [(1,p 0x54a41c420c2105162882)] [])
theorem t149616_ok : checkTreeNode 11 72 11 [3,0,5,7,1,10,9,0,4,2] [] [] t149616 = true := by
  decide +kernel
def t149615 : CertTree := (.conflictDup 0 2 2 5)
theorem t149615_ok : checkTreeNode 11 72 11 [3,10,5,7,1,0,9,0,4,2] [] [] t149615 = true := by
  decide +kernel
def t149614 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t149614_ok : checkTreeNode 11 72 11 [3,0,5,7,1,0,9,0,4,2] [10] [] t149614 = true := by
  decide +kernel
def t149613 : CertTree := (.branch false t182634 [(3,t182635),(6,t182636),(7,t182637)])
theorem t149613_ok : checkTreeNode 11 72 11 [3,7,5,0,1,8,0,0,4,2] [] [] t149613 = true := by
  dsimp only [t149613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182634_ok,t182635_ok,t182636_ok,t182637_ok]
  decide +kernel
def t149612 : CertTree := (.conflictDup 4 6 7 9)
theorem t149612_ok : checkTreeNode 11 72 11 [3,5,0,0,1,10,9,7,4,2] [] [] t149612 = true := by
  decide +kernel
def t149611 : CertTree := (.conflictDup 3 5 7 9)
theorem t149611_ok : checkTreeNode 11 72 11 [3,5,0,10,1,0,9,7,4,2] [] [] t149611 = true := by
  decide +kernel
def t149610 : CertTree := (.advance 7 9 t182633)
theorem t149610_ok : checkTreeNode 11 72 11 [3,5,10,0,1,0,9,7,4,2] [] [] t149610 = true := by
  dsimp only [t149610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182633_ok]
  decide +kernel
def t149609 : CertTree := (.dual 16 [(1,p 0x992628d34518828c2),(2,p 0x34631458e18c4),(1,p 0xd18c51618c6),(1,p 0x18c6)] [])
theorem t149609_ok : checkTreeNode 11 72 11 [3,5,0,0,1,0,9,7,4,2] [10] [] t149609 = true := by
  decide +kernel
def t149608 : CertTree := (.advance 4 6 t182632)
theorem t149608_ok : checkTreeNode 11 72 11 [3,5,0,0,1,10,7,9,4,2] [] [] t149608 = true := by
  dsimp only [t149608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182632_ok]
  decide +kernel
def t149607 : CertTree := (.advance 3 5 t182631)
theorem t149607_ok : checkTreeNode 11 72 11 [3,5,0,10,1,0,7,9,4,2] [] [] t149607 = true := by
  dsimp only [t149607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182631_ok]
  decide +kernel
def t149606 : CertTree := (.conflictDup 1 3 7 10)
theorem t149606_ok : checkTreeNode 11 72 11 [3,5,10,0,1,0,7,9,4,2] [] [] t149606 = true := by
  decide +kernel
def t149605 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t149605_ok : checkTreeNode 11 72 11 [3,5,0,0,1,0,7,9,4,2] [10] [] t149605 = true := by
  decide +kernel
def t149604 : CertTree := (.branch false t182627 [(2,t182628),(3,t182629),(7,t182630)])
theorem t149604_ok : checkTreeNode 11 72 11 [3,5,0,0,1,9,7,0,4,2] [] [] t149604 = true := by
  dsimp only [t149604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182627_ok,t182628_ok,t182629_ok,t182630_ok]
  decide +kernel
def t149603 : CertTree := (.branch false t182623 [(2,t182624),(5,t182625),(7,t182626)])
theorem t149603_ok : checkTreeNode 11 72 11 [3,5,0,9,1,0,7,0,4,2] [] [] t149603 = true := by
  dsimp only [t149603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182623_ok,t182624_ok,t182625_ok,t182626_ok]
  decide +kernel
def t149602 : CertTree := (.conflictDup 1 3 7 9)
theorem t149602_ok : checkTreeNode 11 72 11 [3,5,9,0,1,0,7,10,4,2] [] [] t149602 = true := by
  decide +kernel
def t149601 : CertTree := (.conflictDup 0 3 5 7)
theorem t149601_ok : checkTreeNode 11 72 11 [3,5,9,0,1,10,7,0,4,2] [] [] t149601 = true := by
  decide +kernel
def t149600 : CertTree := (.advance 3 5 t182622)
theorem t149600_ok : checkTreeNode 11 72 11 [3,5,9,10,1,0,7,0,4,2] [] [] t149600 = true := by
  dsimp only [t149600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182622_ok]
  decide +kernel
def t149599 : CertTree := (.dual 4 [(1,p 0xa90838f1cc5162906)] [])
theorem t149599_ok : checkTreeNode 11 72 11 [3,5,9,0,1,0,7,0,4,2] [10] [] t149599 = true := by
  decide +kernel
def t149598 : CertTree := (.branch false t182619 [(3,t182620),(5,t182621)])
theorem t149598_ok : checkTreeNode 11 72 11 [3,5,7,0,1,0,9,10,4,2] [] [] t149598 = true := by
  dsimp only [t149598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182619_ok,t182620_ok,t182621_ok]
  decide +kernel
def t149597 : CertTree := (.advance 4 6 t182618)
theorem t149597_ok : checkTreeNode 11 72 11 [3,5,7,0,1,10,9,0,4,2] [] [] t149597 = true := by
  dsimp only [t149597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182618_ok]
  decide +kernel
def t149596 : CertTree := (.advance 3 5 t182617)
theorem t149596_ok : checkTreeNode 11 72 11 [3,5,7,10,1,0,9,0,4,2] [] [] t149596 = true := by
  dsimp only [t149596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182617_ok]
  decide +kernel
def t149595 : CertTree := (.dual 10001 [(476,p 0x2a520e3c731468a41852082902),(1429,p 0xa92838f1cc5162906)] [])
theorem t149595_ok : checkTreeNode 11 72 11 [3,5,7,0,1,0,9,0,4,2] [10] [] t149595 = true := by
  decide +kernel
def t149594 : CertTree := (.branch false t182613 [(3,t182614),(6,t182615),(7,t182616)])
theorem t149594_ok : checkTreeNode 11 72 11 [3,5,7,0,1,9,0,0,4,2] [] [] t149594 = true := by
  dsimp only [t149594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182613_ok,t182614_ok,t182615_ok,t182616_ok]
  decide +kernel
def t110451 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t110451_ok : checkTreeNode 11 72 10 [3,0,5,0,1,9,8,7,4,2] [] [] t110451 = true := by
  decide +kernel
def t110450 : CertTree := (.conflictDup 2 5 6 8)
theorem t110450_ok : checkTreeNode 11 72 10 [3,0,5,9,1,0,8,7,4,2] [] [] t110450 = true := by
  decide +kernel
def t110449 : CertTree := (.branch false t149642 [(3,t149643),(5,t149644)])
theorem t110449_ok : checkTreeNode 11 72 10 [3,9,5,0,1,0,8,7,4,2] [] [] t110449 = true := by
  dsimp only [t110449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149642_ok,t149643_ok,t149644_ok]
  decide +kernel
def t110448 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t110448_ok : checkTreeNode 11 72 10 [3,0,5,0,1,0,8,7,4,2] [9] [] t110448 = true := by
  decide +kernel
def t110447 : CertTree := (.branch false t149638 [(1,t149639),(3,t149640),(6,t149641)])
theorem t110447_ok : checkTreeNode 11 72 10 [3,0,5,0,1,8,0,7,4,2] [] [] t110447 = true := by
  dsimp only [t110447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149638_ok,t149639_ok,t149640_ok,t149641_ok]
  decide +kernel
def t110446 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t110446_ok : checkTreeNode 11 72 10 [3,0,5,0,1,9,7,8,4,2] [] [] t110446 = true := by
  decide +kernel
def t110445 : CertTree := (.conflictDup 2 4 7 10)
theorem t110445_ok : checkTreeNode 11 72 10 [3,0,5,9,1,0,7,8,4,2] [] [] t110445 = true := by
  decide +kernel
def t110444 : CertTree := (.conflictDup 1 3 7 10)
theorem t110444_ok : checkTreeNode 11 72 10 [3,9,5,0,1,0,7,8,4,2] [] [] t110444 = true := by
  decide +kernel
def t110443 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t110443_ok : checkTreeNode 11 72 10 [3,0,5,0,1,0,7,8,4,2] [9] [] t110443 = true := by
  decide +kernel
def t110442 : CertTree := (.branch false t149634 [(1,t149635),(3,t149636),(7,t149637)])
theorem t110442_ok : checkTreeNode 11 72 10 [3,0,5,0,1,8,7,0,4,2] [] [] t110442 = true := by
  dsimp only [t110442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149634_ok,t149635_ok,t149636_ok,t149637_ok]
  decide +kernel
def t110441 : CertTree := (.branch false t149630 [(1,t149631),(5,t149632),(7,t149633)])
theorem t110441_ok : checkTreeNode 11 72 10 [3,0,5,8,1,0,7,0,4,2] [] [] t110441 = true := by
  dsimp only [t110441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149630_ok,t149631_ok,t149632_ok,t149633_ok]
  decide +kernel
def t110440 : CertTree := (.conflictDup 1 3 7 9)
theorem t110440_ok : checkTreeNode 11 72 10 [3,8,5,0,1,0,7,9,4,2] [] [] t110440 = true := by
  decide +kernel
def t110439 : CertTree := (.conflictDup 0 3 5 7)
theorem t110439_ok : checkTreeNode 11 72 10 [3,8,5,0,1,9,7,0,4,2] [] [] t110439 = true := by
  decide +kernel
def t110438 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t110438_ok : checkTreeNode 11 72 10 [3,8,5,9,1,0,7,0,4,2] [] [] t110438 = true := by
  decide +kernel
def t110437 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110437_ok : checkTreeNode 11 72 10 [3,8,5,0,1,0,7,0,4,2] [9] [] t110437 = true := by
  decide +kernel
def t110436 : CertTree := (.branch false t149626 [(1,t149627),(3,t149628),(6,t149629)])
theorem t110436_ok : checkTreeNode 11 72 10 [3,0,5,0,1,7,0,9,4,2] [] [] t110436 = true := by
  dsimp only [t110436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149626_ok,t149627_ok,t149628_ok,t149629_ok]
  decide +kernel
def t110435 : CertTree := (.branch false t149622 [(1,t149623),(3,t149624),(7,t149625)])
theorem t110435_ok : checkTreeNode 11 72 10 [3,0,5,0,1,7,9,0,4,2] [] [] t110435 = true := by
  dsimp only [t110435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149622_ok,t149623_ok,t149624_ok,t149625_ok]
  decide +kernel
def t110434 : CertTree := (.dual 10000 [(1429,p 0xaa239cc1ce50e1882),(1428,p 0xa9e39cc1ce50e1082)] [])
theorem t110434_ok : checkTreeNode 11 72 10 [3,0,5,9,1,7,0,0,4,2] [] [] t110434 = true := by
  decide +kernel
def t110433 : CertTree := (.branch false t149618 [(3,t149619),(6,t149620),(7,t149621)])
theorem t110433_ok : checkTreeNode 11 72 10 [3,9,5,0,1,7,0,0,4,2] [] [] t110433 = true := by
  dsimp only [t110433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149618_ok,t149619_ok,t149620_ok,t149621_ok]
  decide +kernel
def t110432 : CertTree := (.dual 10005 [(556,p 0x55528e614728f18831a3082),(555,p 0x153c739839ca18840e1882),(556,p 0xa9e39cc14840e1882)] [])
theorem t110432_ok : checkTreeNode 11 72 10 [3,0,5,0,1,7,0,0,4,2] [9] [] t110432 = true := by
  decide +kernel
def t110431 : CertTree := (.conflictDup 2 5 7 9)
theorem t110431_ok : checkTreeNode 11 72 10 [3,0,5,7,1,0,0,9,4,2] [] [] t110431 = true := by
  decide +kernel
def t110430 : CertTree := (.branch false t149614 [(1,t149615),(5,t149616),(7,t149617)])
theorem t110430_ok : checkTreeNode 11 72 10 [3,0,5,7,1,0,9,0,4,2] [] [] t110430 = true := by
  dsimp only [t110430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149614_ok,t149615_ok,t149616_ok,t149617_ok]
  decide +kernel
def t110429 : CertTree := (.dual 10000 [(1429,p 0xaa239cc1ce50e1882),(1428,p 0xa9e39cc1ce50e1082)] [])
theorem t110429_ok : checkTreeNode 11 72 10 [3,0,5,7,1,9,0,0,4,2] [] [] t110429 = true := by
  decide +kernel
def t110428 : CertTree := (.conflictDup 0 2 2 4)
theorem t110428_ok : checkTreeNode 11 72 10 [3,9,5,7,1,0,0,0,4,2] [] [] t110428 = true := by
  decide +kernel
def t110427 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t110427_ok : checkTreeNode 11 72 10 [3,0,5,7,1,0,0,0,4,2] [9] [] t110427 = true := by
  decide +kernel
def t110426 : CertTree := (.conflictDup 0 3 7 10)
theorem t110426_ok : checkTreeNode 11 72 10 [3,7,5,0,1,0,8,9,4,2] [] [] t110426 = true := by
  decide +kernel
def t110425 : CertTree := (.conflictDup 0 2 4 6)
theorem t110425_ok : checkTreeNode 11 72 10 [3,7,5,0,1,9,8,0,4,2] [] [] t110425 = true := by
  decide +kernel
def t110424 : CertTree := (.conflictDup 0 2 3 5)
theorem t110424_ok : checkTreeNode 11 72 10 [3,7,5,9,1,0,8,0,4,2] [] [] t110424 = true := by
  decide +kernel
def t110423 : CertTree := (.dual 10002 [(1429,p 0xa94838f1cc51a2906),(1428,p 0x42103463142908)] [])
theorem t110423_ok : checkTreeNode 11 72 10 [3,7,5,0,1,0,8,0,4,2] [9] [] t110423 = true := by
  decide +kernel
def t110422 : CertTree := (.advance 0 2 t149613)
theorem t110422_ok : checkTreeNode 11 72 10 [3,7,5,0,1,8,0,0,4,2] [] [] t110422 = true := by
  dsimp only [t110422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149613_ok]
  decide +kernel
def t110421 : CertTree := (.branch false t149609 [(2,t149610),(3,t149611),(5,t149612)])
theorem t110421_ok : checkTreeNode 11 72 10 [3,5,0,0,1,0,9,7,4,2] [] [] t110421 = true := by
  dsimp only [t110421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149609_ok,t149610_ok,t149611_ok,t149612_ok]
  decide +kernel
def t110420 : CertTree := (.dual 2 [(1,p 0x1ce71618c6),(1,p 0x739c18c6)] [])
theorem t110420_ok : checkTreeNode 11 72 10 [3,5,0,0,1,9,0,7,4,2] [] [] t110420 = true := by
  decide +kernel
def t110419 : CertTree := (.dual 2 [(1,p 0xf34631418c6),(1,p 0x739c18c6)] [])
theorem t110419_ok : checkTreeNode 11 72 10 [3,5,0,9,1,0,0,7,4,2] [] [] t110419 = true := by
  decide +kernel
def t110418 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t110418_ok : checkTreeNode 11 72 10 [3,5,9,0,1,0,0,7,4,2] [] [] t110418 = true := by
  decide +kernel
def t110417 : CertTree := (.dual 16 [(1,p 0x2a992628d34518828c2),(2,p 0x1334631458e18c4),(1,p 0xd18c51618c6),(1,p 0x18c6)] [])
theorem t110417_ok : checkTreeNode 11 72 10 [3,5,0,0,1,0,0,7,4,2] [9] [] t110417 = true := by
  decide +kernel
def t110416 : CertTree := (.branch false t149605 [(2,t149606),(3,t149607),(5,t149608)])
theorem t110416_ok : checkTreeNode 11 72 10 [3,5,0,0,1,0,7,9,4,2] [] [] t110416 = true := by
  dsimp only [t110416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149605_ok,t149606_ok,t149607_ok,t149608_ok]
  decide +kernel
def t110415 : CertTree := (.advance 4 6 t149604)
theorem t110415_ok : checkTreeNode 11 72 10 [3,5,0,0,1,9,7,0,4,2] [] [] t110415 = true := by
  dsimp only [t110415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149604_ok]
  decide +kernel
def t110414 : CertTree := (.advance 3 5 t149603)
theorem t110414_ok : checkTreeNode 11 72 10 [3,5,0,9,1,0,7,0,4,2] [] [] t110414 = true := by
  dsimp only [t110414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149603_ok]
  decide +kernel
def t110413 : CertTree := (.branch false t149599 [(3,t149600),(5,t149601),(7,t149602)])
theorem t110413_ok : checkTreeNode 11 72 10 [3,5,9,0,1,0,7,0,4,2] [] [] t110413 = true := by
  dsimp only [t110413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149599_ok,t149600_ok,t149601_ok,t149602_ok]
  decide +kernel
def t110412 : CertTree := (.dual 10002 [(1429,p 0x54a41c78e628d2c318818c2),(1428,p 0x421034631458e18c4)] [])
theorem t110412_ok : checkTreeNode 11 72 10 [3,5,0,0,1,0,7,0,4,2] [9] [] t110412 = true := by
  decide +kernel
def t110411 : CertTree := (.conflictDup 0 3 7 10)
theorem t110411_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,0,9,4,2] [] [] t110411 = true := by
  decide +kernel
def t110410 : CertTree := (.branch false t149595 [(3,t149596),(5,t149597),(7,t149598)])
theorem t110410_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,9,0,4,2] [] [] t110410 = true := by
  dsimp only [t110410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149595_ok,t149596_ok,t149597_ok,t149598_ok]
  decide +kernel
def t110409 : CertTree := (.advance 4 6 t149594)
theorem t110409_ok : checkTreeNode 11 72 10 [3,5,7,0,1,9,0,0,4,2] [] [] t110409 = true := by
  dsimp only [t110409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149594_ok]
  decide +kernel
def t110408 : CertTree := (.dual 11 [(1,p 0xaaa78e62863103186),(1,p 0x5533c73143188)] [])
theorem t110408_ok : checkTreeNode 11 72 10 [3,5,7,9,1,0,0,0,4,2] [] [] t110408 = true := by
  decide +kernel
def t110407 : CertTree := (.dual 10001 [(667,p 0x55544831468a41852082902),(666,p 0x2a99e398a2c520c2904),(1334,p 0x2279a318a)] [])
theorem t110407_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,0,0,4,2] [9] [] t110407 = true := by
  decide +kernel
def t70749 : CertTree := (.branch false t110448 [(1,t110449),(3,t110450),(5,t110451)])
theorem t70749_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,8,7,4,2] [] [] t70749 = true := by
  dsimp only [t70749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110448_ok,t110449_ok,t110450_ok,t110451_ok]
  decide +kernel
def t70748 : CertTree := (.advance 4 6 t110447)
theorem t70748_ok : checkTreeNode 11 72 9 [3,0,5,0,1,8,0,7,4,2] [] [] t70748 = true := by
  dsimp only [t70748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110447_ok]
  decide +kernel
def t70747 : CertTree := (.conflictDup 2 4 7 10)
theorem t70747_ok : checkTreeNode 11 72 9 [3,0,5,8,1,0,0,7,4,2] [] [] t70747 = true := by
  decide +kernel
def t70746 : CertTree := (.conflictDup 1 3 7 10)
theorem t70746_ok : checkTreeNode 11 72 9 [3,8,5,0,1,0,0,7,4,2] [] [] t70746 = true := by
  decide +kernel
def t70745 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70745_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,0,7,4,2] [8] [] t70745 = true := by
  decide +kernel
def t70744 : CertTree := (.branch false t110443 [(1,t110444),(3,t110445),(5,t110446)])
theorem t70744_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,7,8,4,2] [] [] t70744 = true := by
  dsimp only [t70744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110443_ok,t110444_ok,t110445_ok,t110446_ok]
  decide +kernel
def t70743 : CertTree := (.advance 4 6 t110442)
theorem t70743_ok : checkTreeNode 11 72 9 [3,0,5,0,1,8,7,0,4,2] [] [] t70743 = true := by
  dsimp only [t70743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110442_ok]
  decide +kernel
def t70742 : CertTree := (.advance 3 5 t110441)
theorem t70742_ok : checkTreeNode 11 72 9 [3,0,5,8,1,0,7,0,4,2] [] [] t70742 = true := by
  dsimp only [t70742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110441_ok]
  decide +kernel
def t70741 : CertTree := (.branch false t110437 [(3,t110438),(5,t110439),(7,t110440)])
theorem t70741_ok : checkTreeNode 11 72 9 [3,8,5,0,1,0,7,0,4,2] [] [] t70741 = true := by
  dsimp only [t70741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110437_ok,t110438_ok,t110439_ok,t110440_ok]
  decide +kernel
def t70740 : CertTree := (.dual 10000 [(769,p 0x54a41ca90628f1883162882),(385,p 0x54a41c78e628b14830e1882)] [])
theorem t70740_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,7,0,4,2] [8] [] t70740 = true := by
  decide +kernel
def t70739 : CertTree := (.branch false t110432 [(1,t110433),(3,t110434),(6,t110435),(7,t110436)])
theorem t70739_ok : checkTreeNode 11 72 9 [3,0,5,0,1,7,0,0,4,2] [] [] t70739 = true := by
  dsimp only [t70739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110432_ok,t110433_ok,t110434_ok,t110435_ok,t110436_ok]
  decide +kernel
def t70738 : CertTree := (.branch false t110427 [(1,t110428),(5,t110429),(6,t110430),(7,t110431)])
theorem t70738_ok : checkTreeNode 11 72 9 [3,0,5,7,1,0,0,0,4,2] [] [] t70738 = true := by
  dsimp only [t70738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110427_ok,t110428_ok,t110429_ok,t110430_ok,t110431_ok]
  decide +kernel
def t70737 : CertTree := (.conflictDup 1 3 7 9)
theorem t70737_ok : checkTreeNode 11 72 9 [3,7,5,0,1,0,0,8,4,2] [] [] t70737 = true := by
  decide +kernel
def t70736 : CertTree := (.branch false t110423 [(3,t110424),(5,t110425),(7,t110426)])
theorem t70736_ok : checkTreeNode 11 72 9 [3,7,5,0,1,0,8,0,4,2] [] [] t70736 = true := by
  dsimp only [t70736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110423_ok,t110424_ok,t110425_ok,t110426_ok]
  decide +kernel
def t70735 : CertTree := (.advance 4 6 t110422)
theorem t70735_ok : checkTreeNode 11 72 9 [3,7,5,0,1,8,0,0,4,2] [] [] t70735 = true := by
  dsimp only [t70735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110422_ok]
  decide +kernel
def t70734 : CertTree := (.dual 9999 [(1333,p 0xaaa78e62873103186),(667,p 0xa9e318c)] [])
theorem t70734_ok : checkTreeNode 11 72 9 [3,7,5,8,1,0,0,0,4,2] [] [] t70734 = true := by
  decide +kernel
def t70733 : CertTree := (.dual 10001 [(667,p 0x55544831468a41852082902),(666,p 0x2a99e398a2c520c2904),(1334,p 0x2279a318a)] [])
theorem t70733_ok : checkTreeNode 11 72 9 [3,7,5,0,1,0,0,0,4,2] [8] [] t70733 = true := by
  decide +kernel
def t70732 : CertTree := (.branch false t110417 [(2,t110418),(3,t110419),(5,t110420),(6,t110421)])
theorem t70732_ok : checkTreeNode 11 72 9 [3,5,0,0,1,0,0,7,4,2] [] [] t70732 = true := by
  dsimp only [t70732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110417_ok,t110418_ok,t110419_ok,t110420_ok,t110421_ok]
  decide +kernel
def t70731 : CertTree := (.branch false t110412 [(2,t110413),(3,t110414),(5,t110415),(7,t110416)])
theorem t70731_ok : checkTreeNode 11 72 9 [3,5,0,0,1,0,7,0,4,2] [] [] t70731 = true := by
  dsimp only [t70731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110412_ok,t110413_ok,t110414_ok,t110415_ok,t110416_ok]
  decide +kernel
def t70730 : CertTree := (.branch false t110407 [(3,t110408),(5,t110409),(6,t110410),(7,t110411)])
theorem t70730_ok : checkTreeNode 11 72 9 [3,5,7,0,1,0,0,0,4,2] [] [] t70730 = true := by
  dsimp only [t70730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110407_ok,t110408_ok,t110409_ok,t110410_ok,t110411_ok]
  decide +kernel
def t70729 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70729_ok : checkTreeNode 11 72 9 [3,0,6,0,1,0,8,4,5,2] [] [] t70729 = true := by
  decide +kernel
def t70728 : CertTree := (.conflictDup 4 6 7 9)
theorem t70728_ok : checkTreeNode 11 72 9 [3,0,6,0,1,8,0,4,5,2] [] [] t70728 = true := by
  decide +kernel
def t70727 : CertTree := (.conflictDup 3 5 7 9)
theorem t70727_ok : checkTreeNode 11 72 9 [3,0,6,8,1,0,0,4,5,2] [] [] t70727 = true := by
  decide +kernel
def t70726 : CertTree := (.conflictDup 0 2 7 10)
theorem t70726_ok : checkTreeNode 11 72 9 [3,8,6,0,1,0,0,4,5,2] [] [] t70726 = true := by
  decide +kernel
def t70725 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70725_ok : checkTreeNode 11 72 9 [3,0,6,0,1,0,0,4,5,2] [8] [] t70725 = true := by
  decide +kernel
def t38805 : CertTree := (.branch false t70745 [(1,t70746),(3,t70747),(5,t70748),(6,t70749)])
theorem t38805_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,0,7,4,2] [] [] t38805 = true := by
  dsimp only [t38805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70745_ok,t70746_ok,t70747_ok,t70748_ok,t70749_ok]
  decide +kernel
def t38804 : CertTree := (.branch false t70740 [(1,t70741),(3,t70742),(5,t70743),(7,t70744)])
theorem t38804_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,7,0,4,2] [] [] t38804 = true := by
  dsimp only [t38804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70740_ok,t70741_ok,t70742_ok,t70743_ok,t70744_ok]
  decide +kernel
def t38803 : CertTree := (.advance 4 6 t70739)
theorem t38803_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,0,0,4,2] [] [] t38803 = true := by
  dsimp only [t38803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70739_ok]
  decide +kernel
def t38802 : CertTree := (.advance 3 5 t70738)
theorem t38802_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,0,0,4,2] [] [] t38802 = true := by
  dsimp only [t38802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70738_ok]
  decide +kernel
def t38801 : CertTree := (.branch false t70733 [(3,t70734),(5,t70735),(6,t70736),(7,t70737)])
theorem t38801_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,0,0,4,2] [] [] t38801 = true := by
  dsimp only [t38801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70733_ok,t70734_ok,t70735_ok,t70736_ok,t70737_ok]
  decide +kernel
def t38800 : CertTree := (.dual 20 [(1,p 0xaaaa90628f1883162882),(1,p 0xaaa88e628d1483122082),(1,p 0x2a79e318a14840e1882)] [])
theorem t38800_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,0,0,4,2] [7] [] t38800 = true := by
  decide +kernel
def t38799 : CertTree := (.advance 0 2 t70732)
theorem t38799_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,0,7,4,2] [] [] t38799 = true := by
  dsimp only [t38799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70732_ok]
  decide +kernel
def t38798 : CertTree := (.advance 0 2 t70731)
theorem t38798_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,7,0,4,2] [] [] t38798 = true := by
  dsimp only [t38798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70731_ok]
  decide +kernel
def t38797 : CertTree := (.conflictDup 0 2 4 6)
theorem t38797_ok : checkTreeNode 11 72 8 [3,5,0,0,1,7,0,0,4,2] [] [] t38797 = true := by
  decide +kernel
def t38796 : CertTree := (.conflictDup 0 2 3 5)
theorem t38796_ok : checkTreeNode 11 72 8 [3,5,0,7,1,0,0,0,4,2] [] [] t38796 = true := by
  decide +kernel
def t38795 : CertTree := (.advance 0 2 t70730)
theorem t38795_ok : checkTreeNode 11 72 8 [3,5,7,0,1,0,0,0,4,2] [] [] t38795 = true := by
  dsimp only [t38795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70730_ok]
  decide +kernel
def t38794 : CertTree := (.dual 11 [(1,p 0xaaa88e628d2c418820c2),(1,p 0xa9e78c628b1c318818c2),(1,p 0x113cd18c51618c6)] [])
theorem t38794_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,0,0,4,2] [7] [] t38794 = true := by
  decide +kernel
def t38793 : CertTree := (.branch false t70725 [(1,t70726),(3,t70727),(5,t70728),(6,t70729)])
theorem t38793_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,0,4,5,2] [] [] t38793 = true := by
  dsimp only [t38793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70725_ok,t70726_ok,t70727_ok,t70728_ok,t70729_ok]
  decide +kernel
def t18620 : CertTree := (.branch false t38800 [(1,t38801),(3,t38802),(5,t38803),(6,t38804),(7,t38805)])
theorem t18620_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,0,0,4,2] [] [] t18620 = true := by
  dsimp only [t18620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38800_ok,t38801_ok,t38802_ok,t38803_ok,t38804_ok,t38805_ok]
  decide +kernel
def t18619 : CertTree := (.branch false t38794 [(2,t38795),(3,t38796),(5,t38797),(6,t38798),(7,t38799)])
theorem t18619_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,0,0,4,2] [] [] t18619 = true := by
  dsimp only [t18619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38794_ok,t38795_ok,t38796_ok,t38797_ok,t38798_ok,t38799_ok]
  decide +kernel
def t18618 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18618_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,6,4,5,2] [] [] t18618 = true := by
  decide +kernel
def t18617 : CertTree := (.conflictDup 4 6 8 10)
theorem t18617_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,0,4,5,2] [] [] t18617 = true := by
  decide +kernel
def t18616 : CertTree := (.conflictDup 3 5 8 10)
theorem t18616_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,0,4,5,2] [] [] t18616 = true := by
  decide +kernel
def t18615 : CertTree := (.advance 8 10 t38793)
theorem t18615_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,0,4,5,2] [] [] t18615 = true := by
  dsimp only [t18615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38793_ok]
  decide +kernel
def t18614 : CertTree := (.conflictDup 0 2 7 9)
theorem t18614_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,0,4,5,2] [] [] t18614 = true := by
  decide +kernel
def t18613 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18613_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,0,4,5,2] [6] [] t18613 = true := by
  decide +kernel
def t6775 : CertTree := (.conflictDup 4 6 8 10)
theorem t6775_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,0,0,4,2] [] [] t6775 = true := by
  decide +kernel
def t6774 : CertTree := (.conflictDup 3 5 8 10)
theorem t6774_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,0,0,4,2] [] [] t6774 = true := by
  decide +kernel
def t6773 : CertTree := (.advance 8 10 t18620)
theorem t6773_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,0,0,4,2] [] [] t6773 = true := by
  dsimp only [t6773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18620_ok]
  decide +kernel
def t6772 : CertTree := (.advance 8 10 t18619)
theorem t6772_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,0,0,4,2] [] [] t6772 = true := by
  dsimp only [t6772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18619_ok]
  decide +kernel
def t6771 : CertTree := (.dual 30 [(1,p 0x1555520c51e6962882),(2,p 0x155511cc51a5922082),(2,p 0x153cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6771_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,0,4,2] [5] [] t6771 = true := by
  decide +kernel
def t6770 : CertTree := (.branch false t18613 [(1,t18614),(2,t18615),(3,t18616),(5,t18617),(6,t18618)])
theorem t6770_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,4,5,2] [] [] t6770 = true := by
  dsimp only [t6770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18613_ok,t18614_ok,t18615_ok,t18616_ok,t18617_ok,t18618_ok]
  decide +kernel
end Pure11L72
