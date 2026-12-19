import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229159 : CertTree := (.conflictDup 1 5 6 10)
theorem t229159_ok : checkTreeNode 11 72 17 [1,4,8,16,3,7,14,6,9,2] [] [] t229159 = true := by
  decide +kernel
def t229158 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t229158_ok : checkTreeNode 11 72 17 [1,4,8,0,3,7,14,6,9,2] [16] [] t229158 = true := by
  decide +kernel
def t227027 : CertTree := (.branch false t229158 [(3,t229159)])
theorem t227027_ok : checkTreeNode 11 72 16 [1,4,8,0,3,7,14,6,9,2] [] [] t227027 = true := by
  dsimp only [t227027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229158_ok,t229159_ok]
  decide +kernel
def t222971 : CertTree := (.advance 7 9 t227027)
theorem t222971_ok : checkTreeNode 11 72 15 [1,4,8,0,3,7,14,6,9,2] [] [] t222971 = true := by
  dsimp only [t222971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227027_ok]
  decide +kernel
def t222970 : CertTree := (.conflictDup 3 5 7 10)
theorem t222970_ok : checkTreeNode 11 72 15 [1,4,8,14,3,7,0,6,9,2] [] [] t222970 = true := by
  decide +kernel
def t222969 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t222969_ok : checkTreeNode 11 72 15 [1,4,8,0,3,7,0,6,9,2] [14] [] t222969 = true := by
  decide +kernel
def t213494 : CertTree := (.branch false t222969 [(3,t222970),(6,t222971)])
theorem t213494_ok : checkTreeNode 11 72 14 [1,4,8,0,3,7,0,6,9,2] [] [] t213494 = true := by
  dsimp only [t213494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222969_ok,t222970_ok,t222971_ok]
  decide +kernel
def t213493 : CertTree := (.conflictDup 3 6 6 9)
theorem t213493_ok : checkTreeNode 11 72 14 [1,4,0,7,3,13,8,6,9,2] [12] [] t213493 = true := by
  decide +kernel
def t213492 : CertTree := (.conflictDup 1 3 7 10)
theorem t213492_ok : checkTreeNode 11 72 14 [1,4,13,7,3,0,8,6,9,2] [12] [] t213492 = true := by
  decide +kernel
def t213491 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213491_ok : checkTreeNode 11 72 14 [1,4,0,7,3,0,8,6,9,2] [13,12] [] t213491 = true := by
  decide +kernel
def t213490 : CertTree := (.conflictDup 4 6 7 10)
theorem t213490_ok : checkTreeNode 11 72 14 [1,4,7,0,3,13,9,6,8,2] [] [] t213490 = true := by
  decide +kernel
def t213489 : CertTree := (.conflictDup 3 5 7 10)
theorem t213489_ok : checkTreeNode 11 72 14 [1,4,7,13,3,0,9,6,8,2] [] [] t213489 = true := by
  decide +kernel
def t213488 : CertTree := (.dual 8 [(1,p 0x3c631458a41842082102),(1,p 0xf18c5122106),(2,p 0x318c)] [])
theorem t213488_ok : checkTreeNode 11 72 14 [1,4,7,0,3,0,9,6,8,2] [13] [] t213488 = true := by
  decide +kernel
def t194643 : CertTree := (.conflictDup 3 5 7 10)
theorem t194643_ok : checkTreeNode 11 72 13 [1,4,0,12,3,8,10,6,7,2] [] [] t194643 = true := by
  decide +kernel
def t194642 : CertTree := (.conflictDup 1 3 6 8)
theorem t194642_ok : checkTreeNode 11 72 13 [1,4,12,0,3,8,10,6,7,2] [] [] t194642 = true := by
  decide +kernel
def t194641 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t194641_ok : checkTreeNode 11 72 13 [1,4,0,0,3,8,10,6,7,2] [12] [] t194641 = true := by
  decide +kernel
def t194640 : CertTree := (.conflictDup 4 6 7 10)
theorem t194640_ok : checkTreeNode 11 72 13 [1,4,0,8,3,12,10,6,7,2] [] [] t194640 = true := by
  decide +kernel
def t194639 : CertTree := (.conflictDup 0 4 6 10)
theorem t194639_ok : checkTreeNode 11 72 13 [1,4,12,8,3,0,10,6,7,2] [] [] t194639 = true := by
  decide +kernel
def t194638 : CertTree := (.dual 2 [(1,p 0xd18c50e18c4)] [])
theorem t194638_ok : checkTreeNode 11 72 13 [1,4,0,8,3,0,10,6,7,2] [12] [] t194638 = true := by
  decide +kernel
def t194637 : CertTree := (.conflictDup 3 6 7 9)
theorem t194637_ok : checkTreeNode 11 72 13 [1,4,0,8,3,7,9,6,12,2] [] [] t194637 = true := by
  decide +kernel
def t194636 : CertTree := (.conflictDup 1 3 5 7)
theorem t194636_ok : checkTreeNode 11 72 13 [1,4,12,8,3,7,9,6,0,2] [] [] t194636 = true := by
  decide +kernel
def t194635 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194635_ok : checkTreeNode 11 72 13 [1,4,0,8,3,7,9,6,0,2] [12] [] t194635 = true := by
  decide +kernel
def t194634 : CertTree := (.advance 0 3 t213494)
theorem t194634_ok : checkTreeNode 11 72 13 [1,4,8,0,3,7,0,6,9,2] [] [] t194634 = true := by
  dsimp only [t194634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213494_ok]
  decide +kernel
def t194633 : CertTree := (.conflictDup 4 6 7 9)
theorem t194633_ok : checkTreeNode 11 72 13 [1,4,0,7,3,12,8,6,9,2] [] [] t194633 = true := by
  decide +kernel
def t194632 : CertTree := (.conflictDup 0 3 7 10)
theorem t194632_ok : checkTreeNode 11 72 13 [1,4,12,7,3,0,8,6,9,2] [] [] t194632 = true := by
  decide +kernel
def t194631 : CertTree := (.branch false t213491 [(2,t213492),(5,t213493)])
theorem t194631_ok : checkTreeNode 11 72 13 [1,4,0,7,3,0,8,6,9,2] [12] [] t194631 = true := by
  dsimp only [t194631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213491_ok,t213492_ok,t213493_ok]
  decide +kernel
def t194630 : CertTree := (.conflictDup 4 7 7 10)
theorem t194630_ok : checkTreeNode 11 72 13 [1,4,0,7,3,8,9,6,12,2] [] [] t194630 = true := by
  decide +kernel
def t194629 : CertTree := (.conflictDup 1 4 5 8)
theorem t194629_ok : checkTreeNode 11 72 13 [1,4,12,7,3,8,9,6,0,2] [] [] t194629 = true := by
  decide +kernel
def t194628 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t194628_ok : checkTreeNode 11 72 13 [1,4,0,7,3,8,9,6,0,2] [12] [] t194628 = true := by
  decide +kernel
def t194627 : CertTree := (.branch false t213488 [(3,t213489),(5,t213490)])
theorem t194627_ok : checkTreeNode 11 72 13 [1,4,7,0,3,0,9,6,8,2] [] [] t194627 = true := by
  dsimp only [t194627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213488_ok,t213489_ok,t213490_ok]
  decide +kernel
def t165830 : CertTree := (.branch false t194641 [(2,t194642),(3,t194643)])
theorem t165830_ok : checkTreeNode 11 72 12 [1,4,0,0,3,8,10,6,7,2] [] [] t165830 = true := by
  dsimp only [t165830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194641_ok,t194642_ok,t194643_ok]
  decide +kernel
def t165829 : CertTree := (.branch false t194638 [(2,t194639),(5,t194640)])
theorem t165829_ok : checkTreeNode 11 72 12 [1,4,0,8,3,0,10,6,7,2] [] [] t165829 = true := by
  dsimp only [t165829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194638_ok,t194639_ok,t194640_ok]
  decide +kernel
def t165828 : CertTree := (.conflictDup 4 6 7 9)
theorem t165828_ok : checkTreeNode 11 72 12 [1,4,0,9,3,11,7,6,8,2] [] [] t165828 = true := by
  decide +kernel
def t165827 : CertTree := (.conflictDup 0 3 7 10)
theorem t165827_ok : checkTreeNode 11 72 12 [1,4,11,9,3,0,7,6,8,2] [] [] t165827 = true := by
  decide +kernel
def t165826 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t165826_ok : checkTreeNode 11 72 12 [1,4,0,9,3,0,7,6,8,2] [11] [] t165826 = true := by
  decide +kernel
def t165825 : CertTree := (.conflictDup 3 6 7 10)
theorem t165825_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,8,6,11,2] [] [] t165825 = true := by
  decide +kernel
def t165824 : CertTree := (.conflictDup 1 3 5 7)
theorem t165824_ok : checkTreeNode 11 72 12 [1,4,11,9,3,7,8,6,0,2] [] [] t165824 = true := by
  decide +kernel
def t165823 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165823_ok : checkTreeNode 11 72 12 [1,4,0,9,3,7,8,6,0,2] [11] [] t165823 = true := by
  decide +kernel
def t165822 : CertTree := (.branch false t194635 [(2,t194636),(8,t194637)])
theorem t165822_ok : checkTreeNode 11 72 12 [1,4,0,8,3,7,9,6,0,2] [] [] t165822 = true := by
  dsimp only [t165822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194635_ok,t194636_ok,t194637_ok]
  decide +kernel
def t165821 : CertTree := (.advance 1 3 t194634)
theorem t165821_ok : checkTreeNode 11 72 12 [1,4,8,0,3,7,0,6,9,2] [] [] t165821 = true := by
  dsimp only [t165821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194634_ok]
  decide +kernel
def t165820 : CertTree := (.conflictDup 0 3 8 10)
theorem t165820_ok : checkTreeNode 11 72 12 [1,4,8,0,3,7,9,6,11,2] [] [] t165820 = true := by
  decide +kernel
def t165819 : CertTree := (.conflictDup 2 5 5 8)
theorem t165819_ok : checkTreeNode 11 72 12 [1,4,8,11,3,7,9,6,0,2] [] [] t165819 = true := by
  decide +kernel
def t165818 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t165818_ok : checkTreeNode 11 72 12 [1,4,8,0,3,7,9,6,0,2] [11] [] t165818 = true := by
  decide +kernel
def t165817 : CertTree := (.branch false t194631 [(2,t194632),(5,t194633)])
theorem t165817_ok : checkTreeNode 11 72 12 [1,4,0,7,3,0,8,6,9,2] [] [] t165817 = true := by
  dsimp only [t165817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194631_ok,t194632_ok,t194633_ok]
  decide +kernel
def t165816 : CertTree := (.conflictDup 3 6 7 10)
theorem t165816_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,8,6,11,2] [] [] t165816 = true := by
  decide +kernel
def t165815 : CertTree := (.conflictDup 0 4 5 8)
theorem t165815_ok : checkTreeNode 11 72 12 [1,4,11,7,3,9,8,6,0,2] [] [] t165815 = true := by
  decide +kernel
def t165814 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t165814_ok : checkTreeNode 11 72 12 [1,4,0,7,3,9,8,6,0,2] [11] [] t165814 = true := by
  decide +kernel
def t165813 : CertTree := (.branch false t194628 [(2,t194629),(8,t194630)])
theorem t165813_ok : checkTreeNode 11 72 12 [1,4,0,7,3,8,9,6,0,2] [] [] t165813 = true := by
  dsimp only [t165813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194628_ok,t194629_ok,t194630_ok]
  decide +kernel
def t165812 : CertTree := (.advance 0 3 t194627)
theorem t165812_ok : checkTreeNode 11 72 12 [1,4,7,0,3,0,9,6,8,2] [] [] t165812 = true := by
  dsimp only [t165812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194627_ok]
  decide +kernel
def t129235 : CertTree := (.conflictDup 4 6 7 9)
theorem t129235_ok : checkTreeNode 11 72 11 [1,4,0,0,3,10,8,6,7,2] [] [] t129235 = true := by
  decide +kernel
def t129234 : CertTree := (.conflictDup 3 5 7 9)
theorem t129234_ok : checkTreeNode 11 72 11 [1,4,0,10,3,0,8,6,7,2] [] [] t129234 = true := by
  decide +kernel
def t129233 : CertTree := (.conflictDup 0 3 7 10)
theorem t129233_ok : checkTreeNode 11 72 11 [1,4,10,0,3,0,8,6,7,2] [] [] t129233 = true := by
  decide +kernel
def t129232 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t129232_ok : checkTreeNode 11 72 11 [1,4,0,0,3,0,8,6,7,2] [10] [] t129232 = true := by
  decide +kernel
def t129231 : CertTree := (.advance 4 6 t165830)
theorem t129231_ok : checkTreeNode 11 72 11 [1,4,0,0,3,8,10,6,7,2] [] [] t129231 = true := by
  dsimp only [t129231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165830_ok]
  decide +kernel
def t129230 : CertTree := (.conflictDup 3 5 7 9)
theorem t129230_ok : checkTreeNode 11 72 11 [1,4,0,10,3,8,0,6,7,2] [] [] t129230 = true := by
  decide +kernel
def t129229 : CertTree := (.conflictDup 0 3 7 10)
theorem t129229_ok : checkTreeNode 11 72 11 [1,4,10,0,3,8,0,6,7,2] [] [] t129229 = true := by
  decide +kernel
def t129228 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t129228_ok : checkTreeNode 11 72 11 [1,4,0,0,3,8,0,6,7,2] [10] [] t129228 = true := by
  decide +kernel
def t129227 : CertTree := (.advance 3 5 t165829)
theorem t129227_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,10,6,7,2] [] [] t129227 = true := by
  dsimp only [t129227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165829_ok]
  decide +kernel
def t129226 : CertTree := (.conflictDup 4 6 7 9)
theorem t129226_ok : checkTreeNode 11 72 11 [1,4,0,8,3,10,0,6,7,2] [] [] t129226 = true := by
  decide +kernel
def t129225 : CertTree := (.conflictDup 0 3 7 10)
theorem t129225_ok : checkTreeNode 11 72 11 [1,4,10,8,3,0,0,6,7,2] [] [] t129225 = true := by
  decide +kernel
def t129224 : CertTree := (.dual 10000 [(3333,p 0x79a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t129224_ok : checkTreeNode 11 72 11 [1,4,0,8,3,0,0,6,7,2] [10] [] t129224 = true := by
  decide +kernel
def t129223 : CertTree := (.branch false t165826 [(2,t165827),(5,t165828)])
theorem t129223_ok : checkTreeNode 11 72 11 [1,4,0,9,3,0,7,6,8,2] [] [] t129223 = true := by
  dsimp only [t129223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165826_ok,t165827_ok,t165828_ok]
  decide +kernel
def t129222 : CertTree := (.conflictDup 3 5 8 10)
theorem t129222_ok : checkTreeNode 11 72 11 [1,4,0,9,3,8,7,6,10,2] [] [] t129222 = true := by
  decide +kernel
def t129221 : CertTree := (.conflictDup 0 3 5 7)
theorem t129221_ok : checkTreeNode 11 72 11 [1,4,10,9,3,8,7,6,0,2] [] [] t129221 = true := by
  decide +kernel
def t129220 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t129220_ok : checkTreeNode 11 72 11 [1,4,0,9,3,8,7,6,0,2] [10] [] t129220 = true := by
  decide +kernel
def t129219 : CertTree := (.conflictDup 4 6 8 10)
theorem t129219_ok : checkTreeNode 11 72 11 [1,4,0,8,3,9,7,6,10,2] [] [] t129219 = true := by
  decide +kernel
def t129218 : CertTree := (.conflictDup 1 4 5 8)
theorem t129218_ok : checkTreeNode 11 72 11 [1,4,10,8,3,9,7,6,0,2] [] [] t129218 = true := by
  decide +kernel
def t129217 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t129217_ok : checkTreeNode 11 72 11 [1,4,0,8,3,9,7,6,0,2] [10] [] t129217 = true := by
  decide +kernel
def t129216 : CertTree := (.branch false t165823 [(2,t165824),(8,t165825)])
theorem t129216_ok : checkTreeNode 11 72 11 [1,4,0,9,3,7,8,6,0,2] [] [] t129216 = true := by
  dsimp only [t129216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165823_ok,t165824_ok,t165825_ok]
  decide +kernel
def t129215 : CertTree := (.advance 3 5 t165822)
theorem t129215_ok : checkTreeNode 11 72 11 [1,4,0,8,3,7,9,6,0,2] [] [] t129215 = true := by
  dsimp only [t129215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165822_ok]
  decide +kernel
def t129214 : CertTree := (.advance 8 10 t165821)
theorem t129214_ok : checkTreeNode 11 72 11 [1,4,8,0,3,7,0,6,9,2] [] [] t129214 = true := by
  dsimp only [t129214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165821_ok]
  decide +kernel
def t129213 : CertTree := (.branch false t165818 [(3,t165819),(8,t165820)])
theorem t129213_ok : checkTreeNode 11 72 11 [1,4,8,0,3,7,9,6,0,2] [] [] t129213 = true := by
  dsimp only [t129213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165818_ok,t165819_ok,t165820_ok]
  decide +kernel
def t129212 : CertTree := (.advance 8 10 t165817)
theorem t129212_ok : checkTreeNode 11 72 11 [1,4,0,7,3,0,8,6,9,2] [] [] t129212 = true := by
  dsimp only [t129212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165817_ok]
  decide +kernel
def t129211 : CertTree := (.branch false t165814 [(2,t165815),(8,t165816)])
theorem t129211_ok : checkTreeNode 11 72 11 [1,4,0,7,3,9,8,6,0,2] [] [] t129211 = true := by
  dsimp only [t129211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165814_ok,t165815_ok,t165816_ok]
  decide +kernel
def t129210 : CertTree := (.advance 4 6 t165813)
theorem t129210_ok : checkTreeNode 11 72 11 [1,4,0,7,3,8,9,6,0,2] [] [] t129210 = true := by
  dsimp only [t129210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165813_ok]
  decide +kernel
def t129209 : CertTree := (.advance 1 3 t165812)
theorem t129209_ok : checkTreeNode 11 72 11 [1,4,7,0,3,0,9,6,8,2] [] [] t129209 = true := by
  dsimp only [t129209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165812_ok]
  decide +kernel
def t89689 : CertTree := (.branch false t129232 [(2,t129233),(3,t129234),(5,t129235)])
theorem t89689_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,8,6,7,2] [] [] t89689 = true := by
  dsimp only [t89689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129232_ok,t129233_ok,t129234_ok,t129235_ok]
  decide +kernel
def t89688 : CertTree := (.branch false t129228 [(2,t129229),(3,t129230),(6,t129231)])
theorem t89688_ok : checkTreeNode 11 72 10 [1,4,0,0,3,8,0,6,7,2] [] [] t89688 = true := by
  dsimp only [t89688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129228_ok,t129229_ok,t129230_ok,t129231_ok]
  decide +kernel
def t89687 : CertTree := (.branch false t129224 [(2,t129225),(5,t129226),(6,t129227)])
theorem t89687_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,0,6,7,2] [] [] t89687 = true := by
  dsimp only [t89687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129224_ok,t129225_ok,t129226_ok,t129227_ok]
  decide +kernel
def t89686 : CertTree := (.conflictDup 5 7 7 10)
theorem t89686_ok : checkTreeNode 11 72 10 [1,4,0,0,3,9,7,6,8,2] [] [] t89686 = true := by
  decide +kernel
def t89685 : CertTree := (.advance 8 10 t129223)
theorem t89685_ok : checkTreeNode 11 72 10 [1,4,0,9,3,0,7,6,8,2] [] [] t89685 = true := by
  dsimp only [t89685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129223_ok]
  decide +kernel
def t89684 : CertTree := (.conflictDup 0 3 7 9)
theorem t89684_ok : checkTreeNode 11 72 10 [1,4,9,0,3,0,7,6,8,2] [] [] t89684 = true := by
  decide +kernel
def t89683 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t89683_ok : checkTreeNode 11 72 10 [1,4,0,0,3,0,7,6,8,2] [9] [] t89683 = true := by
  decide +kernel
def t89682 : CertTree := (.conflictDup 4 6 8 10)
theorem t89682_ok : checkTreeNode 11 72 10 [1,4,0,0,3,8,7,6,9,2] [] [] t89682 = true := by
  decide +kernel
def t89681 : CertTree := (.branch false t129220 [(2,t129221),(8,t129222)])
theorem t89681_ok : checkTreeNode 11 72 10 [1,4,0,9,3,8,7,6,0,2] [] [] t89681 = true := by
  dsimp only [t89681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129220_ok,t129221_ok,t129222_ok]
  decide +kernel
def t89680 : CertTree := (.conflictDup 1 3 6 8)
theorem t89680_ok : checkTreeNode 11 72 10 [1,4,9,0,3,8,7,6,0,2] [] [] t89680 = true := by
  decide +kernel
def t89679 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t89679_ok : checkTreeNode 11 72 10 [1,4,0,0,3,8,7,6,0,2] [9] [] t89679 = true := by
  decide +kernel
def t89678 : CertTree := (.conflictDup 3 5 8 10)
theorem t89678_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,7,6,9,2] [] [] t89678 = true := by
  decide +kernel
def t89677 : CertTree := (.branch false t129217 [(2,t129218),(8,t129219)])
theorem t89677_ok : checkTreeNode 11 72 10 [1,4,0,8,3,9,7,6,0,2] [] [] t89677 = true := by
  dsimp only [t89677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129217_ok,t129218_ok,t129219_ok]
  decide +kernel
def t89676 : CertTree := (.conflictDup 1 3 6 8)
theorem t89676_ok : checkTreeNode 11 72 10 [1,4,9,8,3,0,7,6,0,2] [] [] t89676 = true := by
  decide +kernel
def t89675 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t89675_ok : checkTreeNode 11 72 10 [1,4,0,8,3,0,7,6,0,2] [9] [] t89675 = true := by
  decide +kernel
def t89674 : CertTree := (.conflictDup 5 7 7 9)
theorem t89674_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,8,6,9,2] [] [] t89674 = true := by
  decide +kernel
def t89673 : CertTree := (.advance 4 6 t129216)
theorem t89673_ok : checkTreeNode 11 72 10 [1,4,0,9,3,7,8,6,0,2] [] [] t89673 = true := by
  dsimp only [t89673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129216_ok]
  decide +kernel
def t89672 : CertTree := (.conflictDup 0 3 6 8)
theorem t89672_ok : checkTreeNode 11 72 10 [1,4,9,0,3,7,8,6,0,2] [] [] t89672 = true := by
  decide +kernel
def t89671 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t89671_ok : checkTreeNode 11 72 10 [1,4,0,0,3,7,8,6,0,2] [9] [] t89671 = true := by
  decide +kernel
def t89670 : CertTree := (.conflictDup 3 5 8 10)
theorem t89670_ok : checkTreeNode 11 72 10 [1,4,0,8,3,7,0,6,9,2] [] [] t89670 = true := by
  decide +kernel
def t89669 : CertTree := (.advance 4 6 t129215)
theorem t89669_ok : checkTreeNode 11 72 10 [1,4,0,8,3,7,9,6,0,2] [] [] t89669 = true := by
  dsimp only [t89669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129215_ok]
  decide +kernel
def t89668 : CertTree := (.dual 9998 [(789,p 0x2a525054839841ca),(1053,p 0x1529282239cc),(263,p 0x54a4a041ce)] [])
theorem t89668_ok : checkTreeNode 11 72 10 [1,4,9,8,3,7,0,6,0,2] [] [] t89668 = true := by
  decide +kernel
def t89667 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t89667_ok : checkTreeNode 11 72 10 [1,4,0,8,3,7,0,6,0,2] [9] [] t89667 = true := by
  decide +kernel
def t89666 : CertTree := (.advance 4 6 t129214)
theorem t89666_ok : checkTreeNode 11 72 10 [1,4,8,0,3,7,0,6,9,2] [] [] t89666 = true := by
  dsimp only [t89666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129214_ok]
  decide +kernel
def t89665 : CertTree := (.advance 4 6 t129213)
theorem t89665_ok : checkTreeNode 11 72 10 [1,4,8,0,3,7,9,6,0,2] [] [] t89665 = true := by
  dsimp only [t89665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129213_ok]
  decide +kernel
def t89664 : CertTree := (.conflictDup 1 3 3 5)
theorem t89664_ok : checkTreeNode 11 72 10 [1,4,8,9,3,7,0,6,0,2] [] [] t89664 = true := by
  decide +kernel
def t89663 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839468a41852082902),(264,p 0xa9494111ce6162106),(789,p 0x2a52504473982908),(263,p 0xa94940839c2908)] [])
theorem t89663_ok : checkTreeNode 11 72 10 [1,4,8,0,3,7,0,6,0,2] [9] [] t89663 = true := by
  decide +kernel
def t89662 : CertTree := (.advance 3 5 t129212)
theorem t89662_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,8,6,9,2] [] [] t89662 = true := by
  dsimp only [t89662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129212_ok]
  decide +kernel
def t89661 : CertTree := (.advance 3 5 t129211)
theorem t89661_ok : checkTreeNode 11 72 10 [1,4,0,7,3,9,8,6,0,2] [] [] t89661 = true := by
  dsimp only [t89661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129211_ok]
  decide +kernel
def t89660 : CertTree := (.conflictDup 0 3 6 8)
theorem t89660_ok : checkTreeNode 11 72 10 [1,4,9,7,3,0,8,6,0,2] [] [] t89660 = true := by
  decide +kernel
def t89659 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0xa4a4318c)] [])
theorem t89659_ok : checkTreeNode 11 72 10 [1,4,0,7,3,0,8,6,0,2] [9] [] t89659 = true := by
  decide +kernel
def t89658 : CertTree := (.conflictDup 4 6 8 10)
theorem t89658_ok : checkTreeNode 11 72 10 [1,4,0,7,3,8,0,6,9,2] [] [] t89658 = true := by
  decide +kernel
def t89657 : CertTree := (.advance 3 5 t129210)
theorem t89657_ok : checkTreeNode 11 72 10 [1,4,0,7,3,8,9,6,0,2] [] [] t89657 = true := by
  dsimp only [t89657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129210_ok]
  decide +kernel
def t89656 : CertTree := (.dual 9999 [(1176,p 0x2a525054839839ca),(589,p 0x1529282239cc)] [])
theorem t89656_ok : checkTreeNode 11 72 10 [1,4,9,7,3,8,0,6,0,2] [] [] t89656 = true := by
  decide +kernel
def t89655 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t89655_ok : checkTreeNode 11 72 10 [1,4,0,7,3,8,0,6,0,2] [9] [] t89655 = true := by
  decide +kernel
def t89654 : CertTree := (.advance 8 10 t129209)
theorem t89654_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,9,6,8,2] [] [] t89654 = true := by
  dsimp only [t89654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129209_ok]
  decide +kernel
def t89653 : CertTree := (.conflictDup 0 3 4 6)
theorem t89653_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,0,6,8,2] [] [] t89653 = true := by
  decide +kernel
def t89652 : CertTree := (.conflictDup 2 4 7 10)
theorem t89652_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,0,6,8,2] [] [] t89652 = true := by
  decide +kernel
def t89651 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t89651_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,0,6,8,2] [9] [] t89651 = true := by
  decide +kernel
def t89650 : CertTree := (.conflictDup 1 3 8 10)
theorem t89650_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,8,6,9,2] [] [] t89650 = true := by
  decide +kernel
def t89649 : CertTree := (.conflictDup 0 3 4 6)
theorem t89649_ok : checkTreeNode 11 72 10 [1,4,7,0,3,9,8,6,0,2] [] [] t89649 = true := by
  decide +kernel
def t89648 : CertTree := (.conflictDup 0 3 3 5)
theorem t89648_ok : checkTreeNode 11 72 10 [1,4,7,9,3,0,8,6,0,2] [] [] t89648 = true := by
  decide +kernel
def t89647 : CertTree := (.dual 10001 [(667,p 0x54a4a0524e44831468a41852082902),(666,p 0x2a525025271e398a2c520c2904),(1334,p 0x29291a318a)] [])
theorem t89647_ok : checkTreeNode 11 72 10 [1,4,7,0,3,0,8,6,0,2] [9] [] t89647 = true := by
  decide +kernel
def t53957 : CertTree := (.advance 8 10 t89689)
theorem t53957_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,8,6,7,2] [] [] t53957 = true := by
  dsimp only [t53957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89689_ok]
  decide +kernel
def t53956 : CertTree := (.advance 8 10 t89688)
theorem t53956_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,0,6,7,2] [] [] t53956 = true := by
  dsimp only [t53956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89688_ok]
  decide +kernel
def t53955 : CertTree := (.advance 8 10 t89687)
theorem t53955_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,0,6,7,2] [] [] t53955 = true := by
  dsimp only [t53955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89687_ok]
  decide +kernel
def t53954 : CertTree := (.conflictDup 0 3 7 9)
theorem t53954_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,0,6,7,2] [] [] t53954 = true := by
  decide +kernel
def t53953 : CertTree := (.dual 5 [(1,p 0x1e68c628b1c318818c2),(1,p 0x3cd18c51618c6),(1,p 0xf18c61218c6)] [])
theorem t53953_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,0,6,7,2] [8] [] t53953 = true := by
  decide +kernel
def t53952 : CertTree := (.branch false t89683 [(2,t89684),(3,t89685),(5,t89686)])
theorem t53952_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,7,6,8,2] [] [] t53952 = true := by
  dsimp only [t53952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89683_ok,t89684_ok,t89685_ok,t89686_ok]
  decide +kernel
def t53951 : CertTree := (.branch false t89679 [(2,t89680),(3,t89681),(8,t89682)])
theorem t53951_ok : checkTreeNode 11 72 9 [1,4,0,0,3,8,7,6,0,2] [] [] t53951 = true := by
  dsimp only [t53951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89679_ok,t89680_ok,t89681_ok,t89682_ok]
  decide +kernel
def t53950 : CertTree := (.branch false t89675 [(2,t89676),(5,t89677),(8,t89678)])
theorem t53950_ok : checkTreeNode 11 72 9 [1,4,0,8,3,0,7,6,0,2] [] [] t53950 = true := by
  dsimp only [t53950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89675_ok,t89676_ok,t89677_ok,t89678_ok]
  decide +kernel
def t53949 : CertTree := (.conflictDup 0 3 6 8)
theorem t53949_ok : checkTreeNode 11 72 9 [1,4,8,0,3,0,7,6,0,2] [] [] t53949 = true := by
  decide +kernel
def t53948 : CertTree := (.dual 10002 [(741,p 0xa94940a49c990628f2c518828c2),(1111,p 0x54a4a078c628b1c318818c2),(370,p 0x94a42108)] [])
theorem t53948_ok : checkTreeNode 11 72 9 [1,4,0,0,3,0,7,6,0,2] [8] [] t53948 = true := by
  decide +kernel
def t53947 : CertTree := (.conflictDup 4 6 8 10)
theorem t53947_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,0,6,8,2] [] [] t53947 = true := by
  decide +kernel
def t53946 : CertTree := (.branch false t89671 [(2,t89672),(3,t89673),(8,t89674)])
theorem t53946_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,8,6,0,2] [] [] t53946 = true := by
  dsimp only [t53946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89671_ok,t89672_ok,t89673_ok,t89674_ok]
  decide +kernel
def t53945 : CertTree := (.branch false t89667 [(2,t89668),(6,t89669),(8,t89670)])
theorem t53945_ok : checkTreeNode 11 72 9 [1,4,0,8,3,7,0,6,0,2] [] [] t53945 = true := by
  dsimp only [t53945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89667_ok,t89668_ok,t89669_ok,t89670_ok]
  decide +kernel
def t53944 : CertTree := (.branch false t89663 [(3,t89664),(6,t89665),(8,t89666)])
theorem t53944_ok : checkTreeNode 11 72 9 [1,4,8,0,3,7,0,6,0,2] [] [] t53944 = true := by
  dsimp only [t53944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89663_ok,t89664_ok,t89665_ok,t89666_ok]
  decide +kernel
def t53943 : CertTree := (.dual 4 [(1,p 0xa9494111ce60e728d24318818c2)] [])
theorem t53943_ok : checkTreeNode 11 72 9 [1,4,0,0,3,7,0,6,0,2] [8] [] t53943 = true := by
  decide +kernel
def t53942 : CertTree := (.conflictDup 3 5 8 10)
theorem t53942_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,0,6,8,2] [] [] t53942 = true := by
  decide +kernel
def t53941 : CertTree := (.branch false t89659 [(2,t89660),(5,t89661),(8,t89662)])
theorem t53941_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,8,6,0,2] [] [] t53941 = true := by
  dsimp only [t53941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89659_ok,t89660_ok,t89661_ok,t89662_ok]
  decide +kernel
def t53940 : CertTree := (.branch false t89655 [(2,t89656),(6,t89657),(8,t89658)])
theorem t53940_ok : checkTreeNode 11 72 9 [1,4,0,7,3,8,0,6,0,2] [] [] t53940 = true := by
  dsimp only [t53940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89655_ok,t89656_ok,t89657_ok,t89658_ok]
  decide +kernel
def t53939 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t53939_ok : checkTreeNode 11 72 9 [1,4,8,7,3,0,0,6,0,2] [] [] t53939 = true := by
  decide +kernel
def t53938 : CertTree := (.dual 10003 [(526,p 0xa949415448314398834518828c2),(527,p 0xa94941344731431882c518828c2),(2105,p 0x29291e318c)] [])
theorem t53938_ok : checkTreeNode 11 72 9 [1,4,0,7,3,0,0,6,0,2] [8] [] t53938 = true := by
  decide +kernel
def t53937 : CertTree := (.branch false t89651 [(3,t89652),(5,t89653),(6,t89654)])
theorem t53937_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,0,6,8,2] [] [] t53937 = true := by
  dsimp only [t53937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89651_ok,t89652_ok,t89653_ok,t89654_ok]
  decide +kernel
def t53936 : CertTree := (.branch false t89647 [(3,t89648),(5,t89649),(8,t89650)])
theorem t53936_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,8,6,0,2] [] [] t53936 = true := by
  dsimp only [t53936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89647_ok,t89648_ok,t89649_ok,t89650_ok]
  decide +kernel
def t53935 : CertTree := (.conflictDup 1 3 4 6)
theorem t53935_ok : checkTreeNode 11 72 9 [1,4,7,0,3,8,0,6,0,2] [] [] t53935 = true := by
  decide +kernel
def t53934 : CertTree := (.conflictDup 1 3 3 5)
theorem t53934_ok : checkTreeNode 11 72 9 [1,4,7,8,3,0,0,6,0,2] [] [] t53934 = true := by
  decide +kernel
def t53933 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t53933_ok : checkTreeNode 11 72 9 [1,4,7,0,3,0,0,6,0,2] [8] [] t53933 = true := by
  decide +kernel
def t27691 : CertTree := (.branch false t53953 [(2,t53954),(3,t53955),(5,t53956),(6,t53957)])
theorem t27691_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,6,7,2] [] [] t27691 = true := by
  dsimp only [t27691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53953_ok,t53954_ok,t53955_ok,t53956_ok,t53957_ok]
  decide +kernel
def t27690 : CertTree := (.branch false t53948 [(2,t53949),(3,t53950),(5,t53951),(8,t53952)])
theorem t27690_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,7,6,0,2] [] [] t27690 = true := by
  dsimp only [t27690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53948_ok,t53949_ok,t53950_ok,t53951_ok,t53952_ok]
  decide +kernel
def t27689 : CertTree := (.branch false t53943 [(2,t53944),(3,t53945),(6,t53946),(8,t53947)])
theorem t27689_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,0,6,0,2] [] [] t27689 = true := by
  dsimp only [t27689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53943_ok,t53944_ok,t53945_ok,t53946_ok,t53947_ok]
  decide +kernel
def t27688 : CertTree := (.branch false t53938 [(2,t53939),(5,t53940),(6,t53941),(8,t53942)])
theorem t27688_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,0,6,0,2] [] [] t27688 = true := by
  dsimp only [t27688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53938_ok,t53939_ok,t53940_ok,t53941_ok,t53942_ok]
  decide +kernel
def t27687 : CertTree := (.branch false t53933 [(3,t53934),(5,t53935),(6,t53936),(8,t53937)])
theorem t27687_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,0,6,0,2] [] [] t27687 = true := by
  dsimp only [t27687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53933_ok,t53934_ok,t53935_ok,t53936_ok,t53937_ok]
  decide +kernel
def t27686 : CertTree := (.dual 10001 [(625,p 0x1529282a890628f2c518828c2),(417,p 0x1529282278c628d1c318818c2),(833,p 0x1529282278c628b1c318818c2),(208,p 0x1529282268c628b1c318818c2),(209,p 0x14948f3463142908)] [])
theorem t27686_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,6,0,2] [7] [] t27686 = true := by
  decide +kernel
def t11427 : CertTree := (.branch false t27686 [(2,t27687),(3,t27688),(5,t27689),(6,t27690),(8,t27691)])
theorem t11427_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,0,6,0,2] [] [] t11427 = true := by
  dsimp only [t11427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27686_ok,t27687_ok,t27688_ok,t27689_ok,t27690_ok,t27691_ok]
  decide +kernel
end Pure11L72
