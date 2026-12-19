import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230011 : CertTree := (.conflictDup 0 4 7 10)
theorem t230011_ok : checkTreeNode 11 72 18 [1,3,12,10,8,5,6,17,7,2] [14] [] t230011 = true := by
  decide +kernel
def t230010 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230010_ok : checkTreeNode 11 72 18 [1,3,12,10,8,5,6,0,7,2] [17,14] [] t230010 = true := by
  decide +kernel
def t230009 : CertTree := (.conflictDup 3 7 7 10)
theorem t230009_ok : checkTreeNode 11 72 18 [1,3,12,7,6,5,9,17,8,2] [] [] t230009 = true := by
  decide +kernel
def t230008 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t230008_ok : checkTreeNode 11 72 18 [1,3,12,7,6,5,9,0,8,2] [17] [] t230008 = true := by
  decide +kernel
def t229034 : CertTree := (.branch false t230010 [(7,t230011)])
theorem t229034_ok : checkTreeNode 11 72 17 [1,3,12,10,8,5,6,0,7,2] [14] [] t229034 = true := by
  dsimp only [t229034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230010_ok,t230011_ok]
  decide +kernel
def t229033 : CertTree := (.conflictDup 3 6 7 10)
theorem t229033_ok : checkTreeNode 11 72 17 [1,3,10,8,12,5,6,16,7,2] [15] [] t229033 = true := by
  decide +kernel
def t229032 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229032_ok : checkTreeNode 11 72 17 [1,3,10,8,12,5,6,0,7,2] [16,15] [] t229032 = true := by
  decide +kernel
def t229031 : CertTree := (.conflictDup 2 6 6 10)
theorem t229031_ok : checkTreeNode 11 72 17 [1,3,10,12,6,5,16,8,7,2] [] [] t229031 = true := by
  decide +kernel
def t229030 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t229030_ok : checkTreeNode 11 72 17 [1,3,10,12,6,5,0,8,7,2] [16] [] t229030 = true := by
  decide +kernel
def t229029 : CertTree := (.conflictDup 0 3 7 9)
theorem t229029_ok : checkTreeNode 11 72 17 [1,3,16,8,6,5,10,13,7,2] [12] [] t229029 = true := by
  decide +kernel
def t229028 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229028_ok : checkTreeNode 11 72 17 [1,3,0,8,6,5,10,13,7,2] [16,12] [] t229028 = true := by
  decide +kernel
def t229027 : CertTree := (.conflictDup 2 5 6 10)
theorem t229027_ok : checkTreeNode 11 72 17 [1,3,9,16,6,5,14,7,8,2] [] [] t229027 = true := by
  decide +kernel
def t229026 : CertTree := (.dual 1 [] [])
theorem t229026_ok : checkTreeNode 11 72 17 [1,3,9,0,6,5,14,7,8,2] [16] [] t229026 = true := by
  decide +kernel
def t229025 : CertTree := (.conflictDup 0 5 6 10)
theorem t229025_ok : checkTreeNode 11 72 17 [1,3,9,14,6,5,16,7,8,2] [] [] t229025 = true := by
  decide +kernel
def t229024 : CertTree := (.dual 1 [] [])
theorem t229024_ok : checkTreeNode 11 72 17 [1,3,9,14,6,5,0,7,8,2] [16] [] t229024 = true := by
  decide +kernel
def t229023 : CertTree := (.conflictDup 2 5 6 10)
theorem t229023_ok : checkTreeNode 11 72 17 [1,3,16,9,6,5,7,14,8,2] [13] [] t229023 = true := by
  decide +kernel
def t229022 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229022_ok : checkTreeNode 11 72 17 [1,3,0,9,6,5,7,14,8,2] [16,13] [] t229022 = true := by
  decide +kernel
def t229021 : CertTree := (.branch false t230008 [(7,t230009)])
theorem t229021_ok : checkTreeNode 11 72 17 [1,3,12,7,6,5,9,0,8,2] [] [] t229021 = true := by
  dsimp only [t229021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230008_ok,t230009_ok]
  decide +kernel
def t226817 : CertTree := (.advance 0 3 t229034)
theorem t226817_ok : checkTreeNode 11 72 16 [1,3,12,10,8,5,6,0,7,2] [14] [] t226817 = true := by
  dsimp only [t226817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229034_ok]
  decide +kernel
def t226816 : CertTree := (.conflictDup 0 4 7 9)
theorem t226816_ok : checkTreeNode 11 72 16 [1,3,10,8,12,5,6,15,7,2] [] [] t226816 = true := by
  decide +kernel
def t226815 : CertTree := (.branch false t229032 [(7,t229033)])
theorem t226815_ok : checkTreeNode 11 72 16 [1,3,10,8,12,5,6,0,7,2] [15] [] t226815 = true := by
  dsimp only [t226815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229032_ok,t229033_ok]
  decide +kernel
def t226814 : CertTree := (.conflictDup 2 4 7 10)
theorem t226814_ok : checkTreeNode 11 72 16 [1,3,15,9,7,5,6,14,8,2] [13] [] t226814 = true := by
  decide +kernel
def t226813 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226813_ok : checkTreeNode 11 72 16 [1,3,0,9,7,5,6,14,8,2] [15,13] [] t226813 = true := by
  decide +kernel
def t226812 : CertTree := (.branch false t229030 [(6,t229031)])
theorem t226812_ok : checkTreeNode 11 72 16 [1,3,10,12,6,5,0,8,7,2] [] [] t226812 = true := by
  dsimp only [t226812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229030_ok,t229031_ok]
  decide +kernel
def t226811 : CertTree := (.conflictDup 2 4 7 10)
theorem t226811_ok : checkTreeNode 11 72 16 [1,3,14,10,6,5,8,15,7,2] [12] [] t226811 = true := by
  decide +kernel
def t226810 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226810_ok : checkTreeNode 11 72 16 [1,3,14,10,6,5,8,0,7,2] [15,12] [] t226810 = true := by
  decide +kernel
def t226809 : CertTree := (.branch false t229028 [(2,t229029)])
theorem t226809_ok : checkTreeNode 11 72 16 [1,3,0,8,6,5,10,13,7,2] [12] [] t226809 = true := by
  dsimp only [t226809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229028_ok,t229029_ok]
  decide +kernel
def t226808 : CertTree := (.branch false t229026 [(3,t229027)])
theorem t226808_ok : checkTreeNode 11 72 16 [1,3,9,0,6,5,14,7,8,2] [] [] t226808 = true := by
  dsimp only [t226808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229026_ok,t229027_ok]
  decide +kernel
def t226807 : CertTree := (.branch false t229024 [(6,t229025)])
theorem t226807_ok : checkTreeNode 11 72 16 [1,3,9,14,6,5,0,7,8,2] [] [] t226807 = true := by
  dsimp only [t226807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229024_ok,t229025_ok]
  decide +kernel
def t226806 : CertTree := (.branch false t229022 [(2,t229023)])
theorem t226806_ok : checkTreeNode 11 72 16 [1,3,0,9,6,5,7,14,8,2] [13] [] t226806 = true := by
  dsimp only [t226806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229022_ok,t229023_ok]
  decide +kernel
def t226805 : CertTree := (.advance 0 3 t229021)
theorem t226805_ok : checkTreeNode 11 72 16 [1,3,12,7,6,5,9,0,8,2] [] [] t226805 = true := by
  dsimp only [t226805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229021_ok]
  decide +kernel
def t222536 : CertTree := (.conflictDup 3 6 7 10)
theorem t222536_ok : checkTreeNode 11 72 15 [1,3,12,10,8,5,6,14,7,2] [] [] t222536 = true := by
  decide +kernel
def t222535 : CertTree := (.advance 1 3 t226817)
theorem t222535_ok : checkTreeNode 11 72 15 [1,3,12,10,8,5,6,0,7,2] [14] [] t222535 = true := by
  dsimp only [t222535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226817_ok]
  decide +kernel
def t222534 : CertTree := (.conflictDup 3 6 7 10)
theorem t222534_ok : checkTreeNode 11 72 15 [1,3,0,10,8,5,6,14,7,2] [12] [] t222534 = true := by
  decide +kernel
def t222533 : CertTree := (.conflictDup 0 3 3 5)
theorem t222533_ok : checkTreeNode 11 72 15 [1,3,14,10,8,5,6,0,7,2] [12] [] t222533 = true := by
  decide +kernel
def t222532 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222532_ok : checkTreeNode 11 72 15 [1,3,0,10,8,5,6,0,7,2] [14,12] [] t222532 = true := by
  decide +kernel
def t222531 : CertTree := (.conflictDup 2 4 7 10)
theorem t222531_ok : checkTreeNode 11 72 15 [1,3,14,8,10,5,6,13,7,2] [12] [] t222531 = true := by
  decide +kernel
def t222530 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222530_ok : checkTreeNode 11 72 15 [1,3,0,8,10,5,6,13,7,2] [14,12] [] t222530 = true := by
  decide +kernel
def t222529 : CertTree := (.branch false t226815 [(7,t226816)])
theorem t222529_ok : checkTreeNode 11 72 15 [1,3,10,8,12,5,6,0,7,2] [] [] t222529 = true := by
  dsimp only [t222529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226815_ok,t226816_ok]
  decide +kernel
def t222528 : CertTree := (.branch false t226813 [(2,t226814)])
theorem t222528_ok : checkTreeNode 11 72 15 [1,3,0,9,7,5,6,14,8,2] [13] [] t222528 = true := by
  dsimp only [t222528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226813_ok,t226814_ok]
  decide +kernel
def t222527 : CertTree := (.conflictDup 0 3 4 7)
theorem t222527_ok : checkTreeNode 11 72 15 [1,3,14,9,7,5,6,0,8,2] [13] [] t222527 = true := by
  decide +kernel
def t222526 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222526_ok : checkTreeNode 11 72 15 [1,3,0,9,7,5,6,0,8,2] [14,13] [] t222526 = true := by
  decide +kernel
def t222525 : CertTree := (.conflictDup 0 4 6 8)
theorem t222525_ok : checkTreeNode 11 72 15 [1,3,9,7,0,5,6,14,8,2] [] [] t222525 = true := by
  decide +kernel
def t222524 : CertTree := (.conflictDup 1 4 4 6)
theorem t222524_ok : checkTreeNode 11 72 15 [1,3,9,7,14,5,6,0,8,2] [] [] t222524 = true := by
  decide +kernel
def t222523 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t222523_ok : checkTreeNode 11 72 15 [1,3,9,7,0,5,6,0,8,2] [14] [] t222523 = true := by
  decide +kernel
def t222522 : CertTree := (.conflictDup 4 7 7 10)
theorem t222522_ok : checkTreeNode 11 72 15 [1,3,12,7,13,5,6,14,8,2] [9] [] t222522 = true := by
  decide +kernel
def t222521 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222521_ok : checkTreeNode 11 72 15 [1,3,12,7,13,5,6,0,8,2] [14,9] [] t222521 = true := by
  decide +kernel
def t222520 : CertTree := (.advance 7 9 t226812)
theorem t222520_ok : checkTreeNode 11 72 15 [1,3,10,12,6,5,0,8,7,2] [] [] t222520 = true := by
  dsimp only [t222520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226812_ok]
  decide +kernel
def t222519 : CertTree := (.conflictDup 3 6 7 9)
theorem t222519_ok : checkTreeNode 11 72 15 [1,3,0,10,6,5,8,14,7,2] [12] [] t222519 = true := by
  decide +kernel
def t222518 : CertTree := (.branch false t226810 [(7,t226811)])
theorem t222518_ok : checkTreeNode 11 72 15 [1,3,14,10,6,5,8,0,7,2] [12] [] t222518 = true := by
  dsimp only [t222518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226810_ok,t226811_ok]
  decide +kernel
def t222517 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222517_ok : checkTreeNode 11 72 15 [1,3,0,10,6,5,8,0,7,2] [14,12] [] t222517 = true := by
  decide +kernel
def t222516 : CertTree := (.advance 5 7 t226809)
theorem t222516_ok : checkTreeNode 11 72 15 [1,3,0,8,6,5,10,13,7,2] [12] [] t222516 = true := by
  dsimp only [t222516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226809_ok]
  decide +kernel
def t222515 : CertTree := (.advance 7 9 t226808)
theorem t222515_ok : checkTreeNode 11 72 15 [1,3,9,0,6,5,14,7,8,2] [] [] t222515 = true := by
  dsimp only [t222515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226808_ok]
  decide +kernel
def t222514 : CertTree := (.advance 7 9 t226807)
theorem t222514_ok : checkTreeNode 11 72 15 [1,3,9,14,6,5,0,7,8,2] [] [] t222514 = true := by
  dsimp only [t222514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226807_ok]
  decide +kernel
def t222513 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222513_ok : checkTreeNode 11 72 15 [1,3,9,0,6,5,0,7,8,2] [14] [] t222513 = true := by
  decide +kernel
def t222512 : CertTree := (.conflictDup 2 4 7 9)
theorem t222512_ok : checkTreeNode 11 72 15 [1,3,13,9,6,5,7,14,8,2] [] [] t222512 = true := by
  decide +kernel
def t222511 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t222511_ok : checkTreeNode 11 72 15 [1,3,13,9,6,5,7,0,8,2] [14] [] t222511 = true := by
  decide +kernel
def t222510 : CertTree := (.advance 3 5 t226806)
theorem t222510_ok : checkTreeNode 11 72 15 [1,3,0,9,6,5,7,14,8,2] [13] [] t222510 = true := by
  dsimp only [t222510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226806_ok]
  decide +kernel
def t222509 : CertTree := (.conflictDup 0 3 4 7)
theorem t222509_ok : checkTreeNode 11 72 15 [1,3,14,9,6,5,7,0,8,2] [13] [] t222509 = true := by
  decide +kernel
def t222508 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t222508_ok : checkTreeNode 11 72 15 [1,3,0,9,6,5,7,0,8,2] [14,13] [] t222508 = true := by
  decide +kernel
def t222507 : CertTree := (.conflictDup 5 7 7 10)
theorem t222507_ok : checkTreeNode 11 72 15 [1,3,0,7,6,5,14,9,8,2] [12] [] t222507 = true := by
  decide +kernel
def t222506 : CertTree := (.conflictDup 1 3 7 9)
theorem t222506_ok : checkTreeNode 11 72 15 [1,3,14,7,6,5,0,9,8,2] [12] [] t222506 = true := by
  decide +kernel
def t222505 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t222505_ok : checkTreeNode 11 72 15 [1,3,0,7,6,5,0,9,8,2] [14,12] [] t222505 = true := by
  decide +kernel
def t222504 : CertTree := (.advance 1 3 t226805)
theorem t222504_ok : checkTreeNode 11 72 15 [1,3,12,7,6,5,9,0,8,2] [] [] t222504 = true := by
  dsimp only [t222504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226805_ok]
  decide +kernel
def t212524 : CertTree := (.branch false t222535 [(7,t222536)])
theorem t212524_ok : checkTreeNode 11 72 14 [1,3,12,10,8,5,6,0,7,2] [] [] t212524 = true := by
  dsimp only [t212524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222535_ok,t222536_ok]
  decide +kernel
def t212523 : CertTree := (.branch false t222532 [(2,t222533),(7,t222534)])
theorem t212523_ok : checkTreeNode 11 72 14 [1,3,0,10,8,5,6,0,7,2] [12] [] t212523 = true := by
  dsimp only [t212523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222532_ok,t222533_ok,t222534_ok]
  decide +kernel
def t212522 : CertTree := (.branch false t222530 [(2,t222531)])
theorem t212522_ok : checkTreeNode 11 72 14 [1,3,0,8,10,5,6,13,7,2] [12] [] t212522 = true := by
  dsimp only [t212522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222530_ok,t222531_ok]
  decide +kernel
def t212521 : CertTree := (.conflictDup 2 4 4 7)
theorem t212521_ok : checkTreeNode 11 72 14 [1,3,13,8,10,5,6,0,7,2] [12] [] t212521 = true := by
  decide +kernel
def t212520 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212520_ok : checkTreeNode 11 72 14 [1,3,0,8,10,5,6,0,7,2] [13,12] [] t212520 = true := by
  decide +kernel
def t212519 : CertTree := (.advance 0 3 t222529)
theorem t212519_ok : checkTreeNode 11 72 14 [1,3,10,8,12,5,6,0,7,2] [] [] t212519 = true := by
  dsimp only [t212519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222529_ok]
  decide +kernel
def t212518 : CertTree := (.conflictDup 3 5 7 10)
theorem t212518_ok : checkTreeNode 11 72 14 [1,3,0,8,13,5,6,12,7,2] [10] [] t212518 = true := by
  decide +kernel
def t212517 : CertTree := (.conflictDup 2 4 7 10)
theorem t212517_ok : checkTreeNode 11 72 14 [1,3,13,8,0,5,6,12,7,2] [10] [] t212517 = true := by
  decide +kernel
def t212516 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t212516_ok : checkTreeNode 11 72 14 [1,3,0,8,0,5,6,12,7,2] [13,10] [] t212516 = true := by
  decide +kernel
def t212515 : CertTree := (.conflictDup 3 5 7 9)
theorem t212515_ok : checkTreeNode 11 72 14 [1,3,0,8,12,5,6,13,7,2] [10] [] t212515 = true := by
  decide +kernel
def t212514 : CertTree := (.conflictDup 0 3 4 6)
theorem t212514_ok : checkTreeNode 11 72 14 [1,3,13,8,12,5,6,0,7,2] [10] [] t212514 = true := by
  decide +kernel
def t212513 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212513_ok : checkTreeNode 11 72 14 [1,3,0,8,12,5,6,0,7,2] [13,10] [] t212513 = true := by
  decide +kernel
def t212512 : CertTree := (.conflictDup 2 4 7 9)
theorem t212512_ok : checkTreeNode 11 72 14 [1,3,12,8,0,5,6,13,7,2] [10] [] t212512 = true := by
  decide +kernel
def t212511 : CertTree := (.conflictDup 0 4 4 7)
theorem t212511_ok : checkTreeNode 11 72 14 [1,3,12,8,13,5,6,0,7,2] [10] [] t212511 = true := by
  decide +kernel
def t212510 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212510_ok : checkTreeNode 11 72 14 [1,3,12,8,0,5,6,0,7,2] [13,10] [] t212510 = true := by
  decide +kernel
def t212509 : CertTree := (.conflictDup 3 6 6 10)
theorem t212509_ok : checkTreeNode 11 72 14 [1,3,0,13,7,5,6,9,8,2] [] [] t212509 = true := by
  decide +kernel
def t212508 : CertTree := (.conflictDup 0 3 7 9)
theorem t212508_ok : checkTreeNode 11 72 14 [1,3,13,0,7,5,6,9,8,2] [] [] t212508 = true := by
  decide +kernel
def t212507 : CertTree := (.dual 2 [(1,p 0x48e18c4)] [])
theorem t212507_ok : checkTreeNode 11 72 14 [1,3,0,0,7,5,6,9,8,2] [13] [] t212507 = true := by
  decide +kernel
def t212506 : CertTree := (.conflictDup 3 6 7 9)
theorem t212506_ok : checkTreeNode 11 72 14 [1,3,0,9,7,5,6,13,8,2] [] [] t212506 = true := by
  decide +kernel
def t212505 : CertTree := (.conflictDup 1 3 3 5)
theorem t212505_ok : checkTreeNode 11 72 14 [1,3,13,9,7,5,6,0,8,2] [] [] t212505 = true := by
  decide +kernel
def t212504 : CertTree := (.branch false t222526 [(2,t222527),(7,t222528)])
theorem t212504_ok : checkTreeNode 11 72 14 [1,3,0,9,7,5,6,0,8,2] [13] [] t212504 = true := by
  dsimp only [t212504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222526_ok,t222527_ok,t222528_ok]
  decide +kernel
def t212503 : CertTree := (.conflictDup 3 6 7 9)
theorem t212503_ok : checkTreeNode 11 72 14 [1,3,0,7,9,5,6,13,8,2] [12] [] t212503 = true := by
  decide +kernel
def t212502 : CertTree := (.conflictDup 2 4 4 7)
theorem t212502_ok : checkTreeNode 11 72 14 [1,3,13,7,9,5,6,0,8,2] [12] [] t212502 = true := by
  decide +kernel
def t212501 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212501_ok : checkTreeNode 11 72 14 [1,3,0,7,9,5,6,0,8,2] [13,12] [] t212501 = true := by
  decide +kernel
def t212500 : CertTree := (.branch false t222523 [(4,t222524),(7,t222525)])
theorem t212500_ok : checkTreeNode 11 72 14 [1,3,9,7,0,5,6,0,8,2] [] [] t212500 = true := by
  dsimp only [t212500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222523_ok,t222524_ok,t222525_ok]
  decide +kernel
def t212499 : CertTree := (.conflictDup 4 7 7 10)
theorem t212499_ok : checkTreeNode 11 72 14 [1,3,0,7,12,5,6,13,8,2] [9] [] t212499 = true := by
  decide +kernel
def t212498 : CertTree := (.conflictDup 1 4 4 7)
theorem t212498_ok : checkTreeNode 11 72 14 [1,3,13,7,12,5,6,0,8,2] [9] [] t212498 = true := by
  decide +kernel
def t212497 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212497_ok : checkTreeNode 11 72 14 [1,3,0,7,12,5,6,0,8,2] [13,9] [] t212497 = true := by
  decide +kernel
def t212496 : CertTree := (.conflictDup 0 4 7 10)
theorem t212496_ok : checkTreeNode 11 72 14 [1,3,12,7,0,5,6,13,8,2] [9] [] t212496 = true := by
  decide +kernel
def t212495 : CertTree := (.branch false t222521 [(7,t222522)])
theorem t212495_ok : checkTreeNode 11 72 14 [1,3,12,7,13,5,6,0,8,2] [9] [] t212495 = true := by
  dsimp only [t212495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222521_ok,t222522_ok]
  decide +kernel
def t212494 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212494_ok : checkTreeNode 11 72 14 [1,3,12,7,0,5,6,0,8,2] [13,9] [] t212494 = true := by
  decide +kernel
def t212493 : CertTree := (.conflictDup 3 6 6 8)
theorem t212493_ok : checkTreeNode 11 72 14 [1,3,0,10,6,5,13,8,7,2] [12] [] t212493 = true := by
  decide +kernel
def t212492 : CertTree := (.conflictDup 0 3 7 10)
theorem t212492_ok : checkTreeNode 11 72 14 [1,3,13,10,6,5,0,8,7,2] [12] [] t212492 = true := by
  decide +kernel
def t212491 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t212491_ok : checkTreeNode 11 72 14 [1,3,0,10,6,5,0,8,7,2] [13,12] [] t212491 = true := by
  decide +kernel
def t212490 : CertTree := (.advance 0 3 t222520)
theorem t212490_ok : checkTreeNode 11 72 14 [1,3,10,12,6,5,0,8,7,2] [] [] t212490 = true := by
  dsimp only [t212490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222520_ok]
  decide +kernel
def t212489 : CertTree := (.branch false t222517 [(2,t222518),(7,t222519)])
theorem t212489_ok : checkTreeNode 11 72 14 [1,3,0,10,6,5,8,0,7,2] [12] [] t212489 = true := by
  dsimp only [t212489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222517_ok,t222518_ok,t222519_ok]
  decide +kernel
def t212488 : CertTree := (.advance 3 5 t222516)
theorem t212488_ok : checkTreeNode 11 72 14 [1,3,0,8,6,5,10,13,7,2] [12] [] t212488 = true := by
  dsimp only [t212488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222516_ok]
  decide +kernel
def t212487 : CertTree := (.conflictDup 2 4 4 7)
theorem t212487_ok : checkTreeNode 11 72 14 [1,3,13,8,6,5,10,0,7,2] [12] [] t212487 = true := by
  decide +kernel
def t212486 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212486_ok : checkTreeNode 11 72 14 [1,3,0,8,6,5,10,0,7,2] [13,12] [] t212486 = true := by
  decide +kernel
def t212485 : CertTree := (.conflictDup 0 3 7 10)
theorem t212485_ok : checkTreeNode 11 72 14 [1,3,13,12,6,5,9,7,8,2] [] [] t212485 = true := by
  decide +kernel
def t212484 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t212484_ok : checkTreeNode 11 72 14 [1,3,0,12,6,5,9,7,8,2] [13] [] t212484 = true := by
  decide +kernel
def t212483 : CertTree := (.branch false t222513 [(3,t222514),(6,t222515)])
theorem t212483_ok : checkTreeNode 11 72 14 [1,3,9,0,6,5,0,7,8,2] [] [] t212483 = true := by
  dsimp only [t212483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222513_ok,t222514_ok,t222515_ok]
  decide +kernel
def t212482 : CertTree := (.conflictDup 3 5 7 10)
theorem t212482_ok : checkTreeNode 11 72 14 [1,3,0,13,6,5,7,9,8,2] [] [] t212482 = true := by
  decide +kernel
def t212481 : CertTree := (.conflictDup 0 3 7 9)
theorem t212481_ok : checkTreeNode 11 72 14 [1,3,13,0,6,5,7,9,8,2] [] [] t212481 = true := by
  decide +kernel
def t212480 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t212480_ok : checkTreeNode 11 72 14 [1,3,0,0,6,5,7,9,8,2] [13] [] t212480 = true := by
  decide +kernel
def t212479 : CertTree := (.conflictDup 3 6 6 8)
theorem t212479_ok : checkTreeNode 11 72 14 [1,3,0,9,6,5,7,13,8,2] [] [] t212479 = true := by
  decide +kernel
def t212478 : CertTree := (.branch false t222511 [(7,t222512)])
theorem t212478_ok : checkTreeNode 11 72 14 [1,3,13,9,6,5,7,0,8,2] [] [] t212478 = true := by
  dsimp only [t212478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222511_ok,t222512_ok]
  decide +kernel
def t212477 : CertTree := (.branch false t222508 [(2,t222509),(7,t222510)])
theorem t212477_ok : checkTreeNode 11 72 14 [1,3,0,9,6,5,7,0,8,2] [13] [] t212477 = true := by
  dsimp only [t212477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222508_ok,t222509_ok,t222510_ok]
  decide +kernel
def t212476 : CertTree := (.branch false t222505 [(2,t222506),(6,t222507)])
theorem t212476_ok : checkTreeNode 11 72 14 [1,3,0,7,6,5,0,9,8,2] [12] [] t212476 = true := by
  dsimp only [t212476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222505_ok,t222506_ok,t222507_ok]
  decide +kernel
def t212475 : CertTree := (.advance 5 7 t222504)
theorem t212475_ok : checkTreeNode 11 72 14 [1,3,12,7,6,5,9,0,8,2] [] [] t212475 = true := by
  dsimp only [t212475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222504_ok]
  decide +kernel
def t192766 : CertTree := (.conflictDup 4 6 7 10)
theorem t192766_ok : checkTreeNode 11 72 13 [1,3,0,10,12,5,6,8,7,2] [] [] t192766 = true := by
  decide +kernel
def t192765 : CertTree := (.conflictDup 1 3 7 9)
theorem t192765_ok : checkTreeNode 11 72 13 [1,3,12,10,0,5,6,8,7,2] [] [] t192765 = true := by
  decide +kernel
def t192764 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t192764_ok : checkTreeNode 11 72 13 [1,3,0,10,0,5,6,8,7,2] [12] [] t192764 = true := by
  decide +kernel
def t192763 : CertTree := (.conflictDup 4 7 7 9)
theorem t192763_ok : checkTreeNode 11 72 13 [1,3,0,10,8,5,6,12,7,2] [] [] t192763 = true := by
  decide +kernel
def t192762 : CertTree := (.advance 4 6 t212524)
theorem t192762_ok : checkTreeNode 11 72 13 [1,3,12,10,8,5,6,0,7,2] [] [] t192762 = true := by
  dsimp only [t192762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212524_ok]
  decide +kernel
def t192761 : CertTree := (.advance 4 6 t212523)
theorem t192761_ok : checkTreeNode 11 72 13 [1,3,0,10,8,5,6,0,7,2] [12] [] t192761 = true := by
  dsimp only [t192761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212523_ok]
  decide +kernel
def t192760 : CertTree := (.conflictDup 4 6 7 9)
theorem t192760_ok : checkTreeNode 11 72 13 [1,3,0,8,12,5,6,10,7,2] [] [] t192760 = true := by
  decide +kernel
def t192759 : CertTree := (.conflictDup 1 4 6 9)
theorem t192759_ok : checkTreeNode 11 72 13 [1,3,12,8,0,5,6,10,7,2] [] [] t192759 = true := by
  decide +kernel
def t192758 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t192758_ok : checkTreeNode 11 72 13 [1,3,0,8,0,5,6,10,7,2] [12] [] t192758 = true := by
  decide +kernel
def t192757 : CertTree := (.conflictDup 4 7 7 10)
theorem t192757_ok : checkTreeNode 11 72 13 [1,3,0,8,10,5,6,12,7,2] [] [] t192757 = true := by
  decide +kernel
def t192756 : CertTree := (.conflictDup 1 3 4 6)
theorem t192756_ok : checkTreeNode 11 72 13 [1,3,12,8,10,5,6,0,7,2] [] [] t192756 = true := by
  decide +kernel
def t192755 : CertTree := (.branch false t212520 [(2,t212521),(7,t212522)])
theorem t192755_ok : checkTreeNode 11 72 13 [1,3,0,8,10,5,6,0,7,2] [12] [] t192755 = true := by
  dsimp only [t192755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212520_ok,t212521_ok,t212522_ok]
  decide +kernel
def t192754 : CertTree := (.conflictDup 1 4 7 10)
theorem t192754_ok : checkTreeNode 11 72 13 [1,3,10,8,0,5,6,12,7,2] [] [] t192754 = true := by
  decide +kernel
def t192753 : CertTree := (.advance 1 3 t212519)
theorem t192753_ok : checkTreeNode 11 72 13 [1,3,10,8,12,5,6,0,7,2] [] [] t192753 = true := by
  dsimp only [t192753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212519_ok]
  decide +kernel
def t192752 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t192752_ok : checkTreeNode 11 72 13 [1,3,10,8,0,5,6,0,7,2] [12] [] t192752 = true := by
  decide +kernel
def t192751 : CertTree := (.branch false t212516 [(2,t212517),(4,t212518)])
theorem t192751_ok : checkTreeNode 11 72 13 [1,3,0,8,0,5,6,12,7,2] [10] [] t192751 = true := by
  dsimp only [t192751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212516_ok,t212517_ok,t212518_ok]
  decide +kernel
def t192750 : CertTree := (.branch false t212513 [(2,t212514),(7,t212515)])
theorem t192750_ok : checkTreeNode 11 72 13 [1,3,0,8,12,5,6,0,7,2] [10] [] t192750 = true := by
  dsimp only [t192750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212513_ok,t212514_ok,t212515_ok]
  decide +kernel
def t192749 : CertTree := (.branch false t212510 [(4,t212511),(7,t212512)])
theorem t192749_ok : checkTreeNode 11 72 13 [1,3,12,8,0,5,6,0,7,2] [10] [] t192749 = true := by
  dsimp only [t192749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212510_ok,t212511_ok,t212512_ok]
  decide +kernel
def t192748 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t192748_ok : checkTreeNode 11 72 13 [1,3,0,8,0,5,6,0,7,2] [12,10] [] t192748 = true := by
  decide +kernel
def t192747 : CertTree := (.conflictDup 3 5 6 9)
theorem t192747_ok : checkTreeNode 11 72 13 [1,3,0,12,9,5,6,7,8,2] [] [] t192747 = true := by
  decide +kernel
def t192746 : CertTree := (.conflictDup 1 3 7 9)
theorem t192746_ok : checkTreeNode 11 72 13 [1,3,12,0,9,5,6,7,8,2] [] [] t192746 = true := by
  decide +kernel
def t192745 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192745_ok : checkTreeNode 11 72 13 [1,3,0,0,9,5,6,7,8,2] [12] [] t192745 = true := by
  decide +kernel
def t192744 : CertTree := (.conflictDup 4 6 7 10)
theorem t192744_ok : checkTreeNode 11 72 13 [1,3,0,9,12,5,6,7,8,2] [] [] t192744 = true := by
  decide +kernel
def t192743 : CertTree := (.conflictDup 1 3 7 9)
theorem t192743_ok : checkTreeNode 11 72 13 [1,3,12,9,0,5,6,7,8,2] [] [] t192743 = true := by
  decide +kernel
def t192742 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t192742_ok : checkTreeNode 11 72 13 [1,3,0,9,0,5,6,7,8,2] [12] [] t192742 = true := by
  decide +kernel
def t192741 : CertTree := (.branch false t212507 [(2,t212508),(3,t212509)])
theorem t192741_ok : checkTreeNode 11 72 13 [1,3,0,0,7,5,6,9,8,2] [] [] t192741 = true := by
  dsimp only [t192741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212507_ok,t212508_ok,t212509_ok]
  decide +kernel
def t192740 : CertTree := (.branch false t212504 [(2,t212505),(7,t212506)])
theorem t192740_ok : checkTreeNode 11 72 13 [1,3,0,9,7,5,6,0,8,2] [] [] t192740 = true := by
  dsimp only [t192740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212504_ok,t212505_ok,t212506_ok]
  decide +kernel
def t192739 : CertTree := (.conflictDup 3 5 7 10)
theorem t192739_ok : checkTreeNode 11 72 13 [1,3,0,7,12,5,6,9,8,2] [] [] t192739 = true := by
  decide +kernel
def t192738 : CertTree := (.conflictDup 2 4 7 10)
theorem t192738_ok : checkTreeNode 11 72 13 [1,3,12,7,0,5,6,9,8,2] [] [] t192738 = true := by
  decide +kernel
def t192737 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t192737_ok : checkTreeNode 11 72 13 [1,3,0,7,0,5,6,9,8,2] [12] [] t192737 = true := by
  decide +kernel
def t192736 : CertTree := (.conflictDup 4 7 7 9)
theorem t192736_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,6,12,8,2] [] [] t192736 = true := by
  decide +kernel
def t192735 : CertTree := (.conflictDup 0 3 3 5)
theorem t192735_ok : checkTreeNode 11 72 13 [1,3,12,7,9,5,6,0,8,2] [] [] t192735 = true := by
  decide +kernel
def t192734 : CertTree := (.branch false t212501 [(2,t212502),(7,t212503)])
theorem t192734_ok : checkTreeNode 11 72 13 [1,3,0,7,9,5,6,0,8,2] [12] [] t192734 = true := by
  dsimp only [t192734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212501_ok,t212502_ok,t212503_ok]
  decide +kernel
def t192733 : CertTree := (.advance 0 3 t212500)
theorem t192733_ok : checkTreeNode 11 72 13 [1,3,9,7,0,5,6,0,8,2] [] [] t192733 = true := by
  dsimp only [t192733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212500_ok]
  decide +kernel
def t192732 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t192732_ok : checkTreeNode 11 72 13 [1,3,0,7,0,5,6,12,8,2] [9] [] t192732 = true := by
  decide +kernel
def t192731 : CertTree := (.branch false t212497 [(2,t212498),(7,t212499)])
theorem t192731_ok : checkTreeNode 11 72 13 [1,3,0,7,12,5,6,0,8,2] [9] [] t192731 = true := by
  dsimp only [t192731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212497_ok,t212498_ok,t212499_ok]
  decide +kernel
def t192730 : CertTree := (.branch false t212494 [(4,t212495),(7,t212496)])
theorem t192730_ok : checkTreeNode 11 72 13 [1,3,12,7,0,5,6,0,8,2] [9] [] t192730 = true := by
  dsimp only [t192730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212494_ok,t212495_ok,t212496_ok]
  decide +kernel
def t192729 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t192729_ok : checkTreeNode 11 72 13 [1,3,0,7,0,5,6,0,8,2] [12,9] [] t192729 = true := by
  decide +kernel
def t192728 : CertTree := (.conflictDup 5 7 7 10)
theorem t192728_ok : checkTreeNode 11 72 13 [1,3,0,10,6,5,12,8,7,2] [] [] t192728 = true := by
  decide +kernel
def t192727 : CertTree := (.conflictDup 1 3 7 9)
theorem t192727_ok : checkTreeNode 11 72 13 [1,3,12,10,6,5,0,8,7,2] [] [] t192727 = true := by
  decide +kernel
def t192726 : CertTree := (.branch false t212491 [(2,t212492),(6,t212493)])
theorem t192726_ok : checkTreeNode 11 72 13 [1,3,0,10,6,5,0,8,7,2] [12] [] t192726 = true := by
  dsimp only [t192726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212491_ok,t212492_ok,t212493_ok]
  decide +kernel
def t192725 : CertTree := (.conflictDup 5 7 7 10)
theorem t192725_ok : checkTreeNode 11 72 13 [1,3,10,0,6,5,12,8,7,2] [] [] t192725 = true := by
  decide +kernel
def t192724 : CertTree := (.advance 1 3 t212490)
theorem t192724_ok : checkTreeNode 11 72 13 [1,3,10,12,6,5,0,8,7,2] [] [] t192724 = true := by
  dsimp only [t192724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212490_ok]
  decide +kernel
def t192723 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t192723_ok : checkTreeNode 11 72 13 [1,3,10,0,6,5,0,8,7,2] [12] [] t192723 = true := by
  decide +kernel
def t192722 : CertTree := (.conflictDup 3 6 7 10)
theorem t192722_ok : checkTreeNode 11 72 13 [1,3,0,10,6,5,8,12,7,2] [] [] t192722 = true := by
  decide +kernel
def t192721 : CertTree := (.conflictDup 0 3 3 5)
theorem t192721_ok : checkTreeNode 11 72 13 [1,3,12,10,6,5,8,0,7,2] [] [] t192721 = true := by
  decide +kernel
def t192720 : CertTree := (.advance 5 7 t212489)
theorem t192720_ok : checkTreeNode 11 72 13 [1,3,0,10,6,5,8,0,7,2] [12] [] t192720 = true := by
  dsimp only [t192720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212489_ok]
  decide +kernel
def t192719 : CertTree := (.conflictDup 4 7 7 10)
theorem t192719_ok : checkTreeNode 11 72 13 [1,3,0,8,6,5,10,12,7,2] [] [] t192719 = true := by
  decide +kernel
def t192718 : CertTree := (.conflictDup 1 3 5 7)
theorem t192718_ok : checkTreeNode 11 72 13 [1,3,12,8,6,5,10,0,7,2] [] [] t192718 = true := by
  decide +kernel
def t192717 : CertTree := (.branch false t212486 [(2,t212487),(7,t212488)])
theorem t192717_ok : checkTreeNode 11 72 13 [1,3,0,8,6,5,10,0,7,2] [12] [] t192717 = true := by
  dsimp only [t192717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212486_ok,t212487_ok,t212488_ok]
  decide +kernel
def t192716 : CertTree := (.branch false t212484 [(2,t212485)])
theorem t192716_ok : checkTreeNode 11 72 13 [1,3,0,12,6,5,9,7,8,2] [] [] t192716 = true := by
  dsimp only [t192716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212484_ok,t212485_ok]
  decide +kernel
def t192715 : CertTree := (.conflictDup 1 3 7 9)
theorem t192715_ok : checkTreeNode 11 72 13 [1,3,12,0,6,5,9,7,8,2] [] [] t192715 = true := by
  decide +kernel
def t192714 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t192714_ok : checkTreeNode 11 72 13 [1,3,0,0,6,5,9,7,8,2] [12] [] t192714 = true := by
  decide +kernel
def t192713 : CertTree := (.advance 0 3 t212483)
theorem t192713_ok : checkTreeNode 11 72 13 [1,3,9,0,6,5,0,7,8,2] [] [] t192713 = true := by
  dsimp only [t192713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212483_ok]
  decide +kernel
def t192712 : CertTree := (.branch false t212480 [(2,t212481),(3,t212482)])
theorem t192712_ok : checkTreeNode 11 72 13 [1,3,0,0,6,5,7,9,8,2] [] [] t192712 = true := by
  dsimp only [t192712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212480_ok,t212481_ok,t212482_ok]
  decide +kernel
def t192711 : CertTree := (.branch false t212477 [(2,t212478),(7,t212479)])
theorem t192711_ok : checkTreeNode 11 72 13 [1,3,0,9,6,5,7,0,8,2] [] [] t192711 = true := by
  dsimp only [t192711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212477_ok,t212478_ok,t212479_ok]
  decide +kernel
def t192710 : CertTree := (.conflictDup 5 7 7 9)
theorem t192710_ok : checkTreeNode 11 72 13 [1,3,0,7,6,5,12,9,8,2] [] [] t192710 = true := by
  decide +kernel
def t192709 : CertTree := (.conflictDup 2 4 7 10)
theorem t192709_ok : checkTreeNode 11 72 13 [1,3,12,7,6,5,0,9,8,2] [] [] t192709 = true := by
  decide +kernel
def t192708 : CertTree := (.advance 3 5 t212476)
theorem t192708_ok : checkTreeNode 11 72 13 [1,3,0,7,6,5,0,9,8,2] [12] [] t192708 = true := by
  dsimp only [t192708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212476_ok]
  decide +kernel
def t192707 : CertTree := (.conflictDup 4 7 7 9)
theorem t192707_ok : checkTreeNode 11 72 13 [1,3,0,7,6,5,9,12,8,2] [] [] t192707 = true := by
  decide +kernel
def t192706 : CertTree := (.advance 3 5 t212475)
theorem t192706_ok : checkTreeNode 11 72 13 [1,3,12,7,6,5,9,0,8,2] [] [] t192706 = true := by
  dsimp only [t192706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212475_ok]
  decide +kernel
def t192705 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t192705_ok : checkTreeNode 11 72 13 [1,3,0,7,6,5,9,0,8,2] [12] [] t192705 = true := by
  decide +kernel
def t163580 : CertTree := (.branch false t192764 [(2,t192765),(4,t192766)])
theorem t163580_ok : checkTreeNode 11 72 12 [1,3,0,10,0,5,6,8,7,2] [] [] t163580 = true := by
  dsimp only [t163580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192764_ok,t192765_ok,t192766_ok]
  decide +kernel
def t163579 : CertTree := (.branch false t192761 [(2,t192762),(7,t192763)])
theorem t163579_ok : checkTreeNode 11 72 12 [1,3,0,10,8,5,6,0,7,2] [] [] t163579 = true := by
  dsimp only [t163579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192761_ok,t192762_ok,t192763_ok]
  decide +kernel
def t163578 : CertTree := (.branch false t192758 [(2,t192759),(4,t192760)])
theorem t163578_ok : checkTreeNode 11 72 12 [1,3,0,8,0,5,6,10,7,2] [] [] t163578 = true := by
  dsimp only [t163578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192758_ok,t192759_ok,t192760_ok]
  decide +kernel
def t163577 : CertTree := (.branch false t192755 [(2,t192756),(7,t192757)])
theorem t163577_ok : checkTreeNode 11 72 12 [1,3,0,8,10,5,6,0,7,2] [] [] t163577 = true := by
  dsimp only [t163577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192755_ok,t192756_ok,t192757_ok]
  decide +kernel
def t163576 : CertTree := (.branch false t192752 [(4,t192753),(7,t192754)])
theorem t163576_ok : checkTreeNode 11 72 12 [1,3,10,8,0,5,6,0,7,2] [] [] t163576 = true := by
  dsimp only [t163576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192752_ok,t192753_ok,t192754_ok]
  decide +kernel
def t163575 : CertTree := (.branch false t192748 [(2,t192749),(4,t192750),(7,t192751)])
theorem t163575_ok : checkTreeNode 11 72 12 [1,3,0,8,0,5,6,0,7,2] [10] [] t163575 = true := by
  dsimp only [t163575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192748_ok,t192749_ok,t192750_ok,t192751_ok]
  decide +kernel
def t163574 : CertTree := (.branch false t192745 [(2,t192746),(3,t192747)])
theorem t163574_ok : checkTreeNode 11 72 12 [1,3,0,0,9,5,6,7,8,2] [] [] t163574 = true := by
  dsimp only [t163574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192745_ok,t192746_ok,t192747_ok]
  decide +kernel
def t163573 : CertTree := (.branch false t192742 [(2,t192743),(4,t192744)])
theorem t163573_ok : checkTreeNode 11 72 12 [1,3,0,9,0,5,6,7,8,2] [] [] t163573 = true := by
  dsimp only [t163573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192742_ok,t192743_ok,t192744_ok]
  decide +kernel
def t163572 : CertTree := (.advance 4 6 t192741)
theorem t163572_ok : checkTreeNode 11 72 12 [1,3,0,0,7,5,6,9,8,2] [] [] t163572 = true := by
  dsimp only [t163572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192741_ok]
  decide +kernel
def t163571 : CertTree := (.advance 4 6 t192740)
theorem t163571_ok : checkTreeNode 11 72 12 [1,3,0,9,7,5,6,0,8,2] [] [] t163571 = true := by
  dsimp only [t163571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192740_ok]
  decide +kernel
def t163570 : CertTree := (.branch false t192737 [(2,t192738),(4,t192739)])
theorem t163570_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,6,9,8,2] [] [] t163570 = true := by
  dsimp only [t163570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192737_ok,t192738_ok,t192739_ok]
  decide +kernel
def t163569 : CertTree := (.branch false t192734 [(2,t192735),(7,t192736)])
theorem t163569_ok : checkTreeNode 11 72 12 [1,3,0,7,9,5,6,0,8,2] [] [] t163569 = true := by
  dsimp only [t163569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192734_ok,t192735_ok,t192736_ok]
  decide +kernel
def t163568 : CertTree := (.advance 1 3 t192733)
theorem t163568_ok : checkTreeNode 11 72 12 [1,3,9,7,0,5,6,0,8,2] [] [] t163568 = true := by
  dsimp only [t163568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192733_ok]
  decide +kernel
def t163567 : CertTree := (.branch false t192729 [(2,t192730),(4,t192731),(7,t192732)])
theorem t163567_ok : checkTreeNode 11 72 12 [1,3,0,7,0,5,6,0,8,2] [9] [] t163567 = true := by
  dsimp only [t163567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192729_ok,t192730_ok,t192731_ok,t192732_ok]
  decide +kernel
def t163566 : CertTree := (.branch false t192726 [(2,t192727),(6,t192728)])
theorem t163566_ok : checkTreeNode 11 72 12 [1,3,0,10,6,5,0,8,7,2] [] [] t163566 = true := by
  dsimp only [t163566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192726_ok,t192727_ok,t192728_ok]
  decide +kernel
def t163565 : CertTree := (.branch false t192723 [(3,t192724),(6,t192725)])
theorem t163565_ok : checkTreeNode 11 72 12 [1,3,10,0,6,5,0,8,7,2] [] [] t163565 = true := by
  dsimp only [t163565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192723_ok,t192724_ok,t192725_ok]
  decide +kernel
def t163564 : CertTree := (.branch false t192720 [(2,t192721),(7,t192722)])
theorem t163564_ok : checkTreeNode 11 72 12 [1,3,0,10,6,5,8,0,7,2] [] [] t163564 = true := by
  dsimp only [t163564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192720_ok,t192721_ok,t192722_ok]
  decide +kernel
def t163563 : CertTree := (.branch false t192717 [(2,t192718),(7,t192719)])
theorem t163563_ok : checkTreeNode 11 72 12 [1,3,0,8,6,5,10,0,7,2] [] [] t163563 = true := by
  dsimp only [t163563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192717_ok,t192718_ok,t192719_ok]
  decide +kernel
def t163562 : CertTree := (.branch false t192714 [(2,t192715),(3,t192716)])
theorem t163562_ok : checkTreeNode 11 72 12 [1,3,0,0,6,5,9,7,8,2] [] [] t163562 = true := by
  dsimp only [t163562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192714_ok,t192715_ok,t192716_ok]
  decide +kernel
def t163561 : CertTree := (.advance 1 3 t192713)
theorem t163561_ok : checkTreeNode 11 72 12 [1,3,9,0,6,5,0,7,8,2] [] [] t163561 = true := by
  dsimp only [t163561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192713_ok]
  decide +kernel
def t163560 : CertTree := (.advance 5 7 t192712)
theorem t163560_ok : checkTreeNode 11 72 12 [1,3,0,0,6,5,7,9,8,2] [] [] t163560 = true := by
  dsimp only [t163560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192712_ok]
  decide +kernel
def t163559 : CertTree := (.advance 5 7 t192711)
theorem t163559_ok : checkTreeNode 11 72 12 [1,3,0,9,6,5,7,0,8,2] [] [] t163559 = true := by
  dsimp only [t163559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192711_ok]
  decide +kernel
def t163558 : CertTree := (.branch false t192708 [(2,t192709),(6,t192710)])
theorem t163558_ok : checkTreeNode 11 72 12 [1,3,0,7,6,5,0,9,8,2] [] [] t163558 = true := by
  dsimp only [t163558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192708_ok,t192709_ok,t192710_ok]
  decide +kernel
def t163557 : CertTree := (.branch false t192705 [(2,t192706),(7,t192707)])
theorem t163557_ok : checkTreeNode 11 72 12 [1,3,0,7,6,5,9,0,8,2] [] [] t163557 = true := by
  dsimp only [t163557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192705_ok,t192706_ok,t192707_ok]
  decide +kernel
def t127070 : CertTree := (.conflictDup 4 6 7 9)
theorem t127070_ok : checkTreeNode 11 72 11 [1,3,0,0,10,5,6,8,7,2] [] [] t127070 = true := by
  decide +kernel
def t127069 : CertTree := (.advance 5 7 t163580)
theorem t127069_ok : checkTreeNode 11 72 11 [1,3,0,10,0,5,6,8,7,2] [] [] t127069 = true := by
  dsimp only [t127069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163580_ok]
  decide +kernel
def t127068 : CertTree := (.conflictDup 0 3 6 8)
theorem t127068_ok : checkTreeNode 11 72 11 [1,3,10,0,0,5,6,8,7,2] [] [] t127068 = true := by
  decide +kernel
def t127067 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t127067_ok : checkTreeNode 11 72 11 [1,3,0,0,0,5,6,8,7,2] [10] [] t127067 = true := by
  decide +kernel
def t127066 : CertTree := (.conflictDup 4 7 7 10)
theorem t127066_ok : checkTreeNode 11 72 11 [1,3,0,0,8,5,6,10,7,2] [] [] t127066 = true := by
  decide +kernel
def t127065 : CertTree := (.advance 5 7 t163579)
theorem t127065_ok : checkTreeNode 11 72 11 [1,3,0,10,8,5,6,0,7,2] [] [] t127065 = true := by
  dsimp only [t127065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163579_ok]
  decide +kernel
def t127064 : CertTree := (.conflictDup 1 3 4 6)
theorem t127064_ok : checkTreeNode 11 72 11 [1,3,10,0,8,5,6,0,7,2] [] [] t127064 = true := by
  decide +kernel
def t127063 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t127063_ok : checkTreeNode 11 72 11 [1,3,0,0,8,5,6,0,7,2] [10] [] t127063 = true := by
  decide +kernel
def t127062 : CertTree := (.advance 5 7 t163578)
theorem t127062_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,6,10,7,2] [] [] t127062 = true := by
  dsimp only [t127062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163578_ok]
  decide +kernel
def t127061 : CertTree := (.advance 5 7 t163577)
theorem t127061_ok : checkTreeNode 11 72 11 [1,3,0,8,10,5,6,0,7,2] [] [] t127061 = true := by
  dsimp only [t127061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163577_ok]
  decide +kernel
def t127060 : CertTree := (.advance 5 7 t163576)
theorem t127060_ok : checkTreeNode 11 72 11 [1,3,10,8,0,5,6,0,7,2] [] [] t127060 = true := by
  dsimp only [t127060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163576_ok]
  decide +kernel
def t127059 : CertTree := (.advance 5 7 t163575)
theorem t127059_ok : checkTreeNode 11 72 11 [1,3,0,8,0,5,6,0,7,2] [10] [] t127059 = true := by
  dsimp only [t127059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163575_ok]
  decide +kernel
def t127058 : CertTree := (.advance 5 7 t163574)
theorem t127058_ok : checkTreeNode 11 72 11 [1,3,0,0,9,5,6,7,8,2] [] [] t127058 = true := by
  dsimp only [t127058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163574_ok]
  decide +kernel
def t127057 : CertTree := (.advance 5 7 t163573)
theorem t127057_ok : checkTreeNode 11 72 11 [1,3,0,9,0,5,6,7,8,2] [] [] t127057 = true := by
  dsimp only [t127057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163573_ok]
  decide +kernel
def t127056 : CertTree := (.conflictDup 3 5 7 9)
theorem t127056_ok : checkTreeNode 11 72 11 [1,3,0,8,9,5,6,7,10,2] [] [] t127056 = true := by
  decide +kernel
def t127055 : CertTree := (.conflictDup 1 3 6 8)
theorem t127055_ok : checkTreeNode 11 72 11 [1,3,10,8,9,5,6,7,0,2] [] [] t127055 = true := by
  decide +kernel
def t127054 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127054_ok : checkTreeNode 11 72 11 [1,3,0,8,9,5,6,7,0,2] [10] [] t127054 = true := by
  decide +kernel
def t127053 : CertTree := (.advance 5 7 t163572)
theorem t127053_ok : checkTreeNode 11 72 11 [1,3,0,0,7,5,6,9,8,2] [] [] t127053 = true := by
  dsimp only [t127053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163572_ok]
  decide +kernel
def t127052 : CertTree := (.advance 5 7 t163571)
theorem t127052_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,6,0,8,2] [] [] t127052 = true := by
  dsimp only [t127052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163571_ok]
  decide +kernel
def t127051 : CertTree := (.conflictDup 4 6 8 10)
theorem t127051_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,6,8,10,2] [] [] t127051 = true := by
  decide +kernel
def t127050 : CertTree := (.conflictDup 0 3 6 8)
theorem t127050_ok : checkTreeNode 11 72 11 [1,3,10,9,7,5,6,8,0,2] [] [] t127050 = true := by
  decide +kernel
def t127049 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127049_ok : checkTreeNode 11 72 11 [1,3,0,9,7,5,6,8,0,2] [10] [] t127049 = true := by
  decide +kernel
def t127048 : CertTree := (.advance 5 7 t163570)
theorem t127048_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,6,9,8,2] [] [] t127048 = true := by
  dsimp only [t127048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163570_ok]
  decide +kernel
def t127047 : CertTree := (.advance 5 7 t163569)
theorem t127047_ok : checkTreeNode 11 72 11 [1,3,0,7,9,5,6,0,8,2] [] [] t127047 = true := by
  dsimp only [t127047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163569_ok]
  decide +kernel
def t127046 : CertTree := (.advance 5 7 t163568)
theorem t127046_ok : checkTreeNode 11 72 11 [1,3,9,7,0,5,6,0,8,2] [] [] t127046 = true := by
  dsimp only [t127046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163568_ok]
  decide +kernel
def t127045 : CertTree := (.advance 5 7 t163567)
theorem t127045_ok : checkTreeNode 11 72 11 [1,3,0,7,0,5,6,0,8,2] [9] [] t127045 = true := by
  dsimp only [t127045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163567_ok]
  decide +kernel
def t127044 : CertTree := (.conflictDup 5 7 7 9)
theorem t127044_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,10,8,7,2] [] [] t127044 = true := by
  decide +kernel
def t127043 : CertTree := (.advance 4 6 t163566)
theorem t127043_ok : checkTreeNode 11 72 11 [1,3,0,10,6,5,0,8,7,2] [] [] t127043 = true := by
  dsimp only [t127043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163566_ok]
  decide +kernel
def t127042 : CertTree := (.advance 4 6 t163565)
theorem t127042_ok : checkTreeNode 11 72 11 [1,3,10,0,6,5,0,8,7,2] [] [] t127042 = true := by
  dsimp only [t127042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163565_ok]
  decide +kernel
def t127041 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t127041_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,0,8,7,2] [10] [] t127041 = true := by
  decide +kernel
def t127040 : CertTree := (.conflictDup 4 7 7 10)
theorem t127040_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,8,10,7,2] [] [] t127040 = true := by
  decide +kernel
def t127039 : CertTree := (.advance 4 6 t163564)
theorem t127039_ok : checkTreeNode 11 72 11 [1,3,0,10,6,5,8,0,7,2] [] [] t127039 = true := by
  dsimp only [t127039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163564_ok]
  decide +kernel
def t127038 : CertTree := (.conflictDup 1 3 5 7)
theorem t127038_ok : checkTreeNode 11 72 11 [1,3,10,0,6,5,8,0,7,2] [] [] t127038 = true := by
  decide +kernel
def t127037 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t127037_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,8,0,7,2] [10] [] t127037 = true := by
  decide +kernel
def t127036 : CertTree := (.conflictDup 3 6 7 10)
theorem t127036_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,0,10,7,2] [] [] t127036 = true := by
  decide +kernel
def t127035 : CertTree := (.advance 4 6 t163563)
theorem t127035_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,10,0,7,2] [] [] t127035 = true := by
  dsimp only [t127035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163563_ok]
  decide +kernel
def t127034 : CertTree := (.conflictDup 0 3 3 5)
theorem t127034_ok : checkTreeNode 11 72 11 [1,3,10,8,6,5,0,0,7,2] [] [] t127034 = true := by
  decide +kernel
def t127033 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t127033_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,0,0,7,2] [10] [] t127033 = true := by
  decide +kernel
def t127032 : CertTree := (.advance 4 6 t163562)
theorem t127032_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,9,7,8,2] [] [] t127032 = true := by
  dsimp only [t127032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163562_ok]
  decide +kernel
def t127031 : CertTree := (.advance 4 6 t163561)
theorem t127031_ok : checkTreeNode 11 72 11 [1,3,9,0,6,5,0,7,8,2] [] [] t127031 = true := by
  dsimp only [t127031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163561_ok]
  decide +kernel
def t127030 : CertTree := (.conflictDup 1 3 8 10)
theorem t127030_ok : checkTreeNode 11 72 11 [1,3,9,8,6,5,0,7,10,2] [] [] t127030 = true := by
  decide +kernel
def t127029 : CertTree := (.conflictDup 2 4 6 8)
theorem t127029_ok : checkTreeNode 11 72 11 [1,3,9,8,6,5,10,7,0,2] [] [] t127029 = true := by
  decide +kernel
def t127028 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t127028_ok : checkTreeNode 11 72 11 [1,3,9,8,6,5,0,7,0,2] [10] [] t127028 = true := by
  decide +kernel
def t127027 : CertTree := (.conflictDup 3 6 7 10)
theorem t127027_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,0,7,10,2] [9] [] t127027 = true := by
  decide +kernel
def t127026 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127026_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,10,7,0,2] [9] [] t127026 = true := by
  decide +kernel
def t127025 : CertTree := (.conflictDup 0 3 3 5)
theorem t127025_ok : checkTreeNode 11 72 11 [1,3,10,8,6,5,0,7,0,2] [9] [] t127025 = true := by
  decide +kernel
def t127024 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127024_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,0,7,0,2] [10,9] [] t127024 = true := by
  decide +kernel
def t127023 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t127023_ok : checkTreeNode 11 72 11 [1,3,0,9,6,5,0,7,10,2] [8] [] t127023 = true := by
  decide +kernel
def t127022 : CertTree := (.conflictDup 3 5 5 7)
theorem t127022_ok : checkTreeNode 11 72 11 [1,3,0,9,6,5,10,7,0,2] [8] [] t127022 = true := by
  decide +kernel
def t127021 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t127021_ok : checkTreeNode 11 72 11 [1,3,10,9,6,5,0,7,0,2] [8] [] t127021 = true := by
  decide +kernel
def t127020 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127020_ok : checkTreeNode 11 72 11 [1,3,0,9,6,5,0,7,0,2] [10,8] [] t127020 = true := by
  decide +kernel
def t127019 : CertTree := (.advance 4 6 t163560)
theorem t127019_ok : checkTreeNode 11 72 11 [1,3,0,0,6,5,7,9,8,2] [] [] t127019 = true := by
  dsimp only [t127019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163560_ok]
  decide +kernel
def t127018 : CertTree := (.advance 4 6 t163559)
theorem t127018_ok : checkTreeNode 11 72 11 [1,3,0,9,6,5,7,0,8,2] [] [] t127018 = true := by
  dsimp only [t127018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163559_ok]
  decide +kernel
def t127017 : CertTree := (.conflictDup 5 7 8 10)
theorem t127017_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,7,9,10,2] [] [] t127017 = true := by
  decide +kernel
def t127016 : CertTree := (.conflictDup 1 4 5 8)
theorem t127016_ok : checkTreeNode 11 72 11 [1,3,10,8,6,5,7,9,0,2] [] [] t127016 = true := by
  decide +kernel
def t127015 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127015_ok : checkTreeNode 11 72 11 [1,3,0,8,6,5,7,9,0,2] [10] [] t127015 = true := by
  decide +kernel
def t127014 : CertTree := (.advance 4 6 t163558)
theorem t127014_ok : checkTreeNode 11 72 11 [1,3,0,7,6,5,0,9,8,2] [] [] t127014 = true := by
  dsimp only [t127014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163558_ok]
  decide +kernel
def t127013 : CertTree := (.advance 4 6 t163557)
theorem t127013_ok : checkTreeNode 11 72 11 [1,3,0,7,6,5,9,0,8,2] [] [] t127013 = true := by
  dsimp only [t127013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163557_ok]
  decide +kernel
def t127012 : CertTree := (.conflictDup 4 7 7 10)
theorem t127012_ok : checkTreeNode 11 72 11 [1,3,0,7,6,5,9,8,10,2] [] [] t127012 = true := by
  decide +kernel
def t127011 : CertTree := (.conflictDup 2 4 6 8)
theorem t127011_ok : checkTreeNode 11 72 11 [1,3,10,7,6,5,9,8,0,2] [] [] t127011 = true := by
  decide +kernel
def t127010 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t127010_ok : checkTreeNode 11 72 11 [1,3,0,7,6,5,9,8,0,2] [10] [] t127010 = true := by
  decide +kernel
def t127009 : CertTree := (.conflictDup 3 6 7 9)
theorem t127009_ok : checkTreeNode 11 72 11 [1,3,0,7,6,5,0,8,10,2] [9] [] t127009 = true := by
  decide +kernel
def t127008 : CertTree := (.conflictDup 3 6 6 8)
theorem t127008_ok : checkTreeNode 11 72 11 [1,3,0,7,6,5,10,8,0,2] [9] [] t127008 = true := by
  decide +kernel
def t127007 : CertTree := (.conflictDup 1 3 3 5)
theorem t127007_ok : checkTreeNode 11 72 11 [1,3,10,7,6,5,0,8,0,2] [9] [] t127007 = true := by
  decide +kernel
def t127006 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t127006_ok : checkTreeNode 11 72 11 [1,3,0,7,6,5,0,8,0,2] [10,9] [] t127006 = true := by
  decide +kernel
def t87851 : CertTree := (.branch false t127067 [(2,t127068),(3,t127069),(4,t127070)])
theorem t87851_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,6,8,7,2] [] [] t87851 = true := by
  dsimp only [t87851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127067_ok,t127068_ok,t127069_ok,t127070_ok]
  decide +kernel
def t87850 : CertTree := (.branch false t127063 [(2,t127064),(3,t127065),(7,t127066)])
theorem t87850_ok : checkTreeNode 11 72 10 [1,3,0,0,8,5,6,0,7,2] [] [] t87850 = true := by
  dsimp only [t87850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127063_ok,t127064_ok,t127065_ok,t127066_ok]
  decide +kernel
def t87849 : CertTree := (.branch false t127059 [(2,t127060),(4,t127061),(7,t127062)])
theorem t87849_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,6,0,7,2] [] [] t87849 = true := by
  dsimp only [t87849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127059_ok,t127060_ok,t127061_ok,t127062_ok]
  decide +kernel
def t87848 : CertTree := (.advance 8 10 t127058)
theorem t87848_ok : checkTreeNode 11 72 10 [1,3,0,0,9,5,6,7,8,2] [] [] t87848 = true := by
  dsimp only [t87848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127058_ok]
  decide +kernel
def t87847 : CertTree := (.advance 8 10 t127057)
theorem t87847_ok : checkTreeNode 11 72 10 [1,3,0,9,0,5,6,7,8,2] [] [] t87847 = true := by
  dsimp only [t87847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127057_ok]
  decide +kernel
def t87846 : CertTree := (.conflictDup 0 3 6 8)
theorem t87846_ok : checkTreeNode 11 72 10 [1,3,9,0,0,5,6,7,8,2] [] [] t87846 = true := by
  decide +kernel
def t87845 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t87845_ok : checkTreeNode 11 72 10 [1,3,0,0,0,5,6,7,8,2] [9] [] t87845 = true := by
  decide +kernel
def t87844 : CertTree := (.conflictDup 5 7 8 10)
theorem t87844_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,6,7,9,2] [] [] t87844 = true := by
  decide +kernel
def t87843 : CertTree := (.branch false t127054 [(2,t127055),(8,t127056)])
theorem t87843_ok : checkTreeNode 11 72 10 [1,3,0,8,9,5,6,7,0,2] [] [] t87843 = true := by
  dsimp only [t87843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127054_ok,t127055_ok,t127056_ok]
  decide +kernel
def t87842 : CertTree := (.conflictDup 0 3 6 8)
theorem t87842_ok : checkTreeNode 11 72 10 [1,3,9,8,0,5,6,7,0,2] [] [] t87842 = true := by
  decide +kernel
def t87841 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t87841_ok : checkTreeNode 11 72 10 [1,3,0,8,0,5,6,7,0,2] [9] [] t87841 = true := by
  decide +kernel
def t87840 : CertTree := (.advance 8 10 t127053)
theorem t87840_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,6,9,8,2] [] [] t87840 = true := by
  dsimp only [t87840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127053_ok]
  decide +kernel
def t87839 : CertTree := (.advance 8 10 t127052)
theorem t87839_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,6,0,8,2] [] [] t87839 = true := by
  dsimp only [t87839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127052_ok]
  decide +kernel
def t87838 : CertTree := (.conflictDup 1 3 4 6)
theorem t87838_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,6,0,8,2] [] [] t87838 = true := by
  decide +kernel
def t87837 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t87837_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,6,0,8,2] [9] [] t87837 = true := by
  decide +kernel
def t87836 : CertTree := (.conflictDup 5 7 8 10)
theorem t87836_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,6,8,9,2] [] [] t87836 = true := by
  decide +kernel
def t87835 : CertTree := (.branch false t127049 [(2,t127050),(8,t127051)])
theorem t87835_ok : checkTreeNode 11 72 10 [1,3,0,9,7,5,6,8,0,2] [] [] t87835 = true := by
  dsimp only [t87835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127049_ok,t127050_ok,t127051_ok]
  decide +kernel
def t87834 : CertTree := (.conflictDup 1 3 4 6)
theorem t87834_ok : checkTreeNode 11 72 10 [1,3,9,0,7,5,6,8,0,2] [] [] t87834 = true := by
  decide +kernel
def t87833 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87833_ok : checkTreeNode 11 72 10 [1,3,0,0,7,5,6,8,0,2] [9] [] t87833 = true := by
  decide +kernel
def t87832 : CertTree := (.conflictDup 5 7 8 10)
theorem t87832_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,6,0,9,2] [] [] t87832 = true := by
  decide +kernel
def t87831 : CertTree := (.conflictDup 3 5 6 8)
theorem t87831_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,6,9,0,2] [] [] t87831 = true := by
  decide +kernel
def t87830 : CertTree := (.conflictDup 1 3 4 6)
theorem t87830_ok : checkTreeNode 11 72 10 [1,3,9,8,7,5,6,0,0,2] [] [] t87830 = true := by
  decide +kernel
def t87829 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t87829_ok : checkTreeNode 11 72 10 [1,3,0,8,7,5,6,0,0,2] [9] [] t87829 = true := by
  decide +kernel
def t87828 : CertTree := (.advance 8 10 t127048)
theorem t87828_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,6,9,8,2] [] [] t87828 = true := by
  dsimp only [t87828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127048_ok]
  decide +kernel
def t87827 : CertTree := (.advance 8 10 t127047)
theorem t87827_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,6,0,8,2] [] [] t87827 = true := by
  dsimp only [t87827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127047_ok]
  decide +kernel
def t87826 : CertTree := (.advance 8 10 t127046)
theorem t87826_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,6,0,8,2] [] [] t87826 = true := by
  dsimp only [t87826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127046_ok]
  decide +kernel
def t87825 : CertTree := (.advance 8 10 t127045)
theorem t87825_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,6,0,8,2] [9] [] t87825 = true := by
  dsimp only [t87825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127045_ok]
  decide +kernel
def t87824 : CertTree := (.conflictDup 5 7 8 10)
theorem t87824_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,6,8,9,2] [] [] t87824 = true := by
  decide +kernel
def t87823 : CertTree := (.conflictDup 4 6 6 8)
theorem t87823_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,6,8,0,2] [] [] t87823 = true := by
  decide +kernel
def t87822 : CertTree := (.conflictDup 1 4 5 8)
theorem t87822_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,6,8,0,2] [] [] t87822 = true := by
  decide +kernel
def t87821 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t87821_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,6,8,0,2] [9] [] t87821 = true := by
  decide +kernel
def t87820 : CertTree := (.conflictDup 5 7 8 10)
theorem t87820_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,6,0,9,2] [] [] t87820 = true := by
  decide +kernel
def t87819 : CertTree := (.conflictDup 3 5 6 8)
theorem t87819_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,6,9,0,2] [] [] t87819 = true := by
  decide +kernel
def t87818 : CertTree := (.conflictDup 1 4 4 7)
theorem t87818_ok : checkTreeNode 11 72 10 [1,3,9,7,8,5,6,0,0,2] [] [] t87818 = true := by
  decide +kernel
def t87817 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t87817_ok : checkTreeNode 11 72 10 [1,3,0,7,8,5,6,0,0,2] [9] [] t87817 = true := by
  decide +kernel
def t87816 : CertTree := (.conflictDup 5 7 8 10)
theorem t87816_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,6,0,9,2] [8] [] t87816 = true := by
  decide +kernel
def t87815 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t87815_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,6,9,0,2] [8] [] t87815 = true := by
  decide +kernel
def t87814 : CertTree := (.dual 6 [(1,p 0x1554941c420c24418820c2)] [])
theorem t87814_ok : checkTreeNode 11 72 10 [1,3,0,7,9,5,6,0,0,2] [8] [] t87814 = true := by
  decide +kernel
def t87813 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3c62902946),(1,p 0x548420314a)] [])
theorem t87813_ok : checkTreeNode 11 72 10 [1,3,9,7,0,5,6,0,0,2] [8] [] t87813 = true := by
  decide +kernel
def t87812 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t87812_ok : checkTreeNode 11 72 10 [1,3,0,7,0,5,6,0,0,2] [9,8] [] t87812 = true := by
  decide +kernel
def t87811 : CertTree := (.branch false t127041 [(2,t127042),(3,t127043),(6,t127044)])
theorem t87811_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,0,8,7,2] [] [] t87811 = true := by
  dsimp only [t87811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127041_ok,t127042_ok,t127043_ok,t127044_ok]
  decide +kernel
def t87810 : CertTree := (.branch false t127037 [(2,t127038),(3,t127039),(7,t127040)])
theorem t87810_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,8,0,7,2] [] [] t87810 = true := by
  dsimp only [t87810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127037_ok,t127038_ok,t127039_ok,t127040_ok]
  decide +kernel
def t87809 : CertTree := (.branch false t127033 [(2,t127034),(6,t127035),(7,t127036)])
theorem t87809_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,0,0,7,2] [] [] t87809 = true := by
  dsimp only [t87809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127033_ok,t127034_ok,t127035_ok,t127036_ok]
  decide +kernel
def t87808 : CertTree := (.advance 8 10 t127032)
theorem t87808_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,9,7,8,2] [] [] t87808 = true := by
  dsimp only [t87808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127032_ok]
  decide +kernel
def t87807 : CertTree := (.conflictDup 3 5 7 9)
theorem t87807_ok : checkTreeNode 11 72 10 [1,3,0,9,6,5,0,7,8,2] [] [] t87807 = true := by
  decide +kernel
def t87806 : CertTree := (.advance 8 10 t127031)
theorem t87806_ok : checkTreeNode 11 72 10 [1,3,9,0,6,5,0,7,8,2] [] [] t87806 = true := by
  dsimp only [t87806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127031_ok]
  decide +kernel
def t87805 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t87805_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,0,7,8,2] [9] [] t87805 = true := by
  decide +kernel
def t87804 : CertTree := (.conflictDup 4 6 8 10)
theorem t87804_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,8,7,9,2] [] [] t87804 = true := by
  decide +kernel
def t87803 : CertTree := (.conflictDup 3 5 6 8)
theorem t87803_ok : checkTreeNode 11 72 10 [1,3,0,9,6,5,8,7,0,2] [] [] t87803 = true := by
  decide +kernel
def t87802 : CertTree := (.conflictDup 0 3 5 7)
theorem t87802_ok : checkTreeNode 11 72 10 [1,3,9,0,6,5,8,7,0,2] [] [] t87802 = true := by
  decide +kernel
def t87801 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87801_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,8,7,0,2] [9] [] t87801 = true := by
  decide +kernel
def t87800 : CertTree := (.conflictDup 4 6 8 10)
theorem t87800_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,0,7,9,2] [] [] t87800 = true := by
  decide +kernel
def t87799 : CertTree := (.conflictDup 3 5 5 7)
theorem t87799_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,9,7,0,2] [] [] t87799 = true := by
  decide +kernel
def t87798 : CertTree := (.branch false t127028 [(6,t127029),(8,t127030)])
theorem t87798_ok : checkTreeNode 11 72 10 [1,3,9,8,6,5,0,7,0,2] [] [] t87798 = true := by
  dsimp only [t87798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127028_ok,t127029_ok,t127030_ok]
  decide +kernel
def t87797 : CertTree := (.branch false t127024 [(2,t127025),(6,t127026),(8,t127027)])
theorem t87797_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,0,7,0,2] [9] [] t87797 = true := by
  dsimp only [t87797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127024_ok,t127025_ok,t127026_ok,t127027_ok]
  decide +kernel
def t87796 : CertTree := (.conflictDup 4 6 8 10)
theorem t87796_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,0,7,9,2] [8] [] t87796 = true := by
  decide +kernel
def t87795 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87795_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,9,7,0,2] [8] [] t87795 = true := by
  decide +kernel
def t87794 : CertTree := (.branch false t127020 [(2,t127021),(6,t127022),(8,t127023)])
theorem t87794_ok : checkTreeNode 11 72 10 [1,3,0,9,6,5,0,7,0,2] [8] [] t87794 = true := by
  dsimp only [t87794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127020_ok,t127021_ok,t127022_ok,t127023_ok]
  decide +kernel
def t87793 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730839478c41852082902),(2143,p 0x14948739c2108)] [])
theorem t87793_ok : checkTreeNode 11 72 10 [1,3,9,0,6,5,0,7,0,2] [8] [] t87793 = true := by
  decide +kernel
def t87792 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t87792_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,0,7,0,2] [9,8] [] t87792 = true := by
  decide +kernel
def t87791 : CertTree := (.advance 8 10 t127019)
theorem t87791_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,7,9,8,2] [] [] t87791 = true := by
  dsimp only [t87791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127019_ok]
  decide +kernel
def t87790 : CertTree := (.advance 8 10 t127018)
theorem t87790_ok : checkTreeNode 11 72 10 [1,3,0,9,6,5,7,0,8,2] [] [] t87790 = true := by
  dsimp only [t87790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127018_ok]
  decide +kernel
def t87789 : CertTree := (.conflictDup 1 3 5 7)
theorem t87789_ok : checkTreeNode 11 72 10 [1,3,9,0,6,5,7,0,8,2] [] [] t87789 = true := by
  decide +kernel
def t87788 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t87788_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,7,0,8,2] [9] [] t87788 = true := by
  decide +kernel
def t87787 : CertTree := (.conflictDup 4 6 8 10)
theorem t87787_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,7,8,9,2] [] [] t87787 = true := by
  decide +kernel
def t87786 : CertTree := (.conflictDup 3 5 6 8)
theorem t87786_ok : checkTreeNode 11 72 10 [1,3,0,9,6,5,7,8,0,2] [] [] t87786 = true := by
  decide +kernel
def t87785 : CertTree := (.conflictDup 1 3 5 7)
theorem t87785_ok : checkTreeNode 11 72 10 [1,3,9,0,6,5,7,8,0,2] [] [] t87785 = true := by
  decide +kernel
def t87784 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t87784_ok : checkTreeNode 11 72 10 [1,3,0,0,6,5,7,8,0,2] [9] [] t87784 = true := by
  decide +kernel
def t87783 : CertTree := (.conflictDup 4 6 8 10)
theorem t87783_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,7,0,9,2] [] [] t87783 = true := by
  decide +kernel
def t87782 : CertTree := (.branch false t127015 [(2,t127016),(8,t127017)])
theorem t87782_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,7,9,0,2] [] [] t87782 = true := by
  dsimp only [t87782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127015_ok,t127016_ok,t127017_ok]
  decide +kernel
def t87781 : CertTree := (.conflictDup 1 3 5 7)
theorem t87781_ok : checkTreeNode 11 72 10 [1,3,9,8,6,5,7,0,0,2] [] [] t87781 = true := by
  decide +kernel
def t87780 : CertTree := (.dual 9998 [(833,p 0x2aa94838a418420a34518828c2),(1667,p 0x54842018c6)] [])
theorem t87780_ok : checkTreeNode 11 72 10 [1,3,0,8,6,5,7,0,0,2] [9] [] t87780 = true := by
  decide +kernel
def t87779 : CertTree := (.advance 8 10 t127014)
theorem t87779_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,9,8,2] [] [] t87779 = true := by
  dsimp only [t87779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127014_ok]
  decide +kernel
def t87778 : CertTree := (.advance 8 10 t127013)
theorem t87778_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,9,0,8,2] [] [] t87778 = true := by
  dsimp only [t87778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127013_ok]
  decide +kernel
def t87777 : CertTree := (.conflictDup 0 3 3 5)
theorem t87777_ok : checkTreeNode 11 72 10 [1,3,9,7,6,5,0,0,8,2] [] [] t87777 = true := by
  decide +kernel
def t87776 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t87776_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,0,8,2] [9] [] t87776 = true := by
  decide +kernel
def t87775 : CertTree := (.conflictDup 4 6 8 10)
theorem t87775_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,8,9,2] [] [] t87775 = true := by
  decide +kernel
def t87774 : CertTree := (.branch false t127010 [(2,t127011),(8,t127012)])
theorem t87774_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,9,8,0,2] [] [] t87774 = true := by
  dsimp only [t87774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127010_ok,t127011_ok,t127012_ok]
  decide +kernel
def t87773 : CertTree := (.conflictDup 0 3 3 5)
theorem t87773_ok : checkTreeNode 11 72 10 [1,3,9,7,6,5,0,8,0,2] [] [] t87773 = true := by
  decide +kernel
def t87772 : CertTree := (.branch false t127006 [(2,t127007),(6,t127008),(8,t127009)])
theorem t87772_ok : checkTreeNode 11 72 10 [1,3,0,7,6,5,0,8,0,2] [9] [] t87772 = true := by
  dsimp only [t87772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127006_ok,t127007_ok,t127008_ok,t127009_ok]
  decide +kernel
def t52709 : CertTree := (.advance 8 10 t87851)
theorem t52709_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,6,8,7,2] [] [] t52709 = true := by
  dsimp only [t52709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87851_ok]
  decide +kernel
def t52708 : CertTree := (.advance 8 10 t87850)
theorem t52708_ok : checkTreeNode 11 72 9 [1,3,0,0,8,5,6,0,7,2] [] [] t52708 = true := by
  dsimp only [t52708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87850_ok]
  decide +kernel
def t52707 : CertTree := (.advance 8 10 t87849)
theorem t52707_ok : checkTreeNode 11 72 9 [1,3,0,8,0,5,6,0,7,2] [] [] t52707 = true := by
  dsimp only [t52707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87849_ok]
  decide +kernel
def t52706 : CertTree := (.conflictDup 1 3 5 7)
theorem t52706_ok : checkTreeNode 11 72 9 [1,3,8,0,0,5,6,0,7,2] [] [] t52706 = true := by
  decide +kernel
def t52705 : CertTree := (.dual 10000 [(3333,p 0x42102c91c318818c2),(6667,p 0x2108162108)] [])
theorem t52705_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,6,0,7,2] [8] [] t52705 = true := by
  decide +kernel
def t52704 : CertTree := (.branch false t87845 [(2,t87846),(3,t87847),(4,t87848)])
theorem t52704_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,6,7,8,2] [] [] t52704 = true := by
  dsimp only [t52704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87845_ok,t87846_ok,t87847_ok,t87848_ok]
  decide +kernel
def t52703 : CertTree := (.conflictDup 4 6 6 8)
theorem t52703_ok : checkTreeNode 11 72 9 [1,3,0,0,8,5,6,7,0,2] [] [] t52703 = true := by
  decide +kernel
def t52702 : CertTree := (.branch false t87841 [(2,t87842),(4,t87843),(8,t87844)])
theorem t52702_ok : checkTreeNode 11 72 9 [1,3,0,8,0,5,6,7,0,2] [] [] t52702 = true := by
  dsimp only [t52702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87841_ok,t87842_ok,t87843_ok,t87844_ok]
  decide +kernel
def t52701 : CertTree := (.conflictDup 1 3 5 7)
theorem t52701_ok : checkTreeNode 11 72 9 [1,3,8,0,0,5,6,7,0,2] [] [] t52701 = true := by
  decide +kernel
def t52700 : CertTree := (.dual 6 [(1,p 0x54a4a0524e44d24418820c2)] [])
theorem t52700_ok : checkTreeNode 11 72 9 [1,3,0,0,0,5,6,7,0,2] [8] [] t52700 = true := by
  decide +kernel
def t52699 : CertTree := (.branch false t87837 [(2,t87838),(3,t87839),(7,t87840)])
theorem t52699_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,6,0,8,2] [] [] t52699 = true := by
  dsimp only [t52699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87837_ok,t87838_ok,t87839_ok,t87840_ok]
  decide +kernel
def t52698 : CertTree := (.branch false t87833 [(2,t87834),(3,t87835),(8,t87836)])
theorem t52698_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,6,8,0,2] [] [] t52698 = true := by
  dsimp only [t52698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87833_ok,t87834_ok,t87835_ok,t87836_ok]
  decide +kernel
def t52697 : CertTree := (.branch false t87829 [(2,t87830),(7,t87831),(8,t87832)])
theorem t52697_ok : checkTreeNode 11 72 9 [1,3,0,8,7,5,6,0,0,2] [] [] t52697 = true := by
  dsimp only [t52697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87829_ok,t87830_ok,t87831_ok,t87832_ok]
  decide +kernel
def t52696 : CertTree := (.conflictDup 1 3 5 7)
theorem t52696_ok : checkTreeNode 11 72 9 [1,3,8,0,7,5,6,0,0,2] [] [] t52696 = true := by
  decide +kernel
def t52695 : CertTree := (.dual 9998 [(714,p 0xaaa520e290610828f34518828c2),(238,p 0x555210710830b1c318818c2),(238,p 0xa9084091c318818c2),(1429,p 0x1521081218c6)] [])
theorem t52695_ok : checkTreeNode 11 72 9 [1,3,0,0,7,5,6,0,0,2] [8] [] t52695 = true := by
  decide +kernel
def t52694 : CertTree := (.branch false t87825 [(2,t87826),(4,t87827),(7,t87828)])
theorem t52694_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,6,0,8,2] [] [] t52694 = true := by
  dsimp only [t52694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87825_ok,t87826_ok,t87827_ok,t87828_ok]
  decide +kernel
def t52693 : CertTree := (.branch false t87821 [(2,t87822),(4,t87823),(8,t87824)])
theorem t52693_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,6,8,0,2] [] [] t52693 = true := by
  dsimp only [t52693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87821_ok,t87822_ok,t87823_ok,t87824_ok]
  decide +kernel
def t52692 : CertTree := (.branch false t87817 [(2,t87818),(7,t87819),(8,t87820)])
theorem t52692_ok : checkTreeNode 11 72 9 [1,3,0,7,8,5,6,0,0,2] [] [] t52692 = true := by
  dsimp only [t52692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87817_ok,t87818_ok,t87819_ok,t87820_ok]
  decide +kernel
def t52691 : CertTree := (.conflictDup 1 3 5 7)
theorem t52691_ok : checkTreeNode 11 72 9 [1,3,8,7,0,5,6,0,0,2] [] [] t52691 = true := by
  decide +kernel
def t52690 : CertTree := (.branch false t87812 [(2,t87813),(4,t87814),(7,t87815),(8,t87816)])
theorem t52690_ok : checkTreeNode 11 72 9 [1,3,0,7,0,5,6,0,0,2] [8] [] t52690 = true := by
  dsimp only [t52690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87812_ok,t87813_ok,t87814_ok,t87815_ok,t87816_ok]
  decide +kernel
def t52689 : CertTree := (.advance 8 10 t87811)
theorem t52689_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,8,7,2] [] [] t52689 = true := by
  dsimp only [t52689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87811_ok]
  decide +kernel
def t52688 : CertTree := (.advance 8 10 t87810)
theorem t52688_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,8,0,7,2] [] [] t52688 = true := by
  dsimp only [t52688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87810_ok]
  decide +kernel
def t52687 : CertTree := (.advance 8 10 t87809)
theorem t52687_ok : checkTreeNode 11 72 9 [1,3,0,8,6,5,0,0,7,2] [] [] t52687 = true := by
  dsimp only [t52687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87809_ok]
  decide +kernel
def t52686 : CertTree := (.conflictDup 1 3 4 6)
theorem t52686_ok : checkTreeNode 11 72 9 [1,3,8,0,6,5,0,0,7,2] [] [] t52686 = true := by
  decide +kernel
def t52685 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t52685_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,0,7,2] [8] [] t52685 = true := by
  decide +kernel
def t52684 : CertTree := (.branch false t87805 [(2,t87806),(3,t87807),(6,t87808)])
theorem t52684_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,7,8,2] [] [] t52684 = true := by
  dsimp only [t52684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87805_ok,t87806_ok,t87807_ok,t87808_ok]
  decide +kernel
def t52683 : CertTree := (.branch false t87801 [(2,t87802),(3,t87803),(8,t87804)])
theorem t52683_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,8,7,0,2] [] [] t52683 = true := by
  dsimp only [t52683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87801_ok,t87802_ok,t87803_ok,t87804_ok]
  decide +kernel
def t52682 : CertTree := (.branch false t87797 [(2,t87798),(6,t87799),(8,t87800)])
theorem t52682_ok : checkTreeNode 11 72 9 [1,3,0,8,6,5,0,7,0,2] [] [] t52682 = true := by
  dsimp only [t52682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87797_ok,t87798_ok,t87799_ok,t87800_ok]
  decide +kernel
def t52681 : CertTree := (.conflictDup 1 3 4 6)
theorem t52681_ok : checkTreeNode 11 72 9 [1,3,8,0,6,5,0,7,0,2] [] [] t52681 = true := by
  decide +kernel
def t52680 : CertTree := (.branch false t87792 [(2,t87793),(3,t87794),(6,t87795),(8,t87796)])
theorem t52680_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,0,7,0,2] [8] [] t52680 = true := by
  dsimp only [t52680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87792_ok,t87793_ok,t87794_ok,t87795_ok,t87796_ok]
  decide +kernel
def t52679 : CertTree := (.branch false t87788 [(2,t87789),(3,t87790),(7,t87791)])
theorem t52679_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,7,0,8,2] [] [] t52679 = true := by
  dsimp only [t52679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87788_ok,t87789_ok,t87790_ok,t87791_ok]
  decide +kernel
def t52678 : CertTree := (.branch false t87784 [(2,t87785),(3,t87786),(8,t87787)])
theorem t52678_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,7,8,0,2] [] [] t52678 = true := by
  dsimp only [t52678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87784_ok,t87785_ok,t87786_ok,t87787_ok]
  decide +kernel
def t52677 : CertTree := (.branch false t87780 [(2,t87781),(7,t87782),(8,t87783)])
theorem t52677_ok : checkTreeNode 11 72 9 [1,3,0,8,6,5,7,0,0,2] [] [] t52677 = true := by
  dsimp only [t52677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87780_ok,t87781_ok,t87782_ok,t87783_ok]
  decide +kernel
def t52676 : CertTree := (.conflictDup 0 3 5 7)
theorem t52676_ok : checkTreeNode 11 72 9 [1,3,8,0,6,5,7,0,0,2] [] [] t52676 = true := by
  decide +kernel
def t52675 : CertTree := (.dual 10001 [(435,p 0xaaa520e210610828f2c518828c2),(435,p 0x2aa90838d1c318818c2),(1304,p 0x2a990838b1c318818c2),(869,p 0x1521081618c6)] [])
theorem t52675_ok : checkTreeNode 11 72 9 [1,3,0,0,6,5,7,0,0,2] [8] [] t52675 = true := by
  decide +kernel
def t52674 : CertTree := (.branch false t87776 [(2,t87777),(6,t87778),(7,t87779)])
theorem t52674_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,0,0,8,2] [] [] t52674 = true := by
  dsimp only [t52674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87776_ok,t87777_ok,t87778_ok,t87779_ok]
  decide +kernel
def t52673 : CertTree := (.branch false t87772 [(2,t87773),(6,t87774),(8,t87775)])
theorem t52673_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,0,8,0,2] [] [] t52673 = true := by
  dsimp only [t52673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87772_ok,t87773_ok,t87774_ok,t87775_ok]
  decide +kernel
def t52672 : CertTree := (.conflictDup 3 5 5 7)
theorem t52672_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,8,0,0,2] [] [] t52672 = true := by
  decide +kernel
def t52671 : CertTree := (.conflictDup 1 3 4 6)
theorem t52671_ok : checkTreeNode 11 72 9 [1,3,8,7,6,5,0,0,0,2] [] [] t52671 = true := by
  decide +kernel
def t52670 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t52670_ok : checkTreeNode 11 72 9 [1,3,0,7,6,5,0,0,0,2] [8] [] t52670 = true := by
  decide +kernel
def t26969 : CertTree := (.branch false t52705 [(2,t52706),(3,t52707),(4,t52708),(7,t52709)])
theorem t26969_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,6,0,7,2] [] [] t26969 = true := by
  dsimp only [t26969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52705_ok,t52706_ok,t52707_ok,t52708_ok,t52709_ok]
  decide +kernel
def t26968 : CertTree := (.branch false t52700 [(2,t52701),(3,t52702),(4,t52703),(8,t52704)])
theorem t26968_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,6,7,0,2] [] [] t26968 = true := by
  dsimp only [t26968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52700_ok,t52701_ok,t52702_ok,t52703_ok,t52704_ok]
  decide +kernel
def t26967 : CertTree := (.branch false t52695 [(2,t52696),(3,t52697),(7,t52698),(8,t52699)])
theorem t26967_ok : checkTreeNode 11 72 8 [1,3,0,0,7,5,6,0,0,2] [] [] t26967 = true := by
  dsimp only [t26967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52695_ok,t52696_ok,t52697_ok,t52698_ok,t52699_ok]
  decide +kernel
def t26966 : CertTree := (.branch false t52690 [(2,t52691),(4,t52692),(7,t52693),(8,t52694)])
theorem t26966_ok : checkTreeNode 11 72 8 [1,3,0,7,0,5,6,0,0,2] [] [] t26966 = true := by
  dsimp only [t26966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52690_ok,t52691_ok,t52692_ok,t52693_ok,t52694_ok]
  decide +kernel
def t26965 : CertTree := (.conflictDup 0 3 5 7)
theorem t26965_ok : checkTreeNode 11 72 8 [1,3,7,0,0,5,6,0,0,2] [] [] t26965 = true := by
  decide +kernel
def t26964 : CertTree := (.dual 10002 [(714,p 0x1554a41c420c3cd24418820c2),(715,p 0x1554841c420c3cd24418820c2),(1428,p 0x54842069218c6)] [])
theorem t26964_ok : checkTreeNode 11 72 8 [1,3,0,0,0,5,6,0,0,2] [7] [] t26964 = true := by
  decide +kernel
def t26963 : CertTree := (.branch false t52685 [(2,t52686),(3,t52687),(6,t52688),(7,t52689)])
theorem t26963_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,0,0,7,2] [] [] t26963 = true := by
  dsimp only [t26963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52685_ok,t52686_ok,t52687_ok,t52688_ok,t52689_ok]
  decide +kernel
def t26962 : CertTree := (.branch false t52680 [(2,t52681),(3,t52682),(6,t52683),(8,t52684)])
theorem t26962_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,0,7,0,2] [] [] t26962 = true := by
  dsimp only [t26962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52680_ok,t52681_ok,t52682_ok,t52683_ok,t52684_ok]
  decide +kernel
def t26961 : CertTree := (.branch false t52675 [(2,t52676),(3,t52677),(7,t52678),(8,t52679)])
theorem t26961_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,7,0,0,2] [] [] t26961 = true := by
  dsimp only [t26961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52675_ok,t52676_ok,t52677_ok,t52678_ok,t52679_ok]
  decide +kernel
def t26960 : CertTree := (.branch false t52670 [(2,t52671),(6,t52672),(7,t52673),(8,t52674)])
theorem t26960_ok : checkTreeNode 11 72 8 [1,3,0,7,6,5,0,0,0,2] [] [] t26960 = true := by
  dsimp only [t26960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52670_ok,t52671_ok,t52672_ok,t52673_ok,t52674_ok]
  decide +kernel
def t26959 : CertTree := (.conflictDup 0 3 4 6)
theorem t26959_ok : checkTreeNode 11 72 8 [1,3,7,0,6,5,0,0,0,2] [] [] t26959 = true := by
  decide +kernel
def t26958 : CertTree := (.dual 4 [(1,p 0x155511ce60e728d24318818c2)] [])
theorem t26958_ok : checkTreeNode 11 72 8 [1,3,0,0,6,5,0,0,0,2] [7] [] t26958 = true := by
  decide +kernel
def t11084 : CertTree := (.branch false t26964 [(2,t26965),(3,t26966),(4,t26967),(7,t26968),(8,t26969)])
theorem t11084_ok : checkTreeNode 11 72 7 [1,3,0,0,0,5,6,0,0,2] [] [] t11084 = true := by
  dsimp only [t11084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26964_ok,t26965_ok,t26966_ok,t26967_ok,t26968_ok,t26969_ok]
  decide +kernel
def t11083 : CertTree := (.branch false t26958 [(2,t26959),(3,t26960),(6,t26961),(7,t26962),(8,t26963)])
theorem t11083_ok : checkTreeNode 11 72 7 [1,3,0,0,6,5,0,0,0,2] [] [] t11083 = true := by
  dsimp only [t11083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26958_ok,t26959_ok,t26960_ok,t26961_ok,t26962_ok,t26963_ok]
  decide +kernel
end Pure11L72
