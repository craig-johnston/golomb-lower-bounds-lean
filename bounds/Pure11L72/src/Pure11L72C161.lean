import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221979 : CertTree := (.conflictDup 3 6 6 9)
theorem t221979_ok : checkTreeNode 11 72 15 [1,0,10,3,9,8,14,4,2,5] [] [] t221979 = true := by
  decide +kernel
def t221978 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t221978_ok : checkTreeNode 11 72 15 [1,14,10,3,9,8,0,4,2,5] [] [] t221978 = true := by
  decide +kernel
def t221977 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t221977_ok : checkTreeNode 11 72 15 [1,0,10,3,9,8,0,4,2,5] [14] [] t221977 = true := by
  decide +kernel
def t221976 : CertTree := (.conflictDup 4 6 6 8)
theorem t221976_ok : checkTreeNode 11 72 15 [1,0,9,3,10,8,14,4,2,5] [] [] t221976 = true := by
  decide +kernel
def t221975 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t221975_ok : checkTreeNode 11 72 15 [1,14,9,3,10,8,0,4,2,5] [] [] t221975 = true := by
  decide +kernel
def t221974 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t221974_ok : checkTreeNode 11 72 15 [1,0,9,3,10,8,0,4,2,5] [14] [] t221974 = true := by
  decide +kernel
def t221973 : CertTree := (.conflictDup 0 3 6 10)
theorem t221973_ok : checkTreeNode 11 72 15 [1,9,14,3,12,8,13,4,2,5] [] [] t221973 = true := by
  decide +kernel
def t221972 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221972_ok : checkTreeNode 11 72 15 [1,9,0,3,12,8,13,4,2,5] [14] [] t221972 = true := by
  decide +kernel
def t211271 : CertTree := (.branch false t221977 [(1,t221978),(6,t221979)])
theorem t211271_ok : checkTreeNode 11 72 14 [1,0,10,3,9,8,0,4,2,5] [] [] t211271 = true := by
  dsimp only [t211271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221977_ok,t221978_ok,t221979_ok]
  decide +kernel
def t211270 : CertTree := (.branch false t221974 [(1,t221975),(6,t221976)])
theorem t211270_ok : checkTreeNode 11 72 14 [1,0,9,3,10,8,0,4,2,5] [] [] t211270 = true := by
  dsimp only [t211270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221974_ok,t221975_ok,t221976_ok]
  decide +kernel
def t211269 : CertTree := (.conflictDup 3 5 6 8)
theorem t211269_ok : checkTreeNode 11 72 14 [1,9,0,3,13,8,12,4,2,5] [] [] t211269 = true := by
  decide +kernel
def t211268 : CertTree := (.conflictDup 0 3 6 10)
theorem t211268_ok : checkTreeNode 11 72 14 [1,9,13,3,0,8,12,4,2,5] [] [] t211268 = true := by
  decide +kernel
def t211267 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t211267_ok : checkTreeNode 11 72 14 [1,9,0,3,0,8,12,4,2,5] [13] [] t211267 = true := by
  decide +kernel
def t211266 : CertTree := (.branch false t221972 [(2,t221973)])
theorem t211266_ok : checkTreeNode 11 72 14 [1,9,0,3,12,8,13,4,2,5] [] [] t211266 = true := by
  dsimp only [t211266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221972_ok,t221973_ok]
  decide +kernel
def t211265 : CertTree := (.conflictDup 0 3 3 6)
theorem t211265_ok : checkTreeNode 11 72 14 [1,9,13,3,12,8,0,4,2,5] [] [] t211265 = true := by
  decide +kernel
def t211264 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t211264_ok : checkTreeNode 11 72 14 [1,9,0,3,12,8,0,4,2,5] [13] [] t211264 = true := by
  decide +kernel
def t211263 : CertTree := (.conflictDup 1 4 6 10)
theorem t211263_ok : checkTreeNode 11 72 14 [1,9,12,3,0,8,13,4,2,5] [] [] t211263 = true := by
  decide +kernel
def t211262 : CertTree := (.conflictDup 1 3 4 6)
theorem t211262_ok : checkTreeNode 11 72 14 [1,9,12,3,13,8,0,4,2,5] [] [] t211262 = true := by
  decide +kernel
def t211261 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t211261_ok : checkTreeNode 11 72 14 [1,9,12,3,0,8,0,4,2,5] [13] [] t211261 = true := by
  decide +kernel
def t190517 : CertTree := (.conflictDup 3 5 7 10)
theorem t190517_ok : checkTreeNode 11 72 13 [1,0,4,12,3,6,11,8,2,5] [] [] t190517 = true := by
  decide +kernel
def t190516 : CertTree := (.conflictDup 0 3 5 7)
theorem t190516_ok : checkTreeNode 11 72 13 [1,12,4,0,3,6,11,8,2,5] [] [] t190516 = true := by
  decide +kernel
def t190515 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t190515_ok : checkTreeNode 11 72 13 [1,0,4,0,3,6,11,8,2,5] [12] [] t190515 = true := by
  decide +kernel
def t190323 : CertTree := (.advance 2 4 t211271)
theorem t190323_ok : checkTreeNode 11 72 13 [1,0,10,3,9,8,0,4,2,5] [] [] t190323 = true := by
  dsimp only [t190323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211271_ok]
  decide +kernel
def t190322 : CertTree := (.advance 3 5 t211270)
theorem t190322_ok : checkTreeNode 11 72 13 [1,0,9,3,10,8,0,4,2,5] [] [] t190322 = true := by
  dsimp only [t190322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211270_ok]
  decide +kernel
def t190321 : CertTree := (.branch false t211267 [(2,t211268),(4,t211269)])
theorem t190321_ok : checkTreeNode 11 72 13 [1,9,0,3,0,8,12,4,2,5] [] [] t190321 = true := by
  dsimp only [t190321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211267_ok,t211268_ok,t211269_ok]
  decide +kernel
def t190320 : CertTree := (.branch false t211264 [(2,t211265),(6,t211266)])
theorem t190320_ok : checkTreeNode 11 72 13 [1,9,0,3,12,8,0,4,2,5] [] [] t190320 = true := by
  dsimp only [t190320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211264_ok,t211265_ok,t211266_ok]
  decide +kernel
def t190319 : CertTree := (.branch false t211261 [(4,t211262),(6,t211263)])
theorem t190319_ok : checkTreeNode 11 72 13 [1,9,12,3,0,8,0,4,2,5] [] [] t190319 = true := by
  dsimp only [t190319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211261_ok,t211262_ok,t211263_ok]
  decide +kernel
def t190318 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t190318_ok : checkTreeNode 11 72 13 [1,9,0,3,0,8,0,4,2,5] [12] [] t190318 = true := by
  decide +kernel
def t160801 : CertTree := (.conflictDup 3 6 6 10)
theorem t160801_ok : checkTreeNode 11 72 12 [1,0,4,11,3,9,10,6,2,5] [] [] t160801 = true := by
  decide +kernel
def t160800 : CertTree := (.conflictDup 0 3 6 8)
theorem t160800_ok : checkTreeNode 11 72 12 [1,11,4,0,3,9,10,6,2,5] [] [] t160800 = true := by
  decide +kernel
def t160799 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t160799_ok : checkTreeNode 11 72 12 [1,0,4,0,3,9,10,6,2,5] [11] [] t160799 = true := by
  decide +kernel
def t160798 : CertTree := (.branch false t190515 [(1,t190516),(3,t190517)])
theorem t160798_ok : checkTreeNode 11 72 12 [1,0,4,0,3,6,11,8,2,5] [] [] t160798 = true := by
  dsimp only [t160798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190515_ok,t190516_ok,t190517_ok]
  decide +kernel
def t160797 : CertTree := (.conflictDup 2 4 7 10)
theorem t160797_ok : checkTreeNode 11 72 12 [1,0,4,11,3,6,0,8,2,5] [] [] t160797 = true := by
  decide +kernel
def t160796 : CertTree := (.conflictDup 1 3 7 10)
theorem t160796_ok : checkTreeNode 11 72 12 [1,11,4,0,3,6,0,8,2,5] [] [] t160796 = true := by
  decide +kernel
def t160795 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t160795_ok : checkTreeNode 11 72 12 [1,0,4,0,3,6,0,8,2,5] [11] [] t160795 = true := by
  decide +kernel
def t160794 : CertTree := (.conflictDup 2 5 7 9)
theorem t160794_ok : checkTreeNode 11 72 12 [1,0,4,6,3,0,8,11,2,5] [] [] t160794 = true := by
  decide +kernel
def t160793 : CertTree := (.dual 16 [(1,p 0x54a41c520c2105162882),(1,p 0x152907162882)] [])
theorem t160793_ok : checkTreeNode 11 72 12 [1,0,4,6,3,11,8,0,2,5] [] [] t160793 = true := by
  decide +kernel
def t160792 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160792_ok : checkTreeNode 11 72 12 [1,11,4,6,3,0,8,0,2,5] [] [] t160792 = true := by
  decide +kernel
def t160791 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t160791_ok : checkTreeNode 11 72 12 [1,0,4,6,3,0,8,0,2,5] [11] [] t160791 = true := by
  decide +kernel
def t160790 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t160790_ok : checkTreeNode 11 72 12 [1,0,4,0,3,6,11,5,2,8] [] [] t160790 = true := by
  decide +kernel
def t160789 : CertTree := (.conflictDup 2 4 7 10)
theorem t160789_ok : checkTreeNode 11 72 12 [1,0,4,11,3,6,0,5,2,8] [] [] t160789 = true := by
  decide +kernel
def t160788 : CertTree := (.conflictDup 1 3 7 10)
theorem t160788_ok : checkTreeNode 11 72 12 [1,11,4,0,3,6,0,5,2,8] [] [] t160788 = true := by
  decide +kernel
def t160787 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t160787_ok : checkTreeNode 11 72 12 [1,0,4,0,3,6,0,5,2,8] [11] [] t160787 = true := by
  decide +kernel
def t160549 : CertTree := (.advance 3 5 t190323)
theorem t160549_ok : checkTreeNode 11 72 12 [1,0,10,3,9,8,0,4,2,5] [] [] t160549 = true := by
  dsimp only [t160549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190323_ok]
  decide +kernel
def t160548 : CertTree := (.advance 2 4 t190322)
theorem t160548_ok : checkTreeNode 11 72 12 [1,0,9,3,10,8,0,4,2,5] [] [] t160548 = true := by
  dsimp only [t160548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190322_ok]
  decide +kernel
def t160547 : CertTree := (.branch false t190318 [(2,t190319),(4,t190320),(6,t190321)])
theorem t160547_ok : checkTreeNode 11 72 12 [1,9,0,3,0,8,0,4,2,5] [] [] t160547 = true := by
  dsimp only [t160547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190318_ok,t190319_ok,t190320_ok,t190321_ok]
  decide +kernel
def t124453 : CertTree := (.branch false t160799 [(1,t160800),(3,t160801)])
theorem t124453_ok : checkTreeNode 11 72 11 [1,0,4,0,3,9,10,6,2,5] [] [] t124453 = true := by
  dsimp only [t124453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160799_ok,t160800_ok,t160801_ok]
  decide +kernel
def t124452 : CertTree := (.conflictDup 3 5 7 10)
theorem t124452_ok : checkTreeNode 11 72 11 [1,0,4,10,3,9,0,6,2,5] [] [] t124452 = true := by
  decide +kernel
def t124451 : CertTree := (.dual 10000 [(3333,p 0x1ce7162106),(6667,p 0x39ce)] [])
theorem t124451_ok : checkTreeNode 11 72 11 [1,10,4,0,3,9,0,6,2,5] [] [] t124451 = true := by
  decide +kernel
def t124450 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124450_ok : checkTreeNode 11 72 11 [1,0,4,0,3,9,0,6,2,5] [10] [] t124450 = true := by
  decide +kernel
def t124449 : CertTree := (.conflictDup 1 3 7 9)
theorem t124449_ok : checkTreeNode 11 72 11 [1,8,4,0,3,0,6,10,2,5] [] [] t124449 = true := by
  decide +kernel
def t124448 : CertTree := (.conflictDup 0 3 4 6)
theorem t124448_ok : checkTreeNode 11 72 11 [1,8,4,0,3,10,6,0,2,5] [] [] t124448 = true := by
  decide +kernel
def t124447 : CertTree := (.conflictDup 0 3 3 5)
theorem t124447_ok : checkTreeNode 11 72 11 [1,8,4,10,3,0,6,0,2,5] [] [] t124447 = true := by
  decide +kernel
def t124446 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t124446_ok : checkTreeNode 11 72 11 [1,8,4,0,3,0,6,0,2,5] [10] [] t124446 = true := by
  decide +kernel
def t124445 : CertTree := (.branch false t160795 [(1,t160796),(3,t160797),(6,t160798)])
theorem t124445_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,0,8,2,5] [] [] t124445 = true := by
  dsimp only [t124445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160795_ok,t160796_ok,t160797_ok,t160798_ok]
  decide +kernel
def t124444 : CertTree := (.conflictDup 4 7 7 10)
theorem t124444_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,8,10,2,5] [] [] t124444 = true := by
  decide +kernel
def t124443 : CertTree := (.conflictDup 2 4 5 7)
theorem t124443_ok : checkTreeNode 11 72 11 [1,0,4,10,3,6,8,0,2,5] [] [] t124443 = true := by
  decide +kernel
def t124442 : CertTree := (.conflictDup 1 3 5 7)
theorem t124442_ok : checkTreeNode 11 72 11 [1,10,4,0,3,6,8,0,2,5] [] [] t124442 = true := by
  decide +kernel
def t124441 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t124441_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,8,0,2,5] [10] [] t124441 = true := by
  decide +kernel
def t124440 : CertTree := (.branch false t160791 [(1,t160792),(5,t160793),(7,t160794)])
theorem t124440_ok : checkTreeNode 11 72 11 [1,0,4,6,3,0,8,0,2,5] [] [] t124440 = true := by
  dsimp only [t124440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160791_ok,t160792_ok,t160793_ok,t160794_ok]
  decide +kernel
def t124439 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(833,p 0x14840e1882)] [])
theorem t124439_ok : checkTreeNode 11 72 11 [1,0,4,0,3,9,10,5,2,6] [] [] t124439 = true := by
  decide +kernel
def t124438 : CertTree := (.conflictDup 3 5 7 10)
theorem t124438_ok : checkTreeNode 11 72 11 [1,0,4,10,3,9,0,5,2,6] [] [] t124438 = true := by
  decide +kernel
def t124437 : CertTree := (.dual 10000 [(3333,p 0x1ce7162106),(6667,p 0x39ce)] [])
theorem t124437_ok : checkTreeNode 11 72 11 [1,10,4,0,3,9,0,5,2,6] [] [] t124437 = true := by
  decide +kernel
def t124436 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124436_ok : checkTreeNode 11 72 11 [1,0,4,0,3,9,0,5,2,6] [10] [] t124436 = true := by
  decide +kernel
def t124435 : CertTree := (.branch false t160787 [(1,t160788),(3,t160789),(6,t160790)])
theorem t124435_ok : checkTreeNode 11 72 11 [1,0,4,0,3,6,0,5,2,8] [] [] t124435 = true := by
  dsimp only [t124435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160787_ok,t160788_ok,t160789_ok,t160790_ok]
  decide +kernel
def t124434 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t124434_ok : checkTreeNode 11 72 11 [1,0,4,0,3,5,6,10,2,7] [] [] t124434 = true := by
  decide +kernel
def t124433 : CertTree := (.conflictDup 2 4 4 7)
theorem t124433_ok : checkTreeNode 11 72 11 [1,0,4,10,3,5,6,0,2,7] [] [] t124433 = true := by
  decide +kernel
def t124432 : CertTree := (.conflictDup 0 2 5 7)
theorem t124432_ok : checkTreeNode 11 72 11 [1,10,4,0,3,5,6,0,2,7] [] [] t124432 = true := by
  decide +kernel
def t124431 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t124431_ok : checkTreeNode 11 72 11 [1,0,4,0,3,5,6,0,2,7] [10] [] t124431 = true := by
  decide +kernel
def t124249 : CertTree := (.dual 4 [(1,p 0x48a1082),(1,p 0x38a1082)] [])
theorem t124249_ok : checkTreeNode 11 72 11 [1,0,0,3,9,8,10,4,2,5] [] [] t124249 = true := by
  decide +kernel
def t124248 : CertTree := (.advance 7 10 t160549)
theorem t124248_ok : checkTreeNode 11 72 11 [1,0,10,3,9,8,0,4,2,5] [] [] t124248 = true := by
  dsimp only [t124248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160549_ok]
  decide +kernel
def t124247 : CertTree := (.conflictDup 0 2 7 10)
theorem t124247_ok : checkTreeNode 11 72 11 [1,10,0,3,9,8,0,4,2,5] [] [] t124247 = true := by
  decide +kernel
def t124246 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t124246_ok : checkTreeNode 11 72 11 [1,0,0,3,9,8,0,4,2,5] [10] [] t124246 = true := by
  decide +kernel
def t124245 : CertTree := (.dual 10002 [(833,p 0x1a314818a3122082),(834,p 0x1a314814a3122082)] [])
theorem t124245_ok : checkTreeNode 11 72 11 [1,0,9,3,0,8,10,4,2,5] [] [] t124245 = true := by
  decide +kernel
def t124244 : CertTree := (.advance 7 10 t160548)
theorem t124244_ok : checkTreeNode 11 72 11 [1,0,9,3,10,8,0,4,2,5] [] [] t124244 = true := by
  dsimp only [t124244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160548_ok]
  decide +kernel
def t124243 : CertTree := (.conflictDup 0 2 7 10)
theorem t124243_ok : checkTreeNode 11 72 11 [1,10,9,3,0,8,0,4,2,5] [] [] t124243 = true := by
  decide +kernel
def t124242 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t124242_ok : checkTreeNode 11 72 11 [1,0,9,3,0,8,0,4,2,5] [10] [] t124242 = true := by
  decide +kernel
def t124241 : CertTree := (.advance 7 10 t160547)
theorem t124241_ok : checkTreeNode 11 72 11 [1,9,0,3,0,8,0,4,2,5] [] [] t124241 = true := by
  dsimp only [t124241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160547_ok]
  decide +kernel
def t124240 : CertTree := (.conflictDup 5 7 7 10)
theorem t124240_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,10,4,2,9] [] [] t124240 = true := by
  decide +kernel
def t124239 : CertTree := (.conflictDup 4 6 7 10)
theorem t124239_ok : checkTreeNode 11 72 11 [1,7,0,3,10,5,0,4,2,9] [] [] t124239 = true := by
  decide +kernel
def t124238 : CertTree := (.dual 4 [(1,p 0x1120e61a3148)] [])
theorem t124238_ok : checkTreeNode 11 72 11 [1,7,10,3,0,5,0,4,2,9] [] [] t124238 = true := by
  decide +kernel
def t124237 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124237_ok : checkTreeNode 11 72 11 [1,7,0,3,0,5,0,4,2,9] [10] [] t124237 = true := by
  decide +kernel
def t85573 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t85573_ok : checkTreeNode 11 72 10 [1,0,4,0,3,0,9,6,2,5] [] [] t85573 = true := by
  decide +kernel
def t85572 : CertTree := (.branch false t124450 [(1,t124451),(3,t124452),(6,t124453)])
theorem t85572_ok : checkTreeNode 11 72 10 [1,0,4,0,3,9,0,6,2,5] [] [] t85572 = true := by
  dsimp only [t85572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124450_ok,t124451_ok,t124452_ok,t124453_ok]
  decide +kernel
def t85571 : CertTree := (.conflictDup 2 4 7 10)
theorem t85571_ok : checkTreeNode 11 72 10 [1,0,4,9,3,0,0,6,2,5] [] [] t85571 = true := by
  decide +kernel
def t85570 : CertTree := (.conflictDup 1 3 7 10)
theorem t85570_ok : checkTreeNode 11 72 10 [1,9,4,0,3,0,0,6,2,5] [] [] t85570 = true := by
  decide +kernel
def t85569 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t85569_ok : checkTreeNode 11 72 10 [1,0,4,0,3,0,0,6,2,5] [9] [] t85569 = true := by
  decide +kernel
def t85568 : CertTree := (.conflictDup 4 6 7 9)
theorem t85568_ok : checkTreeNode 11 72 10 [1,0,4,0,3,8,6,9,2,5] [] [] t85568 = true := by
  decide +kernel
def t85567 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t85567_ok : checkTreeNode 11 72 10 [1,0,4,9,3,8,6,0,2,5] [] [] t85567 = true := by
  decide +kernel
def t85566 : CertTree := (.conflictDup 0 3 5 7)
theorem t85566_ok : checkTreeNode 11 72 10 [1,9,4,0,3,8,6,0,2,5] [] [] t85566 = true := by
  decide +kernel
def t85565 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85565_ok : checkTreeNode 11 72 10 [1,0,4,0,3,8,6,0,2,5] [9] [] t85565 = true := by
  decide +kernel
def t85564 : CertTree := (.conflictDup 3 5 7 9)
theorem t85564_ok : checkTreeNode 11 72 10 [1,0,4,8,3,0,6,9,2,5] [] [] t85564 = true := by
  decide +kernel
def t85563 : CertTree := (.conflictDup 2 5 5 7)
theorem t85563_ok : checkTreeNode 11 72 10 [1,0,4,8,3,9,6,0,2,5] [] [] t85563 = true := by
  decide +kernel
def t85562 : CertTree := (.dual 10001 [(1429,p 0x2a4a0e3c63143188),(1428,p 0x9420318c),(2857,p 0x318c)] [])
theorem t85562_ok : checkTreeNode 11 72 10 [1,9,4,8,3,0,6,0,2,5] [] [] t85562 = true := by
  decide +kernel
def t85561 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85561_ok : checkTreeNode 11 72 10 [1,0,4,8,3,0,6,0,2,5] [9] [] t85561 = true := by
  decide +kernel
def t85560 : CertTree := (.branch false t124446 [(3,t124447),(5,t124448),(7,t124449)])
theorem t85560_ok : checkTreeNode 11 72 10 [1,8,4,0,3,0,6,0,2,5] [] [] t85560 = true := by
  dsimp only [t85560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124446_ok,t124447_ok,t124448_ok,t124449_ok]
  decide +kernel
def t85559 : CertTree := (.advance 7 9 t124445)
theorem t85559_ok : checkTreeNode 11 72 10 [1,0,4,0,3,6,0,8,2,5] [] [] t85559 = true := by
  dsimp only [t85559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124445_ok]
  decide +kernel
def t85558 : CertTree := (.branch false t124441 [(1,t124442),(3,t124443),(7,t124444)])
theorem t85558_ok : checkTreeNode 11 72 10 [1,0,4,0,3,6,8,0,2,5] [] [] t85558 = true := by
  dsimp only [t85558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124441_ok,t124442_ok,t124443_ok,t124444_ok]
  decide +kernel
def t85557 : CertTree := (.advance 2 4 t124440)
theorem t85557_ok : checkTreeNode 11 72 10 [1,0,4,6,3,0,8,0,2,5] [] [] t85557 = true := by
  dsimp only [t85557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124440_ok]
  decide +kernel
def t85556 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0x68c628b14830e1882)] [])
theorem t85556_ok : checkTreeNode 11 72 10 [1,0,4,0,3,0,9,5,2,6] [] [] t85556 = true := by
  decide +kernel
def t85555 : CertTree := (.branch false t124436 [(1,t124437),(3,t124438),(6,t124439)])
theorem t85555_ok : checkTreeNode 11 72 10 [1,0,4,0,3,9,0,5,2,6] [] [] t85555 = true := by
  dsimp only [t85555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124436_ok,t124437_ok,t124438_ok,t124439_ok]
  decide +kernel
def t85554 : CertTree := (.conflictDup 2 4 7 10)
theorem t85554_ok : checkTreeNode 11 72 10 [1,0,4,9,3,0,0,5,2,6] [] [] t85554 = true := by
  decide +kernel
def t85553 : CertTree := (.conflictDup 1 3 7 10)
theorem t85553_ok : checkTreeNode 11 72 10 [1,9,4,0,3,0,0,5,2,6] [] [] t85553 = true := by
  decide +kernel
def t85552 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t85552_ok : checkTreeNode 11 72 10 [1,0,4,0,3,0,0,5,2,6] [9] [] t85552 = true := by
  decide +kernel
def t85551 : CertTree := (.advance 8 10 t124435)
theorem t85551_ok : checkTreeNode 11 72 10 [1,0,4,0,3,6,0,5,2,8] [] [] t85551 = true := by
  dsimp only [t85551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124435_ok]
  decide +kernel
def t85550 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t85550_ok : checkTreeNode 11 72 10 [1,0,4,0,3,7,5,9,2,6] [] [] t85550 = true := by
  decide +kernel
def t85549 : CertTree := (.conflictDup 3 5 5 7)
theorem t85549_ok : checkTreeNode 11 72 10 [1,0,4,9,3,7,5,0,2,6] [] [] t85549 = true := by
  decide +kernel
def t85548 : CertTree := (.conflictDup 0 2 4 6)
theorem t85548_ok : checkTreeNode 11 72 10 [1,9,4,0,3,7,5,0,2,6] [] [] t85548 = true := by
  decide +kernel
def t85547 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t85547_ok : checkTreeNode 11 72 10 [1,0,4,0,3,7,5,0,2,6] [9] [] t85547 = true := by
  decide +kernel
def t85546 : CertTree := (.conflictDup 2 4 7 9)
theorem t85546_ok : checkTreeNode 11 72 10 [1,0,4,7,3,0,5,9,2,6] [] [] t85546 = true := by
  decide +kernel
def t85545 : CertTree := (.conflictDup 2 5 5 7)
theorem t85545_ok : checkTreeNode 11 72 10 [1,0,4,7,3,9,5,0,2,6] [] [] t85545 = true := by
  decide +kernel
def t85544 : CertTree := (.conflictDup 0 2 3 5)
theorem t85544_ok : checkTreeNode 11 72 10 [1,9,4,7,3,0,5,0,2,6] [] [] t85544 = true := by
  decide +kernel
def t85543 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t85543_ok : checkTreeNode 11 72 10 [1,0,4,7,3,0,5,0,2,6] [9] [] t85543 = true := by
  decide +kernel
def t85542 : CertTree := (.branch false t124431 [(1,t124432),(3,t124433),(7,t124434)])
theorem t85542_ok : checkTreeNode 11 72 10 [1,0,4,0,3,5,6,0,2,7] [] [] t85542 = true := by
  dsimp only [t85542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124431_ok,t124432_ok,t124433_ok,t124434_ok]
  decide +kernel
def t85396 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082)] [])
theorem t85396_ok : checkTreeNode 11 72 10 [1,0,0,3,0,8,9,4,2,5] [] [] t85396 = true := by
  decide +kernel
def t85395 : CertTree := (.branch false t124246 [(1,t124247),(2,t124248),(6,t124249)])
theorem t85395_ok : checkTreeNode 11 72 10 [1,0,0,3,9,8,0,4,2,5] [] [] t85395 = true := by
  dsimp only [t85395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124246_ok,t124247_ok,t124248_ok,t124249_ok]
  decide +kernel
def t85394 : CertTree := (.branch false t124242 [(1,t124243),(4,t124244),(6,t124245)])
theorem t85394_ok : checkTreeNode 11 72 10 [1,0,9,3,0,8,0,4,2,5] [] [] t85394 = true := by
  dsimp only [t85394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124242_ok,t124243_ok,t124244_ok,t124245_ok]
  decide +kernel
def t85393 : CertTree := (.advance 0 2 t124241)
theorem t85393_ok : checkTreeNode 11 72 10 [1,9,0,3,0,8,0,4,2,5] [] [] t85393 = true := by
  dsimp only [t85393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124241_ok]
  decide +kernel
def t85392 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t85392_ok : checkTreeNode 11 72 10 [1,0,0,3,0,8,0,4,2,5] [9] [] t85392 = true := by
  decide +kernel
def t85391 : CertTree := (.branch false t124237 [(2,t124238),(4,t124239),(6,t124240)])
theorem t85391_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,0,4,2,9] [] [] t85391 = true := by
  dsimp only [t85391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124237_ok,t124238_ok,t124239_ok,t124240_ok]
  decide +kernel
def t85390 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t85390_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,9,4,2,0] [] [] t85390 = true := by
  decide +kernel
def t85389 : CertTree := (.dual 10004 [(385,p 0xa94a48a520a94730939449c834618830c2),(769,p 0x2a529229482649cc2c418820c2)] [])
theorem t85389_ok : checkTreeNode 11 72 10 [1,7,0,3,9,5,0,4,2,0] [] [] t85389 = true := by
  decide +kernel
def t85388 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t85388_ok : checkTreeNode 11 72 10 [1,7,9,3,0,5,0,4,2,0] [] [] t85388 = true := by
  decide +kernel
def t85387 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t85387_ok : checkTreeNode 11 72 10 [1,7,0,3,0,5,0,4,2,0] [9] [] t85387 = true := by
  decide +kernel
def t51272 : CertTree := (.branch false t85569 [(1,t85570),(3,t85571),(5,t85572),(6,t85573)])
theorem t51272_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,0,6,2,5] [] [] t51272 = true := by
  dsimp only [t51272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85569_ok,t85570_ok,t85571_ok,t85572_ok,t85573_ok]
  decide +kernel
def t51271 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t51271_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,6,8,2,5] [] [] t51271 = true := by
  decide +kernel
def t51270 : CertTree := (.branch false t85565 [(1,t85566),(3,t85567),(7,t85568)])
theorem t51270_ok : checkTreeNode 11 72 9 [1,0,4,0,3,8,6,0,2,5] [] [] t51270 = true := by
  dsimp only [t51270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85565_ok,t85566_ok,t85567_ok,t85568_ok]
  decide +kernel
def t51269 : CertTree := (.branch false t85561 [(1,t85562),(5,t85563),(7,t85564)])
theorem t51269_ok : checkTreeNode 11 72 9 [1,0,4,8,3,0,6,0,2,5] [] [] t51269 = true := by
  dsimp only [t51269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85561_ok,t85562_ok,t85563_ok,t85564_ok]
  decide +kernel
def t51268 : CertTree := (.advance 0 2 t85560)
theorem t51268_ok : checkTreeNode 11 72 9 [1,8,4,0,3,0,6,0,2,5] [] [] t51268 = true := by
  dsimp only [t51268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85560_ok]
  decide +kernel
def t51267 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t51267_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,6,0,2,5] [8] [] t51267 = true := by
  decide +kernel
def t51266 : CertTree := (.advance 4 6 t85559)
theorem t51266_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,0,8,2,5] [] [] t51266 = true := by
  dsimp only [t51266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85559_ok]
  decide +kernel
def t51265 : CertTree := (.advance 4 6 t85558)
theorem t51265_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,8,0,2,5] [] [] t51265 = true := by
  dsimp only [t51265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85558_ok]
  decide +kernel
def t51264 : CertTree := (.dual 8 [(1,p 0xaa639cc1ce50e1882),(1,p 0xa9e39cc1ce50e1882)] [])
theorem t51264_ok : checkTreeNode 11 72 9 [1,0,4,8,3,6,0,0,2,5] [] [] t51264 = true := by
  decide +kernel
def t51263 : CertTree := (.conflictDup 0 2 4 6)
theorem t51263_ok : checkTreeNode 11 72 9 [1,8,4,0,3,6,0,0,2,5] [] [] t51263 = true := by
  decide +kernel
def t51262 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t51262_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,0,0,2,5] [8] [] t51262 = true := by
  decide +kernel
def t51261 : CertTree := (.conflictDup 2 4 7 9)
theorem t51261_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,0,8,2,5] [] [] t51261 = true := by
  decide +kernel
def t51260 : CertTree := (.advance 3 5 t85557)
theorem t51260_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,8,0,2,5] [] [] t51260 = true := by
  dsimp only [t51260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85557_ok]
  decide +kernel
def t51259 : CertTree := (.dual 8 [(1,p 0xaa639cc1ce50e1882),(1,p 0xa9e39cc1ce50e1882)] [])
theorem t51259_ok : checkTreeNode 11 72 9 [1,0,4,6,3,8,0,0,2,5] [] [] t51259 = true := by
  decide +kernel
def t51258 : CertTree := (.conflictDup 0 2 3 5)
theorem t51258_ok : checkTreeNode 11 72 9 [1,8,4,6,3,0,0,0,2,5] [] [] t51258 = true := by
  decide +kernel
def t51257 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t51257_ok : checkTreeNode 11 72 9 [1,0,4,6,3,0,0,0,2,5] [8] [] t51257 = true := by
  decide +kernel
def t51256 : CertTree := (.branch false t85552 [(1,t85553),(3,t85554),(5,t85555),(6,t85556)])
theorem t51256_ok : checkTreeNode 11 72 9 [1,0,4,0,3,0,0,5,2,6] [] [] t51256 = true := by
  dsimp only [t51256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85552_ok,t85553_ok,t85554_ok,t85555_ok,t85556_ok]
  decide +kernel
def t51255 : CertTree := (.advance 4 6 t85551)
theorem t51255_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,0,5,2,8] [] [] t51255 = true := by
  dsimp only [t51255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85551_ok]
  decide +kernel
def t51254 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t51254_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,8,5,2,0] [] [] t51254 = true := by
  decide +kernel
def t51253 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t51253_ok : checkTreeNode 11 72 9 [1,0,4,8,3,6,0,5,2,0] [] [] t51253 = true := by
  decide +kernel
def t51252 : CertTree := (.conflictDup 0 2 4 6)
theorem t51252_ok : checkTreeNode 11 72 9 [1,8,4,0,3,6,0,5,2,0] [] [] t51252 = true := by
  decide +kernel
def t51251 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51251_ok : checkTreeNode 11 72 9 [1,0,4,0,3,6,0,5,2,0] [8] [] t51251 = true := by
  decide +kernel
def t51250 : CertTree := (.branch false t85547 [(1,t85548),(3,t85549),(7,t85550)])
theorem t51250_ok : checkTreeNode 11 72 9 [1,0,4,0,3,7,5,0,2,6] [] [] t51250 = true := by
  dsimp only [t51250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85547_ok,t85548_ok,t85549_ok,t85550_ok]
  decide +kernel
def t51249 : CertTree := (.branch false t85543 [(1,t85544),(5,t85545),(7,t85546)])
theorem t51249_ok : checkTreeNode 11 72 9 [1,0,4,7,3,0,5,0,2,6] [] [] t51249 = true := by
  dsimp only [t51249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85543_ok,t85544_ok,t85545_ok,t85546_ok]
  decide +kernel
def t51248 : CertTree := (.conflictDup 1 3 8 10)
theorem t51248_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,5,0,2,8] [] [] t51248 = true := by
  decide +kernel
def t51247 : CertTree := (.conflictDup 1 3 7 9)
theorem t51247_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,5,8,2,0] [] [] t51247 = true := by
  decide +kernel
def t51246 : CertTree := (.conflictDup 0 3 4 6)
theorem t51246_ok : checkTreeNode 11 72 9 [1,6,4,0,3,8,5,0,2,0] [] [] t51246 = true := by
  decide +kernel
def t51245 : CertTree := (.conflictDup 0 3 3 5)
theorem t51245_ok : checkTreeNode 11 72 9 [1,6,4,8,3,0,5,0,2,0] [] [] t51245 = true := by
  decide +kernel
def t51244 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51244_ok : checkTreeNode 11 72 9 [1,6,4,0,3,0,5,0,2,0] [8] [] t51244 = true := by
  decide +kernel
def t51243 : CertTree := (.advance 8 10 t85542)
theorem t51243_ok : checkTreeNode 11 72 9 [1,0,4,0,3,5,6,0,2,7] [] [] t51243 = true := by
  dsimp only [t51243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85542_ok]
  decide +kernel
def t51242 : CertTree := (.conflictDup 0 3 8 10)
theorem t51242_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,7,0,2,8] [] [] t51242 = true := by
  decide +kernel
def t51241 : CertTree := (.conflictDup 0 3 7 9)
theorem t51241_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,7,8,2,0] [] [] t51241 = true := by
  decide +kernel
def t51240 : CertTree := (.dual 10004 [(417,p 0xa94a495290712830941478e41862083102),(1666,p 0xa94a4894202108),(2500,p 0xa94a4884202108)] [])
theorem t51240_ok : checkTreeNode 11 72 9 [1,5,4,0,3,8,7,0,2,0] [] [] t51240 = true := by
  decide +kernel
def t51239 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51239_ok : checkTreeNode 11 72 9 [1,5,4,8,3,0,7,0,2,0] [] [] t51239 = true := by
  decide +kernel
def t51238 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51238_ok : checkTreeNode 11 72 9 [1,5,4,0,3,0,7,0,2,0] [8] [] t51238 = true := by
  decide +kernel
def t51123 : CertTree := (.dual 2 [(1,p 0xd2c529048a1082)] [])
theorem t51123_ok : checkTreeNode 11 72 9 [1,0,0,3,0,0,8,4,2,5] [] [] t51123 = true := by
  decide +kernel
def t51122 : CertTree := (.branch false t85392 [(1,t85393),(2,t85394),(4,t85395),(6,t85396)])
theorem t51122_ok : checkTreeNode 11 72 9 [1,0,0,3,0,8,0,4,2,5] [] [] t51122 = true := by
  dsimp only [t51122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85392_ok,t85393_ok,t85394_ok,t85395_ok,t85396_ok]
  decide +kernel
def t51121 : CertTree := (.conflictDup 3 5 7 10)
theorem t51121_ok : checkTreeNode 11 72 9 [1,0,0,3,8,0,0,4,2,5] [] [] t51121 = true := by
  decide +kernel
def t51120 : CertTree := (.conflictDup 2 4 7 10)
theorem t51120_ok : checkTreeNode 11 72 9 [1,0,8,3,0,0,0,4,2,5] [] [] t51120 = true := by
  decide +kernel
def t51119 : CertTree := (.dual 1 [(1,p 0xf34529418c6)] [])
theorem t51119_ok : checkTreeNode 11 72 9 [1,8,0,3,0,0,0,4,2,5] [] [] t51119 = true := by
  decide +kernel
def t51118 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t51118_ok : checkTreeNode 11 72 9 [1,0,0,3,0,0,0,4,2,5] [8] [] t51118 = true := by
  decide +kernel
def t51117 : CertTree := (.conflictDup 5 7 7 10)
theorem t51117_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,8,4,2,7] [] [] t51117 = true := by
  decide +kernel
def t51116 : CertTree := (.conflictDup 4 6 7 10)
theorem t51116_ok : checkTreeNode 11 72 9 [1,0,0,3,8,5,0,4,2,7] [] [] t51116 = true := by
  decide +kernel
def t51115 : CertTree := (.dual 6 [(1,p 0x1324e61a314818a3122082)] [])
theorem t51115_ok : checkTreeNode 11 72 9 [1,0,8,3,0,5,0,4,2,7] [] [] t51115 = true := by
  decide +kernel
def t51114 : CertTree := (.conflictDup 0 2 8 10)
theorem t51114_ok : checkTreeNode 11 72 9 [1,8,0,3,0,5,0,4,2,7] [] [] t51114 = true := by
  decide +kernel
def t51113 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51113_ok : checkTreeNode 11 72 9 [1,0,0,3,0,5,0,4,2,7] [8] [] t51113 = true := by
  decide +kernel
def t51112 : CertTree := (.branch false t85387 [(2,t85388),(4,t85389),(6,t85390),(9,t85391)])
theorem t51112_ok : checkTreeNode 11 72 9 [1,7,0,3,0,5,0,4,2,0] [] [] t51112 = true := by
  dsimp only [t51112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85387_ok,t85388_ok,t85389_ok,t85390_ok,t85391_ok]
  decide +kernel
def t26295 : CertTree := (.advance 7 9 t51272)
theorem t26295_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,0,6,2,5] [] [] t26295 = true := by
  dsimp only [t26295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51272_ok]
  decide +kernel
def t26294 : CertTree := (.branch false t51267 [(1,t51268),(3,t51269),(5,t51270),(7,t51271)])
theorem t26294_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,6,0,2,5] [] [] t26294 = true := by
  dsimp only [t26294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51267_ok,t51268_ok,t51269_ok,t51270_ok,t51271_ok]
  decide +kernel
def t26293 : CertTree := (.branch false t51262 [(1,t51263),(3,t51264),(6,t51265),(7,t51266)])
theorem t26293_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,0,0,2,5] [] [] t26293 = true := by
  dsimp only [t26293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51262_ok,t51263_ok,t51264_ok,t51265_ok,t51266_ok]
  decide +kernel
def t26292 : CertTree := (.branch false t51257 [(1,t51258),(5,t51259),(6,t51260),(7,t51261)])
theorem t26292_ok : checkTreeNode 11 72 8 [1,0,4,6,3,0,0,0,2,5] [] [] t26292 = true := by
  dsimp only [t26292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51257_ok,t51258_ok,t51259_ok,t51260_ok,t51261_ok]
  decide +kernel
def t26291 : CertTree := (.advance 8 10 t51256)
theorem t26291_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,0,5,2,6] [] [] t26291 = true := by
  dsimp only [t26291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51256_ok]
  decide +kernel
def t26290 : CertTree := (.branch false t51251 [(1,t51252),(3,t51253),(6,t51254),(9,t51255)])
theorem t26290_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,0,5,2,0] [] [] t26290 = true := by
  dsimp only [t26290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51251_ok,t51252_ok,t51253_ok,t51254_ok,t51255_ok]
  decide +kernel
def t26289 : CertTree := (.dual 40 [(1,p 0xa90628b1483122082),(1,p 0xa8e628b1483122082),(1,p 0xa8e628b14830e1882),(6,p 0x78c628b14830e1882)] [])
theorem t26289_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,5,7,2,6] [] [] t26289 = true := by
  decide +kernel
def t26288 : CertTree := (.advance 8 10 t51250)
theorem t26288_ok : checkTreeNode 11 72 8 [1,0,4,0,3,7,5,0,2,6] [] [] t26288 = true := by
  dsimp only [t26288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51250_ok]
  decide +kernel
def t26287 : CertTree := (.advance 8 10 t51249)
theorem t26287_ok : checkTreeNode 11 72 8 [1,0,4,7,3,0,5,0,2,6] [] [] t26287 = true := by
  dsimp only [t26287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51249_ok]
  decide +kernel
def t26286 : CertTree := (.conflictDup 0 2 8 10)
theorem t26286_ok : checkTreeNode 11 72 8 [1,7,4,0,3,0,5,0,2,6] [] [] t26286 = true := by
  decide +kernel
def t26285 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t26285_ok : checkTreeNode 11 72 8 [1,0,4,0,3,0,5,0,2,6] [7] [] t26285 = true := by
  decide +kernel
def t26284 : CertTree := (.conflictDup 4 6 8 10)
theorem t26284_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,5,0,2,7] [] [] t26284 = true := by
  decide +kernel
def t26283 : CertTree := (.conflictDup 4 6 7 9)
theorem t26283_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,5,7,2,0] [] [] t26283 = true := by
  decide +kernel
def t26282 : CertTree := (.conflictDup 2 4 5 7)
theorem t26282_ok : checkTreeNode 11 72 8 [1,0,4,7,3,6,5,0,2,0] [] [] t26282 = true := by
  decide +kernel
def t26281 : CertTree := (.conflictDup 1 3 5 7)
theorem t26281_ok : checkTreeNode 11 72 8 [1,7,4,0,3,6,5,0,2,0] [] [] t26281 = true := by
  decide +kernel
def t26280 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26280_ok : checkTreeNode 11 72 8 [1,0,4,0,3,6,5,0,2,0] [7] [] t26280 = true := by
  decide +kernel
def t26279 : CertTree := (.branch false t51244 [(3,t51245),(5,t51246),(7,t51247),(9,t51248)])
theorem t26279_ok : checkTreeNode 11 72 8 [1,6,4,0,3,0,5,0,2,0] [] [] t26279 = true := by
  dsimp only [t26279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51244_ok,t51245_ok,t51246_ok,t51247_ok,t51248_ok]
  decide +kernel
def t26278 : CertTree := (.advance 4 6 t51243)
theorem t26278_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,6,0,2,7] [] [] t26278 = true := by
  dsimp only [t26278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51243_ok]
  decide +kernel
def t26277 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26277_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,6,7,2,0] [] [] t26277 = true := by
  decide +kernel
def t26276 : CertTree := (.conflictDup 2 4 5 7)
theorem t26276_ok : checkTreeNode 11 72 8 [1,0,4,7,3,5,6,0,2,0] [] [] t26276 = true := by
  decide +kernel
def t26275 : CertTree := (.conflictDup 1 3 5 7)
theorem t26275_ok : checkTreeNode 11 72 8 [1,7,4,0,3,5,6,0,2,0] [] [] t26275 = true := by
  decide +kernel
def t26274 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t26274_ok : checkTreeNode 11 72 8 [1,0,4,0,3,5,6,0,2,0] [7] [] t26274 = true := by
  decide +kernel
def t26273 : CertTree := (.conflictDup 1 3 8 10)
theorem t26273_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,0,0,2,7] [] [] t26273 = true := by
  decide +kernel
def t26272 : CertTree := (.conflictDup 1 3 7 9)
theorem t26272_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,0,7,2,0] [] [] t26272 = true := by
  decide +kernel
def t26271 : CertTree := (.branch false t51238 [(3,t51239),(5,t51240),(7,t51241),(9,t51242)])
theorem t26271_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,7,0,2,0] [] [] t26271 = true := by
  dsimp only [t26271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51238_ok,t51239_ok,t51240_ok,t51241_ok,t51242_ok]
  decide +kernel
def t26270 : CertTree := (.conflictDup 0 3 4 6)
theorem t26270_ok : checkTreeNode 11 72 8 [1,5,4,0,3,7,0,0,2,0] [] [] t26270 = true := by
  decide +kernel
def t26269 : CertTree := (.conflictDup 0 3 3 5)
theorem t26269_ok : checkTreeNode 11 72 8 [1,5,4,7,3,0,0,0,2,0] [] [] t26269 = true := by
  decide +kernel
def t26268 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t26268_ok : checkTreeNode 11 72 8 [1,5,4,0,3,0,0,0,2,0] [7] [] t26268 = true := by
  decide +kernel
def t26206 : CertTree := (.branch false t51118 [(1,t51119),(2,t51120),(4,t51121),(5,t51122),(6,t51123)])
theorem t26206_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,0,4,2,5] [] [] t26206 = true := by
  dsimp only [t26206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51118_ok,t51119_ok,t51120_ok,t51121_ok,t51122_ok,t51123_ok]
  decide +kernel
def t26205 : CertTree := (.branch false t51113 [(1,t51114),(2,t51115),(4,t51116),(6,t51117)])
theorem t26205_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,4,2,7] [] [] t26205 = true := by
  dsimp only [t26205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51113_ok,t51114_ok,t51115_ok,t51116_ok,t51117_ok]
  decide +kernel
def t26204 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t26204_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,7,4,2,0] [] [] t26204 = true := by
  decide +kernel
def t26203 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26203_ok : checkTreeNode 11 72 8 [1,0,0,3,7,5,0,4,2,0] [] [] t26203 = true := by
  decide +kernel
def t26202 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t26202_ok : checkTreeNode 11 72 8 [1,0,7,3,0,5,0,4,2,0] [] [] t26202 = true := by
  decide +kernel
def t26201 : CertTree := (.advance 0 2 t51112)
theorem t26201_ok : checkTreeNode 11 72 8 [1,7,0,3,0,5,0,4,2,0] [] [] t26201 = true := by
  dsimp only [t26201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51112_ok]
  decide +kernel
def t26200 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t26200_ok : checkTreeNode 11 72 8 [1,0,0,3,0,5,0,4,2,0] [7] [] t26200 = true := by
  decide +kernel
def t26199 : CertTree := (.dual 10 [(2,p 0x1334631458a1082),(1,p 0x1134631448a1082),(1,p 0x1134631438a1082),(1,p 0x34631438a1082)] [])
theorem t26199_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,0,4,2,7] [] [] t26199 = true := by
  decide +kernel
def t26198 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c99262883105962882),(1,p 0x15294914a40a51c99062873105962882),(2,p 0x54a52438a1082)] [])
theorem t26198_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,7,4,2,0] [] [] t26198 = true := by
  decide +kernel
def t26197 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26197_ok : checkTreeNode 11 72 8 [1,0,0,3,5,7,0,4,2,0] [] [] t26197 = true := by
  decide +kernel
def t26196 : CertTree := (.dual 10002 [(833,p 0x15294914a4154c6314318818c3122082),(834,p 0xa94a48a5209a2318a18c4122082)] [])
theorem t26196_ok : checkTreeNode 11 72 8 [1,0,7,3,5,0,0,4,2,0] [] [] t26196 = true := by
  decide +kernel
def t26195 : CertTree := (.conflictDup 0 2 3 5)
theorem t26195_ok : checkTreeNode 11 72 8 [1,7,0,3,5,0,0,4,2,0] [] [] t26195 = true := by
  decide +kernel
def t26194 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t26194_ok : checkTreeNode 11 72 8 [1,0,0,3,5,0,0,4,2,0] [7] [] t26194 = true := by
  decide +kernel
def t10760 : CertTree := (.advance 8 10 t26295)
theorem t10760_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,6,2,5] [] [] t10760 = true := by
  dsimp only [t10760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26295_ok]
  decide +kernel
def t10759 : CertTree := (.advance 8 10 t26294)
theorem t10759_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,6,0,2,5] [] [] t10759 = true := by
  dsimp only [t10759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26294_ok]
  decide +kernel
def t10758 : CertTree := (.advance 8 10 t26293)
theorem t10758_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,0,0,2,5] [] [] t10758 = true := by
  dsimp only [t10758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26293_ok]
  decide +kernel
def t10757 : CertTree := (.advance 8 10 t26292)
theorem t10757_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,0,0,2,5] [] [] t10757 = true := by
  dsimp only [t10757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26292_ok]
  decide +kernel
def t10756 : CertTree := (.conflictDup 0 2 8 10)
theorem t10756_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,0,0,2,5] [] [] t10756 = true := by
  decide +kernel
def t10755 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t10755_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,0,2,5] [6] [] t10755 = true := by
  decide +kernel
def t10754 : CertTree := (.advance 7 9 t26291)
theorem t10754_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,5,2,6] [] [] t10754 = true := by
  dsimp only [t10754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26291_ok]
  decide +kernel
def t10753 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t10753_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,6,5,2,0] [] [] t10753 = true := by
  decide +kernel
def t10752 : CertTree := (.advance 7 9 t26290)
theorem t10752_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,0,5,2,0] [] [] t10752 = true := by
  dsimp only [t10752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26290_ok]
  decide +kernel
def t10751 : CertTree := (.dual 16 [(1,p 0x15294914a4154c9314318818c3162882),(2,p 0x54a52452904cd18c50e1082),(1,p 0x15294914a40d18c50a1082),(3,p 0x5294)] [])
theorem t10751_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,0,5,2,0] [] [] t10751 = true := by
  decide +kernel
def t10750 : CertTree := (.conflictDup 0 2 7 9)
theorem t10750_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,0,5,2,0] [] [] t10750 = true := by
  decide +kernel
def t10749 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t10749_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,0,5,2,0] [6] [] t10749 = true := by
  decide +kernel
def t10748 : CertTree := (.branch false t26285 [(1,t26286),(3,t26287),(5,t26288),(7,t26289)])
theorem t10748_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,5,0,2,6] [] [] t10748 = true := by
  dsimp only [t10748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26285_ok,t26286_ok,t26287_ok,t26288_ok,t26289_ok]
  decide +kernel
def t10747 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t10747_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,5,6,2,0] [] [] t10747 = true := by
  decide +kernel
def t10746 : CertTree := (.branch false t26280 [(1,t26281),(3,t26282),(7,t26283),(9,t26284)])
theorem t10746_ok : checkTreeNode 11 72 7 [1,0,4,0,3,6,5,0,2,0] [] [] t10746 = true := by
  dsimp only [t10746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26280_ok,t26281_ok,t26282_ok,t26283_ok,t26284_ok]
  decide +kernel
def t10745 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t10745_ok : checkTreeNode 11 72 7 [1,0,4,6,3,0,5,0,2,0] [] [] t10745 = true := by
  decide +kernel
def t10744 : CertTree := (.advance 0 2 t26279)
theorem t10744_ok : checkTreeNode 11 72 7 [1,6,4,0,3,0,5,0,2,0] [] [] t10744 = true := by
  dsimp only [t10744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26279_ok]
  decide +kernel
def t10743 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t10743_ok : checkTreeNode 11 72 7 [1,0,4,0,3,0,5,0,2,0] [6] [] t10743 = true := by
  decide +kernel
def t10742 : CertTree := (.conflictDup 4 6 8 10)
theorem t10742_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,0,0,2,6] [] [] t10742 = true := by
  decide +kernel
def t10741 : CertTree := (.conflictDup 4 6 7 9)
theorem t10741_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,0,6,2,0] [] [] t10741 = true := by
  decide +kernel
def t10740 : CertTree := (.branch false t26274 [(1,t26275),(3,t26276),(7,t26277),(9,t26278)])
theorem t10740_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,6,0,2,0] [] [] t10740 = true := by
  dsimp only [t10740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26274_ok,t26275_ok,t26276_ok,t26277_ok,t26278_ok]
  decide +kernel
def t10739 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t10739_ok : checkTreeNode 11 72 7 [1,0,4,6,3,5,0,0,2,0] [] [] t10739 = true := by
  decide +kernel
def t10738 : CertTree := (.dual 4 [(1,p 0x2a52924cf1ce6162106),(1,p 0xa94a4933c73982108)] [])
theorem t10738_ok : checkTreeNode 11 72 7 [1,6,4,0,3,5,0,0,2,0] [] [] t10738 = true := by
  decide +kernel
def t10737 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t10737_ok : checkTreeNode 11 72 7 [1,0,4,0,3,5,0,0,2,0] [6] [] t10737 = true := by
  decide +kernel
def t10736 : CertTree := (.branch false t26268 [(3,t26269),(5,t26270),(6,t26271),(7,t26272),(9,t26273)])
theorem t10736_ok : checkTreeNode 11 72 7 [1,5,4,0,3,0,0,0,2,0] [] [] t10736 = true := by
  dsimp only [t10736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26268_ok,t26269_ok,t26270_ok,t26271_ok,t26272_ok,t26273_ok]
  decide +kernel
def t10723 : CertTree := (.advance 8 10 t26206)
theorem t10723_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,0,4,2,5] [] [] t10723 = true := by
  dsimp only [t10723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26206_ok]
  decide +kernel
def t10722 : CertTree := (.branch false t26200 [(1,t26201),(2,t26202),(4,t26203),(6,t26204),(9,t26205)])
theorem t10722_ok : checkTreeNode 11 72 7 [1,0,0,3,0,5,0,4,2,0] [] [] t10722 = true := by
  dsimp only [t10722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26200_ok,t26201_ok,t26202_ok,t26203_ok,t26204_ok,t26205_ok]
  decide +kernel
def t10721 : CertTree := (.branch false t26194 [(1,t26195),(2,t26196),(5,t26197),(6,t26198),(9,t26199)])
theorem t10721_ok : checkTreeNode 11 72 7 [1,0,0,3,5,0,0,4,2,0] [] [] t10721 = true := by
  dsimp only [t10721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26194_ok,t26195_ok,t26196_ok,t26197_ok,t26198_ok,t26199_ok]
  decide +kernel
def t3404 : CertTree := (.branch false t10755 [(1,t10756),(3,t10757),(5,t10758),(6,t10759),(7,t10760)])
theorem t3404_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,0,0,2,5] [] [] t3404 = true := by
  dsimp only [t3404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10755_ok,t10756_ok,t10757_ok,t10758_ok,t10759_ok,t10760_ok]
  decide +kernel
def t3403 : CertTree := (.branch false t10749 [(1,t10750),(3,t10751),(5,t10752),(6,t10753),(9,t10754)])
theorem t3403_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,0,5,2,0] [] [] t3403 = true := by
  dsimp only [t3403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10749_ok,t10750_ok,t10751_ok,t10752_ok,t10753_ok,t10754_ok]
  decide +kernel
def t3402 : CertTree := (.branch false t10743 [(1,t10744),(3,t10745),(5,t10746),(7,t10747),(9,t10748)])
theorem t3402_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,5,0,2,0] [] [] t3402 = true := by
  dsimp only [t3402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10743_ok,t10744_ok,t10745_ok,t10746_ok,t10747_ok,t10748_ok]
  decide +kernel
def t3401 : CertTree := (.branch false t10737 [(1,t10738),(3,t10739),(6,t10740),(7,t10741),(9,t10742)])
theorem t3401_ok : checkTreeNode 11 72 6 [1,0,4,0,3,5,0,0,2,0] [] [] t3401 = true := by
  dsimp only [t3401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10737_ok,t10738_ok,t10739_ok,t10740_ok,t10741_ok,t10742_ok]
  decide +kernel
def t3400 : CertTree := (.dual 10001 [(313,p 0x2a52925554c7314398818c3162882),(937,p 0x2a52925553c7314398818c3162882),(625,p 0x54a524a9e318c)] [])
theorem t3400_ok : checkTreeNode 11 72 6 [1,0,4,5,3,0,0,0,2,0] [] [] t3400 = true := by
  decide +kernel
def t3399 : CertTree := (.advance 0 2 t10736)
theorem t3399_ok : checkTreeNode 11 72 6 [1,5,4,0,3,0,0,0,2,0] [] [] t3399 = true := by
  dsimp only [t3399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10736_ok]
  decide +kernel
def t3398 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t3398_ok : checkTreeNode 11 72 6 [1,0,4,0,3,0,0,0,2,0] [5] [] t3398 = true := by
  decide +kernel
def t3389 : CertTree := (.advance 7 9 t10723)
theorem t3389_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,4,2,5] [] [] t3389 = true := by
  dsimp only [t3389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10723_ok]
  decide +kernel
def t3388 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t3388_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,5,4,2,0] [] [] t3388 = true := by
  decide +kernel
def t3387 : CertTree := (.advance 7 9 t10722)
theorem t3387_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,0,4,2,0] [] [] t3387 = true := by
  dsimp only [t3387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10722_ok]
  decide +kernel
def t3386 : CertTree := (.advance 7 9 t10721)
theorem t3386_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,0,4,2,0] [] [] t3386 = true := by
  dsimp only [t3386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10721_ok]
  decide +kernel
def t3385 : CertTree := (.dual 10002 [(556,p 0x2a529229482a99e314818a3122082),(555,p 0x2a529229482a89a314818a3122082),(556,p 0x2a529229482679a314814a3122082),(3889,p 0x5294)] [])
theorem t3385_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,0,4,2,0] [] [] t3385 = true := by
  decide +kernel
def t3384 : CertTree := (.conflictDup 0 2 7 9)
theorem t3384_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,0,4,2,0] [] [] t3384 = true := by
  decide +kernel
def t3383 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t3383_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,0,4,2,0] [5] [] t3383 = true := by
  decide +kernel
def t752 : CertTree := (.branch false t3398 [(1,t3399),(3,t3400),(5,t3401),(6,t3402),(7,t3403),(9,t3404)])
theorem t752_ok : checkTreeNode 11 72 5 [1,0,4,0,3,0,0,0,2,0] [] [] t752 = true := by
  dsimp only [t752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3398_ok,t3399_ok,t3400_ok,t3401_ok,t3402_ok,t3403_ok,t3404_ok]
  decide +kernel
def t750 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e6962882),(2,p 0xa94a4955511cc51a5922082),(2,p 0xa94a4953cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t750_ok : checkTreeNode 11 72 5 [1,0,0,0,3,0,0,0,2,0] [4] [] t750 = true := by
  decide +kernel
def t748 : CertTree := (.branch false t3383 [(1,t3384),(2,t3385),(4,t3386),(5,t3387),(6,t3388),(9,t3389)])
theorem t748_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,0,4,2,0] [] [] t748 = true := by
  dsimp only [t748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3383_ok,t3384_ok,t3385_ok,t3386_ok,t3387_ok,t3388_ok,t3389_ok]
  decide +kernel
end Pure11L72
