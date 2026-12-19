import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229941 : CertTree := (.conflictDup 0 4 6 10)
theorem t229941_ok : checkTreeNode 11 72 18 [1,9,5,11,12,6,2,17,4,3] [13] [] t229941 = true := by
  decide +kernel
def t229940 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229940_ok : checkTreeNode 11 72 18 [1,9,5,11,12,6,2,0,4,3] [17,13] [] t229940 = true := by
  decide +kernel
def t228822 : CertTree := (.branch false t229940 [(7,t229941)])
theorem t228822_ok : checkTreeNode 11 72 17 [1,9,5,11,12,6,2,0,4,3] [13] [] t228822 = true := by
  dsimp only [t228822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229940_ok,t229941_ok]
  decide +kernel
def t228821 : CertTree := (.conflictDup 0 4 7 9)
theorem t228821_ok : checkTreeNode 11 72 17 [1,8,5,6,15,10,2,16,4,3] [] [] t228821 = true := by
  decide +kernel
def t228820 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228820_ok : checkTreeNode 11 72 17 [1,8,5,6,15,10,2,0,4,3] [16] [] t228820 = true := by
  decide +kernel
def t228819 : CertTree := (.conflictDup 4 7 7 9)
theorem t228819_ok : checkTreeNode 11 72 17 [1,5,9,13,8,10,2,16,4,3] [11] [] t228819 = true := by
  decide +kernel
def t228818 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228818_ok : checkTreeNode 11 72 17 [1,5,9,13,8,10,2,0,4,3] [16,11] [] t228818 = true := by
  decide +kernel
def t228817 : CertTree := (.conflictDup 2 4 7 9)
theorem t228817_ok : checkTreeNode 11 72 17 [1,5,8,12,10,9,2,16,4,3] [15] [] t228817 = true := by
  decide +kernel
def t228816 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228816_ok : checkTreeNode 11 72 17 [1,5,8,12,10,9,2,0,4,3] [16,15] [] t228816 = true := by
  decide +kernel
def t226394 : CertTree := (.advance 2 4 t228822)
theorem t226394_ok : checkTreeNode 11 72 16 [1,9,5,11,12,6,2,0,4,3] [13] [] t226394 = true := by
  dsimp only [t226394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228822_ok]
  decide +kernel
def t226393 : CertTree := (.conflictDup 1 4 7 9)
theorem t226393_ok : checkTreeNode 11 72 16 [1,8,5,6,0,10,2,15,4,3] [] [] t226393 = true := by
  decide +kernel
def t226392 : CertTree := (.branch false t228820 [(7,t228821)])
theorem t226392_ok : checkTreeNode 11 72 16 [1,8,5,6,15,10,2,0,4,3] [] [] t226392 = true := by
  dsimp only [t226392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228820_ok,t228821_ok]
  decide +kernel
def t226391 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t226391_ok : checkTreeNode 11 72 16 [1,8,5,6,0,10,2,0,4,3] [15] [] t226391 = true := by
  decide +kernel
def t226390 : CertTree := (.branch false t228818 [(7,t228819)])
theorem t226390_ok : checkTreeNode 11 72 16 [1,5,9,13,8,10,2,0,4,3] [11] [] t226390 = true := by
  dsimp only [t226390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228818_ok,t228819_ok]
  decide +kernel
def t226389 : CertTree := (.conflictDup 3 5 7 10)
theorem t226389_ok : checkTreeNode 11 72 16 [1,5,8,12,10,9,2,15,4,3] [] [] t226389 = true := by
  decide +kernel
def t226388 : CertTree := (.branch false t228816 [(7,t228817)])
theorem t226388_ok : checkTreeNode 11 72 16 [1,5,8,12,10,9,2,0,4,3] [15] [] t226388 = true := by
  dsimp only [t226388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228816_ok,t228817_ok]
  decide +kernel
def t221560 : CertTree := (.advance 0 3 t226394)
theorem t221560_ok : checkTreeNode 11 72 15 [1,9,5,11,12,6,2,0,4,3] [13] [] t221560 = true := by
  dsimp only [t221560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226394_ok]
  decide +kernel
def t221559 : CertTree := (.branch false t226391 [(4,t226392),(7,t226393)])
theorem t221559_ok : checkTreeNode 11 72 15 [1,8,5,6,0,10,2,0,4,3] [] [] t221559 = true := by
  dsimp only [t221559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226391_ok,t226392_ok,t226393_ok]
  decide +kernel
def t221558 : CertTree := (.conflictDup 3 5 6 9)
theorem t221558_ok : checkTreeNode 11 72 15 [1,5,10,12,8,9,2,14,4,3] [13] [] t221558 = true := by
  decide +kernel
def t221557 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221557_ok : checkTreeNode 11 72 15 [1,5,10,12,8,9,2,0,4,3] [14,13] [] t221557 = true := by
  decide +kernel
def t221556 : CertTree := (.conflictDup 3 5 7 10)
theorem t221556_ok : checkTreeNode 11 72 15 [1,5,10,13,8,9,2,14,4,3] [12] [] t221556 = true := by
  decide +kernel
def t221555 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221555_ok : checkTreeNode 11 72 15 [1,5,10,13,8,9,2,0,4,3] [14,12] [] t221555 = true := by
  decide +kernel
def t221554 : CertTree := (.advance 0 3 t226390)
theorem t221554_ok : checkTreeNode 11 72 15 [1,5,9,13,8,10,2,0,4,3] [11] [] t221554 = true := by
  dsimp only [t221554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226390_ok]
  decide +kernel
def t221553 : CertTree := (.conflictDup 2 4 7 9)
theorem t221553_ok : checkTreeNode 11 72 15 [1,5,10,8,9,11,2,14,4,3] [12] [] t221553 = true := by
  decide +kernel
def t221552 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221552_ok : checkTreeNode 11 72 15 [1,5,10,8,9,11,2,0,4,3] [14,12] [] t221552 = true := by
  decide +kernel
def t221551 : CertTree := (.branch false t226388 [(7,t226389)])
theorem t221551_ok : checkTreeNode 11 72 15 [1,5,8,12,10,9,2,0,4,3] [] [] t221551 = true := by
  dsimp only [t221551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226388_ok,t226389_ok]
  decide +kernel
def t210497 : CertTree := (.conflictDup 4 7 7 10)
theorem t210497_ok : checkTreeNode 11 72 14 [1,10,5,9,12,6,2,13,4,3] [] [] t210497 = true := by
  decide +kernel
def t210496 : CertTree := (.dual 11 [(1,p 0xa94838a418420a),(1,p 0x4210)] [])
theorem t210496_ok : checkTreeNode 11 72 14 [1,10,5,9,12,6,2,0,4,3] [13] [] t210496 = true := by
  decide +kernel
def t210495 : CertTree := (.conflictDup 4 7 7 10)
theorem t210495_ok : checkTreeNode 11 72 14 [1,9,5,11,12,6,2,13,4,3] [] [] t210495 = true := by
  decide +kernel
def t210494 : CertTree := (.advance 1 3 t221560)
theorem t210494_ok : checkTreeNode 11 72 14 [1,9,5,11,12,6,2,0,4,3] [13] [] t210494 = true := by
  dsimp only [t210494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221560_ok]
  decide +kernel
def t210493 : CertTree := (.advance 0 3 t221559)
theorem t210493_ok : checkTreeNode 11 72 14 [1,8,5,6,0,10,2,0,4,3] [] [] t210493 = true := by
  dsimp only [t210493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221559_ok]
  decide +kernel
def t210492 : CertTree := (.conflictDup 3 5 7 10)
theorem t210492_ok : checkTreeNode 11 72 14 [1,5,0,11,9,8,2,13,4,3] [12] [] t210492 = true := by
  decide +kernel
def t210491 : CertTree := (.conflictDup 0 3 4 7)
theorem t210491_ok : checkTreeNode 11 72 14 [1,5,13,11,9,8,2,0,4,3] [12] [] t210491 = true := by
  decide +kernel
def t210490 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210490_ok : checkTreeNode 11 72 14 [1,5,0,11,9,8,2,0,4,3] [13,12] [] t210490 = true := by
  decide +kernel
def t210489 : CertTree := (.conflictDup 4 6 7 9)
theorem t210489_ok : checkTreeNode 11 72 14 [1,5,0,10,8,9,2,13,4,3] [12] [] t210489 = true := by
  decide +kernel
def t210488 : CertTree := (.conflictDup 0 3 4 7)
theorem t210488_ok : checkTreeNode 11 72 14 [1,5,13,10,8,9,2,0,4,3] [12] [] t210488 = true := by
  decide +kernel
def t210487 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210487_ok : checkTreeNode 11 72 14 [1,5,0,10,8,9,2,0,4,3] [13,12] [] t210487 = true := by
  decide +kernel
def t210486 : CertTree := (.conflictDup 3 5 7 10)
theorem t210486_ok : checkTreeNode 11 72 14 [1,5,10,12,8,9,2,13,4,3] [] [] t210486 = true := by
  decide +kernel
def t210485 : CertTree := (.branch false t221557 [(7,t221558)])
theorem t210485_ok : checkTreeNode 11 72 14 [1,5,10,12,8,9,2,0,4,3] [13] [] t210485 = true := by
  dsimp only [t210485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221557_ok,t221558_ok]
  decide +kernel
def t210484 : CertTree := (.conflictDup 4 6 7 9)
theorem t210484_ok : checkTreeNode 11 72 14 [1,5,10,0,8,9,2,13,4,3] [12] [] t210484 = true := by
  decide +kernel
def t210483 : CertTree := (.branch false t221555 [(7,t221556)])
theorem t210483_ok : checkTreeNode 11 72 14 [1,5,10,13,8,9,2,0,4,3] [12] [] t210483 = true := by
  dsimp only [t210483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221555_ok,t221556_ok]
  decide +kernel
def t210482 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t210482_ok : checkTreeNode 11 72 14 [1,5,10,0,8,9,2,0,4,3] [13,12] [] t210482 = true := by
  decide +kernel
def t210481 : CertTree := (.conflictDup 4 7 7 10)
theorem t210481_ok : checkTreeNode 11 72 14 [1,5,0,9,8,10,2,13,4,3] [11] [] t210481 = true := by
  decide +kernel
def t210480 : CertTree := (.conflictDup 1 3 4 6)
theorem t210480_ok : checkTreeNode 11 72 14 [1,5,13,9,8,10,2,0,4,3] [11] [] t210480 = true := by
  decide +kernel
def t210479 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210479_ok : checkTreeNode 11 72 14 [1,5,0,9,8,10,2,0,4,3] [13,11] [] t210479 = true := by
  decide +kernel
def t210478 : CertTree := (.conflictDup 4 6 7 10)
theorem t210478_ok : checkTreeNode 11 72 14 [1,5,10,9,8,12,2,13,4,3] [11] [] t210478 = true := by
  decide +kernel
def t210477 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t210477_ok : checkTreeNode 11 72 14 [1,5,10,9,8,12,2,0,4,3] [13,11] [] t210477 = true := by
  decide +kernel
def t210476 : CertTree := (.conflictDup 4 7 7 10)
theorem t210476_ok : checkTreeNode 11 72 14 [1,5,9,0,8,10,2,13,4,3] [11] [] t210476 = true := by
  decide +kernel
def t210475 : CertTree := (.advance 1 3 t221554)
theorem t210475_ok : checkTreeNode 11 72 14 [1,5,9,13,8,10,2,0,4,3] [11] [] t210475 = true := by
  dsimp only [t210475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221554_ok]
  decide +kernel
def t210474 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t210474_ok : checkTreeNode 11 72 14 [1,5,9,0,8,10,2,0,4,3] [13,11] [] t210474 = true := by
  decide +kernel
def t210473 : CertTree := (.conflictDup 3 5 5 8)
theorem t210473_ok : checkTreeNode 11 72 14 [1,5,0,8,13,9,2,10,4,3] [] [] t210473 = true := by
  decide +kernel
def t210472 : CertTree := (.conflictDup 0 3 6 10)
theorem t210472_ok : checkTreeNode 11 72 14 [1,5,13,8,0,9,2,10,4,3] [] [] t210472 = true := by
  decide +kernel
def t210471 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210471_ok : checkTreeNode 11 72 14 [1,5,0,8,0,9,2,10,4,3] [13] [] t210471 = true := by
  decide +kernel
def t210470 : CertTree := (.conflictDup 4 6 6 9)
theorem t210470_ok : checkTreeNode 11 72 14 [1,5,0,8,10,9,2,13,4,3] [12] [] t210470 = true := by
  decide +kernel
def t210469 : CertTree := (.conflictDup 2 4 4 7)
theorem t210469_ok : checkTreeNode 11 72 14 [1,5,13,8,10,9,2,0,4,3] [12] [] t210469 = true := by
  decide +kernel
def t210468 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210468_ok : checkTreeNode 11 72 14 [1,5,0,8,10,9,2,0,4,3] [13,12] [] t210468 = true := by
  decide +kernel
def t210467 : CertTree := (.conflictDup 3 5 7 9)
theorem t210467_ok : checkTreeNode 11 72 14 [1,5,0,8,9,10,2,13,4,3] [11] [] t210467 = true := by
  decide +kernel
def t210466 : CertTree := (.conflictDup 2 4 4 7)
theorem t210466_ok : checkTreeNode 11 72 14 [1,5,13,8,9,10,2,0,4,3] [11] [] t210466 = true := by
  decide +kernel
def t210465 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210465_ok : checkTreeNode 11 72 14 [1,5,0,8,9,10,2,0,4,3] [13,11] [] t210465 = true := by
  decide +kernel
def t210464 : CertTree := (.branch false t221552 [(7,t221553)])
theorem t210464_ok : checkTreeNode 11 72 14 [1,5,10,8,9,11,2,0,4,3] [12] [] t210464 = true := by
  dsimp only [t210464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221552_ok,t221553_ok]
  decide +kernel
def t210463 : CertTree := (.advance 0 3 t221551)
theorem t210463_ok : checkTreeNode 11 72 14 [1,5,8,12,10,9,2,0,4,3] [] [] t210463 = true := by
  dsimp only [t210463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221551_ok]
  decide +kernel
def t188925 : CertTree := (.conflictDup 0 3 7 9)
theorem t188925_ok : checkTreeNode 11 72 13 [1,10,5,9,0,6,2,12,4,3] [] [] t188925 = true := by
  decide +kernel
def t188924 : CertTree := (.branch false t210496 [(7,t210497)])
theorem t188924_ok : checkTreeNode 11 72 13 [1,10,5,9,12,6,2,0,4,3] [] [] t188924 = true := by
  dsimp only [t188924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210496_ok,t210497_ok]
  decide +kernel
def t188923 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t188923_ok : checkTreeNode 11 72 13 [1,10,5,9,0,6,2,0,4,3] [12] [] t188923 = true := by
  decide +kernel
def t188922 : CertTree := (.conflictDup 4 7 7 10)
theorem t188922_ok : checkTreeNode 11 72 13 [1,9,5,0,11,6,2,12,4,3] [] [] t188922 = true := by
  decide +kernel
def t188921 : CertTree := (.conflictDup 2 4 4 6)
theorem t188921_ok : checkTreeNode 11 72 13 [1,9,5,12,11,6,2,0,4,3] [] [] t188921 = true := by
  decide +kernel
def t188920 : CertTree := (.dual 9 [(1,p 0xa94838a41878a41842082102)] [])
theorem t188920_ok : checkTreeNode 11 72 13 [1,9,5,0,11,6,2,0,4,3] [12] [] t188920 = true := by
  decide +kernel
def t188919 : CertTree := (.conflictDup 2 4 7 9)
theorem t188919_ok : checkTreeNode 11 72 13 [1,9,5,11,0,6,2,12,4,3] [] [] t188919 = true := by
  decide +kernel
def t188918 : CertTree := (.branch false t210494 [(7,t210495)])
theorem t188918_ok : checkTreeNode 11 72 13 [1,9,5,11,12,6,2,0,4,3] [] [] t188918 = true := by
  dsimp only [t188918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210494_ok,t210495_ok]
  decide +kernel
def t188917 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t188917_ok : checkTreeNode 11 72 13 [1,9,5,11,0,6,2,0,4,3] [12] [] t188917 = true := by
  decide +kernel
def t188916 : CertTree := (.conflictDup 4 7 7 10)
theorem t188916_ok : checkTreeNode 11 72 13 [1,0,5,6,9,8,2,12,4,3] [] [] t188916 = true := by
  decide +kernel
def t188915 : CertTree := (.conflictDup 1 3 4 6)
theorem t188915_ok : checkTreeNode 11 72 13 [1,12,5,6,9,8,2,0,4,3] [] [] t188915 = true := by
  decide +kernel
def t188914 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t188914_ok : checkTreeNode 11 72 13 [1,0,5,6,9,8,2,0,4,3] [12] [] t188914 = true := by
  decide +kernel
def t188913 : CertTree := (.advance 1 3 t210493)
theorem t188913_ok : checkTreeNode 11 72 13 [1,8,5,6,0,10,2,0,4,3] [] [] t188913 = true := by
  dsimp only [t188913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210493_ok]
  decide +kernel
def t188912 : CertTree := (.conflictDup 1 4 7 10)
theorem t188912_ok : checkTreeNode 11 72 13 [1,8,5,6,10,0,2,12,4,3] [] [] t188912 = true := by
  decide +kernel
def t188911 : CertTree := (.conflictDup 0 3 5 7)
theorem t188911_ok : checkTreeNode 11 72 13 [1,8,5,6,10,12,2,0,4,3] [] [] t188911 = true := by
  decide +kernel
def t188910 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188910_ok : checkTreeNode 11 72 13 [1,8,5,6,10,0,2,0,4,3] [12] [] t188910 = true := by
  decide +kernel
def t188909 : CertTree := (.conflictDup 4 7 7 10)
theorem t188909_ok : checkTreeNode 11 72 13 [1,5,0,11,9,8,2,12,4,3] [] [] t188909 = true := by
  decide +kernel
def t188908 : CertTree := (.conflictDup 1 3 4 6)
theorem t188908_ok : checkTreeNode 11 72 13 [1,5,12,11,9,8,2,0,4,3] [] [] t188908 = true := by
  decide +kernel
def t188907 : CertTree := (.branch false t210490 [(2,t210491),(7,t210492)])
theorem t188907_ok : checkTreeNode 11 72 13 [1,5,0,11,9,8,2,0,4,3] [12] [] t188907 = true := by
  dsimp only [t188907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210490_ok,t210491_ok,t210492_ok]
  decide +kernel
def t188906 : CertTree := (.conflictDup 4 6 6 10)
theorem t188906_ok : checkTreeNode 11 72 13 [1,5,0,9,12,8,2,11,4,3] [] [] t188906 = true := by
  decide +kernel
def t188905 : CertTree := (.conflictDup 0 3 7 10)
theorem t188905_ok : checkTreeNode 11 72 13 [1,5,12,9,0,8,2,11,4,3] [] [] t188905 = true := by
  decide +kernel
def t188904 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188904_ok : checkTreeNode 11 72 13 [1,5,0,9,0,8,2,11,4,3] [12] [] t188904 = true := by
  decide +kernel
def t188903 : CertTree := (.conflictDup 4 6 7 10)
theorem t188903_ok : checkTreeNode 11 72 13 [1,5,0,9,11,8,2,12,4,3] [] [] t188903 = true := by
  decide +kernel
def t188902 : CertTree := (.conflictDup 2 4 4 7)
theorem t188902_ok : checkTreeNode 11 72 13 [1,5,12,9,11,8,2,0,4,3] [] [] t188902 = true := by
  decide +kernel
def t188901 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t188901_ok : checkTreeNode 11 72 13 [1,5,0,9,11,8,2,0,4,3] [12] [] t188901 = true := by
  decide +kernel
def t188900 : CertTree := (.conflictDup 1 3 7 9)
theorem t188900_ok : checkTreeNode 11 72 13 [1,5,11,9,0,8,2,12,4,3] [] [] t188900 = true := by
  decide +kernel
def t188899 : CertTree := (.conflictDup 2 4 4 6)
theorem t188899_ok : checkTreeNode 11 72 13 [1,5,11,9,12,8,2,0,4,3] [] [] t188899 = true := by
  decide +kernel
def t188898 : CertTree := (.dual 7 [(1,p 0x2a520e21061e2948)] [])
theorem t188898_ok : checkTreeNode 11 72 13 [1,5,11,9,0,8,2,0,4,3] [12] [] t188898 = true := by
  decide +kernel
def t188897 : CertTree := (.conflictDup 4 6 7 10)
theorem t188897_ok : checkTreeNode 11 72 13 [1,5,9,0,11,8,2,12,4,3] [] [] t188897 = true := by
  decide +kernel
def t188896 : CertTree := (.conflictDup 2 4 4 7)
theorem t188896_ok : checkTreeNode 11 72 13 [1,5,9,12,11,8,2,0,4,3] [] [] t188896 = true := by
  decide +kernel
def t188895 : CertTree := (.dual 6 [(1,p 0x152907162106)] [])
theorem t188895_ok : checkTreeNode 11 72 13 [1,5,9,0,11,8,2,0,4,3] [12] [] t188895 = true := by
  decide +kernel
def t188894 : CertTree := (.conflictDup 1 3 6 8)
theorem t188894_ok : checkTreeNode 11 72 13 [1,5,9,11,0,8,2,12,4,3] [] [] t188894 = true := by
  decide +kernel
def t188893 : CertTree := (.conflictDup 2 4 4 6)
theorem t188893_ok : checkTreeNode 11 72 13 [1,5,9,11,12,8,2,0,4,3] [] [] t188893 = true := by
  decide +kernel
def t188892 : CertTree := (.dual 7 [(1,p 0x2a520e21061e2948)] [])
theorem t188892_ok : checkTreeNode 11 72 13 [1,5,9,11,0,8,2,0,4,3] [12] [] t188892 = true := by
  decide +kernel
def t188891 : CertTree := (.conflictDup 4 7 7 10)
theorem t188891_ok : checkTreeNode 11 72 13 [1,5,0,10,8,9,2,12,4,3] [] [] t188891 = true := by
  decide +kernel
def t188890 : CertTree := (.conflictDup 1 3 4 6)
theorem t188890_ok : checkTreeNode 11 72 13 [1,5,12,10,8,9,2,0,4,3] [] [] t188890 = true := by
  decide +kernel
def t188889 : CertTree := (.branch false t210487 [(2,t210488),(7,t210489)])
theorem t188889_ok : checkTreeNode 11 72 13 [1,5,0,10,8,9,2,0,4,3] [12] [] t188889 = true := by
  dsimp only [t188889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210487_ok,t210488_ok,t210489_ok]
  decide +kernel
def t188888 : CertTree := (.conflictDup 4 7 7 10)
theorem t188888_ok : checkTreeNode 11 72 13 [1,5,10,0,8,9,2,12,4,3] [] [] t188888 = true := by
  decide +kernel
def t188887 : CertTree := (.branch false t210485 [(7,t210486)])
theorem t188887_ok : checkTreeNode 11 72 13 [1,5,10,12,8,9,2,0,4,3] [] [] t188887 = true := by
  dsimp only [t188887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210485_ok,t210486_ok]
  decide +kernel
def t188886 : CertTree := (.branch false t210482 [(3,t210483),(7,t210484)])
theorem t188886_ok : checkTreeNode 11 72 13 [1,5,10,0,8,9,2,0,4,3] [12] [] t188886 = true := by
  dsimp only [t188886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210482_ok,t210483_ok,t210484_ok]
  decide +kernel
def t188885 : CertTree := (.branch false t210479 [(2,t210480),(7,t210481)])
theorem t188885_ok : checkTreeNode 11 72 13 [1,5,0,9,8,10,2,0,4,3] [11] [] t188885 = true := by
  dsimp only [t188885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210479_ok,t210480_ok,t210481_ok]
  decide +kernel
def t188884 : CertTree := (.conflictDup 2 4 7 10)
theorem t188884_ok : checkTreeNode 11 72 13 [1,5,10,9,8,0,2,12,4,3] [11] [] t188884 = true := by
  decide +kernel
def t188883 : CertTree := (.branch false t210477 [(7,t210478)])
theorem t188883_ok : checkTreeNode 11 72 13 [1,5,10,9,8,12,2,0,4,3] [11] [] t188883 = true := by
  dsimp only [t188883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210477_ok,t210478_ok]
  decide +kernel
def t188882 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188882_ok : checkTreeNode 11 72 13 [1,5,10,9,8,0,2,0,4,3] [12,11] [] t188882 = true := by
  decide +kernel
def t188881 : CertTree := (.conflictDup 4 6 7 10)
theorem t188881_ok : checkTreeNode 11 72 13 [1,5,0,9,8,11,2,12,4,3] [10] [] t188881 = true := by
  decide +kernel
def t188880 : CertTree := (.conflictDup 2 4 4 7)
theorem t188880_ok : checkTreeNode 11 72 13 [1,5,12,9,8,11,2,0,4,3] [10] [] t188880 = true := by
  decide +kernel
def t188879 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188879_ok : checkTreeNode 11 72 13 [1,5,0,9,8,11,2,0,4,3] [12,10] [] t188879 = true := by
  decide +kernel
def t188878 : CertTree := (.branch false t210474 [(3,t210475),(7,t210476)])
theorem t188878_ok : checkTreeNode 11 72 13 [1,5,9,0,8,10,2,0,4,3] [11] [] t188878 = true := by
  dsimp only [t188878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210474_ok,t210475_ok,t210476_ok]
  decide +kernel
def t188877 : CertTree := (.conflictDup 2 4 7 10)
theorem t188877_ok : checkTreeNode 11 72 13 [1,5,9,10,8,0,2,12,4,3] [11] [] t188877 = true := by
  decide +kernel
def t188876 : CertTree := (.conflictDup 1 3 5 7)
theorem t188876_ok : checkTreeNode 11 72 13 [1,5,9,10,8,12,2,0,4,3] [11] [] t188876 = true := by
  decide +kernel
def t188875 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188875_ok : checkTreeNode 11 72 13 [1,5,9,10,8,0,2,0,4,3] [12,11] [] t188875 = true := by
  decide +kernel
def t188874 : CertTree := (.conflictDup 4 6 7 10)
theorem t188874_ok : checkTreeNode 11 72 13 [1,5,9,0,8,11,2,12,4,3] [10] [] t188874 = true := by
  decide +kernel
def t188873 : CertTree := (.conflictDup 2 4 4 7)
theorem t188873_ok : checkTreeNode 11 72 13 [1,5,9,12,8,11,2,0,4,3] [10] [] t188873 = true := by
  decide +kernel
def t188872 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t188872_ok : checkTreeNode 11 72 13 [1,5,9,0,8,11,2,0,4,3] [12,10] [] t188872 = true := by
  decide +kernel
def t188871 : CertTree := (.branch false t210471 [(2,t210472),(4,t210473)])
theorem t188871_ok : checkTreeNode 11 72 13 [1,5,0,8,0,9,2,10,4,3] [] [] t188871 = true := by
  dsimp only [t188871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210471_ok,t210472_ok,t210473_ok]
  decide +kernel
def t188870 : CertTree := (.conflictDup 4 6 7 10)
theorem t188870_ok : checkTreeNode 11 72 13 [1,5,0,8,10,9,2,12,4,3] [] [] t188870 = true := by
  decide +kernel
def t188869 : CertTree := (.conflictDup 0 3 3 5)
theorem t188869_ok : checkTreeNode 11 72 13 [1,5,12,8,10,9,2,0,4,3] [] [] t188869 = true := by
  decide +kernel
def t188868 : CertTree := (.branch false t210468 [(2,t210469),(7,t210470)])
theorem t188868_ok : checkTreeNode 11 72 13 [1,5,0,8,10,9,2,0,4,3] [12] [] t188868 = true := by
  dsimp only [t188868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210468_ok,t210469_ok,t210470_ok]
  decide +kernel
def t188867 : CertTree := (.conflictDup 0 3 7 9)
theorem t188867_ok : checkTreeNode 11 72 13 [1,5,10,8,0,9,2,12,4,3] [] [] t188867 = true := by
  decide +kernel
def t188866 : CertTree := (.conflictDup 1 4 4 7)
theorem t188866_ok : checkTreeNode 11 72 13 [1,5,10,8,12,9,2,0,4,3] [] [] t188866 = true := by
  decide +kernel
def t188865 : CertTree := (.dual 7 [(1,p 0x2a520e21061e2948)] [])
theorem t188865_ok : checkTreeNode 11 72 13 [1,5,10,8,0,9,2,0,4,3] [12] [] t188865 = true := by
  decide +kernel
def t188864 : CertTree := (.branch false t210465 [(2,t210466),(7,t210467)])
theorem t188864_ok : checkTreeNode 11 72 13 [1,5,0,8,9,10,2,0,4,3] [11] [] t188864 = true := by
  dsimp only [t188864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210465_ok,t210466_ok,t210467_ok]
  decide +kernel
def t188863 : CertTree := (.conflictDup 0 3 7 9)
theorem t188863_ok : checkTreeNode 11 72 13 [1,5,10,8,9,11,2,12,4,3] [] [] t188863 = true := by
  decide +kernel
def t188862 : CertTree := (.advance 5 7 t210464)
theorem t188862_ok : checkTreeNode 11 72 13 [1,5,10,8,9,11,2,0,4,3] [12] [] t188862 = true := by
  dsimp only [t188862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210464_ok]
  decide +kernel
def t188861 : CertTree := (.conflictDup 0 3 7 9)
theorem t188861_ok : checkTreeNode 11 72 13 [1,5,10,8,9,0,2,12,4,3] [11] [] t188861 = true := by
  decide +kernel
def t188860 : CertTree := (.conflictDup 1 4 4 7)
theorem t188860_ok : checkTreeNode 11 72 13 [1,5,10,8,9,12,2,0,4,3] [11] [] t188860 = true := by
  decide +kernel
def t188859 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t188859_ok : checkTreeNode 11 72 13 [1,5,10,8,9,0,2,0,4,3] [12,11] [] t188859 = true := by
  decide +kernel
def t188858 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t188858_ok : checkTreeNode 11 72 13 [1,5,0,8,9,11,2,12,4,3] [10] [] t188858 = true := by
  decide +kernel
def t188857 : CertTree := (.conflictDup 2 4 4 6)
theorem t188857_ok : checkTreeNode 11 72 13 [1,5,12,8,9,11,2,0,4,3] [10] [] t188857 = true := by
  decide +kernel
def t188856 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188856_ok : checkTreeNode 11 72 13 [1,5,0,8,9,11,2,0,4,3] [12,10] [] t188856 = true := by
  decide +kernel
def t188855 : CertTree := (.conflictDup 4 6 7 10)
theorem t188855_ok : checkTreeNode 11 72 13 [1,5,8,0,10,9,2,12,4,3] [] [] t188855 = true := by
  decide +kernel
def t188854 : CertTree := (.advance 1 3 t210463)
theorem t188854_ok : checkTreeNode 11 72 13 [1,5,8,12,10,9,2,0,4,3] [] [] t188854 = true := by
  dsimp only [t188854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210463_ok]
  decide +kernel
def t188853 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t188853_ok : checkTreeNode 11 72 13 [1,5,8,0,10,9,2,0,4,3] [12] [] t188853 = true := by
  decide +kernel
def t188852 : CertTree := (.conflictDup 2 4 6 9)
theorem t188852_ok : checkTreeNode 11 72 13 [1,5,8,10,0,9,2,12,4,3] [] [] t188852 = true := by
  decide +kernel
def t188851 : CertTree := (.conflictDup 1 4 4 7)
theorem t188851_ok : checkTreeNode 11 72 13 [1,5,8,10,12,9,2,0,4,3] [] [] t188851 = true := by
  decide +kernel
def t188850 : CertTree := (.dual 10000 [(3333,p 0x4c841c294a),(6667,p 0x294a)] [])
theorem t188850_ok : checkTreeNode 11 72 13 [1,5,8,10,0,9,2,0,4,3] [12] [] t188850 = true := by
  decide +kernel
def t158618 : CertTree := (.conflictDup 4 7 7 10)
theorem t158618_ok : checkTreeNode 11 72 12 [1,0,5,9,10,6,2,11,4,3] [] [] t158618 = true := by
  decide +kernel
def t158617 : CertTree := (.conflictDup 1 3 4 6)
theorem t158617_ok : checkTreeNode 11 72 12 [1,11,5,9,10,6,2,0,4,3] [] [] t158617 = true := by
  decide +kernel
def t158616 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158616_ok : checkTreeNode 11 72 12 [1,0,5,9,10,6,2,0,4,3] [11] [] t158616 = true := by
  decide +kernel
def t158615 : CertTree := (.branch false t188923 [(4,t188924),(7,t188925)])
theorem t158615_ok : checkTreeNode 11 72 12 [1,10,5,9,0,6,2,0,4,3] [] [] t158615 = true := by
  dsimp only [t158615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188923_ok,t188924_ok,t188925_ok]
  decide +kernel
def t158614 : CertTree := (.conflictDup 0 3 7 9)
theorem t158614_ok : checkTreeNode 11 72 12 [1,9,5,0,0,6,2,11,4,3] [] [] t158614 = true := by
  decide +kernel
def t158613 : CertTree := (.branch false t188920 [(3,t188921),(7,t188922)])
theorem t158613_ok : checkTreeNode 11 72 12 [1,9,5,0,11,6,2,0,4,3] [] [] t158613 = true := by
  dsimp only [t158613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188920_ok,t188921_ok,t188922_ok]
  decide +kernel
def t158612 : CertTree := (.branch false t188917 [(4,t188918),(7,t188919)])
theorem t158612_ok : checkTreeNode 11 72 12 [1,9,5,11,0,6,2,0,4,3] [] [] t158612 = true := by
  dsimp only [t158612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188917_ok,t188918_ok,t188919_ok]
  decide +kernel
def t158611 : CertTree := (.dual 10 [(1,p 0x2a520e29062278c41842082102),(1,p 0x162108)] [])
theorem t158611_ok : checkTreeNode 11 72 12 [1,9,5,0,0,6,2,0,4,3] [11] [] t158611 = true := by
  decide +kernel
def t158610 : CertTree := (.conflictDup 4 7 7 10)
theorem t158610_ok : checkTreeNode 11 72 12 [1,8,5,0,6,10,2,11,4,3] [] [] t158610 = true := by
  decide +kernel
def t158609 : CertTree := (.conflictDup 2 4 4 6)
theorem t158609_ok : checkTreeNode 11 72 12 [1,8,5,11,6,10,2,0,4,3] [] [] t158609 = true := by
  decide +kernel
def t158608 : CertTree := (.dual 5 [(1,p 0x152507162106),(2,p 0x2108)] [])
theorem t158608_ok : checkTreeNode 11 72 12 [1,8,5,0,6,10,2,0,4,3] [11] [] t158608 = true := by
  decide +kernel
def t158607 : CertTree := (.conflictDup 2 4 7 9)
theorem t158607_ok : checkTreeNode 11 72 12 [1,8,5,10,6,0,2,11,4,3] [] [] t158607 = true := by
  decide +kernel
def t158606 : CertTree := (.conflictDup 1 3 5 7)
theorem t158606_ok : checkTreeNode 11 72 12 [1,8,5,10,6,11,2,0,4,3] [] [] t158606 = true := by
  decide +kernel
def t158605 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158605_ok : checkTreeNode 11 72 12 [1,8,5,10,6,0,2,0,4,3] [11] [] t158605 = true := by
  decide +kernel
def t158604 : CertTree := (.branch false t188914 [(1,t188915),(7,t188916)])
theorem t158604_ok : checkTreeNode 11 72 12 [1,0,5,6,9,8,2,0,4,3] [] [] t158604 = true := by
  dsimp only [t158604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188914_ok,t188915_ok,t188916_ok]
  decide +kernel
def t158603 : CertTree := (.advance 5 7 t188913)
theorem t158603_ok : checkTreeNode 11 72 12 [1,8,5,6,0,10,2,0,4,3] [] [] t158603 = true := by
  dsimp only [t158603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188913_ok]
  decide +kernel
def t158602 : CertTree := (.branch false t188910 [(5,t188911),(7,t188912)])
theorem t158602_ok : checkTreeNode 11 72 12 [1,8,5,6,10,0,2,0,4,3] [] [] t158602 = true := by
  dsimp only [t158602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188910_ok,t188911_ok,t188912_ok]
  decide +kernel
def t158601 : CertTree := (.conflictDup 4 6 6 9)
theorem t158601_ok : checkTreeNode 11 72 12 [1,5,0,0,9,8,2,11,4,3] [] [] t158601 = true := by
  decide +kernel
def t158600 : CertTree := (.branch false t188907 [(2,t188908),(7,t188909)])
theorem t158600_ok : checkTreeNode 11 72 12 [1,5,0,11,9,8,2,0,4,3] [] [] t158600 = true := by
  dsimp only [t158600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188907_ok,t188908_ok,t188909_ok]
  decide +kernel
def t158599 : CertTree := (.conflictDup 0 3 4 6)
theorem t158599_ok : checkTreeNode 11 72 12 [1,5,11,0,9,8,2,0,4,3] [] [] t158599 = true := by
  decide +kernel
def t158598 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t158598_ok : checkTreeNode 11 72 12 [1,5,0,0,9,8,2,0,4,3] [11] [] t158598 = true := by
  decide +kernel
def t158597 : CertTree := (.branch false t188904 [(2,t188905),(4,t188906)])
theorem t158597_ok : checkTreeNode 11 72 12 [1,5,0,9,0,8,2,11,4,3] [] [] t158597 = true := by
  dsimp only [t158597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188904_ok,t188905_ok,t188906_ok]
  decide +kernel
def t158596 : CertTree := (.branch false t188901 [(2,t188902),(7,t188903)])
theorem t158596_ok : checkTreeNode 11 72 12 [1,5,0,9,11,8,2,0,4,3] [] [] t158596 = true := by
  dsimp only [t158596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188901_ok,t188902_ok,t188903_ok]
  decide +kernel
def t158595 : CertTree := (.branch false t188898 [(4,t188899),(7,t188900)])
theorem t158595_ok : checkTreeNode 11 72 12 [1,5,11,9,0,8,2,0,4,3] [] [] t158595 = true := by
  dsimp only [t158595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188898_ok,t188899_ok,t188900_ok]
  decide +kernel
def t158594 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t158594_ok : checkTreeNode 11 72 12 [1,5,0,9,0,8,2,0,4,3] [11] [] t158594 = true := by
  decide +kernel
def t158593 : CertTree := (.conflictDup 0 3 7 9)
theorem t158593_ok : checkTreeNode 11 72 12 [1,5,9,0,0,8,2,11,4,3] [] [] t158593 = true := by
  decide +kernel
def t158592 : CertTree := (.branch false t188895 [(3,t188896),(7,t188897)])
theorem t158592_ok : checkTreeNode 11 72 12 [1,5,9,0,11,8,2,0,4,3] [] [] t158592 = true := by
  dsimp only [t158592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188895_ok,t188896_ok,t188897_ok]
  decide +kernel
def t158591 : CertTree := (.branch false t188892 [(4,t188893),(7,t188894)])
theorem t158591_ok : checkTreeNode 11 72 12 [1,5,9,11,0,8,2,0,4,3] [] [] t158591 = true := by
  dsimp only [t158591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188892_ok,t188893_ok,t188894_ok]
  decide +kernel
def t158590 : CertTree := (.dual 10000 [(3333,p 0x132107162108),(6667,p 0x162108)] [])
theorem t158590_ok : checkTreeNode 11 72 12 [1,5,9,0,0,8,2,0,4,3] [11] [] t158590 = true := by
  decide +kernel
def t158589 : CertTree := (.branch false t188889 [(2,t188890),(7,t188891)])
theorem t158589_ok : checkTreeNode 11 72 12 [1,5,0,10,8,9,2,0,4,3] [] [] t158589 = true := by
  dsimp only [t158589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188889_ok,t188890_ok,t188891_ok]
  decide +kernel
def t158588 : CertTree := (.branch false t188886 [(3,t188887),(7,t188888)])
theorem t158588_ok : checkTreeNode 11 72 12 [1,5,10,0,8,9,2,0,4,3] [] [] t158588 = true := by
  dsimp only [t158588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188886_ok,t188887_ok,t188888_ok]
  decide +kernel
def t158587 : CertTree := (.conflictDup 4 6 7 10)
theorem t158587_ok : checkTreeNode 11 72 12 [1,5,0,9,8,10,2,11,4,3] [] [] t158587 = true := by
  decide +kernel
def t158586 : CertTree := (.conflictDup 2 4 4 7)
theorem t158586_ok : checkTreeNode 11 72 12 [1,5,11,9,8,10,2,0,4,3] [] [] t158586 = true := by
  decide +kernel
def t158585 : CertTree := (.advance 5 7 t188885)
theorem t158585_ok : checkTreeNode 11 72 12 [1,5,0,9,8,10,2,0,4,3] [11] [] t158585 = true := by
  dsimp only [t158585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188885_ok]
  decide +kernel
def t158584 : CertTree := (.conflictDup 1 3 7 9)
theorem t158584_ok : checkTreeNode 11 72 12 [1,5,10,9,8,0,2,11,4,3] [] [] t158584 = true := by
  decide +kernel
def t158583 : CertTree := (.conflictDup 2 4 4 6)
theorem t158583_ok : checkTreeNode 11 72 12 [1,5,10,9,8,11,2,0,4,3] [] [] t158583 = true := by
  decide +kernel
def t158582 : CertTree := (.branch false t188882 [(5,t188883),(7,t188884)])
theorem t158582_ok : checkTreeNode 11 72 12 [1,5,10,9,8,0,2,0,4,3] [11] [] t158582 = true := by
  dsimp only [t158582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188882_ok,t188883_ok,t188884_ok]
  decide +kernel
def t158581 : CertTree := (.conflictDup 3 5 6 9)
theorem t158581_ok : checkTreeNode 11 72 12 [1,5,0,9,8,0,2,11,4,3] [10] [] t158581 = true := by
  decide +kernel
def t158580 : CertTree := (.branch false t188879 [(2,t188880),(7,t188881)])
theorem t158580_ok : checkTreeNode 11 72 12 [1,5,0,9,8,11,2,0,4,3] [10] [] t158580 = true := by
  dsimp only [t158580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188879_ok,t188880_ok,t188881_ok]
  decide +kernel
def t158579 : CertTree := (.conflictDup 0 3 3 5)
theorem t158579_ok : checkTreeNode 11 72 12 [1,5,11,9,8,0,2,0,4,3] [10] [] t158579 = true := by
  decide +kernel
def t158578 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t158578_ok : checkTreeNode 11 72 12 [1,5,0,9,8,0,2,0,4,3] [11,10] [] t158578 = true := by
  decide +kernel
def t158577 : CertTree := (.conflictDup 4 6 7 10)
theorem t158577_ok : checkTreeNode 11 72 12 [1,5,9,0,8,10,2,11,4,3] [] [] t158577 = true := by
  decide +kernel
def t158576 : CertTree := (.conflictDup 2 4 4 7)
theorem t158576_ok : checkTreeNode 11 72 12 [1,5,9,11,8,10,2,0,4,3] [] [] t158576 = true := by
  decide +kernel
def t158575 : CertTree := (.advance 5 7 t188878)
theorem t158575_ok : checkTreeNode 11 72 12 [1,5,9,0,8,10,2,0,4,3] [11] [] t158575 = true := by
  dsimp only [t158575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188878_ok]
  decide +kernel
def t158574 : CertTree := (.conflictDup 3 5 7 10)
theorem t158574_ok : checkTreeNode 11 72 12 [1,5,9,10,8,0,2,11,4,3] [] [] t158574 = true := by
  decide +kernel
def t158573 : CertTree := (.conflictDup 2 4 4 6)
theorem t158573_ok : checkTreeNode 11 72 12 [1,5,9,10,8,11,2,0,4,3] [] [] t158573 = true := by
  decide +kernel
def t158572 : CertTree := (.branch false t188875 [(5,t188876),(7,t188877)])
theorem t158572_ok : checkTreeNode 11 72 12 [1,5,9,10,8,0,2,0,4,3] [11] [] t158572 = true := by
  dsimp only [t158572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188875_ok,t188876_ok,t188877_ok]
  decide +kernel
def t158571 : CertTree := (.conflictDup 0 3 7 9)
theorem t158571_ok : checkTreeNode 11 72 12 [1,5,9,0,8,0,2,11,4,3] [10] [] t158571 = true := by
  decide +kernel
def t158570 : CertTree := (.branch false t188872 [(3,t188873),(7,t188874)])
theorem t158570_ok : checkTreeNode 11 72 12 [1,5,9,0,8,11,2,0,4,3] [10] [] t158570 = true := by
  dsimp only [t158570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188872_ok,t188873_ok,t188874_ok]
  decide +kernel
def t158569 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158569_ok : checkTreeNode 11 72 12 [1,5,9,11,8,0,2,0,4,3] [10] [] t158569 = true := by
  decide +kernel
def t158568 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t158568_ok : checkTreeNode 11 72 12 [1,5,9,0,8,0,2,0,4,3] [11,10] [] t158568 = true := by
  decide +kernel
def t158567 : CertTree := (.advance 6 8 t188871)
theorem t158567_ok : checkTreeNode 11 72 12 [1,5,0,8,0,9,2,10,4,3] [] [] t158567 = true := by
  dsimp only [t158567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188871_ok]
  decide +kernel
def t158566 : CertTree := (.branch false t188868 [(2,t188869),(7,t188870)])
theorem t158566_ok : checkTreeNode 11 72 12 [1,5,0,8,10,9,2,0,4,3] [] [] t158566 = true := by
  dsimp only [t158566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188868_ok,t188869_ok,t188870_ok]
  decide +kernel
def t158565 : CertTree := (.branch false t188865 [(4,t188866),(7,t188867)])
theorem t158565_ok : checkTreeNode 11 72 12 [1,5,10,8,0,9,2,0,4,3] [] [] t158565 = true := by
  dsimp only [t158565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188865_ok,t188866_ok,t188867_ok]
  decide +kernel
def t158564 : CertTree := (.conflictDup 3 5 6 9)
theorem t158564_ok : checkTreeNode 11 72 12 [1,5,0,8,9,10,2,11,4,3] [] [] t158564 = true := by
  decide +kernel
def t158563 : CertTree := (.conflictDup 2 4 4 6)
theorem t158563_ok : checkTreeNode 11 72 12 [1,5,11,8,9,10,2,0,4,3] [] [] t158563 = true := by
  decide +kernel
def t158562 : CertTree := (.advance 5 7 t188864)
theorem t158562_ok : checkTreeNode 11 72 12 [1,5,0,8,9,10,2,0,4,3] [11] [] t158562 = true := by
  dsimp only [t158562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188864_ok]
  decide +kernel
def t158561 : CertTree := (.conflictDup 2 4 7 10)
theorem t158561_ok : checkTreeNode 11 72 12 [1,5,10,8,9,0,2,11,4,3] [] [] t158561 = true := by
  decide +kernel
def t158560 : CertTree := (.branch false t188862 [(7,t188863)])
theorem t158560_ok : checkTreeNode 11 72 12 [1,5,10,8,9,11,2,0,4,3] [] [] t158560 = true := by
  dsimp only [t158560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188862_ok,t188863_ok]
  decide +kernel
def t158559 : CertTree := (.branch false t188859 [(5,t188860),(7,t188861)])
theorem t158559_ok : checkTreeNode 11 72 12 [1,5,10,8,9,0,2,0,4,3] [11] [] t158559 = true := by
  dsimp only [t158559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188859_ok,t188860_ok,t188861_ok]
  decide +kernel
def t158558 : CertTree := (.conflictDup 3 5 6 9)
theorem t158558_ok : checkTreeNode 11 72 12 [1,5,0,8,9,0,2,11,4,3] [10] [] t158558 = true := by
  decide +kernel
def t158557 : CertTree := (.branch false t188856 [(2,t188857),(7,t188858)])
theorem t158557_ok : checkTreeNode 11 72 12 [1,5,0,8,9,11,2,0,4,3] [10] [] t158557 = true := by
  dsimp only [t158557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188856_ok,t188857_ok,t188858_ok]
  decide +kernel
def t158556 : CertTree := (.conflictDup 0 3 3 5)
theorem t158556_ok : checkTreeNode 11 72 12 [1,5,11,8,9,0,2,0,4,3] [10] [] t158556 = true := by
  decide +kernel
def t158555 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t158555_ok : checkTreeNode 11 72 12 [1,5,0,8,9,0,2,0,4,3] [11,10] [] t158555 = true := by
  decide +kernel
def t158554 : CertTree := (.conflictDup 0 3 7 9)
theorem t158554_ok : checkTreeNode 11 72 12 [1,5,9,8,0,10,2,11,4,3] [] [] t158554 = true := by
  decide +kernel
def t158553 : CertTree := (.conflictDup 0 4 4 7)
theorem t158553_ok : checkTreeNode 11 72 12 [1,5,9,8,11,10,2,0,4,3] [] [] t158553 = true := by
  decide +kernel
def t158552 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t158552_ok : checkTreeNode 11 72 12 [1,5,9,8,0,10,2,0,4,3] [11] [] t158552 = true := by
  decide +kernel
def t158551 : CertTree := (.conflictDup 3 5 7 10)
theorem t158551_ok : checkTreeNode 11 72 12 [1,5,9,8,10,0,2,11,4,3] [] [] t158551 = true := by
  decide +kernel
def t158550 : CertTree := (.conflictDup 0 4 4 7)
theorem t158550_ok : checkTreeNode 11 72 12 [1,5,9,8,10,11,2,0,4,3] [] [] t158550 = true := by
  decide +kernel
def t158549 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158549_ok : checkTreeNode 11 72 12 [1,5,9,8,10,0,2,0,4,3] [11] [] t158549 = true := by
  decide +kernel
def t158548 : CertTree := (.branch false t188853 [(3,t188854),(7,t188855)])
theorem t158548_ok : checkTreeNode 11 72 12 [1,5,8,0,10,9,2,0,4,3] [] [] t158548 = true := by
  dsimp only [t158548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188853_ok,t188854_ok,t188855_ok]
  decide +kernel
def t158547 : CertTree := (.branch false t188850 [(4,t188851),(7,t188852)])
theorem t158547_ok : checkTreeNode 11 72 12 [1,5,8,10,0,9,2,0,4,3] [] [] t158547 = true := by
  dsimp only [t158547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188850_ok,t188851_ok,t188852_ok]
  decide +kernel
def t158546 : CertTree := (.conflictDup 1 3 6 8)
theorem t158546_ok : checkTreeNode 11 72 12 [1,5,8,0,9,10,2,11,4,3] [] [] t158546 = true := by
  decide +kernel
def t158545 : CertTree := (.conflictDup 2 4 4 6)
theorem t158545_ok : checkTreeNode 11 72 12 [1,5,8,11,9,10,2,0,4,3] [] [] t158545 = true := by
  decide +kernel
def t158544 : CertTree := (.dual 10002 [(1667,p 0x152907162106),(5000,p 0x2108)] [])
theorem t158544_ok : checkTreeNode 11 72 12 [1,5,8,0,9,10,2,0,4,3] [11] [] t158544 = true := by
  decide +kernel
def t158543 : CertTree := (.conflictDup 2 4 7 10)
theorem t158543_ok : checkTreeNode 11 72 12 [1,5,8,10,9,0,2,11,4,3] [] [] t158543 = true := by
  decide +kernel
def t158542 : CertTree := (.conflictDup 1 3 5 7)
theorem t158542_ok : checkTreeNode 11 72 12 [1,5,8,10,9,11,2,0,4,3] [] [] t158542 = true := by
  decide +kernel
def t158541 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158541_ok : checkTreeNode 11 72 12 [1,5,8,10,9,0,2,0,4,3] [11] [] t158541 = true := by
  decide +kernel
def t158540 : CertTree := (.conflictDup 2 4 6 9)
theorem t158540_ok : checkTreeNode 11 72 12 [1,5,8,9,0,10,2,11,4,3] [] [] t158540 = true := by
  decide +kernel
def t158539 : CertTree := (.conflictDup 0 4 4 7)
theorem t158539_ok : checkTreeNode 11 72 12 [1,5,8,9,11,10,2,0,4,3] [] [] t158539 = true := by
  decide +kernel
def t158538 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t158538_ok : checkTreeNode 11 72 12 [1,5,8,9,0,10,2,0,4,3] [11] [] t158538 = true := by
  decide +kernel
def t158537 : CertTree := (.conflictDup 2 4 6 9)
theorem t158537_ok : checkTreeNode 11 72 12 [1,5,8,9,10,0,2,11,4,3] [] [] t158537 = true := by
  decide +kernel
def t158536 : CertTree := (.conflictDup 1 3 5 7)
theorem t158536_ok : checkTreeNode 11 72 12 [1,5,8,9,10,11,2,0,4,3] [] [] t158536 = true := by
  decide +kernel
def t158535 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158535_ok : checkTreeNode 11 72 12 [1,5,8,9,10,0,2,0,4,3] [11] [] t158535 = true := by
  decide +kernel
def t121686 : CertTree := (.conflictDup 4 7 7 10)
theorem t121686_ok : checkTreeNode 11 72 11 [1,0,5,0,9,6,2,10,4,3] [] [] t121686 = true := by
  decide +kernel
def t121685 : CertTree := (.conflictDup 2 4 4 6)
theorem t121685_ok : checkTreeNode 11 72 11 [1,0,5,10,9,6,2,0,4,3] [] [] t121685 = true := by
  decide +kernel
def t121684 : CertTree := (.conflictDup 1 3 4 6)
theorem t121684_ok : checkTreeNode 11 72 11 [1,10,5,0,9,6,2,0,4,3] [] [] t121684 = true := by
  decide +kernel
def t121683 : CertTree := (.dual 10 [(1,p 0x2a520e290610828f1483122082),(2,p 0x10840a1082)] [])
theorem t121683_ok : checkTreeNode 11 72 11 [1,0,5,0,9,6,2,0,4,3] [10] [] t121683 = true := by
  decide +kernel
def t121682 : CertTree := (.conflictDup 2 4 7 9)
theorem t121682_ok : checkTreeNode 11 72 11 [1,0,5,9,0,6,2,10,4,3] [] [] t121682 = true := by
  decide +kernel
def t121681 : CertTree := (.branch false t158616 [(1,t158617),(7,t158618)])
theorem t121681_ok : checkTreeNode 11 72 11 [1,0,5,9,10,6,2,0,4,3] [] [] t121681 = true := by
  dsimp only [t121681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158616_ok,t158617_ok,t158618_ok]
  decide +kernel
def t121680 : CertTree := (.advance 0 2 t158615)
theorem t121680_ok : checkTreeNode 11 72 11 [1,10,5,9,0,6,2,0,4,3] [] [] t121680 = true := by
  dsimp only [t121680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158615_ok]
  decide +kernel
def t121679 : CertTree := (.dual 9999 [(667,p 0x2a520e25061e394814a3162082),(666,p 0x2a520e21061e394814a3122082),(1334,p 0x1084)] [])
theorem t121679_ok : checkTreeNode 11 72 11 [1,0,5,9,0,6,2,0,4,3] [10] [] t121679 = true := by
  decide +kernel
def t121678 : CertTree := (.branch false t158611 [(3,t158612),(4,t158613),(7,t158614)])
theorem t121678_ok : checkTreeNode 11 72 11 [1,9,5,0,0,6,2,0,4,3] [] [] t121678 = true := by
  dsimp only [t121678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158611_ok,t158612_ok,t158613_ok,t158614_ok]
  decide +kernel
def t121677 : CertTree := (.conflictDup 4 7 7 10)
theorem t121677_ok : checkTreeNode 11 72 11 [1,0,5,8,6,9,2,10,4,3] [] [] t121677 = true := by
  decide +kernel
def t121676 : CertTree := (.conflictDup 0 2 5 7)
theorem t121676_ok : checkTreeNode 11 72 11 [1,10,5,8,6,9,2,0,4,3] [] [] t121676 = true := by
  decide +kernel
def t121675 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t121675_ok : checkTreeNode 11 72 11 [1,0,5,8,6,9,2,0,4,3] [10] [] t121675 = true := by
  decide +kernel
def t121674 : CertTree := (.conflictDup 0 3 7 9)
theorem t121674_ok : checkTreeNode 11 72 11 [1,8,5,0,6,0,2,10,4,3] [] [] t121674 = true := by
  decide +kernel
def t121673 : CertTree := (.branch false t158608 [(3,t158609),(7,t158610)])
theorem t121673_ok : checkTreeNode 11 72 11 [1,8,5,0,6,10,2,0,4,3] [] [] t121673 = true := by
  dsimp only [t121673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158608_ok,t158609_ok,t158610_ok]
  decide +kernel
def t121672 : CertTree := (.branch false t158605 [(5,t158606),(7,t158607)])
theorem t121672_ok : checkTreeNode 11 72 11 [1,8,5,10,6,0,2,0,4,3] [] [] t121672 = true := by
  dsimp only [t121672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158605_ok,t158606_ok,t158607_ok]
  decide +kernel
def t121671 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t121671_ok : checkTreeNode 11 72 11 [1,8,5,0,6,0,2,0,4,3] [10] [] t121671 = true := by
  decide +kernel
def t121670 : CertTree := (.advance 2 4 t158604)
theorem t121670_ok : checkTreeNode 11 72 11 [1,0,5,6,9,8,2,0,4,3] [] [] t121670 = true := by
  dsimp only [t121670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158604_ok]
  decide +kernel
def t121669 : CertTree := (.conflictDup 0 3 7 9)
theorem t121669_ok : checkTreeNode 11 72 11 [1,8,5,6,0,0,2,10,4,3] [] [] t121669 = true := by
  decide +kernel
def t121668 : CertTree := (.advance 2 4 t158603)
theorem t121668_ok : checkTreeNode 11 72 11 [1,8,5,6,0,10,2,0,4,3] [] [] t121668 = true := by
  dsimp only [t121668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158603_ok]
  decide +kernel
def t121667 : CertTree := (.advance 2 4 t158602)
theorem t121667_ok : checkTreeNode 11 72 11 [1,8,5,6,10,0,2,0,4,3] [] [] t121667 = true := by
  dsimp only [t121667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158602_ok]
  decide +kernel
def t121666 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t121666_ok : checkTreeNode 11 72 11 [1,8,5,6,0,0,2,0,4,3] [10] [] t121666 = true := by
  decide +kernel
def t121665 : CertTree := (.branch false t158598 [(2,t158599),(3,t158600),(7,t158601)])
theorem t121665_ok : checkTreeNode 11 72 11 [1,5,0,0,9,8,2,0,4,3] [] [] t121665 = true := by
  dsimp only [t121665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158598_ok,t158599_ok,t158600_ok,t158601_ok]
  decide +kernel
def t121664 : CertTree := (.branch false t158594 [(2,t158595),(4,t158596),(7,t158597)])
theorem t121664_ok : checkTreeNode 11 72 11 [1,5,0,9,0,8,2,0,4,3] [] [] t121664 = true := by
  dsimp only [t121664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158594_ok,t158595_ok,t158596_ok,t158597_ok]
  decide +kernel
def t121663 : CertTree := (.branch false t158590 [(3,t158591),(4,t158592),(7,t158593)])
theorem t121663_ok : checkTreeNode 11 72 11 [1,5,9,0,0,8,2,0,4,3] [] [] t121663 = true := by
  dsimp only [t121663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158590_ok,t158591_ok,t158592_ok,t158593_ok]
  decide +kernel
def t121662 : CertTree := (.conflictDup 4 6 6 10)
theorem t121662_ok : checkTreeNode 11 72 11 [1,5,0,0,8,10,2,9,4,3] [] [] t121662 = true := by
  decide +kernel
def t121661 : CertTree := (.conflictDup 3 5 6 10)
theorem t121661_ok : checkTreeNode 11 72 11 [1,5,0,10,8,0,2,9,4,3] [] [] t121661 = true := by
  decide +kernel
def t121660 : CertTree := (.conflictDup 0 3 7 10)
theorem t121660_ok : checkTreeNode 11 72 11 [1,5,10,0,8,0,2,9,4,3] [] [] t121660 = true := by
  decide +kernel
def t121659 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121659_ok : checkTreeNode 11 72 11 [1,5,0,0,8,0,2,9,4,3] [10] [] t121659 = true := by
  decide +kernel
def t121658 : CertTree := (.conflictDup 4 6 7 10)
theorem t121658_ok : checkTreeNode 11 72 11 [1,5,0,0,8,9,2,10,4,3] [] [] t121658 = true := by
  decide +kernel
def t121657 : CertTree := (.advance 5 7 t158589)
theorem t121657_ok : checkTreeNode 11 72 11 [1,5,0,10,8,9,2,0,4,3] [] [] t121657 = true := by
  dsimp only [t121657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158589_ok]
  decide +kernel
def t121656 : CertTree := (.advance 5 7 t158588)
theorem t121656_ok : checkTreeNode 11 72 11 [1,5,10,0,8,9,2,0,4,3] [] [] t121656 = true := by
  dsimp only [t121656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158588_ok]
  decide +kernel
def t121655 : CertTree := (.dual 10002 [(1667,p 0xa94838b24318818c2),(3333,p 0x1218c6),(1667,p 0x2108)] [])
theorem t121655_ok : checkTreeNode 11 72 11 [1,5,0,0,8,9,2,0,4,3] [10] [] t121655 = true := by
  decide +kernel
def t121654 : CertTree := (.conflictDup 3 5 7 10)
theorem t121654_ok : checkTreeNode 11 72 11 [1,5,0,9,8,0,2,10,4,3] [] [] t121654 = true := by
  decide +kernel
def t121653 : CertTree := (.branch false t158585 [(2,t158586),(7,t158587)])
theorem t121653_ok : checkTreeNode 11 72 11 [1,5,0,9,8,10,2,0,4,3] [] [] t121653 = true := by
  dsimp only [t121653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158585_ok,t158586_ok,t158587_ok]
  decide +kernel
def t121652 : CertTree := (.branch false t158582 [(5,t158583),(7,t158584)])
theorem t121652_ok : checkTreeNode 11 72 11 [1,5,10,9,8,0,2,0,4,3] [] [] t121652 = true := by
  dsimp only [t121652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158582_ok,t158583_ok,t158584_ok]
  decide +kernel
def t121651 : CertTree := (.branch false t158578 [(2,t158579),(5,t158580),(7,t158581)])
theorem t121651_ok : checkTreeNode 11 72 11 [1,5,0,9,8,0,2,0,4,3] [10] [] t121651 = true := by
  dsimp only [t121651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158578_ok,t158579_ok,t158580_ok,t158581_ok]
  decide +kernel
def t121650 : CertTree := (.conflictDup 1 3 7 9)
theorem t121650_ok : checkTreeNode 11 72 11 [1,5,9,0,8,0,2,10,4,3] [] [] t121650 = true := by
  decide +kernel
def t121649 : CertTree := (.branch false t158575 [(3,t158576),(7,t158577)])
theorem t121649_ok : checkTreeNode 11 72 11 [1,5,9,0,8,10,2,0,4,3] [] [] t121649 = true := by
  dsimp only [t121649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158575_ok,t158576_ok,t158577_ok]
  decide +kernel
def t121648 : CertTree := (.branch false t158572 [(5,t158573),(7,t158574)])
theorem t121648_ok : checkTreeNode 11 72 11 [1,5,9,10,8,0,2,0,4,3] [] [] t121648 = true := by
  dsimp only [t121648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158572_ok,t158573_ok,t158574_ok]
  decide +kernel
def t121647 : CertTree := (.branch false t158568 [(3,t158569),(5,t158570),(7,t158571)])
theorem t121647_ok : checkTreeNode 11 72 11 [1,5,9,0,8,0,2,0,4,3] [10] [] t121647 = true := by
  dsimp only [t121647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158568_ok,t158569_ok,t158570_ok,t158571_ok]
  decide +kernel
def t121646 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t121646_ok : checkTreeNode 11 72 11 [1,5,0,8,0,10,2,9,4,3] [] [] t121646 = true := by
  decide +kernel
def t121645 : CertTree := (.conflictDup 3 5 6 10)
theorem t121645_ok : checkTreeNode 11 72 11 [1,5,0,8,10,0,2,9,4,3] [] [] t121645 = true := by
  decide +kernel
def t121644 : CertTree := (.conflictDup 0 3 7 10)
theorem t121644_ok : checkTreeNode 11 72 11 [1,5,10,8,0,0,2,9,4,3] [] [] t121644 = true := by
  decide +kernel
def t121643 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121643_ok : checkTreeNode 11 72 11 [1,5,0,8,0,0,2,9,4,3] [10] [] t121643 = true := by
  decide +kernel
def t121642 : CertTree := (.advance 5 7 t158567)
theorem t121642_ok : checkTreeNode 11 72 11 [1,5,0,8,0,9,2,10,4,3] [] [] t121642 = true := by
  dsimp only [t121642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158567_ok]
  decide +kernel
def t121641 : CertTree := (.advance 5 7 t158566)
theorem t121641_ok : checkTreeNode 11 72 11 [1,5,0,8,10,9,2,0,4,3] [] [] t121641 = true := by
  dsimp only [t121641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158566_ok]
  decide +kernel
def t121640 : CertTree := (.advance 5 7 t158565)
theorem t121640_ok : checkTreeNode 11 72 11 [1,5,10,8,0,9,2,0,4,3] [] [] t121640 = true := by
  dsimp only [t121640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158565_ok]
  decide +kernel
def t121639 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t121639_ok : checkTreeNode 11 72 11 [1,5,0,8,0,9,2,0,4,3] [10] [] t121639 = true := by
  decide +kernel
def t121638 : CertTree := (.conflictDup 3 5 7 10)
theorem t121638_ok : checkTreeNode 11 72 11 [1,5,0,8,9,0,2,10,4,3] [] [] t121638 = true := by
  decide +kernel
def t121637 : CertTree := (.branch false t158562 [(2,t158563),(7,t158564)])
theorem t121637_ok : checkTreeNode 11 72 11 [1,5,0,8,9,10,2,0,4,3] [] [] t121637 = true := by
  dsimp only [t121637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158562_ok,t158563_ok,t158564_ok]
  decide +kernel
def t121636 : CertTree := (.branch false t158559 [(5,t158560),(7,t158561)])
theorem t121636_ok : checkTreeNode 11 72 11 [1,5,10,8,9,0,2,0,4,3] [] [] t121636 = true := by
  dsimp only [t121636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158559_ok,t158560_ok,t158561_ok]
  decide +kernel
def t121635 : CertTree := (.branch false t158555 [(2,t158556),(5,t158557),(7,t158558)])
theorem t121635_ok : checkTreeNode 11 72 11 [1,5,0,8,9,0,2,0,4,3] [10] [] t121635 = true := by
  dsimp only [t121635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158555_ok,t158556_ok,t158557_ok,t158558_ok]
  decide +kernel
def t121634 : CertTree := (.conflictDup 2 4 7 10)
theorem t121634_ok : checkTreeNode 11 72 11 [1,5,9,8,0,0,2,10,4,3] [] [] t121634 = true := by
  decide +kernel
def t121633 : CertTree := (.branch false t158552 [(4,t158553),(7,t158554)])
theorem t121633_ok : checkTreeNode 11 72 11 [1,5,9,8,0,10,2,0,4,3] [] [] t121633 = true := by
  dsimp only [t121633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158552_ok,t158553_ok,t158554_ok]
  decide +kernel
def t121632 : CertTree := (.branch false t158549 [(5,t158550),(7,t158551)])
theorem t121632_ok : checkTreeNode 11 72 11 [1,5,9,8,10,0,2,0,4,3] [] [] t121632 = true := by
  dsimp only [t121632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158549_ok,t158550_ok,t158551_ok]
  decide +kernel
def t121631 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t121631_ok : checkTreeNode 11 72 11 [1,5,9,8,0,0,2,0,4,3] [10] [] t121631 = true := by
  decide +kernel
def t121630 : CertTree := (.conflictDup 0 3 7 9)
theorem t121630_ok : checkTreeNode 11 72 11 [1,5,8,0,0,9,2,10,4,3] [] [] t121630 = true := by
  decide +kernel
def t121629 : CertTree := (.advance 5 7 t158548)
theorem t121629_ok : checkTreeNode 11 72 11 [1,5,8,0,10,9,2,0,4,3] [] [] t121629 = true := by
  dsimp only [t121629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158548_ok]
  decide +kernel
def t121628 : CertTree := (.advance 5 7 t158547)
theorem t121628_ok : checkTreeNode 11 72 11 [1,5,8,10,0,9,2,0,4,3] [] [] t121628 = true := by
  dsimp only [t121628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158547_ok]
  decide +kernel
def t121627 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t121627_ok : checkTreeNode 11 72 11 [1,5,8,0,0,9,2,0,4,3] [10] [] t121627 = true := by
  decide +kernel
def t121626 : CertTree := (.conflictDup 0 3 7 9)
theorem t121626_ok : checkTreeNode 11 72 11 [1,5,8,0,9,0,2,10,4,3] [] [] t121626 = true := by
  decide +kernel
def t121625 : CertTree := (.branch false t158544 [(3,t158545),(7,t158546)])
theorem t121625_ok : checkTreeNode 11 72 11 [1,5,8,0,9,10,2,0,4,3] [] [] t121625 = true := by
  dsimp only [t121625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158544_ok,t158545_ok,t158546_ok]
  decide +kernel
def t121624 : CertTree := (.branch false t158541 [(5,t158542),(7,t158543)])
theorem t121624_ok : checkTreeNode 11 72 11 [1,5,8,10,9,0,2,0,4,3] [] [] t121624 = true := by
  dsimp only [t121624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158541_ok,t158542_ok,t158543_ok]
  decide +kernel
def t121623 : CertTree := (.dual 11 [(1,p 0x2a520e3c731458841842082102),(1,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t121623_ok : checkTreeNode 11 72 11 [1,5,8,0,9,0,2,0,4,3] [10] [] t121623 = true := by
  decide +kernel
def t121622 : CertTree := (.conflictDup 2 4 7 10)
theorem t121622_ok : checkTreeNode 11 72 11 [1,5,8,9,0,0,2,10,4,3] [] [] t121622 = true := by
  decide +kernel
def t121621 : CertTree := (.branch false t158538 [(4,t158539),(7,t158540)])
theorem t121621_ok : checkTreeNode 11 72 11 [1,5,8,9,0,10,2,0,4,3] [] [] t121621 = true := by
  dsimp only [t121621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158538_ok,t158539_ok,t158540_ok]
  decide +kernel
def t121620 : CertTree := (.branch false t158535 [(5,t158536),(7,t158537)])
theorem t121620_ok : checkTreeNode 11 72 11 [1,5,8,9,10,0,2,0,4,3] [] [] t121620 = true := by
  dsimp only [t121620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158535_ok,t158536_ok,t158537_ok]
  decide +kernel
def t121619 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t121619_ok : checkTreeNode 11 72 11 [1,5,8,9,0,0,2,0,4,3] [10] [] t121619 = true := by
  decide +kernel
def t83006 : CertTree := (.dual 10000 [(833,p 0x44d10830e1882),(1667,p 0x3c910830e1882)] [])
theorem t83006_ok : checkTreeNode 11 72 10 [1,0,5,0,0,6,2,9,4,3] [] [] t83006 = true := by
  decide +kernel
def t83005 : CertTree := (.branch false t121683 [(1,t121684),(3,t121685),(7,t121686)])
theorem t83005_ok : checkTreeNode 11 72 10 [1,0,5,0,9,6,2,0,4,3] [] [] t83005 = true := by
  dsimp only [t83005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121683_ok,t121684_ok,t121685_ok,t121686_ok]
  decide +kernel
def t83004 : CertTree := (.branch false t121679 [(1,t121680),(4,t121681),(7,t121682)])
theorem t83004_ok : checkTreeNode 11 72 10 [1,0,5,9,0,6,2,0,4,3] [] [] t83004 = true := by
  dsimp only [t83004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121679_ok,t121680_ok,t121681_ok,t121682_ok]
  decide +kernel
def t83003 : CertTree := (.advance 0 2 t121678)
theorem t83003_ok : checkTreeNode 11 72 10 [1,9,5,0,0,6,2,0,4,3] [] [] t83003 = true := by
  dsimp only [t83003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121678_ok]
  decide +kernel
def t83002 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cf1883122082),(682,p 0x4a1034910830e1882),(454,p 0x10840d10840a1082),(455,p 0x14a50a1082)] [])
theorem t83002_ok : checkTreeNode 11 72 10 [1,0,5,0,0,6,2,0,4,3] [9] [] t83002 = true := by
  decide +kernel
def t83001 : CertTree := (.conflictDup 4 7 7 10)
theorem t83001_ok : checkTreeNode 11 72 10 [1,0,5,0,6,8,2,9,4,3] [] [] t83001 = true := by
  decide +kernel
def t83000 : CertTree := (.conflictDup 2 4 4 6)
theorem t83000_ok : checkTreeNode 11 72 10 [1,0,5,9,6,8,2,0,4,3] [] [] t83000 = true := by
  decide +kernel
def t82999 : CertTree := (.conflictDup 0 2 5 7)
theorem t82999_ok : checkTreeNode 11 72 10 [1,9,5,0,6,8,2,0,4,3] [] [] t82999 = true := by
  decide +kernel
def t82998 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t82998_ok : checkTreeNode 11 72 10 [1,0,5,0,6,8,2,0,4,3] [9] [] t82998 = true := by
  decide +kernel
def t82997 : CertTree := (.conflictDup 2 4 7 9)
theorem t82997_ok : checkTreeNode 11 72 10 [1,0,5,8,6,0,2,9,4,3] [] [] t82997 = true := by
  decide +kernel
def t82996 : CertTree := (.branch false t121675 [(1,t121676),(7,t121677)])
theorem t82996_ok : checkTreeNode 11 72 10 [1,0,5,8,6,9,2,0,4,3] [] [] t82996 = true := by
  dsimp only [t82996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121675_ok,t121676_ok,t121677_ok]
  decide +kernel
def t82995 : CertTree := (.conflictDup 1 3 3 5)
theorem t82995_ok : checkTreeNode 11 72 10 [1,9,5,8,6,0,2,0,4,3] [] [] t82995 = true := by
  decide +kernel
def t82994 : CertTree := (.dual 10002 [(714,p 0x2a520e4c731439881cc3162882),(715,p 0x1529071e318a18c4122082)] [])
theorem t82994_ok : checkTreeNode 11 72 10 [1,0,5,8,6,0,2,0,4,3] [9] [] t82994 = true := by
  decide +kernel
def t82993 : CertTree := (.branch false t121671 [(3,t121672),(5,t121673),(7,t121674)])
theorem t82993_ok : checkTreeNode 11 72 10 [1,8,5,0,6,0,2,0,4,3] [] [] t82993 = true := by
  dsimp only [t82993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121671_ok,t121672_ok,t121673_ok,t121674_ok]
  decide +kernel
def t82992 : CertTree := (.conflictDup 2 4 6 8)
theorem t82992_ok : checkTreeNode 11 72 10 [1,0,5,6,0,8,2,9,4,3] [] [] t82992 = true := by
  decide +kernel
def t82991 : CertTree := (.advance 5 7 t121670)
theorem t82991_ok : checkTreeNode 11 72 10 [1,0,5,6,9,8,2,0,4,3] [] [] t82991 = true := by
  dsimp only [t82991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121670_ok]
  decide +kernel
def t82990 : CertTree := (.conflictDup 0 2 5 7)
theorem t82990_ok : checkTreeNode 11 72 10 [1,9,5,6,0,8,2,0,4,3] [] [] t82990 = true := by
  decide +kernel
def t82989 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82989_ok : checkTreeNode 11 72 10 [1,0,5,6,0,8,2,0,4,3] [9] [] t82989 = true := by
  decide +kernel
def t82988 : CertTree := (.conflictDup 2 4 6 8)
theorem t82988_ok : checkTreeNode 11 72 10 [1,0,5,6,8,0,2,9,4,3] [] [] t82988 = true := by
  decide +kernel
def t82987 : CertTree := (.conflictDup 2 4 5 7)
theorem t82987_ok : checkTreeNode 11 72 10 [1,0,5,6,8,9,2,0,4,3] [] [] t82987 = true := by
  decide +kernel
def t82986 : CertTree := (.conflictDup 1 3 3 5)
theorem t82986_ok : checkTreeNode 11 72 10 [1,9,5,6,8,0,2,0,4,3] [] [] t82986 = true := by
  decide +kernel
def t82985 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t82985_ok : checkTreeNode 11 72 10 [1,0,5,6,8,0,2,0,4,3] [9] [] t82985 = true := by
  decide +kernel
def t82984 : CertTree := (.branch false t121666 [(4,t121667),(5,t121668),(7,t121669)])
theorem t82984_ok : checkTreeNode 11 72 10 [1,8,5,6,0,0,2,0,4,3] [] [] t82984 = true := by
  dsimp only [t82984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121666_ok,t121667_ok,t121668_ok,t121669_ok]
  decide +kernel
def t82983 : CertTree := (.dual 5 [(1,p 0x3c924318818c2),(1,p 0x59218c6),(1,p 0x162108),(1,p 0x2108)] [])
theorem t82983_ok : checkTreeNode 11 72 10 [1,5,0,0,0,8,2,9,4,3] [] [] t82983 = true := by
  decide +kernel
def t82982 : CertTree := (.advance 5 7 t121665)
theorem t82982_ok : checkTreeNode 11 72 10 [1,5,0,0,9,8,2,0,4,3] [] [] t82982 = true := by
  dsimp only [t82982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121665_ok]
  decide +kernel
def t82981 : CertTree := (.advance 5 7 t121664)
theorem t82981_ok : checkTreeNode 11 72 10 [1,5,0,9,0,8,2,0,4,3] [] [] t82981 = true := by
  dsimp only [t82981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121664_ok]
  decide +kernel
def t82980 : CertTree := (.advance 5 7 t121663)
theorem t82980_ok : checkTreeNode 11 72 10 [1,5,9,0,0,8,2,0,4,3] [] [] t82980 = true := by
  dsimp only [t82980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121663_ok]
  decide +kernel
def t82979 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t82979_ok : checkTreeNode 11 72 10 [1,5,0,0,0,8,2,0,4,3] [9] [] t82979 = true := by
  decide +kernel
def t82978 : CertTree := (.branch false t121659 [(2,t121660),(3,t121661),(5,t121662)])
theorem t82978_ok : checkTreeNode 11 72 10 [1,5,0,0,8,0,2,9,4,3] [] [] t82978 = true := by
  dsimp only [t82978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121659_ok,t121660_ok,t121661_ok,t121662_ok]
  decide +kernel
def t82977 : CertTree := (.branch false t121655 [(2,t121656),(3,t121657),(7,t121658)])
theorem t82977_ok : checkTreeNode 11 72 10 [1,5,0,0,8,9,2,0,4,3] [] [] t82977 = true := by
  dsimp only [t82977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121655_ok,t121656_ok,t121657_ok,t121658_ok]
  decide +kernel
def t82976 : CertTree := (.branch false t121651 [(2,t121652),(5,t121653),(7,t121654)])
theorem t82976_ok : checkTreeNode 11 72 10 [1,5,0,9,8,0,2,0,4,3] [] [] t82976 = true := by
  dsimp only [t82976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121651_ok,t121652_ok,t121653_ok,t121654_ok]
  decide +kernel
def t82975 : CertTree := (.branch false t121647 [(3,t121648),(5,t121649),(7,t121650)])
theorem t82975_ok : checkTreeNode 11 72 10 [1,5,9,0,8,0,2,0,4,3] [] [] t82975 = true := by
  dsimp only [t82975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121647_ok,t121648_ok,t121649_ok,t121650_ok]
  decide +kernel
def t82974 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b24318818c2),(3333,p 0x18c61218c6)] [])
theorem t82974_ok : checkTreeNode 11 72 10 [1,5,0,0,8,0,2,0,4,3] [9] [] t82974 = true := by
  decide +kernel
def t82973 : CertTree := (.branch false t121643 [(2,t121644),(4,t121645),(5,t121646)])
theorem t82973_ok : checkTreeNode 11 72 10 [1,5,0,8,0,0,2,9,4,3] [] [] t82973 = true := by
  dsimp only [t82973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121643_ok,t121644_ok,t121645_ok,t121646_ok]
  decide +kernel
def t82972 : CertTree := (.branch false t121639 [(2,t121640),(4,t121641),(7,t121642)])
theorem t82972_ok : checkTreeNode 11 72 10 [1,5,0,8,0,9,2,0,4,3] [] [] t82972 = true := by
  dsimp only [t82972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121639_ok,t121640_ok,t121641_ok,t121642_ok]
  decide +kernel
def t82971 : CertTree := (.branch false t121635 [(2,t121636),(5,t121637),(7,t121638)])
theorem t82971_ok : checkTreeNode 11 72 10 [1,5,0,8,9,0,2,0,4,3] [] [] t82971 = true := by
  dsimp only [t82971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121635_ok,t121636_ok,t121637_ok,t121638_ok]
  decide +kernel
def t82970 : CertTree := (.branch false t121631 [(4,t121632),(5,t121633),(7,t121634)])
theorem t82970_ok : checkTreeNode 11 72 10 [1,5,9,8,0,0,2,0,4,3] [] [] t82970 = true := by
  dsimp only [t82970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121631_ok,t121632_ok,t121633_ok,t121634_ok]
  decide +kernel
def t82969 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t82969_ok : checkTreeNode 11 72 10 [1,5,0,8,0,0,2,0,4,3] [9] [] t82969 = true := by
  decide +kernel
def t82968 : CertTree := (.conflictDup 1 3 7 9)
theorem t82968_ok : checkTreeNode 11 72 10 [1,5,8,0,0,0,2,9,4,3] [] [] t82968 = true := by
  decide +kernel
def t82967 : CertTree := (.branch false t121627 [(3,t121628),(4,t121629),(7,t121630)])
theorem t82967_ok : checkTreeNode 11 72 10 [1,5,8,0,0,9,2,0,4,3] [] [] t82967 = true := by
  dsimp only [t82967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121627_ok,t121628_ok,t121629_ok,t121630_ok]
  decide +kernel
def t82966 : CertTree := (.branch false t121623 [(3,t121624),(5,t121625),(7,t121626)])
theorem t82966_ok : checkTreeNode 11 72 10 [1,5,8,0,9,0,2,0,4,3] [] [] t82966 = true := by
  dsimp only [t82966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121623_ok,t121624_ok,t121625_ok,t121626_ok]
  decide +kernel
def t82965 : CertTree := (.branch false t121619 [(4,t121620),(5,t121621),(7,t121622)])
theorem t82965_ok : checkTreeNode 11 72 10 [1,5,8,9,0,0,2,0,4,3] [] [] t82965 = true := by
  dsimp only [t82965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121619_ok,t121620_ok,t121621_ok,t121622_ok]
  decide +kernel
def t82964 : CertTree := (.dual 9 [(1,p 0x54a41c89e58841842082102),(2,p 0x84207962108)] [])
theorem t82964_ok : checkTreeNode 11 72 10 [1,5,8,0,0,0,2,0,4,3] [9] [] t82964 = true := by
  decide +kernel
def t49015 : CertTree := (.branch false t83002 [(1,t83003),(3,t83004),(4,t83005),(7,t83006)])
theorem t49015_ok : checkTreeNode 11 72 9 [1,0,5,0,0,6,2,0,4,3] [] [] t49015 = true := by
  dsimp only [t49015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83002_ok,t83003_ok,t83004_ok,t83005_ok,t83006_ok]
  decide +kernel
def t49014 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0xe630b14830e1882)] [])
theorem t49014_ok : checkTreeNode 11 72 9 [1,0,5,0,6,0,2,8,4,3] [] [] t49014 = true := by
  decide +kernel
def t49013 : CertTree := (.branch false t82998 [(1,t82999),(3,t83000),(7,t83001)])
theorem t49013_ok : checkTreeNode 11 72 9 [1,0,5,0,6,8,2,0,4,3] [] [] t49013 = true := by
  dsimp only [t49013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82998_ok,t82999_ok,t83000_ok,t83001_ok]
  decide +kernel
def t49012 : CertTree := (.branch false t82994 [(1,t82995),(5,t82996),(7,t82997)])
theorem t49012_ok : checkTreeNode 11 72 9 [1,0,5,8,6,0,2,0,4,3] [] [] t49012 = true := by
  dsimp only [t49012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82994_ok,t82995_ok,t82996_ok,t82997_ok]
  decide +kernel
def t49011 : CertTree := (.advance 0 2 t82993)
theorem t49011_ok : checkTreeNode 11 72 9 [1,8,5,0,6,0,2,0,4,3] [] [] t49011 = true := by
  dsimp only [t49011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82993_ok]
  decide +kernel
def t49010 : CertTree := (.dual 10001 [(714,p 0x54a41c88e628d1483122082),(715,p 0x54941c78e628b14830e1882),(714,p 0x44841c78e628b10830e1882)] [])
theorem t49010_ok : checkTreeNode 11 72 9 [1,0,5,0,6,0,2,0,4,3] [8] [] t49010 = true := by
  decide +kernel
def t49009 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t49009_ok : checkTreeNode 11 72 9 [1,0,5,6,0,0,2,8,4,3] [] [] t49009 = true := by
  decide +kernel
def t49008 : CertTree := (.branch false t82989 [(1,t82990),(4,t82991),(7,t82992)])
theorem t49008_ok : checkTreeNode 11 72 9 [1,0,5,6,0,8,2,0,4,3] [] [] t49008 = true := by
  dsimp only [t49008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82989_ok,t82990_ok,t82991_ok,t82992_ok]
  decide +kernel
def t49007 : CertTree := (.branch false t82985 [(1,t82986),(5,t82987),(7,t82988)])
theorem t49007_ok : checkTreeNode 11 72 9 [1,0,5,6,8,0,2,0,4,3] [] [] t49007 = true := by
  dsimp only [t49007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82985_ok,t82986_ok,t82987_ok,t82988_ok]
  decide +kernel
def t49006 : CertTree := (.advance 0 2 t82984)
theorem t49006_ok : checkTreeNode 11 72 9 [1,8,5,6,0,0,2,0,4,3] [] [] t49006 = true := by
  dsimp only [t49006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82984_ok]
  decide +kernel
def t49005 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t49005_ok : checkTreeNode 11 72 9 [1,0,5,6,0,0,2,0,4,3] [8] [] t49005 = true := by
  decide +kernel
def t49004 : CertTree := (.dual 4 [(1,p 0x1134b24318818c2),(1,p 0x162108)] [])
theorem t49004_ok : checkTreeNode 11 72 9 [1,5,0,0,0,0,2,8,4,3] [] [] t49004 = true := by
  decide +kernel
def t49003 : CertTree := (.branch false t82979 [(2,t82980),(3,t82981),(4,t82982),(7,t82983)])
theorem t49003_ok : checkTreeNode 11 72 9 [1,5,0,0,0,8,2,0,4,3] [] [] t49003 = true := by
  dsimp only [t49003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82979_ok,t82980_ok,t82981_ok,t82982_ok,t82983_ok]
  decide +kernel
def t49002 : CertTree := (.branch false t82974 [(2,t82975),(3,t82976),(5,t82977),(7,t82978)])
theorem t49002_ok : checkTreeNode 11 72 9 [1,5,0,0,8,0,2,0,4,3] [] [] t49002 = true := by
  dsimp only [t49002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82974_ok,t82975_ok,t82976_ok,t82977_ok,t82978_ok]
  decide +kernel
def t49001 : CertTree := (.branch false t82969 [(2,t82970),(4,t82971),(5,t82972),(7,t82973)])
theorem t49001_ok : checkTreeNode 11 72 9 [1,5,0,8,0,0,2,0,4,3] [] [] t49001 = true := by
  dsimp only [t49001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82969_ok,t82970_ok,t82971_ok,t82972_ok,t82973_ok]
  decide +kernel
def t49000 : CertTree := (.branch false t82964 [(3,t82965),(4,t82966),(5,t82967),(7,t82968)])
theorem t49000_ok : checkTreeNode 11 72 9 [1,5,8,0,0,0,2,0,4,3] [] [] t49000 = true := by
  dsimp only [t49000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82964_ok,t82965_ok,t82966_ok,t82967_ok,t82968_ok]
  decide +kernel
def t48999 : CertTree := (.dual 10002 [(1667,p 0xa94838f3cb24418818c2),(1666,p 0x1e59218c6)] [])
theorem t48999_ok : checkTreeNode 11 72 9 [1,5,0,0,0,0,2,0,4,3] [8] [] t48999 = true := by
  decide +kernel
def t24836 : CertTree := (.advance 5 7 t49015)
theorem t24836_ok : checkTreeNode 11 72 8 [1,0,5,0,0,6,2,0,4,3] [] [] t24836 = true := by
  dsimp only [t24836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49015_ok]
  decide +kernel
def t24835 : CertTree := (.branch false t49010 [(1,t49011),(3,t49012),(5,t49013),(7,t49014)])
theorem t24835_ok : checkTreeNode 11 72 8 [1,0,5,0,6,0,2,0,4,3] [] [] t24835 = true := by
  dsimp only [t24835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49010_ok,t49011_ok,t49012_ok,t49013_ok,t49014_ok]
  decide +kernel
def t24834 : CertTree := (.branch false t49005 [(1,t49006),(4,t49007),(5,t49008),(7,t49009)])
theorem t24834_ok : checkTreeNode 11 72 8 [1,0,5,6,0,0,2,0,4,3] [] [] t24834 = true := by
  dsimp only [t24834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49005_ok,t49006_ok,t49007_ok,t49008_ok,t49009_ok]
  decide +kernel
def t24833 : CertTree := (.branch false t48999 [(2,t49000),(3,t49001),(4,t49002),(5,t49003),(7,t49004)])
theorem t24833_ok : checkTreeNode 11 72 8 [1,5,0,0,0,0,2,0,4,3] [] [] t24833 = true := by
  dsimp only [t24833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48999_ok,t49000_ok,t49001_ok,t49002_ok,t49003_ok,t49004_ok]
  decide +kernel
def t9998 : CertTree := (.dual 10000 [(833,p 0x113cb14830e1882),(834,p 0xf34b10830e1882),(833,p 0xf2cb10830a1082),(833,p 0x3cb14840a1082)] [])
theorem t9998_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,2,6,4,3] [] [] t9998 = true := by
  decide +kernel
def t9997 : CertTree := (.advance 8 10 t24836)
theorem t9997_ok : checkTreeNode 11 72 7 [1,0,5,0,0,6,2,0,4,3] [] [] t9997 = true := by
  dsimp only [t9997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24836_ok]
  decide +kernel
def t9996 : CertTree := (.advance 8 10 t24835)
theorem t9996_ok : checkTreeNode 11 72 7 [1,0,5,0,6,0,2,0,4,3] [] [] t9996 = true := by
  dsimp only [t9996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24835_ok]
  decide +kernel
def t9995 : CertTree := (.advance 8 10 t24834)
theorem t9995_ok : checkTreeNode 11 72 7 [1,0,5,6,0,0,2,0,4,3] [] [] t9995 = true := by
  dsimp only [t9995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24834_ok]
  decide +kernel
def t9994 : CertTree := (.conflictDup 0 2 8 10)
theorem t9994_ok : checkTreeNode 11 72 7 [1,6,5,0,0,0,2,0,4,3] [] [] t9994 = true := by
  decide +kernel
def t9993 : CertTree := (.dual 10003 [(1429,p 0xa9483913cd1483122082),(714,p 0xf14a50a1082)] [])
theorem t9993_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,2,0,4,3] [6] [] t9993 = true := by
  decide +kernel
def t9992 : CertTree := (.advance 8 10 t24833)
theorem t9992_ok : checkTreeNode 11 72 7 [1,5,0,0,0,0,2,0,4,3] [] [] t9992 = true := by
  dsimp only [t9992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24833_ok]
  decide +kernel
def t3099 : CertTree := (.branch false t9993 [(1,t9994),(3,t9995),(4,t9996),(5,t9997),(7,t9998)])
theorem t3099_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,2,0,4,3] [] [] t3099 = true := by
  dsimp only [t3099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9993_ok,t9994_ok,t9995_ok,t9996_ok,t9997_ok,t9998_ok]
  decide +kernel
def t3098 : CertTree := (.advance 0 2 t9992)
theorem t3098_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,2,0,4,3] [] [] t3098 = true := by
  dsimp only [t3098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9992_ok]
  decide +kernel
end Pure11L72
