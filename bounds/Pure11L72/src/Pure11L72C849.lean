import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230179 : CertTree := (.conflictDup 4 7 7 9)
theorem t230179_ok : checkTreeNode 11 72 18 [3,1,11,10,6,8,5,17,2,7] [] [] t230179 = true := by
  decide +kernel
def t230178 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230178_ok : checkTreeNode 11 72 18 [3,1,11,10,6,8,5,0,2,7] [17] [] t230178 = true := by
  decide +kernel
def t229486 : CertTree := (.branch false t230178 [(7,t230179)])
theorem t229486_ok : checkTreeNode 11 72 17 [3,1,11,10,6,8,5,0,2,7] [] [] t229486 = true := by
  dsimp only [t229486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230178_ok,t230179_ok]
  decide +kernel
def t227702 : CertTree := (.conflictDup 2 4 7 10)
theorem t227702_ok : checkTreeNode 11 72 16 [3,1,10,13,9,7,5,15,2,6] [] [] t227702 = true := by
  decide +kernel
def t227701 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227701_ok : checkTreeNode 11 72 16 [3,1,10,13,9,7,5,0,2,6] [15] [] t227701 = true := by
  decide +kernel
def t227700 : CertTree := (.conflictDup 1 4 6 10)
theorem t227700_ok : checkTreeNode 11 72 16 [3,1,9,15,7,11,5,12,2,6] [] [] t227700 = true := by
  decide +kernel
def t227699 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227699_ok : checkTreeNode 11 72 16 [3,1,9,0,7,11,5,12,2,6] [15] [] t227699 = true := by
  decide +kernel
def t227698 : CertTree := (.conflictDup 3 6 7 10)
theorem t227698_ok : checkTreeNode 11 72 16 [3,1,12,10,8,6,5,15,2,7] [] [] t227698 = true := by
  decide +kernel
def t227697 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227697_ok : checkTreeNode 11 72 16 [3,1,12,10,8,6,5,0,2,7] [15] [] t227697 = true := by
  decide +kernel
def t227696 : CertTree := (.advance 3 5 t229486)
theorem t227696_ok : checkTreeNode 11 72 16 [3,1,11,10,6,8,5,0,2,7] [] [] t227696 = true := by
  dsimp only [t227696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229486_ok]
  decide +kernel
def t227695 : CertTree := (.conflictDup 0 3 7 10)
theorem t227695_ok : checkTreeNode 11 72 16 [3,1,15,7,6,12,5,9,2,8] [] [] t227695 = true := by
  decide +kernel
def t227694 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227694_ok : checkTreeNode 11 72 16 [3,1,0,7,6,12,5,9,2,8] [15] [] t227694 = true := by
  decide +kernel
def t224324 : CertTree := (.branch false t227701 [(7,t227702)])
theorem t224324_ok : checkTreeNode 11 72 15 [3,1,10,13,9,7,5,0,2,6] [] [] t224324 = true := by
  dsimp only [t224324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227701_ok,t227702_ok]
  decide +kernel
def t224323 : CertTree := (.branch false t227699 [(3,t227700)])
theorem t224323_ok : checkTreeNode 11 72 15 [3,1,9,0,7,11,5,12,2,6] [] [] t224323 = true := by
  dsimp only [t224323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227699_ok,t227700_ok]
  decide +kernel
def t224322 : CertTree := (.conflictDup 1 4 7 10)
theorem t224322_ok : checkTreeNode 11 72 15 [3,1,9,12,7,11,5,14,2,6] [] [] t224322 = true := by
  decide +kernel
def t224321 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t224321_ok : checkTreeNode 11 72 15 [3,1,9,12,7,11,5,0,2,6] [14] [] t224321 = true := by
  decide +kernel
def t224320 : CertTree := (.branch false t227697 [(7,t227698)])
theorem t224320_ok : checkTreeNode 11 72 15 [3,1,12,10,8,6,5,0,2,7] [] [] t224320 = true := by
  dsimp only [t224320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227697_ok,t227698_ok]
  decide +kernel
def t224319 : CertTree := (.advance 0 3 t227696)
theorem t224319_ok : checkTreeNode 11 72 15 [3,1,11,10,6,8,5,0,2,7] [] [] t224319 = true := by
  dsimp only [t224319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227696_ok]
  decide +kernel
def t224318 : CertTree := (.branch false t227694 [(2,t227695)])
theorem t224318_ok : checkTreeNode 11 72 15 [3,1,0,7,6,12,5,9,2,8] [] [] t224318 = true := by
  dsimp only [t224318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227694_ok,t227695_ok]
  decide +kernel
def t216536 : CertTree := (.conflictDup 4 7 7 10)
theorem t216536_ok : checkTreeNode 11 72 14 [3,1,10,0,9,7,5,13,2,6] [] [] t216536 = true := by
  decide +kernel
def t216535 : CertTree := (.advance 0 3 t224324)
theorem t216535_ok : checkTreeNode 11 72 14 [3,1,10,13,9,7,5,0,2,6] [] [] t216535 = true := by
  dsimp only [t216535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224324_ok]
  decide +kernel
def t216534 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t216534_ok : checkTreeNode 11 72 14 [3,1,10,0,9,7,5,0,2,6] [13] [] t216534 = true := by
  decide +kernel
def t216533 : CertTree := (.conflictDup 1 4 6 9)
theorem t216533_ok : checkTreeNode 11 72 14 [3,1,10,9,0,7,5,13,2,6] [] [] t216533 = true := by
  decide +kernel
def t216532 : CertTree := (.conflictDup 1 4 4 6)
theorem t216532_ok : checkTreeNode 11 72 14 [3,1,10,9,13,7,5,0,2,6] [] [] t216532 = true := by
  decide +kernel
def t216531 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216531_ok : checkTreeNode 11 72 14 [3,1,10,9,0,7,5,0,2,6] [13] [] t216531 = true := by
  decide +kernel
def t216530 : CertTree := (.advance 7 9 t224323)
theorem t216530_ok : checkTreeNode 11 72 14 [3,1,9,0,7,11,5,12,2,6] [] [] t216530 = true := by
  dsimp only [t216530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224323_ok]
  decide +kernel
def t216529 : CertTree := (.branch false t224321 [(7,t224322)])
theorem t216529_ok : checkTreeNode 11 72 14 [3,1,9,12,7,11,5,0,2,6] [] [] t216529 = true := by
  dsimp only [t216529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224321_ok,t224322_ok]
  decide +kernel
def t216528 : CertTree := (.advance 4 6 t224320)
theorem t216528_ok : checkTreeNode 11 72 14 [3,1,12,10,8,6,5,0,2,7] [] [] t216528 = true := by
  dsimp only [t216528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224320_ok]
  decide +kernel
def t216527 : CertTree := (.advance 4 6 t224319)
theorem t216527_ok : checkTreeNode 11 72 14 [3,1,11,10,6,8,5,0,2,7] [] [] t216527 = true := by
  dsimp only [t216527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224319_ok]
  decide +kernel
def t216526 : CertTree := (.advance 6 8 t224318)
theorem t216526_ok : checkTreeNode 11 72 14 [3,1,0,7,6,12,5,9,2,8] [] [] t216526 = true := by
  dsimp only [t216526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224318_ok]
  decide +kernel
def t200426 : CertTree := (.branch false t216534 [(3,t216535),(7,t216536)])
theorem t200426_ok : checkTreeNode 11 72 13 [3,1,10,0,9,7,5,0,2,6] [] [] t200426 = true := by
  dsimp only [t200426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216534_ok,t216535_ok,t216536_ok]
  decide +kernel
def t200425 : CertTree := (.branch false t216531 [(4,t216532),(7,t216533)])
theorem t200425_ok : checkTreeNode 11 72 13 [3,1,10,9,0,7,5,0,2,6] [] [] t200425 = true := by
  dsimp only [t200425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216531_ok,t216532_ok,t216533_ok]
  decide +kernel
def t200424 : CertTree := (.conflictDup 1 4 7 10)
theorem t200424_ok : checkTreeNode 11 72 13 [3,1,10,9,7,0,5,12,2,6] [] [] t200424 = true := by
  decide +kernel
def t200423 : CertTree := (.conflictDup 2 4 4 6)
theorem t200423_ok : checkTreeNode 11 72 13 [3,1,10,9,7,12,5,0,2,6] [] [] t200423 = true := by
  decide +kernel
def t200422 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200422_ok : checkTreeNode 11 72 13 [3,1,10,9,7,0,5,0,2,6] [12] [] t200422 = true := by
  decide +kernel
def t200421 : CertTree := (.advance 0 3 t216530)
theorem t200421_ok : checkTreeNode 11 72 13 [3,1,9,0,7,11,5,12,2,6] [] [] t200421 = true := by
  dsimp only [t200421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216530_ok]
  decide +kernel
def t200420 : CertTree := (.advance 0 3 t216529)
theorem t200420_ok : checkTreeNode 11 72 13 [3,1,9,12,7,11,5,0,2,6] [] [] t200420 = true := by
  dsimp only [t200420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216529_ok]
  decide +kernel
def t200419 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t200419_ok : checkTreeNode 11 72 13 [3,1,9,0,7,11,5,0,2,6] [12] [] t200419 = true := by
  decide +kernel
def t200418 : CertTree := (.conflictDup 2 4 7 10)
theorem t200418_ok : checkTreeNode 11 72 13 [3,1,9,11,7,0,5,12,2,6] [] [] t200418 = true := by
  decide +kernel
def t200417 : CertTree := (.conflictDup 0 4 4 7)
theorem t200417_ok : checkTreeNode 11 72 13 [3,1,9,11,7,12,5,0,2,6] [] [] t200417 = true := by
  decide +kernel
def t200416 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200416_ok : checkTreeNode 11 72 13 [3,1,9,11,7,0,5,0,2,6] [12] [] t200416 = true := by
  decide +kernel
def t200415 : CertTree := (.conflictDup 4 6 6 10)
theorem t200415_ok : checkTreeNode 11 72 13 [3,1,0,7,12,10,5,9,2,6] [] [] t200415 = true := by
  decide +kernel
def t200414 : CertTree := (.conflictDup 0 3 6 9)
theorem t200414_ok : checkTreeNode 11 72 13 [3,1,12,7,0,10,5,9,2,6] [] [] t200414 = true := by
  decide +kernel
def t200413 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200413_ok : checkTreeNode 11 72 13 [3,1,0,7,0,10,5,9,2,6] [12] [] t200413 = true := by
  decide +kernel
def t200412 : CertTree := (.conflictDup 0 3 7 9)
theorem t200412_ok : checkTreeNode 11 72 13 [3,1,10,7,9,0,5,12,2,6] [] [] t200412 = true := by
  decide +kernel
def t200411 : CertTree := (.conflictDup 2 4 5 7)
theorem t200411_ok : checkTreeNode 11 72 13 [3,1,10,7,9,12,5,0,2,6] [] [] t200411 = true := by
  decide +kernel
def t200410 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t200410_ok : checkTreeNode 11 72 13 [3,1,10,7,9,0,5,0,2,6] [12] [] t200410 = true := by
  decide +kernel
def t200409 : CertTree := (.conflictDup 4 6 7 9)
theorem t200409_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,5,12,2,7] [] [] t200409 = true := by
  decide +kernel
def t200408 : CertTree := (.advance 1 3 t216528)
theorem t200408_ok : checkTreeNode 11 72 13 [3,1,12,10,8,6,5,0,2,7] [] [] t200408 = true := by
  dsimp only [t200408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216528_ok]
  decide +kernel
def t200407 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200407_ok : checkTreeNode 11 72 13 [3,1,0,10,8,6,5,0,2,7] [12] [] t200407 = true := by
  decide +kernel
def t200406 : CertTree := (.conflictDup 4 7 7 10)
theorem t200406_ok : checkTreeNode 11 72 13 [3,1,0,8,10,6,5,12,2,7] [] [] t200406 = true := by
  decide +kernel
def t200405 : CertTree := (.conflictDup 1 4 4 7)
theorem t200405_ok : checkTreeNode 11 72 13 [3,1,12,8,10,6,5,0,2,7] [] [] t200405 = true := by
  decide +kernel
def t200404 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200404_ok : checkTreeNode 11 72 13 [3,1,0,8,10,6,5,0,2,7] [12] [] t200404 = true := by
  decide +kernel
def t200403 : CertTree := (.conflictDup 3 6 7 10)
theorem t200403_ok : checkTreeNode 11 72 13 [3,1,0,9,7,6,5,12,2,8] [] [] t200403 = true := by
  decide +kernel
def t200402 : CertTree := (.conflictDup 1 3 4 6)
theorem t200402_ok : checkTreeNode 11 72 13 [3,1,12,9,7,6,5,0,2,8] [] [] t200402 = true := by
  decide +kernel
def t200401 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200401_ok : checkTreeNode 11 72 13 [3,1,0,9,7,6,5,0,2,8] [12] [] t200401 = true := by
  decide +kernel
def t200400 : CertTree := (.conflictDup 3 6 7 10)
theorem t200400_ok : checkTreeNode 11 72 13 [3,1,0,7,9,6,5,12,2,8] [] [] t200400 = true := by
  decide +kernel
def t200399 : CertTree := (.conflictDup 1 4 4 7)
theorem t200399_ok : checkTreeNode 11 72 13 [3,1,12,7,9,6,5,0,2,8] [] [] t200399 = true := by
  decide +kernel
def t200398 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t200398_ok : checkTreeNode 11 72 13 [3,1,0,7,9,6,5,0,2,8] [12] [] t200398 = true := by
  decide +kernel
def t200397 : CertTree := (.advance 5 7 t216527)
theorem t200397_ok : checkTreeNode 11 72 13 [3,1,11,10,6,8,5,0,2,7] [] [] t200397 = true := by
  dsimp only [t200397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216527_ok]
  decide +kernel
def t200396 : CertTree := (.advance 3 5 t216526)
theorem t200396_ok : checkTreeNode 11 72 13 [3,1,0,7,6,12,5,9,2,8] [] [] t200396 = true := by
  dsimp only [t200396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216526_ok]
  decide +kernel
def t200395 : CertTree := (.conflictDup 2 4 7 10)
theorem t200395_ok : checkTreeNode 11 72 13 [3,1,12,7,6,0,5,9,2,8] [] [] t200395 = true := by
  decide +kernel
def t200394 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t200394_ok : checkTreeNode 11 72 13 [3,1,0,7,6,0,5,9,2,8] [12] [] t200394 = true := by
  decide +kernel
def t173520 : CertTree := (.conflictDup 3 5 7 10)
theorem t173520_ok : checkTreeNode 11 72 12 [3,1,0,10,9,7,5,11,2,6] [] [] t173520 = true := by
  decide +kernel
def t173519 : CertTree := (.conflictDup 1 3 5 7)
theorem t173519_ok : checkTreeNode 11 72 12 [3,1,11,10,9,7,5,0,2,6] [] [] t173519 = true := by
  decide +kernel
def t173518 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173518_ok : checkTreeNode 11 72 12 [3,1,0,10,9,7,5,0,2,6] [11] [] t173518 = true := by
  decide +kernel
def t173517 : CertTree := (.advance 5 7 t200426)
theorem t173517_ok : checkTreeNode 11 72 12 [3,1,10,0,9,7,5,0,2,6] [] [] t173517 = true := by
  dsimp only [t173517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200426_ok]
  decide +kernel
def t173516 : CertTree := (.conflictDup 3 5 7 10)
theorem t173516_ok : checkTreeNode 11 72 12 [3,1,0,9,10,7,5,11,2,6] [] [] t173516 = true := by
  decide +kernel
def t173515 : CertTree := (.conflictDup 1 3 5 7)
theorem t173515_ok : checkTreeNode 11 72 12 [3,1,11,9,10,7,5,0,2,6] [] [] t173515 = true := by
  decide +kernel
def t173514 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173514_ok : checkTreeNode 11 72 12 [3,1,0,9,10,7,5,0,2,6] [11] [] t173514 = true := by
  decide +kernel
def t173513 : CertTree := (.advance 5 7 t200425)
theorem t173513_ok : checkTreeNode 11 72 12 [3,1,10,9,0,7,5,0,2,6] [] [] t173513 = true := by
  dsimp only [t173513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200425_ok]
  decide +kernel
def t173512 : CertTree := (.conflictDup 3 5 7 10)
theorem t173512_ok : checkTreeNode 11 72 12 [3,1,0,11,7,9,5,10,2,6] [] [] t173512 = true := by
  decide +kernel
def t173511 : CertTree := (.conflictDup 1 3 7 9)
theorem t173511_ok : checkTreeNode 11 72 12 [3,1,11,0,7,9,5,10,2,6] [] [] t173511 = true := by
  decide +kernel
def t173510 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t173510_ok : checkTreeNode 11 72 12 [3,1,0,0,7,9,5,10,2,6] [11] [] t173510 = true := by
  decide +kernel
def t173509 : CertTree := (.conflictDup 4 6 6 8)
theorem t173509_ok : checkTreeNode 11 72 12 [3,1,0,10,7,9,5,11,2,6] [] [] t173509 = true := by
  decide +kernel
def t173508 : CertTree := (.conflictDup 2 4 4 7)
theorem t173508_ok : checkTreeNode 11 72 12 [3,1,11,10,7,9,5,0,2,6] [] [] t173508 = true := by
  decide +kernel
def t173507 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173507_ok : checkTreeNode 11 72 12 [3,1,0,10,7,9,5,0,2,6] [11] [] t173507 = true := by
  decide +kernel
def t173506 : CertTree := (.conflictDup 4 6 7 10)
theorem t173506_ok : checkTreeNode 11 72 12 [3,1,0,9,7,11,5,10,2,6] [] [] t173506 = true := by
  decide +kernel
def t173505 : CertTree := (.conflictDup 1 3 7 9)
theorem t173505_ok : checkTreeNode 11 72 12 [3,1,11,9,7,0,5,10,2,6] [] [] t173505 = true := by
  decide +kernel
def t173504 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173504_ok : checkTreeNode 11 72 12 [3,1,0,9,7,0,5,10,2,6] [11] [] t173504 = true := by
  decide +kernel
def t173503 : CertTree := (.conflictDup 3 5 6 8)
theorem t173503_ok : checkTreeNode 11 72 12 [3,1,0,9,7,10,5,11,2,6] [] [] t173503 = true := by
  decide +kernel
def t173502 : CertTree := (.conflictDup 0 3 5 7)
theorem t173502_ok : checkTreeNode 11 72 12 [3,1,11,9,7,10,5,0,2,6] [] [] t173502 = true := by
  decide +kernel
def t173501 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173501_ok : checkTreeNode 11 72 12 [3,1,0,9,7,10,5,0,2,6] [11] [] t173501 = true := by
  decide +kernel
def t173500 : CertTree := (.branch false t200422 [(5,t200423),(7,t200424)])
theorem t173500_ok : checkTreeNode 11 72 12 [3,1,10,9,7,0,5,0,2,6] [] [] t173500 = true := by
  dsimp only [t173500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200422_ok,t200423_ok,t200424_ok]
  decide +kernel
def t173499 : CertTree := (.conflictDup 0 3 7 9)
theorem t173499_ok : checkTreeNode 11 72 12 [3,1,9,0,7,0,5,11,2,6] [] [] t173499 = true := by
  decide +kernel
def t173498 : CertTree := (.branch false t200419 [(3,t200420),(7,t200421)])
theorem t173498_ok : checkTreeNode 11 72 12 [3,1,9,0,7,11,5,0,2,6] [] [] t173498 = true := by
  dsimp only [t173498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200419_ok,t200420_ok,t200421_ok]
  decide +kernel
def t173497 : CertTree := (.branch false t200416 [(5,t200417),(7,t200418)])
theorem t173497_ok : checkTreeNode 11 72 12 [3,1,9,11,7,0,5,0,2,6] [] [] t173497 = true := by
  dsimp only [t173497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200416_ok,t200417_ok,t200418_ok]
  decide +kernel
def t173496 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t173496_ok : checkTreeNode 11 72 12 [3,1,9,0,7,0,5,0,2,6] [11] [] t173496 = true := by
  decide +kernel
def t173495 : CertTree := (.branch false t200413 [(2,t200414),(4,t200415)])
theorem t173495_ok : checkTreeNode 11 72 12 [3,1,0,7,0,10,5,9,2,6] [] [] t173495 = true := by
  dsimp only [t173495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200413_ok,t200414_ok,t200415_ok]
  decide +kernel
def t173494 : CertTree := (.conflictDup 3 5 7 10)
theorem t173494_ok : checkTreeNode 11 72 12 [3,1,0,7,11,9,5,10,2,6] [] [] t173494 = true := by
  decide +kernel
def t173493 : CertTree := (.conflictDup 2 4 7 10)
theorem t173493_ok : checkTreeNode 11 72 12 [3,1,11,7,0,9,5,10,2,6] [] [] t173493 = true := by
  decide +kernel
def t173492 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173492_ok : checkTreeNode 11 72 12 [3,1,0,7,0,9,5,10,2,6] [11] [] t173492 = true := by
  decide +kernel
def t173491 : CertTree := (.conflictDup 4 6 7 10)
theorem t173491_ok : checkTreeNode 11 72 12 [3,1,0,7,10,9,5,11,2,6] [] [] t173491 = true := by
  decide +kernel
def t173490 : CertTree := (.conflictDup 1 4 4 6)
theorem t173490_ok : checkTreeNode 11 72 12 [3,1,11,7,10,9,5,0,2,6] [] [] t173490 = true := by
  decide +kernel
def t173489 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173489_ok : checkTreeNode 11 72 12 [3,1,0,7,10,9,5,0,2,6] [11] [] t173489 = true := by
  decide +kernel
def t173488 : CertTree := (.conflictDup 3 5 5 7)
theorem t173488_ok : checkTreeNode 11 72 12 [3,1,0,7,9,11,5,10,2,6] [] [] t173488 = true := by
  decide +kernel
def t173487 : CertTree := (.conflictDup 2 4 7 10)
theorem t173487_ok : checkTreeNode 11 72 12 [3,1,11,7,9,0,5,10,2,6] [] [] t173487 = true := by
  decide +kernel
def t173486 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173486_ok : checkTreeNode 11 72 12 [3,1,0,7,9,0,5,10,2,6] [11] [] t173486 = true := by
  decide +kernel
def t173485 : CertTree := (.conflictDup 4 6 7 10)
theorem t173485_ok : checkTreeNode 11 72 12 [3,1,0,7,9,10,5,11,2,6] [] [] t173485 = true := by
  decide +kernel
def t173484 : CertTree := (.conflictDup 0 3 5 7)
theorem t173484_ok : checkTreeNode 11 72 12 [3,1,11,7,9,10,5,0,2,6] [] [] t173484 = true := by
  decide +kernel
def t173483 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173483_ok : checkTreeNode 11 72 12 [3,1,0,7,9,10,5,0,2,6] [11] [] t173483 = true := by
  decide +kernel
def t173482 : CertTree := (.branch false t200410 [(5,t200411),(7,t200412)])
theorem t173482_ok : checkTreeNode 11 72 12 [3,1,10,7,9,0,5,0,2,6] [] [] t173482 = true := by
  dsimp only [t173482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200410_ok,t200411_ok,t200412_ok]
  decide +kernel
def t173481 : CertTree := (.branch false t200407 [(2,t200408),(7,t200409)])
theorem t173481_ok : checkTreeNode 11 72 12 [3,1,0,10,8,6,5,0,2,7] [] [] t173481 = true := by
  dsimp only [t173481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200407_ok,t200408_ok,t200409_ok]
  decide +kernel
def t173480 : CertTree := (.branch false t200404 [(2,t200405),(7,t200406)])
theorem t173480_ok : checkTreeNode 11 72 12 [3,1,0,8,10,6,5,0,2,7] [] [] t173480 = true := by
  dsimp only [t173480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200404_ok,t200405_ok,t200406_ok]
  decide +kernel
def t173479 : CertTree := (.branch false t200401 [(2,t200402),(7,t200403)])
theorem t173479_ok : checkTreeNode 11 72 12 [3,1,0,9,7,6,5,0,2,8] [] [] t173479 = true := by
  dsimp only [t173479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200401_ok,t200402_ok,t200403_ok]
  decide +kernel
def t173478 : CertTree := (.branch false t200398 [(2,t200399),(7,t200400)])
theorem t173478_ok : checkTreeNode 11 72 12 [3,1,0,7,9,6,5,0,2,8] [] [] t173478 = true := by
  dsimp only [t173478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200398_ok,t200399_ok,t200400_ok]
  decide +kernel
def t173477 : CertTree := (.conflictDup 5 7 7 9)
theorem t173477_ok : checkTreeNode 11 72 12 [3,1,0,10,6,8,5,11,2,7] [] [] t173477 = true := by
  decide +kernel
def t173476 : CertTree := (.advance 1 3 t200397)
theorem t173476_ok : checkTreeNode 11 72 12 [3,1,11,10,6,8,5,0,2,7] [] [] t173476 = true := by
  dsimp only [t173476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200397_ok]
  decide +kernel
def t173475 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173475_ok : checkTreeNode 11 72 12 [3,1,0,10,6,8,5,0,2,7] [11] [] t173475 = true := by
  decide +kernel
def t173474 : CertTree := (.conflictDup 4 6 6 9)
theorem t173474_ok : checkTreeNode 11 72 12 [3,1,0,8,6,11,5,10,2,7] [] [] t173474 = true := by
  decide +kernel
def t173473 : CertTree := (.conflictDup 2 4 7 10)
theorem t173473_ok : checkTreeNode 11 72 12 [3,1,11,8,6,0,5,10,2,7] [] [] t173473 = true := by
  decide +kernel
def t173472 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t173472_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,5,10,2,7] [11] [] t173472 = true := by
  decide +kernel
def t173471 : CertTree := (.conflictDup 4 6 6 8)
theorem t173471_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,5,11,2,7] [] [] t173471 = true := by
  decide +kernel
def t173470 : CertTree := (.conflictDup 0 3 5 7)
theorem t173470_ok : checkTreeNode 11 72 12 [3,1,11,8,6,10,5,0,2,7] [] [] t173470 = true := by
  decide +kernel
def t173469 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173469_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,5,0,2,7] [11] [] t173469 = true := by
  decide +kernel
def t173468 : CertTree := (.conflictDup 4 6 7 9)
theorem t173468_ok : checkTreeNode 11 72 12 [3,1,0,9,6,7,5,11,2,8] [] [] t173468 = true := by
  decide +kernel
def t173467 : CertTree := (.conflictDup 1 3 5 7)
theorem t173467_ok : checkTreeNode 11 72 12 [3,1,11,9,6,7,5,0,2,8] [] [] t173467 = true := by
  decide +kernel
def t173466 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173466_ok : checkTreeNode 11 72 12 [3,1,0,9,6,7,5,0,2,8] [11] [] t173466 = true := by
  decide +kernel
def t173465 : CertTree := (.branch false t200394 [(2,t200395),(5,t200396)])
theorem t173465_ok : checkTreeNode 11 72 12 [3,1,0,7,6,0,5,9,2,8] [] [] t173465 = true := by
  dsimp only [t173465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200394_ok,t200395_ok,t200396_ok]
  decide +kernel
def t173464 : CertTree := (.conflictDup 3 5 7 9)
theorem t173464_ok : checkTreeNode 11 72 12 [3,1,0,7,6,9,5,11,2,8] [] [] t173464 = true := by
  decide +kernel
def t173463 : CertTree := (.conflictDup 0 3 4 6)
theorem t173463_ok : checkTreeNode 11 72 12 [3,1,11,7,6,9,5,0,2,8] [] [] t173463 = true := by
  decide +kernel
def t173462 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t173462_ok : checkTreeNode 11 72 12 [3,1,0,7,6,9,5,0,2,8] [11] [] t173462 = true := by
  decide +kernel
def t138811 : CertTree := (.conflictDup 5 7 7 9)
theorem t138811_ok : checkTreeNode 11 72 11 [3,1,0,0,9,7,5,10,2,6] [] [] t138811 = true := by
  decide +kernel
def t138810 : CertTree := (.branch false t173518 [(2,t173519),(7,t173520)])
theorem t138810_ok : checkTreeNode 11 72 11 [3,1,0,10,9,7,5,0,2,6] [] [] t138810 = true := by
  dsimp only [t138810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173518_ok,t173519_ok,t173520_ok]
  decide +kernel
def t138809 : CertTree := (.advance 1 3 t173517)
theorem t138809_ok : checkTreeNode 11 72 11 [3,1,10,0,9,7,5,0,2,6] [] [] t138809 = true := by
  dsimp only [t138809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173517_ok]
  decide +kernel
def t138808 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138808_ok : checkTreeNode 11 72 11 [3,1,0,0,9,7,5,0,2,6] [10] [] t138808 = true := by
  decide +kernel
def t138807 : CertTree := (.conflictDup 5 7 7 9)
theorem t138807_ok : checkTreeNode 11 72 11 [3,1,0,9,0,7,5,10,2,6] [] [] t138807 = true := by
  decide +kernel
def t138806 : CertTree := (.branch false t173514 [(2,t173515),(7,t173516)])
theorem t138806_ok : checkTreeNode 11 72 11 [3,1,0,9,10,7,5,0,2,6] [] [] t138806 = true := by
  dsimp only [t138806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173514_ok,t173515_ok,t173516_ok]
  decide +kernel
def t138805 : CertTree := (.advance 1 3 t173513)
theorem t138805_ok : checkTreeNode 11 72 11 [3,1,10,9,0,7,5,0,2,6] [] [] t138805 = true := by
  dsimp only [t138805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173513_ok]
  decide +kernel
def t138804 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138804_ok : checkTreeNode 11 72 11 [3,1,0,9,0,7,5,0,2,6] [10] [] t138804 = true := by
  decide +kernel
def t138803 : CertTree := (.conflictDup 4 6 7 10)
theorem t138803_ok : checkTreeNode 11 72 11 [3,1,0,0,7,10,5,9,2,6] [] [] t138803 = true := by
  decide +kernel
def t138802 : CertTree := (.conflictDup 3 5 7 10)
theorem t138802_ok : checkTreeNode 11 72 11 [3,1,0,10,7,0,5,9,2,6] [] [] t138802 = true := by
  decide +kernel
def t138801 : CertTree := (.conflictDup 1 3 7 9)
theorem t138801_ok : checkTreeNode 11 72 11 [3,1,10,0,7,0,5,9,2,6] [] [] t138801 = true := by
  decide +kernel
def t138800 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t138800_ok : checkTreeNode 11 72 11 [3,1,0,0,7,0,5,9,2,6] [10] [] t138800 = true := by
  decide +kernel
def t138799 : CertTree := (.branch false t173510 [(2,t173511),(3,t173512)])
theorem t138799_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,5,10,2,6] [] [] t138799 = true := by
  dsimp only [t138799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173510_ok,t173511_ok,t173512_ok]
  decide +kernel
def t138798 : CertTree := (.branch false t173507 [(2,t173508),(7,t173509)])
theorem t138798_ok : checkTreeNode 11 72 11 [3,1,0,10,7,9,5,0,2,6] [] [] t138798 = true := by
  dsimp only [t138798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173507_ok,t173508_ok,t173509_ok]
  decide +kernel
def t138797 : CertTree := (.conflictDup 0 3 5 7)
theorem t138797_ok : checkTreeNode 11 72 11 [3,1,10,0,7,9,5,0,2,6] [] [] t138797 = true := by
  decide +kernel
def t138796 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138796_ok : checkTreeNode 11 72 11 [3,1,0,0,7,9,5,0,2,6] [10] [] t138796 = true := by
  decide +kernel
def t138795 : CertTree := (.branch false t173504 [(2,t173505),(5,t173506)])
theorem t138795_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,5,10,2,6] [] [] t138795 = true := by
  dsimp only [t138795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173504_ok,t173505_ok,t173506_ok]
  decide +kernel
def t138794 : CertTree := (.branch false t173501 [(2,t173502),(7,t173503)])
theorem t138794_ok : checkTreeNode 11 72 11 [3,1,0,9,7,10,5,0,2,6] [] [] t138794 = true := by
  dsimp only [t138794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173501_ok,t173502_ok,t173503_ok]
  decide +kernel
def t138793 : CertTree := (.advance 1 3 t173500)
theorem t138793_ok : checkTreeNode 11 72 11 [3,1,10,9,7,0,5,0,2,6] [] [] t138793 = true := by
  dsimp only [t138793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173500_ok]
  decide +kernel
def t138792 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138792_ok : checkTreeNode 11 72 11 [3,1,0,9,7,0,5,0,2,6] [10] [] t138792 = true := by
  decide +kernel
def t138791 : CertTree := (.branch false t173496 [(3,t173497),(5,t173498),(7,t173499)])
theorem t138791_ok : checkTreeNode 11 72 11 [3,1,9,0,7,0,5,0,2,6] [] [] t138791 = true := by
  dsimp only [t138791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173496_ok,t173497_ok,t173498_ok,t173499_ok]
  decide +kernel
def t138790 : CertTree := (.advance 7 9 t173495)
theorem t138790_ok : checkTreeNode 11 72 11 [3,1,0,7,0,10,5,9,2,6] [] [] t138790 = true := by
  dsimp only [t138790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173495_ok]
  decide +kernel
def t138789 : CertTree := (.conflictDup 3 5 7 10)
theorem t138789_ok : checkTreeNode 11 72 11 [3,1,0,7,10,0,5,9,2,6] [] [] t138789 = true := by
  decide +kernel
def t138788 : CertTree := (.conflictDup 2 4 7 10)
theorem t138788_ok : checkTreeNode 11 72 11 [3,1,10,7,0,0,5,9,2,6] [] [] t138788 = true := by
  decide +kernel
def t138787 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t138787_ok : checkTreeNode 11 72 11 [3,1,0,7,0,0,5,9,2,6] [10] [] t138787 = true := by
  decide +kernel
def t138786 : CertTree := (.branch false t173492 [(2,t173493),(4,t173494)])
theorem t138786_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,5,10,2,6] [] [] t138786 = true := by
  dsimp only [t138786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173492_ok,t173493_ok,t173494_ok]
  decide +kernel
def t138785 : CertTree := (.branch false t173489 [(2,t173490),(7,t173491)])
theorem t138785_ok : checkTreeNode 11 72 11 [3,1,0,7,10,9,5,0,2,6] [] [] t138785 = true := by
  dsimp only [t138785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173489_ok,t173490_ok,t173491_ok]
  decide +kernel
def t138784 : CertTree := (.conflictDup 0 3 5 7)
theorem t138784_ok : checkTreeNode 11 72 11 [3,1,10,7,0,9,5,0,2,6] [] [] t138784 = true := by
  decide +kernel
def t138783 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138783_ok : checkTreeNode 11 72 11 [3,1,0,7,0,9,5,0,2,6] [10] [] t138783 = true := by
  decide +kernel
def t138782 : CertTree := (.branch false t173486 [(2,t173487),(5,t173488)])
theorem t138782_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,5,10,2,6] [] [] t138782 = true := by
  dsimp only [t138782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173486_ok,t173487_ok,t173488_ok]
  decide +kernel
def t138781 : CertTree := (.branch false t173483 [(2,t173484),(7,t173485)])
theorem t138781_ok : checkTreeNode 11 72 11 [3,1,0,7,9,10,5,0,2,6] [] [] t138781 = true := by
  dsimp only [t138781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173483_ok,t173484_ok,t173485_ok]
  decide +kernel
def t138780 : CertTree := (.advance 1 3 t173482)
theorem t138780_ok : checkTreeNode 11 72 11 [3,1,10,7,9,0,5,0,2,6] [] [] t138780 = true := by
  dsimp only [t138780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173482_ok]
  decide +kernel
def t138779 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138779_ok : checkTreeNode 11 72 11 [3,1,0,7,9,0,5,0,2,6] [10] [] t138779 = true := by
  decide +kernel
def t138778 : CertTree := (.conflictDup 4 7 7 10)
theorem t138778_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,5,10,2,7] [] [] t138778 = true := by
  decide +kernel
def t138777 : CertTree := (.advance 5 7 t173481)
theorem t138777_ok : checkTreeNode 11 72 11 [3,1,0,10,8,6,5,0,2,7] [] [] t138777 = true := by
  dsimp only [t138777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173481_ok]
  decide +kernel
def t138776 : CertTree := (.conflictDup 1 3 5 7)
theorem t138776_ok : checkTreeNode 11 72 11 [3,1,10,0,8,6,5,0,2,7] [] [] t138776 = true := by
  decide +kernel
def t138775 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138775_ok : checkTreeNode 11 72 11 [3,1,0,0,8,6,5,0,2,7] [10] [] t138775 = true := by
  decide +kernel
def t138774 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t138774_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,5,10,2,7] [] [] t138774 = true := by
  decide +kernel
def t138773 : CertTree := (.advance 5 7 t173480)
theorem t138773_ok : checkTreeNode 11 72 11 [3,1,0,8,10,6,5,0,2,7] [] [] t138773 = true := by
  dsimp only [t138773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173480_ok]
  decide +kernel
def t138772 : CertTree := (.conflictDup 1 3 5 7)
theorem t138772_ok : checkTreeNode 11 72 11 [3,1,10,8,0,6,5,0,2,7] [] [] t138772 = true := by
  decide +kernel
def t138771 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t138771_ok : checkTreeNode 11 72 11 [3,1,0,8,0,6,5,0,2,7] [10] [] t138771 = true := by
  decide +kernel
def t138770 : CertTree := (.advance 5 7 t173479)
theorem t138770_ok : checkTreeNode 11 72 11 [3,1,0,9,7,6,5,0,2,8] [] [] t138770 = true := by
  dsimp only [t138770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173479_ok]
  decide +kernel
def t138769 : CertTree := (.advance 5 7 t173478)
theorem t138769_ok : checkTreeNode 11 72 11 [3,1,0,7,9,6,5,0,2,8] [] [] t138769 = true := by
  dsimp only [t138769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173478_ok]
  decide +kernel
def t138768 : CertTree := (.conflictDup 4 7 7 10)
theorem t138768_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,5,10,2,7] [] [] t138768 = true := by
  decide +kernel
def t138767 : CertTree := (.branch false t173475 [(2,t173476),(7,t173477)])
theorem t138767_ok : checkTreeNode 11 72 11 [3,1,0,10,6,8,5,0,2,7] [] [] t138767 = true := by
  dsimp only [t138767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173475_ok,t173476_ok,t173477_ok]
  decide +kernel
def t138766 : CertTree := (.conflictDup 0 3 4 6)
theorem t138766_ok : checkTreeNode 11 72 11 [3,1,10,0,6,8,5,0,2,7] [] [] t138766 = true := by
  decide +kernel
def t138765 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t138765_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,5,0,2,7] [10] [] t138765 = true := by
  decide +kernel
def t138764 : CertTree := (.branch false t173472 [(2,t173473),(5,t173474)])
theorem t138764_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,5,10,2,7] [] [] t138764 = true := by
  dsimp only [t138764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173472_ok,t173473_ok,t173474_ok]
  decide +kernel
def t138763 : CertTree := (.branch false t173469 [(2,t173470),(7,t173471)])
theorem t138763_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,5,0,2,7] [] [] t138763 = true := by
  dsimp only [t138763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173469_ok,t173470_ok,t173471_ok]
  decide +kernel
def t138762 : CertTree := (.conflictDup 0 3 3 5)
theorem t138762_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,5,0,2,7] [] [] t138762 = true := by
  decide +kernel
def t138761 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t138761_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,5,0,2,7] [10] [] t138761 = true := by
  decide +kernel
def t138760 : CertTree := (.branch false t173466 [(2,t173467),(7,t173468)])
theorem t138760_ok : checkTreeNode 11 72 11 [3,1,0,9,6,7,5,0,2,8] [] [] t138760 = true := by
  dsimp only [t138760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173466_ok,t173467_ok,t173468_ok]
  decide +kernel
def t138759 : CertTree := (.conflictDup 3 6 7 10)
theorem t138759_ok : checkTreeNode 11 72 11 [3,1,0,8,6,7,5,10,2,9] [] [] t138759 = true := by
  decide +kernel
def t138758 : CertTree := (.conflictDup 1 3 8 10)
theorem t138758_ok : checkTreeNode 11 72 11 [3,1,10,8,6,7,5,0,2,9] [] [] t138758 = true := by
  decide +kernel
def t138757 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t138757_ok : checkTreeNode 11 72 11 [3,1,0,8,6,7,5,0,2,9] [10] [] t138757 = true := by
  decide +kernel
def t138756 : CertTree := (.advance 7 9 t173465)
theorem t138756_ok : checkTreeNode 11 72 11 [3,1,0,7,6,0,5,9,2,8] [] [] t138756 = true := by
  dsimp only [t138756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173465_ok]
  decide +kernel
def t138755 : CertTree := (.branch false t173462 [(2,t173463),(7,t173464)])
theorem t138755_ok : checkTreeNode 11 72 11 [3,1,0,7,6,9,5,0,2,8] [] [] t138755 = true := by
  dsimp only [t138755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173462_ok,t173463_ok,t173464_ok]
  decide +kernel
def t99994 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x3491c318818c2),(2,p 0x162108)] [])
theorem t99994_ok : checkTreeNode 11 72 10 [3,1,0,0,0,7,5,9,2,6] [] [] t99994 = true := by
  decide +kernel
def t99993 : CertTree := (.branch false t138808 [(2,t138809),(3,t138810),(7,t138811)])
theorem t99993_ok : checkTreeNode 11 72 10 [3,1,0,0,9,7,5,0,2,6] [] [] t99993 = true := by
  dsimp only [t99993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138808_ok,t138809_ok,t138810_ok,t138811_ok]
  decide +kernel
def t99992 : CertTree := (.branch false t138804 [(2,t138805),(4,t138806),(7,t138807)])
theorem t99992_ok : checkTreeNode 11 72 10 [3,1,0,9,0,7,5,0,2,6] [] [] t99992 = true := by
  dsimp only [t99992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138804_ok,t138805_ok,t138806_ok,t138807_ok]
  decide +kernel
def t99991 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t99991_ok : checkTreeNode 11 72 10 [3,1,9,0,0,7,5,0,2,6] [] [] t99991 = true := by
  decide +kernel
def t99990 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t99990_ok : checkTreeNode 11 72 10 [3,1,0,0,0,7,5,0,2,6] [9] [] t99990 = true := by
  decide +kernel
def t99989 : CertTree := (.branch false t138800 [(2,t138801),(3,t138802),(5,t138803)])
theorem t99989_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,5,9,2,6] [] [] t99989 = true := by
  dsimp only [t99989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138800_ok,t138801_ok,t138802_ok,t138803_ok]
  decide +kernel
def t99988 : CertTree := (.branch false t138796 [(2,t138797),(3,t138798),(7,t138799)])
theorem t99988_ok : checkTreeNode 11 72 10 [3,1,0,0,7,9,5,0,2,6] [] [] t99988 = true := by
  dsimp only [t99988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138796_ok,t138797_ok,t138798_ok,t138799_ok]
  decide +kernel
def t99987 : CertTree := (.branch false t138792 [(2,t138793),(5,t138794),(7,t138795)])
theorem t99987_ok : checkTreeNode 11 72 10 [3,1,0,9,7,0,5,0,2,6] [] [] t99987 = true := by
  dsimp only [t99987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138792_ok,t138793_ok,t138794_ok,t138795_ok]
  decide +kernel
def t99986 : CertTree := (.advance 1 3 t138791)
theorem t99986_ok : checkTreeNode 11 72 10 [3,1,9,0,7,0,5,0,2,6] [] [] t99986 = true := by
  dsimp only [t99986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138791_ok]
  decide +kernel
def t99985 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t99985_ok : checkTreeNode 11 72 10 [3,1,0,0,7,0,5,0,2,6] [9] [] t99985 = true := by
  decide +kernel
def t99984 : CertTree := (.branch false t138787 [(2,t138788),(4,t138789),(5,t138790)])
theorem t99984_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,5,9,2,6] [] [] t99984 = true := by
  dsimp only [t99984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138787_ok,t138788_ok,t138789_ok,t138790_ok]
  decide +kernel
def t99983 : CertTree := (.branch false t138783 [(2,t138784),(4,t138785),(7,t138786)])
theorem t99983_ok : checkTreeNode 11 72 10 [3,1,0,7,0,9,5,0,2,6] [] [] t99983 = true := by
  dsimp only [t99983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138783_ok,t138784_ok,t138785_ok,t138786_ok]
  decide +kernel
def t99982 : CertTree := (.branch false t138779 [(2,t138780),(5,t138781),(7,t138782)])
theorem t99982_ok : checkTreeNode 11 72 10 [3,1,0,7,9,0,5,0,2,6] [] [] t99982 = true := by
  dsimp only [t99982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138779_ok,t138780_ok,t138781_ok,t138782_ok]
  decide +kernel
def t99981 : CertTree := (.dual 5 [(1,p 0x54941c79a2948),(2,p 0x1a294a)] [])
theorem t99981_ok : checkTreeNode 11 72 10 [3,1,9,7,0,0,5,0,2,6] [] [] t99981 = true := by
  decide +kernel
def t99980 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t99980_ok : checkTreeNode 11 72 10 [3,1,0,7,0,0,5,0,2,6] [9] [] t99980 = true := by
  decide +kernel
def t99979 : CertTree := (.branch false t138775 [(2,t138776),(3,t138777),(7,t138778)])
theorem t99979_ok : checkTreeNode 11 72 10 [3,1,0,0,8,6,5,0,2,7] [] [] t99979 = true := by
  dsimp only [t99979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138775_ok,t138776_ok,t138777_ok,t138778_ok]
  decide +kernel
def t99978 : CertTree := (.branch false t138771 [(2,t138772),(4,t138773),(7,t138774)])
theorem t99978_ok : checkTreeNode 11 72 10 [3,1,0,8,0,6,5,0,2,7] [] [] t99978 = true := by
  dsimp only [t99978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138771_ok,t138772_ok,t138773_ok,t138774_ok]
  decide +kernel
def t99977 : CertTree := (.conflictDup 5 7 7 9)
theorem t99977_ok : checkTreeNode 11 72 10 [3,1,0,0,7,6,5,9,2,8] [] [] t99977 = true := by
  decide +kernel
def t99976 : CertTree := (.advance 8 10 t138770)
theorem t99976_ok : checkTreeNode 11 72 10 [3,1,0,9,7,6,5,0,2,8] [] [] t99976 = true := by
  dsimp only [t99976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138770_ok]
  decide +kernel
def t99975 : CertTree := (.conflictDup 1 3 8 10)
theorem t99975_ok : checkTreeNode 11 72 10 [3,1,9,0,7,6,5,0,2,8] [] [] t99975 = true := by
  decide +kernel
def t99974 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t99974_ok : checkTreeNode 11 72 10 [3,1,0,0,7,6,5,0,2,8] [9] [] t99974 = true := by
  decide +kernel
def t99973 : CertTree := (.conflictDup 5 7 8 10)
theorem t99973_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,5,0,2,9] [] [] t99973 = true := by
  decide +kernel
def t99972 : CertTree := (.conflictDup 5 7 7 9)
theorem t99972_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,5,9,2,0] [] [] t99972 = true := by
  decide +kernel
def t99971 : CertTree := (.conflictDup 1 4 4 7)
theorem t99971_ok : checkTreeNode 11 72 10 [3,1,9,8,7,6,5,0,2,0] [] [] t99971 = true := by
  decide +kernel
def t99970 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99970_ok : checkTreeNode 11 72 10 [3,1,0,8,7,6,5,0,2,0] [9] [] t99970 = true := by
  decide +kernel
def t99969 : CertTree := (.conflictDup 5 7 7 9)
theorem t99969_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,5,9,2,8] [] [] t99969 = true := by
  decide +kernel
def t99968 : CertTree := (.advance 8 10 t138769)
theorem t99968_ok : checkTreeNode 11 72 10 [3,1,0,7,9,6,5,0,2,8] [] [] t99968 = true := by
  dsimp only [t99968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138769_ok]
  decide +kernel
def t99967 : CertTree := (.conflictDup 1 3 8 10)
theorem t99967_ok : checkTreeNode 11 72 10 [3,1,9,7,0,6,5,0,2,8] [] [] t99967 = true := by
  decide +kernel
def t99966 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t99966_ok : checkTreeNode 11 72 10 [3,1,0,7,0,6,5,0,2,8] [9] [] t99966 = true := by
  decide +kernel
def t99965 : CertTree := (.conflictDup 5 7 8 10)
theorem t99965_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,5,0,2,9] [] [] t99965 = true := by
  decide +kernel
def t99964 : CertTree := (.conflictDup 5 7 7 9)
theorem t99964_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,5,9,2,0] [] [] t99964 = true := by
  decide +kernel
def t99963 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a),(2,p 0x2a529254a41c420c),(2,p 0x54a5245210),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99963_ok : checkTreeNode 11 72 10 [3,1,9,7,8,6,5,0,2,0] [] [] t99963 = true := by
  decide +kernel
def t99962 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99962_ok : checkTreeNode 11 72 10 [3,1,0,7,8,6,5,0,2,0] [9] [] t99962 = true := by
  decide +kernel
def t99961 : CertTree := (.branch false t138765 [(2,t138766),(3,t138767),(7,t138768)])
theorem t99961_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,5,0,2,7] [] [] t99961 = true := by
  dsimp only [t99961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138765_ok,t138766_ok,t138767_ok,t138768_ok]
  decide +kernel
def t99960 : CertTree := (.branch false t138761 [(2,t138762),(5,t138763),(7,t138764)])
theorem t99960_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,5,0,2,7] [] [] t99960 = true := by
  dsimp only [t99960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138761_ok,t138762_ok,t138763_ok,t138764_ok]
  decide +kernel
def t99959 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t99959_ok : checkTreeNode 11 72 10 [3,1,0,0,6,7,5,9,2,8] [] [] t99959 = true := by
  decide +kernel
def t99958 : CertTree := (.advance 8 10 t138760)
theorem t99958_ok : checkTreeNode 11 72 10 [3,1,0,9,6,7,5,0,2,8] [] [] t99958 = true := by
  dsimp only [t99958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138760_ok]
  decide +kernel
def t99957 : CertTree := (.conflictDup 1 3 8 10)
theorem t99957_ok : checkTreeNode 11 72 10 [3,1,9,0,6,7,5,0,2,8] [] [] t99957 = true := by
  decide +kernel
def t99956 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t99956_ok : checkTreeNode 11 72 10 [3,1,0,0,6,7,5,0,2,8] [9] [] t99956 = true := by
  decide +kernel
def t99955 : CertTree := (.branch false t138757 [(2,t138758),(7,t138759)])
theorem t99955_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,5,0,2,9] [] [] t99955 = true := by
  dsimp only [t99955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138757_ok,t138758_ok,t138759_ok]
  decide +kernel
def t99954 : CertTree := (.conflictDup 3 5 6 8)
theorem t99954_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,5,9,2,0] [] [] t99954 = true := by
  decide +kernel
def t99953 : CertTree := (.conflictDup 1 4 4 7)
theorem t99953_ok : checkTreeNode 11 72 10 [3,1,9,8,6,7,5,0,2,0] [] [] t99953 = true := by
  decide +kernel
def t99952 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t99952_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,5,0,2,0] [9] [] t99952 = true := by
  decide +kernel
def t99951 : CertTree := (.advance 8 10 t138756)
theorem t99951_ok : checkTreeNode 11 72 10 [3,1,0,7,6,0,5,9,2,8] [] [] t99951 = true := by
  dsimp only [t99951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138756_ok]
  decide +kernel
def t99950 : CertTree := (.advance 8 10 t138755)
theorem t99950_ok : checkTreeNode 11 72 10 [3,1,0,7,6,9,5,0,2,8] [] [] t99950 = true := by
  dsimp only [t99950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138755_ok]
  decide +kernel
def t99949 : CertTree := (.conflictDup 1 3 8 10)
theorem t99949_ok : checkTreeNode 11 72 10 [3,1,9,7,6,0,5,0,2,8] [] [] t99949 = true := by
  decide +kernel
def t99948 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t99948_ok : checkTreeNode 11 72 10 [3,1,0,7,6,0,5,0,2,8] [9] [] t99948 = true := by
  decide +kernel
def t99947 : CertTree := (.conflictDup 0 3 8 10)
theorem t99947_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,5,0,2,9] [] [] t99947 = true := by
  decide +kernel
def t99946 : CertTree := (.conflictDup 0 3 7 9)
theorem t99946_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,5,9,2,0] [] [] t99946 = true := by
  decide +kernel
def t99945 : CertTree := (.dual 4 [(1,p 0x152949264a0e2c420c2104)] [])
theorem t99945_ok : checkTreeNode 11 72 10 [3,1,7,0,6,9,5,0,2,0] [] [] t99945 = true := by
  decide +kernel
def t99944 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t99944_ok : checkTreeNode 11 72 10 [3,1,7,9,6,0,5,0,2,0] [] [] t99944 = true := by
  decide +kernel
def t99943 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t99943_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,5,0,2,0] [9] [] t99943 = true := by
  decide +kernel
def t61693 : CertTree := (.branch false t99990 [(2,t99991),(3,t99992),(4,t99993),(7,t99994)])
theorem t61693_ok : checkTreeNode 11 72 9 [3,1,0,0,0,7,5,0,2,6] [] [] t61693 = true := by
  dsimp only [t61693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99990_ok,t99991_ok,t99992_ok,t99993_ok,t99994_ok]
  decide +kernel
def t61692 : CertTree := (.branch false t99985 [(2,t99986),(3,t99987),(5,t99988),(7,t99989)])
theorem t61692_ok : checkTreeNode 11 72 9 [3,1,0,0,7,0,5,0,2,6] [] [] t61692 = true := by
  dsimp only [t61692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99985_ok,t99986_ok,t99987_ok,t99988_ok,t99989_ok]
  decide +kernel
def t61691 : CertTree := (.branch false t99980 [(2,t99981),(4,t99982),(5,t99983),(7,t99984)])
theorem t61691_ok : checkTreeNode 11 72 9 [3,1,0,7,0,0,5,0,2,6] [] [] t61691 = true := by
  dsimp only [t61691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99980_ok,t99981_ok,t99982_ok,t99983_ok,t99984_ok]
  decide +kernel
def t61690 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t61690_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,5,8,2,7] [] [] t61690 = true := by
  decide +kernel
def t61689 : CertTree := (.advance 8 10 t99979)
theorem t61689_ok : checkTreeNode 11 72 9 [3,1,0,0,8,6,5,0,2,7] [] [] t61689 = true := by
  dsimp only [t61689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99979_ok]
  decide +kernel
def t61688 : CertTree := (.advance 8 10 t99978)
theorem t61688_ok : checkTreeNode 11 72 9 [3,1,0,8,0,6,5,0,2,7] [] [] t61688 = true := by
  dsimp only [t61688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99978_ok]
  decide +kernel
def t61687 : CertTree := (.conflictDup 1 3 8 10)
theorem t61687_ok : checkTreeNode 11 72 9 [3,1,8,0,0,6,5,0,2,7] [] [] t61687 = true := by
  decide +kernel
def t61686 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t61686_ok : checkTreeNode 11 72 9 [3,1,0,0,0,6,5,0,2,7] [8] [] t61686 = true := by
  decide +kernel
def t61685 : CertTree := (.branch false t99974 [(2,t99975),(3,t99976),(7,t99977)])
theorem t61685_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,5,0,2,8] [] [] t61685 = true := by
  dsimp only [t61685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99974_ok,t99975_ok,t99976_ok,t99977_ok]
  decide +kernel
def t61684 : CertTree := (.conflictDup 4 6 6 8)
theorem t61684_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,5,8,2,0] [] [] t61684 = true := by
  decide +kernel
def t61683 : CertTree := (.branch false t99970 [(2,t99971),(7,t99972),(9,t99973)])
theorem t61683_ok : checkTreeNode 11 72 9 [3,1,0,8,7,6,5,0,2,0] [] [] t61683 = true := by
  dsimp only [t61683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99970_ok,t99971_ok,t99972_ok,t99973_ok]
  decide +kernel
def t61682 : CertTree := (.dual 10000 [(357,p 0xa94a495290712830941478c41862083102),(1072,p 0x2a52924c841c2908),(3214,p 0xa94a4884202108)] [])
theorem t61682_ok : checkTreeNode 11 72 9 [3,1,8,0,7,6,5,0,2,0] [] [] t61682 = true := by
  decide +kernel
def t61681 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61681_ok : checkTreeNode 11 72 9 [3,1,0,0,7,6,5,0,2,0] [8] [] t61681 = true := by
  decide +kernel
def t61680 : CertTree := (.branch false t99966 [(2,t99967),(4,t99968),(7,t99969)])
theorem t61680_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,5,0,2,8] [] [] t61680 = true := by
  dsimp only [t61680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99966_ok,t99967_ok,t99968_ok,t99969_ok]
  decide +kernel
def t61679 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61679_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,5,8,2,0] [] [] t61679 = true := by
  decide +kernel
def t61678 : CertTree := (.branch false t99962 [(2,t99963),(7,t99964),(9,t99965)])
theorem t61678_ok : checkTreeNode 11 72 9 [3,1,0,7,8,6,5,0,2,0] [] [] t61678 = true := by
  dsimp only [t61678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99962_ok,t99963_ok,t99964_ok,t99965_ok]
  decide +kernel
def t61677 : CertTree := (.dual 9999 [(667,p 0x54a524a94838941878e520528c2944),(666,p 0x2a529254a41c420c3c72902946),(4667,p 0x5294)] [])
theorem t61677_ok : checkTreeNode 11 72 9 [3,1,8,7,0,6,5,0,2,0] [] [] t61677 = true := by
  decide +kernel
def t61676 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t61676_ok : checkTreeNode 11 72 9 [3,1,0,7,0,6,5,0,2,0] [8] [] t61676 = true := by
  decide +kernel
def t61675 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t61675_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,5,8,2,7] [] [] t61675 = true := by
  decide +kernel
def t61674 : CertTree := (.advance 8 10 t99961)
theorem t61674_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,5,0,2,7] [] [] t61674 = true := by
  dsimp only [t61674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99961_ok]
  decide +kernel
def t61673 : CertTree := (.advance 8 10 t99960)
theorem t61673_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,5,0,2,7] [] [] t61673 = true := by
  dsimp only [t61673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99960_ok]
  decide +kernel
def t61672 : CertTree := (.conflictDup 1 3 8 10)
theorem t61672_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,5,0,2,7] [] [] t61672 = true := by
  decide +kernel
def t61671 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t61671_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,5,0,2,7] [8] [] t61671 = true := by
  decide +kernel
def t61670 : CertTree := (.branch false t99956 [(2,t99957),(3,t99958),(7,t99959)])
theorem t61670_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,5,0,2,8] [] [] t61670 = true := by
  dsimp only [t61670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99956_ok,t99957_ok,t99958_ok,t99959_ok]
  decide +kernel
def t61669 : CertTree := (.conflictDup 4 6 6 8)
theorem t61669_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,5,8,2,0] [] [] t61669 = true := by
  decide +kernel
def t61668 : CertTree := (.branch false t99952 [(2,t99953),(7,t99954),(9,t99955)])
theorem t61668_ok : checkTreeNode 11 72 9 [3,1,0,8,6,7,5,0,2,0] [] [] t61668 = true := by
  dsimp only [t61668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99952_ok,t99953_ok,t99954_ok,t99955_ok]
  decide +kernel
def t61667 : CertTree := (.conflictDup 0 3 5 7)
theorem t61667_ok : checkTreeNode 11 72 9 [3,1,8,0,6,7,5,0,2,0] [] [] t61667 = true := by
  decide +kernel
def t61666 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t61666_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,5,0,2,0] [8] [] t61666 = true := by
  decide +kernel
def t61665 : CertTree := (.branch false t99948 [(2,t99949),(5,t99950),(7,t99951)])
theorem t61665_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,5,0,2,8] [] [] t61665 = true := by
  dsimp only [t61665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99948_ok,t99949_ok,t99950_ok,t99951_ok]
  decide +kernel
def t61664 : CertTree := (.conflictDup 3 5 6 8)
theorem t61664_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,5,8,2,0] [] [] t61664 = true := by
  decide +kernel
def t61663 : CertTree := (.conflictDup 3 5 5 7)
theorem t61663_ok : checkTreeNode 11 72 9 [3,1,0,7,6,8,5,0,2,0] [] [] t61663 = true := by
  decide +kernel
def t61662 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61662_ok : checkTreeNode 11 72 9 [3,1,8,7,6,0,5,0,2,0] [] [] t61662 = true := by
  decide +kernel
def t61661 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t61661_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,5,0,2,0] [8] [] t61661 = true := by
  decide +kernel
def t61660 : CertTree := (.branch false t99943 [(3,t99944),(5,t99945),(7,t99946),(9,t99947)])
theorem t61660_ok : checkTreeNode 11 72 9 [3,1,7,0,6,0,5,0,2,0] [] [] t61660 = true := by
  dsimp only [t61660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99943_ok,t99944_ok,t99945_ok,t99946_ok,t99947_ok]
  decide +kernel
def t31463 : CertTree := (.dual 5 [(1,p 0x113cb24418818c2),(1,p 0x162108)] [])
theorem t31463_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,5,7,2,6] [] [] t31463 = true := by
  decide +kernel
def t31462 : CertTree := (.advance 8 10 t61693)
theorem t31462_ok : checkTreeNode 11 72 8 [3,1,0,0,0,7,5,0,2,6] [] [] t31462 = true := by
  dsimp only [t31462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61693_ok]
  decide +kernel
def t31461 : CertTree := (.advance 8 10 t61692)
theorem t31461_ok : checkTreeNode 11 72 8 [3,1,0,0,7,0,5,0,2,6] [] [] t31461 = true := by
  dsimp only [t31461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61692_ok]
  decide +kernel
def t31460 : CertTree := (.advance 8 10 t61691)
theorem t31460_ok : checkTreeNode 11 72 8 [3,1,0,7,0,0,5,0,2,6] [] [] t31460 = true := by
  dsimp only [t31460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61691_ok]
  decide +kernel
def t31459 : CertTree := (.conflictDup 1 3 8 10)
theorem t31459_ok : checkTreeNode 11 72 8 [3,1,7,0,0,0,5,0,2,6] [] [] t31459 = true := by
  decide +kernel
def t31458 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t31458_ok : checkTreeNode 11 72 8 [3,1,0,0,0,0,5,0,2,6] [7] [] t31458 = true := by
  decide +kernel
def t31457 : CertTree := (.branch false t61686 [(2,t61687),(3,t61688),(4,t61689),(7,t61690)])
theorem t31457_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,5,0,2,7] [] [] t31457 = true := by
  dsimp only [t31457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61686_ok,t61687_ok,t61688_ok,t61689_ok,t61690_ok]
  decide +kernel
def t31456 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31456_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,5,7,2,0] [] [] t31456 = true := by
  decide +kernel
def t31455 : CertTree := (.branch false t61681 [(2,t61682),(3,t61683),(7,t61684),(9,t61685)])
theorem t31455_ok : checkTreeNode 11 72 8 [3,1,0,0,7,6,5,0,2,0] [] [] t31455 = true := by
  dsimp only [t31455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61681_ok,t61682_ok,t61683_ok,t61684_ok,t61685_ok]
  decide +kernel
def t31454 : CertTree := (.branch false t61676 [(2,t61677),(4,t61678),(7,t61679),(9,t61680)])
theorem t31454_ok : checkTreeNode 11 72 8 [3,1,0,7,0,6,5,0,2,0] [] [] t31454 = true := by
  dsimp only [t31454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61676_ok,t61677_ok,t61678_ok,t61679_ok,t61680_ok]
  decide +kernel
def t31453 : CertTree := (.conflictDup 0 3 5 7)
theorem t31453_ok : checkTreeNode 11 72 8 [3,1,7,0,0,6,5,0,2,0] [] [] t31453 = true := by
  decide +kernel
def t31452 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t31452_ok : checkTreeNode 11 72 8 [3,1,0,0,0,6,5,0,2,0] [7] [] t31452 = true := by
  decide +kernel
def t31451 : CertTree := (.branch false t61671 [(2,t61672),(3,t61673),(5,t61674),(7,t61675)])
theorem t31451_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,5,0,2,7] [] [] t31451 = true := by
  dsimp only [t31451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61671_ok,t61672_ok,t61673_ok,t61674_ok,t61675_ok]
  decide +kernel
def t31450 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c990628d2c518820c2),(4,p 0xa94a48a52078c628b1c318818c2),(4,p 0xa5282108)] [])
theorem t31450_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,5,7,2,0] [] [] t31450 = true := by
  decide +kernel
def t31449 : CertTree := (.branch false t61666 [(2,t61667),(3,t61668),(7,t61669),(9,t61670)])
theorem t31449_ok : checkTreeNode 11 72 8 [3,1,0,0,6,7,5,0,2,0] [] [] t31449 = true := by
  dsimp only [t31449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61666_ok,t61667_ok,t61668_ok,t61669_ok,t61670_ok]
  decide +kernel
def t31448 : CertTree := (.branch false t61661 [(2,t61662),(5,t61663),(7,t61664),(9,t61665)])
theorem t31448_ok : checkTreeNode 11 72 8 [3,1,0,7,6,0,5,0,2,0] [] [] t31448 = true := by
  dsimp only [t31448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61661_ok,t61662_ok,t61663_ok,t61664_ok,t61665_ok]
  decide +kernel
def t31447 : CertTree := (.advance 1 3 t61660)
theorem t31447_ok : checkTreeNode 11 72 8 [3,1,7,0,6,0,5,0,2,0] [] [] t31447 = true := by
  dsimp only [t31447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61660_ok]
  decide +kernel
def t31446 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t31446_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,5,0,2,0] [7] [] t31446 = true := by
  decide +kernel
def t13215 : CertTree := (.conflictDup 1 3 8 10)
theorem t13215_ok : checkTreeNode 11 72 7 [3,1,6,0,0,0,0,0,2,5] [] [] t13215 = true := by
  decide +kernel
def t13214 : CertTree := (.dual 30 [(1,p 0x1555544f34518828c2),(2,p 0x155513cd2c418820c2),(2,p 0x153cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t13214_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,0,0,2,5] [6] [] t13214 = true := by
  decide +kernel
def t13206 : CertTree := (.branch false t31458 [(2,t31459),(3,t31460),(4,t31461),(5,t31462),(7,t31463)])
theorem t13206_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,5,0,2,6] [] [] t13206 = true := by
  dsimp only [t13206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31458_ok,t31459_ok,t31460_ok,t31461_ok,t31462_ok,t31463_ok]
  decide +kernel
def t13205 : CertTree := (.dual 10000 [(833,p 0x2a5292294814a3933cd24418820c2),(834,p 0x15294914a40f34b1c318818c2),(833,p 0x15294914a40f2cb1c318818c2),(1667,p 0x294a162108)] [])
theorem t13205_ok : checkTreeNode 11 72 7 [3,1,0,0,0,0,5,6,2,0] [] [] t13205 = true := by
  decide +kernel
def t13204 : CertTree := (.branch false t31452 [(2,t31453),(3,t31454),(4,t31455),(7,t31456),(9,t31457)])
theorem t13204_ok : checkTreeNode 11 72 7 [3,1,0,0,0,6,5,0,2,0] [] [] t13204 = true := by
  dsimp only [t13204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31452_ok,t31453_ok,t31454_ok,t31455_ok,t31456_ok,t31457_ok]
  decide +kernel
def t13203 : CertTree := (.branch false t31446 [(2,t31447),(3,t31448),(5,t31449),(7,t31450),(9,t31451)])
theorem t13203_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,5,0,2,0] [] [] t13203 = true := by
  dsimp only [t13203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31446_ok,t31447_ok,t31448_ok,t31449_ok,t31450_ok,t31451_ok]
  decide +kernel
end Pure11L72
