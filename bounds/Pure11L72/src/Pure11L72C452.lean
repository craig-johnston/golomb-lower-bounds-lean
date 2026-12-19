import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228805 : CertTree := (.conflictDup 0 3 7 10)
theorem t228805_ok : checkTreeNode 11 72 17 [1,10,14,4,8,5,2,16,6,3] [] [] t228805 = true := by
  decide +kernel
def t228804 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228804_ok : checkTreeNode 11 72 17 [1,10,14,4,8,5,2,0,6,3] [16] [] t228804 = true := by
  decide +kernel
def t228803 : CertTree := (.conflictDup 4 7 7 10)
theorem t228803_ok : checkTreeNode 11 72 17 [1,5,8,4,15,9,2,16,7,3] [] [] t228803 = true := by
  decide +kernel
def t228802 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228802_ok : checkTreeNode 11 72 17 [1,5,8,4,15,9,2,0,7,3] [16] [] t228802 = true := by
  decide +kernel
def t226378 : CertTree := (.branch false t228804 [(7,t228805)])
theorem t226378_ok : checkTreeNode 11 72 16 [1,10,14,4,8,5,2,0,6,3] [] [] t226378 = true := by
  dsimp only [t226378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228804_ok,t228805_ok]
  decide +kernel
def t226377 : CertTree := (.conflictDup 1 4 6 8)
theorem t226377_ok : checkTreeNode 11 72 16 [1,5,8,4,0,9,2,15,7,3] [] [] t226377 = true := by
  decide +kernel
def t226376 : CertTree := (.branch false t228802 [(7,t228803)])
theorem t226376_ok : checkTreeNode 11 72 16 [1,5,8,4,15,9,2,0,7,3] [] [] t226376 = true := by
  dsimp only [t226376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228802_ok,t228803_ok]
  decide +kernel
def t226375 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t226375_ok : checkTreeNode 11 72 16 [1,5,8,4,0,9,2,0,7,3] [15] [] t226375 = true := by
  decide +kernel
def t221528 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t221528_ok : checkTreeNode 11 72 15 [1,10,0,4,8,5,2,14,6,3] [] [] t221528 = true := by
  decide +kernel
def t221527 : CertTree := (.advance 4 7 t226378)
theorem t221527_ok : checkTreeNode 11 72 15 [1,10,14,4,8,5,2,0,6,3] [] [] t221527 = true := by
  dsimp only [t221527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226378_ok]
  decide +kernel
def t221526 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221526_ok : checkTreeNode 11 72 15 [1,10,0,4,8,5,2,0,6,3] [14] [] t221526 = true := by
  decide +kernel
def t221525 : CertTree := (.conflictDup 5 7 7 10)
theorem t221525_ok : checkTreeNode 11 72 15 [1,11,0,4,5,14,2,6,7,3] [] [] t221525 = true := by
  decide +kernel
def t221524 : CertTree := (.conflictDup 2 4 6 10)
theorem t221524_ok : checkTreeNode 11 72 15 [1,11,14,4,5,0,2,6,7,3] [] [] t221524 = true := by
  decide +kernel
def t221523 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221523_ok : checkTreeNode 11 72 15 [1,11,0,4,5,0,2,6,7,3] [14] [] t221523 = true := by
  decide +kernel
def t221522 : CertTree := (.branch false t226375 [(4,t226376),(7,t226377)])
theorem t221522_ok : checkTreeNode 11 72 15 [1,5,8,4,0,9,2,0,7,3] [] [] t221522 = true := by
  dsimp only [t221522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226375_ok,t226376_ok,t226377_ok]
  decide +kernel
def t210424 : CertTree := (.branch false t221526 [(2,t221527),(7,t221528)])
theorem t210424_ok : checkTreeNode 11 72 14 [1,10,0,4,8,5,2,0,6,3] [] [] t210424 = true := by
  dsimp only [t210424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221526_ok,t221527_ok,t221528_ok]
  decide +kernel
def t210423 : CertTree := (.conflictDup 1 4 7 10)
theorem t210423_ok : checkTreeNode 11 72 14 [1,10,8,4,0,5,2,13,6,3] [] [] t210423 = true := by
  decide +kernel
def t210422 : CertTree := (.conflictDup 1 3 4 6)
theorem t210422_ok : checkTreeNode 11 72 14 [1,10,8,4,13,5,2,0,6,3] [] [] t210422 = true := by
  decide +kernel
def t210421 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t210421_ok : checkTreeNode 11 72 14 [1,10,8,4,0,5,2,0,6,3] [13] [] t210421 = true := by
  decide +kernel
def t210420 : CertTree := (.branch false t221523 [(2,t221524),(5,t221525)])
theorem t210420_ok : checkTreeNode 11 72 14 [1,11,0,4,5,0,2,6,7,3] [] [] t210420 = true := by
  dsimp only [t210420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221523_ok,t221524_ok,t221525_ok]
  decide +kernel
def t210419 : CertTree := (.conflictDup 4 6 7 9)
theorem t210419_ok : checkTreeNode 11 72 14 [1,6,0,4,5,13,2,10,8,3] [] [] t210419 = true := by
  decide +kernel
def t210418 : CertTree := (.conflictDup 1 4 6 10)
theorem t210418_ok : checkTreeNode 11 72 14 [1,6,13,4,5,0,2,10,8,3] [] [] t210418 = true := by
  decide +kernel
def t210417 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t210417_ok : checkTreeNode 11 72 14 [1,6,0,4,5,0,2,10,8,3] [13] [] t210417 = true := by
  decide +kernel
def t210416 : CertTree := (.conflictDup 3 7 7 9)
theorem t210416_ok : checkTreeNode 11 72 14 [1,6,0,4,5,10,2,13,8,3] [] [] t210416 = true := by
  decide +kernel
def t210415 : CertTree := (.conflictDup 2 4 4 7)
theorem t210415_ok : checkTreeNode 11 72 14 [1,6,13,4,5,10,2,0,8,3] [] [] t210415 = true := by
  decide +kernel
def t210414 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t210414_ok : checkTreeNode 11 72 14 [1,6,0,4,5,10,2,0,8,3] [13] [] t210414 = true := by
  decide +kernel
def t210413 : CertTree := (.conflictDup 1 4 7 9)
theorem t210413_ok : checkTreeNode 11 72 14 [1,11,5,4,0,6,2,13,7,3] [] [] t210413 = true := by
  decide +kernel
def t210412 : CertTree := (.conflictDup 0 4 4 7)
theorem t210412_ok : checkTreeNode 11 72 14 [1,11,5,4,13,6,2,0,7,3] [] [] t210412 = true := by
  decide +kernel
def t210411 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t210411_ok : checkTreeNode 11 72 14 [1,11,5,4,0,6,2,0,7,3] [13] [] t210411 = true := by
  decide +kernel
def t210410 : CertTree := (.conflictDup 4 6 6 10)
theorem t210410_ok : checkTreeNode 11 72 14 [1,5,0,4,8,13,2,9,7,3] [] [] t210410 = true := by
  decide +kernel
def t210409 : CertTree := (.conflictDup 0 3 7 10)
theorem t210409_ok : checkTreeNode 11 72 14 [1,5,13,4,8,0,2,9,7,3] [] [] t210409 = true := by
  decide +kernel
def t210408 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t210408_ok : checkTreeNode 11 72 14 [1,5,0,4,8,0,2,9,7,3] [13] [] t210408 = true := by
  decide +kernel
def t210407 : CertTree := (.conflictDup 3 7 7 10)
theorem t210407_ok : checkTreeNode 11 72 14 [1,5,0,4,8,9,2,13,7,3] [] [] t210407 = true := by
  decide +kernel
def t210406 : CertTree := (.conflictDup 0 3 4 7)
theorem t210406_ok : checkTreeNode 11 72 14 [1,5,13,4,8,9,2,0,7,3] [] [] t210406 = true := by
  decide +kernel
def t210405 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t210405_ok : checkTreeNode 11 72 14 [1,5,0,4,8,9,2,0,7,3] [13] [] t210405 = true := by
  decide +kernel
def t210404 : CertTree := (.advance 0 3 t221522)
theorem t210404_ok : checkTreeNode 11 72 14 [1,5,8,4,0,9,2,0,7,3] [] [] t210404 = true := by
  dsimp only [t210404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221522_ok]
  decide +kernel
def t210403 : CertTree := (.conflictDup 3 5 6 9)
theorem t210403_ok : checkTreeNode 11 72 14 [1,5,0,4,13,10,2,7,8,3] [] [] t210403 = true := by
  decide +kernel
def t210402 : CertTree := (.conflictDup 1 3 7 10)
theorem t210402_ok : checkTreeNode 11 72 14 [1,5,13,4,0,10,2,7,8,3] [] [] t210402 = true := by
  decide +kernel
def t210401 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210401_ok : checkTreeNode 11 72 14 [1,5,0,4,0,10,2,7,8,3] [13] [] t210401 = true := by
  decide +kernel
def t210400 : CertTree := (.conflictDup 4 6 6 9)
theorem t210400_ok : checkTreeNode 11 72 14 [1,5,0,4,13,7,2,10,8,3] [] [] t210400 = true := by
  decide +kernel
def t210399 : CertTree := (.conflictDup 1 3 7 9)
theorem t210399_ok : checkTreeNode 11 72 14 [1,5,13,4,0,7,2,10,8,3] [] [] t210399 = true := by
  decide +kernel
def t210398 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t210398_ok : checkTreeNode 11 72 14 [1,5,0,4,0,7,2,10,8,3] [13] [] t210398 = true := by
  decide +kernel
def t210397 : CertTree := (.conflictDup 4 6 7 10)
theorem t210397_ok : checkTreeNode 11 72 14 [1,5,0,4,7,13,2,8,9,3] [] [] t210397 = true := by
  decide +kernel
def t210396 : CertTree := (.conflictDup 2 4 7 9)
theorem t210396_ok : checkTreeNode 11 72 14 [1,5,13,4,7,0,2,8,9,3] [] [] t210396 = true := by
  decide +kernel
def t210395 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t210395_ok : checkTreeNode 11 72 14 [1,5,0,4,7,0,2,8,9,3] [13] [] t210395 = true := by
  decide +kernel
def t210394 : CertTree := (.conflictDup 4 6 6 8)
theorem t210394_ok : checkTreeNode 11 72 14 [1,5,0,4,7,8,2,13,9,3] [] [] t210394 = true := by
  decide +kernel
def t210393 : CertTree := (.conflictDup 2 4 4 7)
theorem t210393_ok : checkTreeNode 11 72 14 [1,5,13,4,7,8,2,0,9,3] [] [] t210393 = true := by
  decide +kernel
def t210392 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t210392_ok : checkTreeNode 11 72 14 [1,5,0,4,7,8,2,0,9,3] [13] [] t210392 = true := by
  decide +kernel
def t188743 : CertTree := (.advance 4 6 t210424)
theorem t188743_ok : checkTreeNode 11 72 13 [1,10,0,4,8,5,2,0,6,3] [] [] t188743 = true := by
  dsimp only [t188743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210424_ok]
  decide +kernel
def t188742 : CertTree := (.branch false t210421 [(4,t210422),(7,t210423)])
theorem t188742_ok : checkTreeNode 11 72 13 [1,10,8,4,0,5,2,0,6,3] [] [] t188742 = true := by
  dsimp only [t188742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210421_ok,t210422_ok,t210423_ok]
  decide +kernel
def t188741 : CertTree := (.advance 7 9 t210420)
theorem t188741_ok : checkTreeNode 11 72 13 [1,11,0,4,5,0,2,6,7,3] [] [] t188741 = true := by
  dsimp only [t188741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210420_ok]
  decide +kernel
def t188740 : CertTree := (.branch false t210417 [(2,t210418),(5,t210419)])
theorem t188740_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,2,10,8,3] [] [] t188740 = true := by
  dsimp only [t188740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210417_ok,t210418_ok,t210419_ok]
  decide +kernel
def t188739 : CertTree := (.branch false t210414 [(2,t210415),(7,t210416)])
theorem t188739_ok : checkTreeNode 11 72 13 [1,6,0,4,5,10,2,0,8,3] [] [] t188739 = true := by
  dsimp only [t188739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210414_ok,t210415_ok,t210416_ok]
  decide +kernel
def t188738 : CertTree := (.conflictDup 5 7 8 10)
theorem t188738_ok : checkTreeNode 11 72 13 [1,6,0,4,5,12,2,8,11,3] [] [] t188738 = true := by
  decide +kernel
def t188737 : CertTree := (.conflictDup 1 4 7 10)
theorem t188737_ok : checkTreeNode 11 72 13 [1,6,12,4,5,0,2,8,11,3] [] [] t188737 = true := by
  decide +kernel
def t188736 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t188736_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,2,8,11,3] [12] [] t188736 = true := by
  decide +kernel
def t188735 : CertTree := (.conflictDup 3 6 7 9)
theorem t188735_ok : checkTreeNode 11 72 13 [1,6,0,4,5,11,2,8,12,3] [] [] t188735 = true := by
  decide +kernel
def t188734 : CertTree := (.conflictDup 2 5 5 8)
theorem t188734_ok : checkTreeNode 11 72 13 [1,6,12,4,5,11,2,8,0,3] [] [] t188734 = true := by
  decide +kernel
def t188733 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188733_ok : checkTreeNode 11 72 13 [1,6,0,4,5,11,2,8,0,3] [12] [] t188733 = true := by
  decide +kernel
def t188732 : CertTree := (.conflictDup 6 8 8 10)
theorem t188732_ok : checkTreeNode 11 72 13 [1,6,0,4,5,8,2,12,11,3] [] [] t188732 = true := by
  decide +kernel
def t188731 : CertTree := (.conflictDup 0 3 3 7)
theorem t188731_ok : checkTreeNode 11 72 13 [1,6,12,4,5,8,2,0,11,3] [] [] t188731 = true := by
  decide +kernel
def t188730 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188730_ok : checkTreeNode 11 72 13 [1,6,0,4,5,8,2,0,11,3] [12] [] t188730 = true := by
  decide +kernel
def t188729 : CertTree := (.branch false t210411 [(4,t210412),(7,t210413)])
theorem t188729_ok : checkTreeNode 11 72 13 [1,11,5,4,0,6,2,0,7,3] [] [] t188729 = true := by
  dsimp only [t188729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210411_ok,t210412_ok,t210413_ok]
  decide +kernel
def t188728 : CertTree := (.branch false t210408 [(2,t210409),(5,t210410)])
theorem t188728_ok : checkTreeNode 11 72 13 [1,5,0,4,8,0,2,9,7,3] [] [] t188728 = true := by
  dsimp only [t188728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210408_ok,t210409_ok,t210410_ok]
  decide +kernel
def t188727 : CertTree := (.branch false t210405 [(2,t210406),(7,t210407)])
theorem t188727_ok : checkTreeNode 11 72 13 [1,5,0,4,8,9,2,0,7,3] [] [] t188727 = true := by
  dsimp only [t188727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210405_ok,t210406_ok,t210407_ok]
  decide +kernel
def t188726 : CertTree := (.advance 1 3 t210404)
theorem t188726_ok : checkTreeNode 11 72 13 [1,5,8,4,0,9,2,0,7,3] [] [] t188726 = true := by
  dsimp only [t188726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210404_ok]
  decide +kernel
def t188725 : CertTree := (.branch false t210401 [(2,t210402),(4,t210403)])
theorem t188725_ok : checkTreeNode 11 72 13 [1,5,0,4,0,10,2,7,8,3] [] [] t188725 = true := by
  dsimp only [t188725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210401_ok,t210402_ok,t210403_ok]
  decide +kernel
def t188724 : CertTree := (.conflictDup 3 5 5 7)
theorem t188724_ok : checkTreeNode 11 72 13 [1,5,0,4,10,12,2,7,8,3] [] [] t188724 = true := by
  decide +kernel
def t188723 : CertTree := (.conflictDup 0 3 7 10)
theorem t188723_ok : checkTreeNode 11 72 13 [1,5,12,4,10,0,2,7,8,3] [] [] t188723 = true := by
  decide +kernel
def t188722 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188722_ok : checkTreeNode 11 72 13 [1,5,0,4,10,0,2,7,8,3] [12] [] t188722 = true := by
  decide +kernel
def t188721 : CertTree := (.conflictDup 4 6 6 9)
theorem t188721_ok : checkTreeNode 11 72 13 [1,5,0,4,12,8,2,7,11,3] [] [] t188721 = true := by
  decide +kernel
def t188720 : CertTree := (.conflictDup 1 4 7 10)
theorem t188720_ok : checkTreeNode 11 72 13 [1,5,12,4,0,8,2,7,11,3] [] [] t188720 = true := by
  decide +kernel
def t188719 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188719_ok : checkTreeNode 11 72 13 [1,5,0,4,0,8,2,7,11,3] [12] [] t188719 = true := by
  decide +kernel
def t188718 : CertTree := (.conflictDup 3 5 8 10)
theorem t188718_ok : checkTreeNode 11 72 13 [1,5,0,4,11,8,2,7,12,3] [] [] t188718 = true := by
  decide +kernel
def t188717 : CertTree := (.conflictDup 1 3 5 8)
theorem t188717_ok : checkTreeNode 11 72 13 [1,5,12,4,11,8,2,7,0,3] [] [] t188717 = true := by
  decide +kernel
def t188716 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188716_ok : checkTreeNode 11 72 13 [1,5,0,4,11,8,2,7,0,3] [12] [] t188716 = true := by
  decide +kernel
def t188715 : CertTree := (.branch false t210398 [(2,t210399),(4,t210400)])
theorem t188715_ok : checkTreeNode 11 72 13 [1,5,0,4,0,7,2,10,8,3] [] [] t188715 = true := by
  dsimp only [t188715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210398_ok,t210399_ok,t210400_ok]
  decide +kernel
def t188714 : CertTree := (.conflictDup 3 7 7 10)
theorem t188714_ok : checkTreeNode 11 72 13 [1,5,0,4,10,7,2,12,8,3] [] [] t188714 = true := by
  decide +kernel
def t188713 : CertTree := (.conflictDup 1 3 4 6)
theorem t188713_ok : checkTreeNode 11 72 13 [1,5,12,4,10,7,2,0,8,3] [] [] t188713 = true := by
  decide +kernel
def t188712 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t188712_ok : checkTreeNode 11 72 13 [1,5,0,4,10,7,2,0,8,3] [12] [] t188712 = true := by
  decide +kernel
def t188711 : CertTree := (.conflictDup 0 4 7 9)
theorem t188711_ok : checkTreeNode 11 72 13 [1,5,10,4,0,7,2,12,8,3] [] [] t188711 = true := by
  decide +kernel
def t188710 : CertTree := (.conflictDup 1 4 4 6)
theorem t188710_ok : checkTreeNode 11 72 13 [1,5,10,4,12,7,2,0,8,3] [] [] t188710 = true := by
  decide +kernel
def t188709 : CertTree := (.dual 9998 [(667,p 0xa94838941878e520528c2944),(666,p 0x54a41c420c3c72902946)] [])
theorem t188709_ok : checkTreeNode 11 72 13 [1,5,10,4,0,7,2,0,8,3] [12] [] t188709 = true := by
  decide +kernel
def t188708 : CertTree := (.conflictDup 4 6 7 9)
theorem t188708_ok : checkTreeNode 11 72 13 [1,5,0,4,12,7,2,8,11,3] [] [] t188708 = true := by
  decide +kernel
def t188707 : CertTree := (.conflictDup 0 4 7 10)
theorem t188707_ok : checkTreeNode 11 72 13 [1,5,12,4,0,7,2,8,11,3] [] [] t188707 = true := by
  decide +kernel
def t188706 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188706_ok : checkTreeNode 11 72 13 [1,5,0,4,0,7,2,8,11,3] [12] [] t188706 = true := by
  decide +kernel
def t188705 : CertTree := (.conflictDup 3 5 8 10)
theorem t188705_ok : checkTreeNode 11 72 13 [1,5,0,4,11,7,2,8,12,3] [] [] t188705 = true := by
  decide +kernel
def t188704 : CertTree := (.conflictDup 1 3 5 8)
theorem t188704_ok : checkTreeNode 11 72 13 [1,5,12,4,11,7,2,8,0,3] [] [] t188704 = true := by
  decide +kernel
def t188703 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188703_ok : checkTreeNode 11 72 13 [1,5,0,4,11,7,2,8,0,3] [12] [] t188703 = true := by
  decide +kernel
def t188702 : CertTree := (.branch false t210395 [(2,t210396),(5,t210397)])
theorem t188702_ok : checkTreeNode 11 72 13 [1,5,0,4,7,0,2,8,9,3] [] [] t188702 = true := by
  dsimp only [t188702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210395_ok,t210396_ok,t210397_ok]
  decide +kernel
def t188701 : CertTree := (.branch false t210392 [(2,t210393),(7,t210394)])
theorem t188701_ok : checkTreeNode 11 72 13 [1,5,0,4,7,8,2,0,9,3] [] [] t188701 = true := by
  dsimp only [t188701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210392_ok,t210393_ok,t210394_ok]
  decide +kernel
def t158350 : CertTree := (.advance 3 5 t188743)
theorem t158350_ok : checkTreeNode 11 72 12 [1,10,0,4,8,5,2,0,6,3] [] [] t158350 = true := by
  dsimp only [t158350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188743_ok]
  decide +kernel
def t158349 : CertTree := (.conflictDup 4 7 7 9)
theorem t158349_ok : checkTreeNode 11 72 12 [1,0,8,4,10,5,2,11,6,3] [] [] t158349 = true := by
  decide +kernel
def t158348 : CertTree := (.conflictDup 1 3 3 6)
theorem t158348_ok : checkTreeNode 11 72 12 [1,11,8,4,10,5,2,0,6,3] [] [] t158348 = true := by
  decide +kernel
def t158347 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t158347_ok : checkTreeNode 11 72 12 [1,0,8,4,10,5,2,0,6,3] [11] [] t158347 = true := by
  decide +kernel
def t158346 : CertTree := (.advance 2 4 t188742)
theorem t158346_ok : checkTreeNode 11 72 12 [1,10,8,4,0,5,2,0,6,3] [] [] t158346 = true := by
  dsimp only [t158346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188742_ok]
  decide +kernel
def t158345 : CertTree := (.conflictDup 1 3 8 10)
theorem t158345_ok : checkTreeNode 11 72 12 [1,8,6,4,0,5,2,0,11,3] [] [] t158345 = true := by
  decide +kernel
def t158344 : CertTree := (.conflictDup 1 4 5 8)
theorem t158344_ok : checkTreeNode 11 72 12 [1,8,6,4,0,5,2,11,0,3] [] [] t158344 = true := by
  decide +kernel
def t158343 : CertTree := (.conflictDup 1 4 4 7)
theorem t158343_ok : checkTreeNode 11 72 12 [1,8,6,4,11,5,2,0,0,3] [] [] t158343 = true := by
  decide +kernel
def t158342 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t158342_ok : checkTreeNode 11 72 12 [1,8,6,4,0,5,2,0,0,3] [11] [] t158342 = true := by
  decide +kernel
def t158341 : CertTree := (.conflictDup 4 6 7 10)
theorem t158341_ok : checkTreeNode 11 72 12 [1,0,0,4,5,11,2,6,7,3] [] [] t158341 = true := by
  decide +kernel
def t158340 : CertTree := (.conflictDup 2 4 6 9)
theorem t158340_ok : checkTreeNode 11 72 12 [1,0,11,4,5,0,2,6,7,3] [] [] t158340 = true := by
  decide +kernel
def t158339 : CertTree := (.advance 0 2 t188741)
theorem t158339_ok : checkTreeNode 11 72 12 [1,11,0,4,5,0,2,6,7,3] [] [] t158339 = true := by
  dsimp only [t158339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188741_ok]
  decide +kernel
def t158338 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t158338_ok : checkTreeNode 11 72 12 [1,0,0,4,5,0,2,6,7,3] [11] [] t158338 = true := by
  decide +kernel
def t158337 : CertTree := (.advance 6 8 t188740)
theorem t158337_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,2,10,8,3] [] [] t158337 = true := by
  dsimp only [t158337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188740_ok]
  decide +kernel
def t158336 : CertTree := (.advance 5 7 t188739)
theorem t158336_ok : checkTreeNode 11 72 12 [1,6,0,4,5,10,2,0,8,3] [] [] t158336 = true := by
  dsimp only [t158336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188739_ok]
  decide +kernel
def t158335 : CertTree := (.branch false t188736 [(2,t188737),(5,t188738)])
theorem t158335_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,2,8,11,3] [] [] t158335 = true := by
  dsimp only [t158335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188736_ok,t188737_ok,t188738_ok]
  decide +kernel
def t158334 : CertTree := (.branch false t188733 [(2,t188734),(8,t188735)])
theorem t158334_ok : checkTreeNode 11 72 12 [1,6,0,4,5,11,2,8,0,3] [] [] t158334 = true := by
  dsimp only [t158334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188733_ok,t188734_ok,t188735_ok]
  decide +kernel
def t158333 : CertTree := (.dual 8 [(1,p 0x54a4a0524e4483143988)] [])
theorem t158333_ok : checkTreeNode 11 72 12 [1,6,11,4,5,0,2,8,0,3] [] [] t158333 = true := by
  decide +kernel
def t158332 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t158332_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,2,8,0,3] [11] [] t158332 = true := by
  decide +kernel
def t158331 : CertTree := (.branch false t188730 [(2,t188731),(7,t188732)])
theorem t158331_ok : checkTreeNode 11 72 12 [1,6,0,4,5,8,2,0,11,3] [] [] t158331 = true := by
  dsimp only [t158331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188730_ok,t188731_ok,t188732_ok]
  decide +kernel
def t158330 : CertTree := (.conflictDup 4 6 6 8)
theorem t158330_ok : checkTreeNode 11 72 12 [1,6,0,4,5,8,2,11,0,3] [] [] t158330 = true := by
  decide +kernel
def t158329 : CertTree := (.conflictDup 2 4 4 7)
theorem t158329_ok : checkTreeNode 11 72 12 [1,6,11,4,5,8,2,0,0,3] [] [] t158329 = true := by
  decide +kernel
def t158328 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t158328_ok : checkTreeNode 11 72 12 [1,6,0,4,5,8,2,0,0,3] [11] [] t158328 = true := by
  decide +kernel
def t158327 : CertTree := (.dual 6 [(1,p 0x1e314814a3122082)] [])
theorem t158327_ok : checkTreeNode 11 72 12 [1,0,5,4,0,6,2,11,7,3] [] [] t158327 = true := by
  decide +kernel
def t158326 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t158326_ok : checkTreeNode 11 72 12 [1,0,5,4,11,6,2,0,7,3] [] [] t158326 = true := by
  decide +kernel
def t158325 : CertTree := (.advance 0 2 t188729)
theorem t158325_ok : checkTreeNode 11 72 12 [1,11,5,4,0,6,2,0,7,3] [] [] t158325 = true := by
  dsimp only [t158325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188729_ok]
  decide +kernel
def t158324 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t158324_ok : checkTreeNode 11 72 12 [1,0,5,4,0,6,2,0,7,3] [11] [] t158324 = true := by
  decide +kernel
def t158323 : CertTree := (.advance 3 5 t188728)
theorem t158323_ok : checkTreeNode 11 72 12 [1,5,0,4,8,0,2,9,7,3] [] [] t158323 = true := by
  dsimp only [t158323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188728_ok]
  decide +kernel
def t158322 : CertTree := (.advance 3 5 t188727)
theorem t158322_ok : checkTreeNode 11 72 12 [1,5,0,4,8,9,2,0,7,3] [] [] t158322 = true := by
  dsimp only [t158322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188727_ok]
  decide +kernel
def t158321 : CertTree := (.conflictDup 2 5 7 10)
theorem t158321_ok : checkTreeNode 11 72 12 [1,5,9,4,8,0,2,11,7,3] [] [] t158321 = true := by
  decide +kernel
def t158320 : CertTree := (.conflictDup 2 4 5 7)
theorem t158320_ok : checkTreeNode 11 72 12 [1,5,9,4,8,11,2,0,7,3] [] [] t158320 = true := by
  decide +kernel
def t158319 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t158319_ok : checkTreeNode 11 72 12 [1,5,9,4,8,0,2,0,7,3] [11] [] t158319 = true := by
  decide +kernel
def t158318 : CertTree := (.advance 2 4 t188726)
theorem t158318_ok : checkTreeNode 11 72 12 [1,5,8,4,0,9,2,0,7,3] [] [] t158318 = true := by
  dsimp only [t158318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188726_ok]
  decide +kernel
def t158317 : CertTree := (.advance 5 7 t188725)
theorem t158317_ok : checkTreeNode 11 72 12 [1,5,0,4,0,10,2,7,8,3] [] [] t158317 = true := by
  dsimp only [t158317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188725_ok]
  decide +kernel
def t158316 : CertTree := (.branch false t188722 [(2,t188723),(5,t188724)])
theorem t158316_ok : checkTreeNode 11 72 12 [1,5,0,4,10,0,2,7,8,3] [] [] t158316 = true := by
  dsimp only [t158316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188722_ok,t188723_ok,t188724_ok]
  decide +kernel
def t158315 : CertTree := (.branch false t188719 [(2,t188720),(4,t188721)])
theorem t158315_ok : checkTreeNode 11 72 12 [1,5,0,4,0,8,2,7,11,3] [] [] t158315 = true := by
  dsimp only [t158315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188719_ok,t188720_ok,t188721_ok]
  decide +kernel
def t158314 : CertTree := (.branch false t188716 [(2,t188717),(8,t188718)])
theorem t158314_ok : checkTreeNode 11 72 12 [1,5,0,4,11,8,2,7,0,3] [] [] t158314 = true := by
  dsimp only [t158314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188716_ok,t188717_ok,t188718_ok]
  decide +kernel
def t158313 : CertTree := (.conflictDup 0 3 5 8)
theorem t158313_ok : checkTreeNode 11 72 12 [1,5,11,4,0,8,2,7,0,3] [] [] t158313 = true := by
  decide +kernel
def t158312 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t158312_ok : checkTreeNode 11 72 12 [1,5,0,4,0,8,2,7,0,3] [11] [] t158312 = true := by
  decide +kernel
def t158311 : CertTree := (.conflictDup 5 7 8 10)
theorem t158311_ok : checkTreeNode 11 72 12 [1,5,0,4,8,11,2,7,10,3] [] [] t158311 = true := by
  decide +kernel
def t158310 : CertTree := (.conflictDup 1 4 7 10)
theorem t158310_ok : checkTreeNode 11 72 12 [1,5,11,4,8,0,2,7,10,3] [] [] t158310 = true := by
  decide +kernel
def t158309 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158309_ok : checkTreeNode 11 72 12 [1,5,0,4,8,0,2,7,10,3] [11] [] t158309 = true := by
  decide +kernel
def t158308 : CertTree := (.conflictDup 2 4 8 10)
theorem t158308_ok : checkTreeNode 11 72 12 [1,5,10,4,8,0,2,7,11,3] [] [] t158308 = true := by
  decide +kernel
def t158307 : CertTree := (.conflictDup 0 4 5 8)
theorem t158307_ok : checkTreeNode 11 72 12 [1,5,10,4,8,11,2,7,0,3] [] [] t158307 = true := by
  decide +kernel
def t158306 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158306_ok : checkTreeNode 11 72 12 [1,5,10,4,8,0,2,7,0,3] [11] [] t158306 = true := by
  decide +kernel
def t158305 : CertTree := (.advance 6 8 t188715)
theorem t158305_ok : checkTreeNode 11 72 12 [1,5,0,4,0,7,2,10,8,3] [] [] t158305 = true := by
  dsimp only [t158305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188715_ok]
  decide +kernel
def t158304 : CertTree := (.branch false t188712 [(2,t188713),(7,t188714)])
theorem t158304_ok : checkTreeNode 11 72 12 [1,5,0,4,10,7,2,0,8,3] [] [] t158304 = true := by
  dsimp only [t158304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188712_ok,t188713_ok,t188714_ok]
  decide +kernel
def t158303 : CertTree := (.branch false t188709 [(4,t188710),(7,t188711)])
theorem t158303_ok : checkTreeNode 11 72 12 [1,5,10,4,0,7,2,0,8,3] [] [] t158303 = true := by
  dsimp only [t158303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188709_ok,t188710_ok,t188711_ok]
  decide +kernel
def t158302 : CertTree := (.branch false t188706 [(2,t188707),(4,t188708)])
theorem t158302_ok : checkTreeNode 11 72 12 [1,5,0,4,0,7,2,8,11,3] [] [] t158302 = true := by
  dsimp only [t158302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188706_ok,t188707_ok,t188708_ok]
  decide +kernel
def t158301 : CertTree := (.branch false t188703 [(2,t188704),(8,t188705)])
theorem t158301_ok : checkTreeNode 11 72 12 [1,5,0,4,11,7,2,8,0,3] [] [] t158301 = true := by
  dsimp only [t158301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188703_ok,t188704_ok,t188705_ok]
  decide +kernel
def t158300 : CertTree := (.conflictDup 0 3 5 8)
theorem t158300_ok : checkTreeNode 11 72 12 [1,5,11,4,0,7,2,8,0,3] [] [] t158300 = true := by
  decide +kernel
def t158299 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t158299_ok : checkTreeNode 11 72 12 [1,5,0,4,0,7,2,8,0,3] [11] [] t158299 = true := by
  decide +kernel
def t158298 : CertTree := (.conflictDup 6 8 8 10)
theorem t158298_ok : checkTreeNode 11 72 12 [1,5,0,4,8,7,2,11,10,3] [] [] t158298 = true := by
  decide +kernel
def t158297 : CertTree := (.conflictDup 0 3 4 7)
theorem t158297_ok : checkTreeNode 11 72 12 [1,5,11,4,8,7,2,0,10,3] [] [] t158297 = true := by
  decide +kernel
def t158296 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t158296_ok : checkTreeNode 11 72 12 [1,5,0,4,8,7,2,0,10,3] [11] [] t158296 = true := by
  decide +kernel
def t158295 : CertTree := (.advance 8 10 t188702)
theorem t158295_ok : checkTreeNode 11 72 12 [1,5,0,4,7,0,2,8,9,3] [] [] t158295 = true := by
  dsimp only [t158295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188702_ok]
  decide +kernel
def t158294 : CertTree := (.advance 8 10 t188701)
theorem t158294_ok : checkTreeNode 11 72 12 [1,5,0,4,7,8,2,0,9,3] [] [] t158294 = true := by
  dsimp only [t158294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188701_ok]
  decide +kernel
def t121405 : CertTree := (.conflictDup 3 7 7 10)
theorem t121405_ok : checkTreeNode 11 72 11 [1,0,0,4,8,5,2,10,6,3] [] [] t121405 = true := by
  decide +kernel
def t121404 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041a3082),(1154,p 0xa1082)] [])
theorem t121404_ok : checkTreeNode 11 72 11 [1,0,10,4,8,5,2,0,6,3] [] [] t121404 = true := by
  decide +kernel
def t121403 : CertTree := (.advance 0 2 t158350)
theorem t121403_ok : checkTreeNode 11 72 11 [1,10,0,4,8,5,2,0,6,3] [] [] t121403 = true := by
  dsimp only [t121403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158350_ok]
  decide +kernel
def t121402 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t121402_ok : checkTreeNode 11 72 11 [1,0,0,4,8,5,2,0,6,3] [10] [] t121402 = true := by
  decide +kernel
def t121401 : CertTree := (.conflictDup 2 4 6 8)
theorem t121401_ok : checkTreeNode 11 72 11 [1,0,8,4,0,5,2,10,6,3] [] [] t121401 = true := by
  decide +kernel
def t121400 : CertTree := (.branch false t158347 [(1,t158348),(7,t158349)])
theorem t121400_ok : checkTreeNode 11 72 11 [1,0,8,4,10,5,2,0,6,3] [] [] t121400 = true := by
  dsimp only [t121400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158347_ok,t158348_ok,t158349_ok]
  decide +kernel
def t121399 : CertTree := (.advance 0 2 t158346)
theorem t121399_ok : checkTreeNode 11 72 11 [1,10,8,4,0,5,2,0,6,3] [] [] t121399 = true := by
  dsimp only [t121399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158346_ok]
  decide +kernel
def t121398 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t121398_ok : checkTreeNode 11 72 11 [1,0,8,4,0,5,2,0,6,3] [10] [] t121398 = true := by
  decide +kernel
def t121397 : CertTree := (.branch false t158342 [(4,t158343),(7,t158344),(8,t158345)])
theorem t121397_ok : checkTreeNode 11 72 11 [1,8,6,4,0,5,2,0,0,3] [] [] t121397 = true := by
  dsimp only [t121397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158342_ok,t158343_ok,t158344_ok,t158345_ok]
  decide +kernel
def t121396 : CertTree := (.branch false t158338 [(1,t158339),(2,t158340),(5,t158341)])
theorem t121396_ok : checkTreeNode 11 72 11 [1,0,0,4,5,0,2,6,7,3] [] [] t121396 = true := by
  dsimp only [t121396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158338_ok,t158339_ok,t158340_ok,t158341_ok]
  decide +kernel
def t121395 : CertTree := (.advance 8 10 t158337)
theorem t121395_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,2,10,8,3] [] [] t121395 = true := by
  dsimp only [t121395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158337_ok]
  decide +kernel
def t121394 : CertTree := (.advance 8 10 t158336)
theorem t121394_ok : checkTreeNode 11 72 11 [1,6,0,4,5,10,2,0,8,3] [] [] t121394 = true := by
  dsimp only [t121394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158336_ok]
  decide +kernel
def t121393 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t121393_ok : checkTreeNode 11 72 11 [1,6,10,4,5,0,2,0,8,3] [] [] t121393 = true := by
  decide +kernel
def t121392 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t121392_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,2,0,8,3] [10] [] t121392 = true := by
  decide +kernel
def t121391 : CertTree := (.branch false t158332 [(2,t158333),(5,t158334),(8,t158335)])
theorem t121391_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,2,8,0,3] [] [] t121391 = true := by
  dsimp only [t121391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158332_ok,t158333_ok,t158334_ok,t158335_ok]
  decide +kernel
def t121390 : CertTree := (.branch false t158328 [(2,t158329),(7,t158330),(8,t158331)])
theorem t121390_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,2,0,0,3] [] [] t121390 = true := by
  dsimp only [t121390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158328_ok,t158329_ok,t158330_ok,t158331_ok]
  decide +kernel
def t121389 : CertTree := (.conflictDup 2 5 7 9)
theorem t121389_ok : checkTreeNode 11 72 11 [1,0,5,4,7,0,2,6,10,3] [] [] t121389 = true := by
  decide +kernel
def t121388 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t121388_ok : checkTreeNode 11 72 11 [1,0,5,4,7,10,2,6,0,3] [] [] t121388 = true := by
  decide +kernel
def t121387 : CertTree := (.conflictDup 0 2 3 5)
theorem t121387_ok : checkTreeNode 11 72 11 [1,10,5,4,7,0,2,6,0,3] [] [] t121387 = true := by
  decide +kernel
def t121386 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t121386_ok : checkTreeNode 11 72 11 [1,0,5,4,7,0,2,6,0,3] [10] [] t121386 = true := by
  decide +kernel
def t121385 : CertTree := (.branch false t158324 [(1,t158325),(4,t158326),(7,t158327)])
theorem t121385_ok : checkTreeNode 11 72 11 [1,0,5,4,0,6,2,0,7,3] [] [] t121385 = true := by
  dsimp only [t121385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158324_ok,t158325_ok,t158326_ok,t158327_ok]
  decide +kernel
def t121384 : CertTree := (.advance 6 8 t158323)
theorem t121384_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,2,9,7,3] [] [] t121384 = true := by
  dsimp only [t121384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158323_ok]
  decide +kernel
def t121383 : CertTree := (.advance 5 7 t158322)
theorem t121383_ok : checkTreeNode 11 72 11 [1,5,0,4,8,9,2,0,7,3] [] [] t121383 = true := by
  dsimp only [t121383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158322_ok]
  decide +kernel
def t121382 : CertTree := (.branch false t158319 [(5,t158320),(7,t158321)])
theorem t121382_ok : checkTreeNode 11 72 11 [1,5,9,4,8,0,2,0,7,3] [] [] t121382 = true := by
  dsimp only [t121382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158319_ok,t158320_ok,t158321_ok]
  decide +kernel
def t121381 : CertTree := (.advance 5 7 t158318)
theorem t121381_ok : checkTreeNode 11 72 11 [1,5,8,4,0,9,2,0,7,3] [] [] t121381 = true := by
  dsimp only [t121381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158318_ok]
  decide +kernel
def t121380 : CertTree := (.advance 8 10 t158317)
theorem t121380_ok : checkTreeNode 11 72 11 [1,5,0,4,0,10,2,7,8,3] [] [] t121380 = true := by
  dsimp only [t121380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158317_ok]
  decide +kernel
def t121379 : CertTree := (.advance 8 10 t158316)
theorem t121379_ok : checkTreeNode 11 72 11 [1,5,0,4,10,0,2,7,8,3] [] [] t121379 = true := by
  dsimp only [t121379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158316_ok]
  decide +kernel
def t121378 : CertTree := (.conflictDup 1 3 7 9)
theorem t121378_ok : checkTreeNode 11 72 11 [1,5,10,4,0,0,2,7,8,3] [] [] t121378 = true := by
  decide +kernel
def t121377 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121377_ok : checkTreeNode 11 72 11 [1,5,0,4,0,0,2,7,8,3] [10] [] t121377 = true := by
  decide +kernel
def t121376 : CertTree := (.branch false t158312 [(2,t158313),(4,t158314),(8,t158315)])
theorem t121376_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,2,7,0,3] [] [] t121376 = true := by
  dsimp only [t121376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158312_ok,t158313_ok,t158314_ok,t158315_ok]
  decide +kernel
def t121375 : CertTree := (.branch false t158309 [(2,t158310),(5,t158311)])
theorem t121375_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,2,7,10,3] [] [] t121375 = true := by
  dsimp only [t121375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158309_ok,t158310_ok,t158311_ok]
  decide +kernel
def t121374 : CertTree := (.conflictDup 3 5 5 7)
theorem t121374_ok : checkTreeNode 11 72 11 [1,5,0,4,8,10,2,7,0,3] [] [] t121374 = true := by
  decide +kernel
def t121373 : CertTree := (.branch false t158306 [(5,t158307),(8,t158308)])
theorem t121373_ok : checkTreeNode 11 72 11 [1,5,10,4,8,0,2,7,0,3] [] [] t121373 = true := by
  dsimp only [t121373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158306_ok,t158307_ok,t158308_ok]
  decide +kernel
def t121372 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t121372_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,2,7,0,3] [10] [] t121372 = true := by
  decide +kernel
def t121371 : CertTree := (.conflictDup 1 3 8 10)
theorem t121371_ok : checkTreeNode 11 72 11 [1,5,8,4,0,0,2,7,10,3] [] [] t121371 = true := by
  decide +kernel
def t121370 : CertTree := (.conflictDup 2 4 5 7)
theorem t121370_ok : checkTreeNode 11 72 11 [1,5,8,4,0,10,2,7,0,3] [] [] t121370 = true := by
  decide +kernel
def t121369 : CertTree := (.conflictDup 0 3 3 5)
theorem t121369_ok : checkTreeNode 11 72 11 [1,5,8,4,10,0,2,7,0,3] [] [] t121369 = true := by
  decide +kernel
def t121368 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t121368_ok : checkTreeNode 11 72 11 [1,5,8,4,0,0,2,7,0,3] [10] [] t121368 = true := by
  decide +kernel
def t121367 : CertTree := (.advance 8 10 t158305)
theorem t121367_ok : checkTreeNode 11 72 11 [1,5,0,4,0,7,2,10,8,3] [] [] t121367 = true := by
  dsimp only [t121367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158305_ok]
  decide +kernel
def t121366 : CertTree := (.advance 8 10 t158304)
theorem t121366_ok : checkTreeNode 11 72 11 [1,5,0,4,10,7,2,0,8,3] [] [] t121366 = true := by
  dsimp only [t121366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158304_ok]
  decide +kernel
def t121365 : CertTree := (.advance 8 10 t158303)
theorem t121365_ok : checkTreeNode 11 72 11 [1,5,10,4,0,7,2,0,8,3] [] [] t121365 = true := by
  dsimp only [t121365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158303_ok]
  decide +kernel
def t121364 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t121364_ok : checkTreeNode 11 72 11 [1,5,0,4,0,7,2,0,8,3] [10] [] t121364 = true := by
  decide +kernel
def t121363 : CertTree := (.branch false t158299 [(2,t158300),(4,t158301),(8,t158302)])
theorem t121363_ok : checkTreeNode 11 72 11 [1,5,0,4,0,7,2,8,0,3] [] [] t121363 = true := by
  dsimp only [t121363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158299_ok,t158300_ok,t158301_ok,t158302_ok]
  decide +kernel
def t121362 : CertTree := (.branch false t158296 [(2,t158297),(7,t158298)])
theorem t121362_ok : checkTreeNode 11 72 11 [1,5,0,4,8,7,2,0,10,3] [] [] t121362 = true := by
  dsimp only [t121362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158296_ok,t158297_ok,t158298_ok]
  decide +kernel
def t121361 : CertTree := (.conflictDup 3 5 6 8)
theorem t121361_ok : checkTreeNode 11 72 11 [1,5,0,4,8,7,2,10,0,3] [] [] t121361 = true := by
  decide +kernel
def t121360 : CertTree := (.conflictDup 1 3 4 6)
theorem t121360_ok : checkTreeNode 11 72 11 [1,5,10,4,8,7,2,0,0,3] [] [] t121360 = true := by
  decide +kernel
def t121359 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t121359_ok : checkTreeNode 11 72 11 [1,5,0,4,8,7,2,0,0,3] [10] [] t121359 = true := by
  decide +kernel
def t121358 : CertTree := (.conflictDup 1 3 8 10)
theorem t121358_ok : checkTreeNode 11 72 11 [1,5,8,4,0,7,2,0,10,3] [] [] t121358 = true := by
  decide +kernel
def t121357 : CertTree := (.conflictDup 2 4 6 8)
theorem t121357_ok : checkTreeNode 11 72 11 [1,5,8,4,0,7,2,10,0,3] [] [] t121357 = true := by
  decide +kernel
def t121356 : CertTree := (.conflictDup 1 4 4 6)
theorem t121356_ok : checkTreeNode 11 72 11 [1,5,8,4,10,7,2,0,0,3] [] [] t121356 = true := by
  decide +kernel
def t121355 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t121355_ok : checkTreeNode 11 72 11 [1,5,8,4,0,7,2,0,0,3] [10] [] t121355 = true := by
  decide +kernel
def t121354 : CertTree := (.advance 3 5 t158295)
theorem t121354_ok : checkTreeNode 11 72 11 [1,5,0,4,7,0,2,8,9,3] [] [] t121354 = true := by
  dsimp only [t121354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158295_ok]
  decide +kernel
def t121353 : CertTree := (.advance 3 5 t158294)
theorem t121353_ok : checkTreeNode 11 72 11 [1,5,0,4,7,8,2,0,9,3] [] [] t121353 = true := by
  dsimp only [t121353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158294_ok]
  decide +kernel
def t82766 : CertTree := (.branch false t121402 [(1,t121403),(2,t121404),(7,t121405)])
theorem t82766_ok : checkTreeNode 11 72 10 [1,0,0,4,8,5,2,0,6,3] [] [] t82766 = true := by
  dsimp only [t82766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121402_ok,t121403_ok,t121404_ok,t121405_ok]
  decide +kernel
def t82765 : CertTree := (.branch false t121398 [(1,t121399),(4,t121400),(7,t121401)])
theorem t82765_ok : checkTreeNode 11 72 10 [1,0,8,4,0,5,2,0,6,3] [] [] t82765 = true := by
  dsimp only [t82765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121398_ok,t121399_ok,t121400_ok,t121401_ok]
  decide +kernel
def t82764 : CertTree := (.conflictDup 6 8 8 10)
theorem t82764_ok : checkTreeNode 11 72 10 [1,0,6,4,0,5,2,9,8,3] [] [] t82764 = true := by
  decide +kernel
def t82763 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t82763_ok : checkTreeNode 11 72 10 [1,0,6,4,9,5,2,0,8,3] [] [] t82763 = true := by
  decide +kernel
def t82762 : CertTree := (.conflictDup 0 2 2 4)
theorem t82762_ok : checkTreeNode 11 72 10 [1,9,6,4,0,5,2,0,8,3] [] [] t82762 = true := by
  decide +kernel
def t82761 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82761_ok : checkTreeNode 11 72 10 [1,0,6,4,0,5,2,0,8,3] [9] [] t82761 = true := by
  decide +kernel
def t82760 : CertTree := (.advance 2 4 t121397)
theorem t82760_ok : checkTreeNode 11 72 10 [1,8,6,4,0,5,2,0,0,3] [] [] t82760 = true := by
  dsimp only [t82760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121397_ok]
  decide +kernel
def t82759 : CertTree := (.advance 8 10 t121396)
theorem t82759_ok : checkTreeNode 11 72 10 [1,0,0,4,5,0,2,6,7,3] [] [] t82759 = true := by
  dsimp only [t82759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121396_ok]
  decide +kernel
def t82758 : CertTree := (.branch false t121392 [(2,t121393),(5,t121394),(7,t121395)])
theorem t82758_ok : checkTreeNode 11 72 10 [1,6,0,4,5,0,2,0,8,3] [] [] t82758 = true := by
  dsimp only [t82758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121392_ok,t121393_ok,t121394_ok,t121395_ok]
  decide +kernel
def t82757 : CertTree := (.advance 6 8 t121391)
theorem t82757_ok : checkTreeNode 11 72 10 [1,6,0,4,5,0,2,8,0,3] [] [] t82757 = true := by
  dsimp only [t82757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121391_ok]
  decide +kernel
def t82756 : CertTree := (.advance 5 7 t121390)
theorem t82756_ok : checkTreeNode 11 72 10 [1,6,0,4,5,8,2,0,0,3] [] [] t82756 = true := by
  dsimp only [t82756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121390_ok]
  decide +kernel
def t82755 : CertTree := (.branch false t121386 [(1,t121387),(5,t121388),(8,t121389)])
theorem t82755_ok : checkTreeNode 11 72 10 [1,0,5,4,7,0,2,6,0,3] [] [] t82755 = true := by
  dsimp only [t82755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121386_ok,t121387_ok,t121388_ok,t121389_ok]
  decide +kernel
def t82754 : CertTree := (.advance 8 10 t121385)
theorem t82754_ok : checkTreeNode 11 72 10 [1,0,5,4,0,6,2,0,7,3] [] [] t82754 = true := by
  dsimp only [t82754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121385_ok]
  decide +kernel
def t82753 : CertTree := (.advance 8 10 t121384)
theorem t82753_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,2,9,7,3] [] [] t82753 = true := by
  dsimp only [t82753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121384_ok]
  decide +kernel
def t82752 : CertTree := (.advance 8 10 t121383)
theorem t82752_ok : checkTreeNode 11 72 10 [1,5,0,4,8,9,2,0,7,3] [] [] t82752 = true := by
  dsimp only [t82752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121383_ok]
  decide +kernel
def t82751 : CertTree := (.advance 8 10 t121382)
theorem t82751_ok : checkTreeNode 11 72 10 [1,5,9,4,8,0,2,0,7,3] [] [] t82751 = true := by
  dsimp only [t82751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121382_ok]
  decide +kernel
def t82750 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t82750_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,2,0,7,3] [9] [] t82750 = true := by
  decide +kernel
def t82749 : CertTree := (.conflictDup 0 4 6 9)
theorem t82749_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,2,9,7,3] [] [] t82749 = true := by
  decide +kernel
def t82748 : CertTree := (.advance 8 10 t121381)
theorem t82748_ok : checkTreeNode 11 72 10 [1,5,8,4,0,9,2,0,7,3] [] [] t82748 = true := by
  dsimp only [t82748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121381_ok]
  decide +kernel
def t82747 : CertTree := (.conflictDup 1 3 3 5)
theorem t82747_ok : checkTreeNode 11 72 10 [1,5,8,4,9,0,2,0,7,3] [] [] t82747 = true := by
  decide +kernel
def t82746 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t82746_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,2,0,7,3] [9] [] t82746 = true := by
  decide +kernel
def t82745 : CertTree := (.branch false t121377 [(2,t121378),(4,t121379),(5,t121380)])
theorem t82745_ok : checkTreeNode 11 72 10 [1,5,0,4,0,0,2,7,8,3] [] [] t82745 = true := by
  dsimp only [t82745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121377_ok,t121378_ok,t121379_ok,t121380_ok]
  decide +kernel
def t82744 : CertTree := (.advance 5 7 t121376)
theorem t82744_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,2,7,0,3] [] [] t82744 = true := by
  dsimp only [t82744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121376_ok]
  decide +kernel
def t82743 : CertTree := (.branch false t121372 [(2,t121373),(5,t121374),(8,t121375)])
theorem t82743_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,2,7,0,3] [] [] t82743 = true := by
  dsimp only [t82743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121372_ok,t121373_ok,t121374_ok,t121375_ok]
  decide +kernel
def t82742 : CertTree := (.branch false t121368 [(4,t121369),(5,t121370),(8,t121371)])
theorem t82742_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,2,7,0,3] [] [] t82742 = true := by
  dsimp only [t82742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121368_ok,t121369_ok,t121370_ok,t121371_ok]
  decide +kernel
def t82741 : CertTree := (.branch false t121364 [(2,t121365),(4,t121366),(7,t121367)])
theorem t82741_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,2,0,8,3] [] [] t82741 = true := by
  dsimp only [t82741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121364_ok,t121365_ok,t121366_ok,t121367_ok]
  decide +kernel
def t82740 : CertTree := (.advance 6 8 t121363)
theorem t82740_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,2,8,0,3] [] [] t82740 = true := by
  dsimp only [t82740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121363_ok]
  decide +kernel
def t82739 : CertTree := (.branch false t121359 [(2,t121360),(7,t121361),(8,t121362)])
theorem t82739_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,2,0,0,3] [] [] t82739 = true := by
  dsimp only [t82739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121359_ok,t121360_ok,t121361_ok,t121362_ok]
  decide +kernel
def t82738 : CertTree := (.branch false t121355 [(4,t121356),(7,t121357),(8,t121358)])
theorem t82738_ok : checkTreeNode 11 72 10 [1,5,8,4,0,7,2,0,0,3] [] [] t82738 = true := by
  dsimp only [t82738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121355_ok,t121356_ok,t121357_ok,t121358_ok]
  decide +kernel
def t82737 : CertTree := (.advance 6 8 t121354)
theorem t82737_ok : checkTreeNode 11 72 10 [1,5,0,4,7,0,2,8,9,3] [] [] t82737 = true := by
  dsimp only [t82737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121354_ok]
  decide +kernel
def t82736 : CertTree := (.conflictDup 3 5 5 7)
theorem t82736_ok : checkTreeNode 11 72 10 [1,5,0,4,7,9,2,8,0,3] [] [] t82736 = true := by
  decide +kernel
def t82735 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t82735_ok : checkTreeNode 11 72 10 [1,5,9,4,7,0,2,8,0,3] [] [] t82735 = true := by
  decide +kernel
def t82734 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t82734_ok : checkTreeNode 11 72 10 [1,5,0,4,7,0,2,8,0,3] [9] [] t82734 = true := by
  decide +kernel
def t82733 : CertTree := (.advance 5 7 t121353)
theorem t82733_ok : checkTreeNode 11 72 10 [1,5,0,4,7,8,2,0,9,3] [] [] t82733 = true := by
  dsimp only [t82733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121353_ok]
  decide +kernel
def t82732 : CertTree := (.conflictDup 3 5 6 8)
theorem t82732_ok : checkTreeNode 11 72 10 [1,5,0,4,7,8,2,9,0,3] [] [] t82732 = true := by
  decide +kernel
def t82731 : CertTree := (.conflictDup 0 3 4 6)
theorem t82731_ok : checkTreeNode 11 72 10 [1,5,9,4,7,8,2,0,0,3] [] [] t82731 = true := by
  decide +kernel
def t82730 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t82730_ok : checkTreeNode 11 72 10 [1,5,0,4,7,8,2,0,0,3] [9] [] t82730 = true := by
  decide +kernel
def t48846 : CertTree := (.dual 2 [(1,p 0x2c529048a1082)] [])
theorem t48846_ok : checkTreeNode 11 72 9 [1,0,0,4,0,5,2,8,6,3] [] [] t48846 = true := by
  decide +kernel
def t48845 : CertTree := (.advance 8 10 t82766)
theorem t48845_ok : checkTreeNode 11 72 9 [1,0,0,4,8,5,2,0,6,3] [] [] t48845 = true := by
  dsimp only [t48845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82766_ok]
  decide +kernel
def t48844 : CertTree := (.advance 8 10 t82765)
theorem t48844_ok : checkTreeNode 11 72 9 [1,0,8,4,0,5,2,0,6,3] [] [] t48844 = true := by
  dsimp only [t48844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82765_ok]
  decide +kernel
def t48843 : CertTree := (.conflictDup 0 2 8 10)
theorem t48843_ok : checkTreeNode 11 72 9 [1,8,0,4,0,5,2,0,6,3] [] [] t48843 = true := by
  decide +kernel
def t48842 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t48842_ok : checkTreeNode 11 72 9 [1,0,0,4,0,5,2,0,6,3] [8] [] t48842 = true := by
  decide +kernel
def t48841 : CertTree := (.branch false t82761 [(1,t82762),(4,t82763),(7,t82764)])
theorem t48841_ok : checkTreeNode 11 72 9 [1,0,6,4,0,5,2,0,8,3] [] [] t48841 = true := by
  dsimp only [t48841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82761_ok,t82762_ok,t82763_ok,t82764_ok]
  decide +kernel
def t48840 : CertTree := (.conflictDup 2 4 6 8)
theorem t48840_ok : checkTreeNode 11 72 9 [1,0,6,4,0,5,2,8,0,3] [] [] t48840 = true := by
  decide +kernel
def t48839 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t48839_ok : checkTreeNode 11 72 9 [1,0,6,4,8,5,2,0,0,3] [] [] t48839 = true := by
  decide +kernel
def t48838 : CertTree := (.advance 0 2 t82760)
theorem t48838_ok : checkTreeNode 11 72 9 [1,8,6,4,0,5,2,0,0,3] [] [] t48838 = true := by
  dsimp only [t48838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82760_ok]
  decide +kernel
def t48837 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t48837_ok : checkTreeNode 11 72 9 [1,0,6,4,0,5,2,0,0,3] [8] [] t48837 = true := by
  decide +kernel
def t48836 : CertTree := (.advance 3 5 t82759)
theorem t48836_ok : checkTreeNode 11 72 9 [1,0,0,4,5,0,2,6,7,3] [] [] t48836 = true := by
  dsimp only [t48836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82759_ok]
  decide +kernel
def t48835 : CertTree := (.advance 3 5 t82758)
theorem t48835_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,2,0,8,3] [] [] t48835 = true := by
  dsimp only [t48835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82758_ok]
  decide +kernel
def t48834 : CertTree := (.advance 3 5 t82757)
theorem t48834_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,2,8,0,3] [] [] t48834 = true := by
  dsimp only [t48834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82757_ok]
  decide +kernel
def t48833 : CertTree := (.advance 3 5 t82756)
theorem t48833_ok : checkTreeNode 11 72 9 [1,6,0,4,5,8,2,0,0,3] [] [] t48833 = true := by
  dsimp only [t48833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82756_ok]
  decide +kernel
def t48832 : CertTree := (.dual 10 [(1,p 0xaaa520e4473143188),(1,p 0x55321071e398a)] [])
theorem t48832_ok : checkTreeNode 11 72 9 [1,6,8,4,5,0,2,0,0,3] [] [] t48832 = true := by
  decide +kernel
def t48831 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t48831_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,2,0,0,3] [8] [] t48831 = true := by
  decide +kernel
def t48830 : CertTree := (.advance 2 4 t82755)
theorem t48830_ok : checkTreeNode 11 72 9 [1,0,5,4,7,0,2,6,0,3] [] [] t48830 = true := by
  dsimp only [t48830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82755_ok]
  decide +kernel
def t48829 : CertTree := (.advance 2 4 t82754)
theorem t48829_ok : checkTreeNode 11 72 9 [1,0,5,4,0,6,2,0,7,3] [] [] t48829 = true := by
  dsimp only [t48829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82754_ok]
  decide +kernel
def t48828 : CertTree := (.conflictDup 6 8 8 10)
theorem t48828_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,2,8,7,3] [] [] t48828 = true := by
  decide +kernel
def t48827 : CertTree := (.conflictDup 5 7 8 10)
theorem t48827_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,2,0,7,3] [] [] t48827 = true := by
  decide +kernel
def t48826 : CertTree := (.branch false t82750 [(2,t82751),(5,t82752),(7,t82753)])
theorem t48826_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,2,0,7,3] [] [] t48826 = true := by
  dsimp only [t48826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82750_ok,t82751_ok,t82752_ok,t82753_ok]
  decide +kernel
def t48825 : CertTree := (.branch false t82746 [(4,t82747),(5,t82748),(7,t82749)])
theorem t48825_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,2,0,7,3] [] [] t48825 = true := by
  dsimp only [t48825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82746_ok,t82747_ok,t82748_ok,t82749_ok]
  decide +kernel
def t48824 : CertTree := (.dual 7 [(1,p 0x54a41c89e31482c418820c2)] [])
theorem t48824_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,2,0,7,3] [8] [] t48824 = true := by
  decide +kernel
def t48823 : CertTree := (.advance 6 8 t82745)
theorem t48823_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,2,7,8,3] [] [] t48823 = true := by
  dsimp only [t48823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82745_ok]
  decide +kernel
def t48822 : CertTree := (.advance 6 8 t82744)
theorem t48822_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,2,7,0,3] [] [] t48822 = true := by
  dsimp only [t48822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82744_ok]
  decide +kernel
def t48821 : CertTree := (.advance 6 8 t82743)
theorem t48821_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,2,7,0,3] [] [] t48821 = true := by
  dsimp only [t48821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82743_ok]
  decide +kernel
def t48820 : CertTree := (.advance 6 8 t82742)
theorem t48820_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,2,7,0,3] [] [] t48820 = true := by
  dsimp only [t48820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82742_ok]
  decide +kernel
def t48819 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t48819_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,2,7,0,3] [8] [] t48819 = true := by
  decide +kernel
def t48818 : CertTree := (.advance 5 7 t82741)
theorem t48818_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,2,0,8,3] [] [] t48818 = true := by
  dsimp only [t48818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82741_ok]
  decide +kernel
def t48817 : CertTree := (.advance 5 7 t82740)
theorem t48817_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,2,8,0,3] [] [] t48817 = true := by
  dsimp only [t48817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82740_ok]
  decide +kernel
def t48816 : CertTree := (.advance 5 7 t82739)
theorem t48816_ok : checkTreeNode 11 72 9 [1,5,0,4,8,7,2,0,0,3] [] [] t48816 = true := by
  dsimp only [t48816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82739_ok]
  decide +kernel
def t48815 : CertTree := (.advance 5 7 t82738)
theorem t48815_ok : checkTreeNode 11 72 9 [1,5,8,4,0,7,2,0,0,3] [] [] t48815 = true := by
  dsimp only [t48815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82738_ok]
  decide +kernel
def t48814 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t48814_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,2,0,0,3] [8] [] t48814 = true := by
  decide +kernel
def t48813 : CertTree := (.conflictDup 3 5 8 10)
theorem t48813_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,2,0,8,3] [] [] t48813 = true := by
  decide +kernel
def t48812 : CertTree := (.branch false t82734 [(2,t82735),(5,t82736),(8,t82737)])
theorem t48812_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,2,8,0,3] [] [] t48812 = true := by
  dsimp only [t48812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82734_ok,t82735_ok,t82736_ok,t82737_ok]
  decide +kernel
def t48811 : CertTree := (.branch false t82730 [(2,t82731),(7,t82732),(8,t82733)])
theorem t48811_ok : checkTreeNode 11 72 9 [1,5,0,4,7,8,2,0,0,3] [] [] t48811 = true := by
  dsimp only [t48811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82730_ok,t82731_ok,t82732_ok,t82733_ok]
  decide +kernel
def t48810 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t48810_ok : checkTreeNode 11 72 9 [1,5,8,4,7,0,2,0,0,3] [] [] t48810 = true := by
  decide +kernel
def t48809 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t48809_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,2,0,0,3] [8] [] t48809 = true := by
  decide +kernel
def t24725 : CertTree := (.branch false t48842 [(1,t48843),(2,t48844),(4,t48845),(7,t48846)])
theorem t24725_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,2,0,6,3] [] [] t24725 = true := by
  dsimp only [t24725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48842_ok,t48843_ok,t48844_ok,t48845_ok,t48846_ok]
  decide +kernel
def t24724 : CertTree := (.branch false t48837 [(1,t48838),(4,t48839),(7,t48840),(8,t48841)])
theorem t24724_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,2,0,0,3] [] [] t24724 = true := by
  dsimp only [t24724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48837_ok,t48838_ok,t48839_ok,t48840_ok,t48841_ok]
  decide +kernel
def t24723 : CertTree := (.advance 6 8 t48836)
theorem t24723_ok : checkTreeNode 11 72 8 [1,0,0,4,5,0,2,6,7,3] [] [] t24723 = true := by
  dsimp only [t24723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48836_ok]
  decide +kernel
def t24722 : CertTree := (.conflictDup 3 5 5 7)
theorem t24722_ok : checkTreeNode 11 72 8 [1,0,0,4,5,7,2,6,0,3] [] [] t24722 = true := by
  decide +kernel
def t24721 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t24721_ok : checkTreeNode 11 72 8 [1,0,7,4,5,0,2,6,0,3] [] [] t24721 = true := by
  decide +kernel
def t24720 : CertTree := (.conflictDup 0 2 6 8)
theorem t24720_ok : checkTreeNode 11 72 8 [1,7,0,4,5,0,2,6,0,3] [] [] t24720 = true := by
  decide +kernel
def t24719 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t24719_ok : checkTreeNode 11 72 8 [1,0,0,4,5,0,2,6,0,3] [7] [] t24719 = true := by
  decide +kernel
def t24718 : CertTree := (.conflictDup 2 4 8 10)
theorem t24718_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,2,0,7,3] [] [] t24718 = true := by
  decide +kernel
def t24717 : CertTree := (.conflictDup 3 5 6 8)
theorem t24717_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,2,7,0,3] [] [] t24717 = true := by
  decide +kernel
def t24716 : CertTree := (.conflictDup 3 5 5 7)
theorem t24716_ok : checkTreeNode 11 72 8 [1,0,6,4,5,7,2,0,0,3] [] [] t24716 = true := by
  decide +kernel
def t24715 : CertTree := (.dual 10000 [(323,p 0x555250722318a),(322,p 0x55525071e318a),(323,p 0x55325071e318a),(1613,p 0x55121071e318a),(967,p 0x1544841c398c)] [])
theorem t24715_ok : checkTreeNode 11 72 8 [1,7,6,4,5,0,2,0,0,3] [] [] t24715 = true := by
  decide +kernel
def t24714 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t24714_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,2,0,0,3] [7] [] t24714 = true := by
  decide +kernel
def t24713 : CertTree := (.branch false t48831 [(2,t48832),(5,t48833),(7,t48834),(8,t48835)])
theorem t24713_ok : checkTreeNode 11 72 8 [1,6,0,4,5,0,2,0,0,3] [] [] t24713 = true := by
  dsimp only [t24713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48831_ok,t48832_ok,t48833_ok,t48834_ok,t48835_ok]
  decide +kernel
def t24712 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t24712_ok : checkTreeNode 11 72 8 [1,0,5,4,0,0,2,6,7,3] [] [] t24712 = true := by
  decide +kernel
def t24711 : CertTree := (.conflictDup 2 4 5 7)
theorem t24711_ok : checkTreeNode 11 72 8 [1,0,5,4,0,7,2,6,0,3] [] [] t24711 = true := by
  decide +kernel
def t24710 : CertTree := (.advance 6 8 t48830)
theorem t24710_ok : checkTreeNode 11 72 8 [1,0,5,4,7,0,2,6,0,3] [] [] t24710 = true := by
  dsimp only [t24710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48830_ok]
  decide +kernel
def t24709 : CertTree := (.conflictDup 0 2 6 8)
theorem t24709_ok : checkTreeNode 11 72 8 [1,7,5,4,0,0,2,6,0,3] [] [] t24709 = true := by
  decide +kernel
def t24708 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t24708_ok : checkTreeNode 11 72 8 [1,0,5,4,0,0,2,6,0,3] [7] [] t24708 = true := by
  decide +kernel
def t24707 : CertTree := (.advance 5 7 t48829)
theorem t24707_ok : checkTreeNode 11 72 8 [1,0,5,4,0,6,2,0,7,3] [] [] t24707 = true := by
  dsimp only [t24707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48829_ok]
  decide +kernel
def t24706 : CertTree := (.conflictDup 2 4 6 8)
theorem t24706_ok : checkTreeNode 11 72 8 [1,0,5,4,0,6,2,7,0,3] [] [] t24706 = true := by
  decide +kernel
def t24705 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t24705_ok : checkTreeNode 11 72 8 [1,0,5,4,7,6,2,0,0,3] [] [] t24705 = true := by
  decide +kernel
def t24704 : CertTree := (.conflictDup 0 2 5 7)
theorem t24704_ok : checkTreeNode 11 72 8 [1,7,5,4,0,6,2,0,0,3] [] [] t24704 = true := by
  decide +kernel
def t24703 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t24703_ok : checkTreeNode 11 72 8 [1,0,5,4,0,6,2,0,0,3] [7] [] t24703 = true := by
  decide +kernel
def t24702 : CertTree := (.conflictDup 3 5 8 10)
theorem t24702_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,2,0,7,3] [] [] t24702 = true := by
  decide +kernel
def t24701 : CertTree := (.conflictDup 2 4 6 8)
theorem t24701_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,2,7,0,3] [] [] t24701 = true := by
  decide +kernel
def t24700 : CertTree := (.conflictDup 2 4 5 7)
theorem t24700_ok : checkTreeNode 11 72 8 [1,0,5,4,6,7,2,0,0,3] [] [] t24700 = true := by
  decide +kernel
def t24699 : CertTree := (.dual 33 [(1,p 0xaaa520e4c83143988),(1,p 0xaaa520e4483143988),(2,p 0xaaa520e4473143188),(1,p 0x55121071e398a)] [])
theorem t24699_ok : checkTreeNode 11 72 8 [1,7,5,4,6,0,2,0,0,3] [] [] t24699 = true := by
  decide +kernel
def t24698 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t24698_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,2,0,0,3] [7] [] t24698 = true := by
  decide +kernel
def t24697 : CertTree := (.branch false t48824 [(2,t48825),(4,t48826),(5,t48827),(7,t48828)])
theorem t24697_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,2,0,7,3] [] [] t24697 = true := by
  dsimp only [t24697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48824_ok,t48825_ok,t48826_ok,t48827_ok,t48828_ok]
  decide +kernel
def t24696 : CertTree := (.branch false t48819 [(2,t48820),(4,t48821),(5,t48822),(8,t48823)])
theorem t24696_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,2,7,0,3] [] [] t24696 = true := by
  dsimp only [t24696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48819_ok,t48820_ok,t48821_ok,t48822_ok,t48823_ok]
  decide +kernel
def t24695 : CertTree := (.branch false t48814 [(2,t48815),(4,t48816),(7,t48817),(8,t48818)])
theorem t24695_ok : checkTreeNode 11 72 8 [1,5,0,4,0,7,2,0,0,3] [] [] t24695 = true := by
  dsimp only [t24695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48814_ok,t48815_ok,t48816_ok,t48817_ok,t48818_ok]
  decide +kernel
def t24694 : CertTree := (.branch false t48809 [(2,t48810),(5,t48811),(7,t48812),(8,t48813)])
theorem t24694_ok : checkTreeNode 11 72 8 [1,5,0,4,7,0,2,0,0,3] [] [] t24694 = true := by
  dsimp only [t24694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48809_ok,t48810_ok,t48811_ok,t48812_ok,t48813_ok]
  decide +kernel
def t24693 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t24693_ok : checkTreeNode 11 72 8 [1,5,7,4,0,0,2,0,0,3] [] [] t24693 = true := by
  decide +kernel
def t24692 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t24692_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,2,0,0,3] [7] [] t24692 = true := by
  decide +kernel
def t9941 : CertTree := (.advance 5 7 t24725)
theorem t9941_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,2,0,6,3] [] [] t9941 = true := by
  dsimp only [t9941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24725_ok]
  decide +kernel
def t9940 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t9940_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,2,6,0,3] [] [] t9940 = true := by
  decide +kernel
def t9939 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t9939_ok : checkTreeNode 11 72 7 [1,0,0,4,6,5,2,0,0,3] [] [] t9939 = true := by
  decide +kernel
def t9938 : CertTree := (.advance 5 7 t24724)
theorem t9938_ok : checkTreeNode 11 72 7 [1,0,6,4,0,5,2,0,0,3] [] [] t9938 = true := by
  dsimp only [t9938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24724_ok]
  decide +kernel
def t9937 : CertTree := (.conflictDup 0 2 5 7)
theorem t9937_ok : checkTreeNode 11 72 7 [1,6,0,4,0,5,2,0,0,3] [] [] t9937 = true := by
  decide +kernel
def t9936 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t9936_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,2,0,0,3] [6] [] t9936 = true := by
  decide +kernel
def t9935 : CertTree := (.conflictDup 3 5 8 10)
theorem t9935_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,2,0,6,3] [] [] t9935 = true := by
  decide +kernel
def t9934 : CertTree := (.branch false t24719 [(1,t24720),(2,t24721),(5,t24722),(8,t24723)])
theorem t9934_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,2,6,0,3] [] [] t9934 = true := by
  dsimp only [t9934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24719_ok,t24720_ok,t24721_ok,t24722_ok,t24723_ok]
  decide +kernel
def t9933 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t9933_ok : checkTreeNode 11 72 7 [1,0,0,4,5,6,2,0,0,3] [] [] t9933 = true := by
  decide +kernel
def t9932 : CertTree := (.branch false t24714 [(1,t24715),(5,t24716),(7,t24717),(8,t24718)])
theorem t9932_ok : checkTreeNode 11 72 7 [1,0,6,4,5,0,2,0,0,3] [] [] t9932 = true := by
  dsimp only [t9932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24714_ok,t24715_ok,t24716_ok,t24717_ok,t24718_ok]
  decide +kernel
def t9931 : CertTree := (.advance 0 2 t24713)
theorem t9931_ok : checkTreeNode 11 72 7 [1,6,0,4,5,0,2,0,0,3] [] [] t9931 = true := by
  dsimp only [t9931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24713_ok]
  decide +kernel
def t9930 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t9930_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,2,0,0,3] [6] [] t9930 = true := by
  decide +kernel
def t9929 : CertTree := (.conflictDup 2 4 8 10)
theorem t9929_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,2,0,6,3] [] [] t9929 = true := by
  decide +kernel
def t9928 : CertTree := (.branch false t24708 [(1,t24709),(4,t24710),(5,t24711),(8,t24712)])
theorem t9928_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,2,6,0,3] [] [] t9928 = true := by
  dsimp only [t9928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24708_ok,t24709_ok,t24710_ok,t24711_ok,t24712_ok]
  decide +kernel
def t9927 : CertTree := (.branch false t24703 [(1,t24704),(4,t24705),(7,t24706),(8,t24707)])
theorem t9927_ok : checkTreeNode 11 72 7 [1,0,5,4,0,6,2,0,0,3] [] [] t9927 = true := by
  dsimp only [t9927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24703_ok,t24704_ok,t24705_ok,t24706_ok,t24707_ok]
  decide +kernel
def t9926 : CertTree := (.branch false t24698 [(1,t24699),(5,t24700),(7,t24701),(8,t24702)])
theorem t9926_ok : checkTreeNode 11 72 7 [1,0,5,4,6,0,2,0,0,3] [] [] t9926 = true := by
  dsimp only [t9926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24698_ok,t24699_ok,t24700_ok,t24701_ok,t24702_ok]
  decide +kernel
def t9925 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t9925_ok : checkTreeNode 11 72 7 [1,6,5,4,0,0,2,0,0,3] [] [] t9925 = true := by
  decide +kernel
def t9924 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t9924_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,2,0,0,3] [6] [] t9924 = true := by
  decide +kernel
def t9923 : CertTree := (.branch false t24692 [(2,t24693),(4,t24694),(5,t24695),(7,t24696),(8,t24697)])
theorem t9923_ok : checkTreeNode 11 72 7 [1,5,0,4,0,0,2,0,0,3] [] [] t9923 = true := by
  dsimp only [t9923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24692_ok,t24693_ok,t24694_ok,t24695_ok,t24696_ok,t24697_ok]
  decide +kernel
def t3073 : CertTree := (.branch false t9936 [(1,t9937),(2,t9938),(4,t9939),(7,t9940),(8,t9941)])
theorem t3073_ok : checkTreeNode 11 72 6 [1,0,0,4,0,5,2,0,0,3] [] [] t3073 = true := by
  dsimp only [t3073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9936_ok,t9937_ok,t9938_ok,t9939_ok,t9940_ok,t9941_ok]
  decide +kernel
def t3072 : CertTree := (.branch false t9930 [(1,t9931),(2,t9932),(5,t9933),(7,t9934),(8,t9935)])
theorem t3072_ok : checkTreeNode 11 72 6 [1,0,0,4,5,0,2,0,0,3] [] [] t3072 = true := by
  dsimp only [t3072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9930_ok,t9931_ok,t9932_ok,t9933_ok,t9934_ok,t9935_ok]
  decide +kernel
def t3071 : CertTree := (.branch false t9924 [(1,t9925),(4,t9926),(5,t9927),(7,t9928),(8,t9929)])
theorem t3071_ok : checkTreeNode 11 72 6 [1,0,5,4,0,0,2,0,0,3] [] [] t3071 = true := by
  dsimp only [t3071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9924_ok,t9925_ok,t9926_ok,t9927_ok,t9928_ok,t9929_ok]
  decide +kernel
def t3070 : CertTree := (.advance 0 2 t9923)
theorem t3070_ok : checkTreeNode 11 72 6 [1,5,0,4,0,0,2,0,0,3] [] [] t3070 = true := by
  dsimp only [t3070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9923_ok]
  decide +kernel
end Pure11L72
