import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228385 : CertTree := (.conflictDup 3 6 7 10)
theorem t228385_ok : checkTreeNode 11 72 16 [4,6,7,11,1,8,14,15,2,3] [] [] t228385 = true := by
  decide +kernel
def t228384 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228384_ok : checkTreeNode 11 72 16 [4,6,7,11,1,8,14,0,2,3] [15] [] t228384 = true := by
  decide +kernel
def t228350 : CertTree := (.conflictDup 1 3 7 10)
theorem t228350_ok : checkTreeNode 11 72 16 [3,2,15,11,1,8,14,7,6,4] [] [] t228350 = true := by
  decide +kernel
def t228349 : CertTree := (.dual 1 [] [])
theorem t228349_ok : checkTreeNode 11 72 16 [3,2,0,11,1,8,14,7,6,4] [15] [] t228349 = true := by
  decide +kernel
def t228348 : CertTree := (.conflictDup 1 5 6 9)
theorem t228348_ok : checkTreeNode 11 72 16 [3,2,14,11,1,8,15,7,6,4] [] [] t228348 = true := by
  decide +kernel
def t228347 : CertTree := (.dual 1 [] [])
theorem t228347_ok : checkTreeNode 11 72 16 [3,2,14,11,1,8,0,7,6,4] [15] [] t228347 = true := by
  decide +kernel
def t228346 : CertTree := (.conflictDup 1 3 7 10)
theorem t228346_ok : checkTreeNode 11 72 16 [3,2,15,8,1,11,14,7,6,4] [] [] t228346 = true := by
  decide +kernel
def t228345 : CertTree := (.dual 1 [] [])
theorem t228345_ok : checkTreeNode 11 72 16 [3,2,0,8,1,11,14,7,6,4] [15] [] t228345 = true := by
  decide +kernel
def t228344 : CertTree := (.conflictDup 0 5 6 9)
theorem t228344_ok : checkTreeNode 11 72 16 [3,2,14,8,1,11,15,7,6,4] [] [] t228344 = true := by
  decide +kernel
def t228343 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t228343_ok : checkTreeNode 11 72 16 [3,2,14,8,1,11,0,7,6,4] [15] [] t228343 = true := by
  decide +kernel
def t225578 : CertTree := (.conflictDup 1 3 7 10)
theorem t225578_ok : checkTreeNode 11 72 15 [4,6,13,11,1,8,7,14,2,3] [] [] t225578 = true := by
  decide +kernel
def t225577 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225577_ok : checkTreeNode 11 72 15 [4,6,13,11,1,8,7,0,2,3] [14] [] t225577 = true := by
  decide +kernel
def t225576 : CertTree := (.conflictDup 0 3 6 9)
theorem t225576_ok : checkTreeNode 11 72 15 [4,6,14,11,1,7,9,13,2,3] [] [] t225576 = true := by
  decide +kernel
def t225575 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225575_ok : checkTreeNode 11 72 15 [4,6,0,11,1,7,9,13,2,3] [14] [] t225575 = true := by
  decide +kernel
def t225574 : CertTree := (.conflictDup 1 4 6 10)
theorem t225574_ok : checkTreeNode 11 72 15 [4,6,14,7,1,11,9,13,2,3] [] [] t225574 = true := by
  decide +kernel
def t225573 : CertTree := (.dual 11 [(1,p 0x3c518828c2)] [])
theorem t225573_ok : checkTreeNode 11 72 15 [4,6,0,7,1,11,9,13,2,3] [14] [] t225573 = true := by
  decide +kernel
def t225572 : CertTree := (.conflictDup 2 5 7 10)
theorem t225572_ok : checkTreeNode 11 72 15 [4,6,7,11,1,8,0,14,2,3] [] [] t225572 = true := by
  decide +kernel
def t225571 : CertTree := (.branch false t228384 [(7,t228385)])
theorem t225571_ok : checkTreeNode 11 72 15 [4,6,7,11,1,8,14,0,2,3] [] [] t225571 = true := by
  dsimp only [t225571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228384_ok,t228385_ok]
  decide +kernel
def t225570 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t225570_ok : checkTreeNode 11 72 15 [4,6,7,11,1,8,0,0,2,3] [14] [] t225570 = true := by
  decide +kernel
def t225513 : CertTree := (.branch false t228349 [(2,t228350)])
theorem t225513_ok : checkTreeNode 11 72 15 [3,2,0,11,1,8,14,7,6,4] [] [] t225513 = true := by
  dsimp only [t225513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228349_ok,t228350_ok]
  decide +kernel
def t225512 : CertTree := (.branch false t228347 [(6,t228348)])
theorem t225512_ok : checkTreeNode 11 72 15 [3,2,14,11,1,8,0,7,6,4] [] [] t225512 = true := by
  dsimp only [t225512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228347_ok,t228348_ok]
  decide +kernel
def t225511 : CertTree := (.dual 1 [] [])
theorem t225511_ok : checkTreeNode 11 72 15 [3,2,0,11,1,8,0,7,6,4] [14] [] t225511 = true := by
  decide +kernel
def t225510 : CertTree := (.branch false t228345 [(2,t228346)])
theorem t225510_ok : checkTreeNode 11 72 15 [3,2,0,8,1,11,14,7,6,4] [] [] t225510 = true := by
  dsimp only [t225510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228345_ok,t228346_ok]
  decide +kernel
def t225509 : CertTree := (.branch false t228343 [(6,t228344)])
theorem t225509_ok : checkTreeNode 11 72 15 [3,2,14,8,1,11,0,7,6,4] [] [] t225509 = true := by
  dsimp only [t225509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228343_ok,t228344_ok]
  decide +kernel
def t225508 : CertTree := (.dual 1 [] [])
theorem t225508_ok : checkTreeNode 11 72 15 [3,2,0,8,1,11,0,7,6,4] [14] [] t225508 = true := by
  decide +kernel
def t225507 : CertTree := (.conflictDup 2 4 7 10)
theorem t225507_ok : checkTreeNode 11 72 15 [3,2,13,11,1,7,9,14,6,4] [] [] t225507 = true := by
  decide +kernel
def t225506 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225506_ok : checkTreeNode 11 72 15 [3,2,13,11,1,7,9,0,6,4] [14] [] t225506 = true := by
  decide +kernel
def t219837 : CertTree := (.conflictDup 5 7 7 9)
theorem t219837_ok : checkTreeNode 11 72 14 [4,6,0,11,1,8,7,13,2,3] [] [] t219837 = true := by
  decide +kernel
def t219836 : CertTree := (.branch false t225577 [(7,t225578)])
theorem t219836_ok : checkTreeNode 11 72 14 [4,6,13,11,1,8,7,0,2,3] [] [] t219836 = true := by
  dsimp only [t219836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225577_ok,t225578_ok]
  decide +kernel
def t219835 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219835_ok : checkTreeNode 11 72 14 [4,6,0,11,1,8,7,0,2,3] [13] [] t219835 = true := by
  decide +kernel
def t219834 : CertTree := (.conflictDup 5 7 7 10)
theorem t219834_ok : checkTreeNode 11 72 14 [4,6,0,8,1,11,7,13,2,3] [] [] t219834 = true := by
  decide +kernel
def t219833 : CertTree := (.conflictDup 1 3 4 7)
theorem t219833_ok : checkTreeNode 11 72 14 [4,6,13,8,1,11,7,0,2,3] [] [] t219833 = true := by
  decide +kernel
def t219832 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219832_ok : checkTreeNode 11 72 14 [4,6,0,8,1,11,7,0,2,3] [13] [] t219832 = true := by
  decide +kernel
def t219831 : CertTree := (.branch false t225575 [(2,t225576)])
theorem t219831_ok : checkTreeNode 11 72 14 [4,6,0,11,1,7,9,13,2,3] [] [] t219831 = true := by
  dsimp only [t219831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225575_ok,t225576_ok]
  decide +kernel
def t219830 : CertTree := (.conflictDup 1 3 3 6)
theorem t219830_ok : checkTreeNode 11 72 14 [4,6,13,11,1,7,9,0,2,3] [] [] t219830 = true := by
  decide +kernel
def t219829 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219829_ok : checkTreeNode 11 72 14 [4,6,0,11,1,7,9,0,2,3] [13] [] t219829 = true := by
  decide +kernel
def t219828 : CertTree := (.branch false t225573 [(2,t225574)])
theorem t219828_ok : checkTreeNode 11 72 14 [4,6,0,7,1,11,9,13,2,3] [] [] t219828 = true := by
  dsimp only [t219828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225573_ok,t225574_ok]
  decide +kernel
def t219827 : CertTree := (.conflictDup 2 4 5 7)
theorem t219827_ok : checkTreeNode 11 72 14 [4,6,13,7,1,11,9,0,2,3] [] [] t219827 = true := by
  decide +kernel
def t219826 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219826_ok : checkTreeNode 11 72 14 [4,6,0,7,1,11,9,0,2,3] [13] [] t219826 = true := by
  decide +kernel
def t219825 : CertTree := (.branch false t225570 [(6,t225571),(7,t225572)])
theorem t219825_ok : checkTreeNode 11 72 14 [4,6,7,11,1,8,0,0,2,3] [] [] t219825 = true := by
  dsimp only [t219825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225570_ok,t225571_ok,t225572_ok]
  decide +kernel
def t219615 : CertTree := (.branch false t225511 [(2,t225512),(6,t225513)])
theorem t219615_ok : checkTreeNode 11 72 14 [3,2,0,11,1,8,0,7,6,4] [] [] t219615 = true := by
  dsimp only [t219615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225511_ok,t225512_ok,t225513_ok]
  decide +kernel
def t219614 : CertTree := (.branch false t225508 [(2,t225509),(6,t225510)])
theorem t219614_ok : checkTreeNode 11 72 14 [3,2,0,8,1,11,0,7,6,4] [] [] t219614 = true := by
  dsimp only [t219614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225508_ok,t225509_ok,t225510_ok]
  decide +kernel
def t219613 : CertTree := (.conflictDup 3 6 6 8)
theorem t219613_ok : checkTreeNode 11 72 14 [3,2,0,11,1,8,7,13,6,4] [] [] t219613 = true := by
  decide +kernel
def t219612 : CertTree := (.conflictDup 1 3 5 7)
theorem t219612_ok : checkTreeNode 11 72 14 [3,2,13,11,1,8,7,0,6,4] [] [] t219612 = true := by
  decide +kernel
def t219611 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219611_ok : checkTreeNode 11 72 14 [3,2,0,11,1,8,7,0,6,4] [13] [] t219611 = true := by
  decide +kernel
def t219610 : CertTree := (.conflictDup 4 7 7 9)
theorem t219610_ok : checkTreeNode 11 72 14 [3,2,0,8,1,11,7,13,6,4] [] [] t219610 = true := by
  decide +kernel
def t219609 : CertTree := (.conflictDup 0 3 5 7)
theorem t219609_ok : checkTreeNode 11 72 14 [3,2,13,8,1,11,7,0,6,4] [] [] t219609 = true := by
  decide +kernel
def t219608 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219608_ok : checkTreeNode 11 72 14 [3,2,0,8,1,11,7,0,6,4] [13] [] t219608 = true := by
  decide +kernel
def t219607 : CertTree := (.conflictDup 3 6 7 9)
theorem t219607_ok : checkTreeNode 11 72 14 [3,2,0,11,1,7,9,13,6,4] [] [] t219607 = true := by
  decide +kernel
def t219606 : CertTree := (.branch false t225506 [(7,t225507)])
theorem t219606_ok : checkTreeNode 11 72 14 [3,2,13,11,1,7,9,0,6,4] [] [] t219606 = true := by
  dsimp only [t219606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225506_ok,t225507_ok]
  decide +kernel
def t219605 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219605_ok : checkTreeNode 11 72 14 [3,2,0,11,1,7,9,0,6,4] [13] [] t219605 = true := by
  decide +kernel
def t219604 : CertTree := (.conflictDup 3 6 7 9)
theorem t219604_ok : checkTreeNode 11 72 14 [3,2,0,7,1,11,9,13,6,4] [] [] t219604 = true := by
  decide +kernel
def t219603 : CertTree := (.conflictDup 2 4 5 7)
theorem t219603_ok : checkTreeNode 11 72 14 [3,2,13,7,1,11,9,0,6,4] [] [] t219603 = true := by
  decide +kernel
def t219602 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219602_ok : checkTreeNode 11 72 14 [3,2,0,7,1,11,9,0,6,4] [13] [] t219602 = true := by
  decide +kernel
def t219601 : CertTree := (.conflictDup 5 7 7 10)
theorem t219601_ok : checkTreeNode 11 72 14 [3,2,7,0,1,13,8,11,6,4] [] [] t219601 = true := by
  decide +kernel
def t219600 : CertTree := (.conflictDup 2 5 7 10)
theorem t219600_ok : checkTreeNode 11 72 14 [3,2,7,13,1,0,8,11,6,4] [] [] t219600 = true := by
  decide +kernel
def t219599 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t219599_ok : checkTreeNode 11 72 14 [3,2,7,0,1,0,8,11,6,4] [13] [] t219599 = true := by
  decide +kernel
def t206842 : CertTree := (.branch false t219835 [(2,t219836),(7,t219837)])
theorem t206842_ok : checkTreeNode 11 72 13 [4,6,0,11,1,8,7,0,2,3] [] [] t206842 = true := by
  dsimp only [t206842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219835_ok,t219836_ok,t219837_ok]
  decide +kernel
def t206841 : CertTree := (.conflictDup 1 3 7 10)
theorem t206841_ok : checkTreeNode 11 72 13 [4,6,11,0,1,8,7,12,2,3] [] [] t206841 = true := by
  decide +kernel
def t206840 : CertTree := (.conflictDup 0 3 3 6)
theorem t206840_ok : checkTreeNode 11 72 13 [4,6,11,12,1,8,7,0,2,3] [] [] t206840 = true := by
  decide +kernel
def t206839 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t206839_ok : checkTreeNode 11 72 13 [4,6,11,0,1,8,7,0,2,3] [12] [] t206839 = true := by
  decide +kernel
def t206838 : CertTree := (.conflictDup 4 6 7 9)
theorem t206838_ok : checkTreeNode 11 72 13 [4,6,0,8,1,12,7,11,2,3] [] [] t206838 = true := by
  decide +kernel
def t206837 : CertTree := (.conflictDup 2 4 6 9)
theorem t206837_ok : checkTreeNode 11 72 13 [4,6,12,8,1,0,7,11,2,3] [] [] t206837 = true := by
  decide +kernel
def t206836 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t206836_ok : checkTreeNode 11 72 13 [4,6,0,8,1,0,7,11,2,3] [12] [] t206836 = true := by
  decide +kernel
def t206835 : CertTree := (.branch false t219832 [(2,t219833),(7,t219834)])
theorem t206835_ok : checkTreeNode 11 72 13 [4,6,0,8,1,11,7,0,2,3] [] [] t206835 = true := by
  dsimp only [t206835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219832_ok,t219833_ok,t219834_ok]
  decide +kernel
def t206834 : CertTree := (.conflictDup 1 3 7 10)
theorem t206834_ok : checkTreeNode 11 72 13 [4,6,11,8,1,0,7,12,2,3] [] [] t206834 = true := by
  decide +kernel
def t206833 : CertTree := (.conflictDup 2 4 5 7)
theorem t206833_ok : checkTreeNode 11 72 13 [4,6,11,8,1,12,7,0,2,3] [] [] t206833 = true := by
  decide +kernel
def t206832 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206832_ok : checkTreeNode 11 72 13 [4,6,11,8,1,0,7,0,2,3] [12] [] t206832 = true := by
  decide +kernel
def t206831 : CertTree := (.branch false t219829 [(2,t219830),(7,t219831)])
theorem t206831_ok : checkTreeNode 11 72 13 [4,6,0,11,1,7,9,0,2,3] [] [] t206831 = true := by
  dsimp only [t206831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219829_ok,t219830_ok,t219831_ok]
  decide +kernel
def t206830 : CertTree := (.conflictDup 0 3 5 7)
theorem t206830_ok : checkTreeNode 11 72 13 [4,6,9,0,1,7,12,11,2,3] [] [] t206830 = true := by
  decide +kernel
def t206829 : CertTree := (.conflictDup 3 5 7 9)
theorem t206829_ok : checkTreeNode 11 72 13 [4,6,9,12,1,7,0,11,2,3] [] [] t206829 = true := by
  decide +kernel
def t206828 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206828_ok : checkTreeNode 11 72 13 [4,6,9,0,1,7,0,11,2,3] [12] [] t206828 = true := by
  decide +kernel
def t206827 : CertTree := (.conflictDup 4 6 7 9)
theorem t206827_ok : checkTreeNode 11 72 13 [4,6,0,7,1,12,9,11,2,3] [] [] t206827 = true := by
  decide +kernel
def t206826 : CertTree := (.conflictDup 1 4 6 10)
theorem t206826_ok : checkTreeNode 11 72 13 [4,6,12,7,1,0,9,11,2,3] [] [] t206826 = true := by
  decide +kernel
def t206825 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t206825_ok : checkTreeNode 11 72 13 [4,6,0,7,1,0,9,11,2,3] [12] [] t206825 = true := by
  decide +kernel
def t206824 : CertTree := (.branch false t219826 [(2,t219827),(7,t219828)])
theorem t206824_ok : checkTreeNode 11 72 13 [4,6,0,7,1,11,9,0,2,3] [] [] t206824 = true := by
  dsimp only [t206824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219826_ok,t219827_ok,t219828_ok]
  decide +kernel
def t206823 : CertTree := (.conflictDup 1 3 7 10)
theorem t206823_ok : checkTreeNode 11 72 13 [4,6,11,7,1,0,9,12,2,3] [] [] t206823 = true := by
  decide +kernel
def t206822 : CertTree := (.conflictDup 0 3 5 7)
theorem t206822_ok : checkTreeNode 11 72 13 [4,6,11,7,1,12,9,0,2,3] [] [] t206822 = true := by
  decide +kernel
def t206821 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206821_ok : checkTreeNode 11 72 13 [4,6,11,7,1,0,9,0,2,3] [12] [] t206821 = true := by
  decide +kernel
def t206820 : CertTree := (.conflictDup 0 3 7 10)
theorem t206820_ok : checkTreeNode 11 72 13 [4,6,7,0,1,8,11,12,2,3] [] [] t206820 = true := by
  decide +kernel
def t206819 : CertTree := (.conflictDup 2 4 5 7)
theorem t206819_ok : checkTreeNode 11 72 13 [4,6,7,12,1,8,11,0,2,3] [] [] t206819 = true := by
  decide +kernel
def t206818 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t206818_ok : checkTreeNode 11 72 13 [4,6,7,0,1,8,11,0,2,3] [12] [] t206818 = true := by
  decide +kernel
def t206817 : CertTree := (.advance 1 3 t219825)
theorem t206817_ok : checkTreeNode 11 72 13 [4,6,7,11,1,8,0,0,2,3] [] [] t206817 = true := by
  dsimp only [t206817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219825_ok]
  decide +kernel
def t206523 : CertTree := (.conflictDup 3 5 7 9)
theorem t206523_ok : checkTreeNode 11 72 13 [3,2,0,12,1,8,11,7,6,4] [] [] t206523 = true := by
  decide +kernel
def t206522 : CertTree := (.conflictDup 0 3 7 10)
theorem t206522_ok : checkTreeNode 11 72 13 [3,2,12,0,1,8,11,7,6,4] [] [] t206522 = true := by
  decide +kernel
def t206521 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206521_ok : checkTreeNode 11 72 13 [3,2,0,0,1,8,11,7,6,4] [12] [] t206521 = true := by
  decide +kernel
def t206520 : CertTree := (.advance 7 9 t219615)
theorem t206520_ok : checkTreeNode 11 72 13 [3,2,0,11,1,8,0,7,6,4] [] [] t206520 = true := by
  dsimp only [t206520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219615_ok]
  decide +kernel
def t206519 : CertTree := (.conflictDup 4 6 7 9)
theorem t206519_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,11,7,6,4] [] [] t206519 = true := by
  decide +kernel
def t206518 : CertTree := (.conflictDup 0 3 7 10)
theorem t206518_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,11,7,6,4] [] [] t206518 = true := by
  decide +kernel
def t206517 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206517_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,11,7,6,4] [12] [] t206517 = true := by
  decide +kernel
def t206516 : CertTree := (.advance 7 9 t219614)
theorem t206516_ok : checkTreeNode 11 72 13 [3,2,0,8,1,11,0,7,6,4] [] [] t206516 = true := by
  dsimp only [t206516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219614_ok]
  decide +kernel
def t206515 : CertTree := (.conflictDup 3 6 7 10)
theorem t206515_ok : checkTreeNode 11 72 13 [3,2,0,12,1,8,7,11,6,4] [] [] t206515 = true := by
  decide +kernel
def t206514 : CertTree := (.conflictDup 0 3 7 9)
theorem t206514_ok : checkTreeNode 11 72 13 [3,2,12,0,1,8,7,11,6,4] [] [] t206514 = true := by
  decide +kernel
def t206513 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t206513_ok : checkTreeNode 11 72 13 [3,2,0,0,1,8,7,11,6,4] [12] [] t206513 = true := by
  decide +kernel
def t206512 : CertTree := (.branch false t219611 [(2,t219612),(7,t219613)])
theorem t206512_ok : checkTreeNode 11 72 13 [3,2,0,11,1,8,7,0,6,4] [] [] t206512 = true := by
  dsimp only [t206512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219611_ok,t219612_ok,t219613_ok]
  decide +kernel
def t206511 : CertTree := (.conflictDup 3 6 7 10)
theorem t206511_ok : checkTreeNode 11 72 13 [3,2,0,8,1,12,7,11,6,4] [] [] t206511 = true := by
  decide +kernel
def t206510 : CertTree := (.conflictDup 2 5 7 10)
theorem t206510_ok : checkTreeNode 11 72 13 [3,2,12,8,1,0,7,11,6,4] [] [] t206510 = true := by
  decide +kernel
def t206509 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206509_ok : checkTreeNode 11 72 13 [3,2,0,8,1,0,7,11,6,4] [12] [] t206509 = true := by
  decide +kernel
def t206508 : CertTree := (.branch false t219608 [(2,t219609),(7,t219610)])
theorem t206508_ok : checkTreeNode 11 72 13 [3,2,0,8,1,11,7,0,6,4] [] [] t206508 = true := by
  dsimp only [t206508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219608_ok,t219609_ok,t219610_ok]
  decide +kernel
def t206507 : CertTree := (.conflictDup 5 7 7 10)
theorem t206507_ok : checkTreeNode 11 72 13 [3,2,11,0,1,7,12,9,6,4] [] [] t206507 = true := by
  decide +kernel
def t206506 : CertTree := (.conflictDup 1 3 3 5)
theorem t206506_ok : checkTreeNode 11 72 13 [3,2,11,12,1,7,0,9,6,4] [] [] t206506 = true := by
  decide +kernel
def t206505 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t206505_ok : checkTreeNode 11 72 13 [3,2,11,0,1,7,0,9,6,4] [12] [] t206505 = true := by
  decide +kernel
def t206504 : CertTree := (.branch false t219605 [(2,t219606),(7,t219607)])
theorem t206504_ok : checkTreeNode 11 72 13 [3,2,0,11,1,7,9,0,6,4] [] [] t206504 = true := by
  dsimp only [t206504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219605_ok,t219606_ok,t219607_ok]
  decide +kernel
def t206503 : CertTree := (.conflictDup 3 6 6 8)
theorem t206503_ok : checkTreeNode 11 72 13 [3,2,0,7,1,12,11,9,6,4] [] [] t206503 = true := by
  decide +kernel
def t206502 : CertTree := (.conflictDup 2 4 7 10)
theorem t206502_ok : checkTreeNode 11 72 13 [3,2,12,7,1,0,11,9,6,4] [] [] t206502 = true := by
  decide +kernel
def t206501 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206501_ok : checkTreeNode 11 72 13 [3,2,0,7,1,0,11,9,6,4] [12] [] t206501 = true := by
  decide +kernel
def t206500 : CertTree := (.conflictDup 5 7 7 10)
theorem t206500_ok : checkTreeNode 11 72 13 [3,2,0,7,1,12,9,11,6,4] [] [] t206500 = true := by
  decide +kernel
def t206499 : CertTree := (.conflictDup 1 4 7 10)
theorem t206499_ok : checkTreeNode 11 72 13 [3,2,12,7,1,0,9,11,6,4] [] [] t206499 = true := by
  decide +kernel
def t206498 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t206498_ok : checkTreeNode 11 72 13 [3,2,0,7,1,0,9,11,6,4] [12] [] t206498 = true := by
  decide +kernel
def t206497 : CertTree := (.branch false t219602 [(2,t219603),(7,t219604)])
theorem t206497_ok : checkTreeNode 11 72 13 [3,2,0,7,1,11,9,0,6,4] [] [] t206497 = true := by
  dsimp only [t206497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219602_ok,t219603_ok,t219604_ok]
  decide +kernel
def t206496 : CertTree := (.branch false t219599 [(3,t219600),(5,t219601)])
theorem t206496_ok : checkTreeNode 11 72 13 [3,2,7,0,1,0,8,11,6,4] [] [] t206496 = true := by
  dsimp only [t206496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219599_ok,t219600_ok,t219601_ok]
  decide +kernel
def t182234 : CertTree := (.conflictDup 4 7 7 10)
theorem t182234_ok : checkTreeNode 11 72 12 [4,6,0,0,1,8,7,11,2,3] [] [] t182234 = true := by
  decide +kernel
def t182233 : CertTree := (.advance 3 5 t206842)
theorem t182233_ok : checkTreeNode 11 72 12 [4,6,0,11,1,8,7,0,2,3] [] [] t182233 = true := by
  dsimp only [t182233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206842_ok]
  decide +kernel
def t182232 : CertTree := (.branch false t206839 [(3,t206840),(7,t206841)])
theorem t182232_ok : checkTreeNode 11 72 12 [4,6,11,0,1,8,7,0,2,3] [] [] t182232 = true := by
  dsimp only [t182232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206839_ok,t206840_ok,t206841_ok]
  decide +kernel
def t182231 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182231_ok : checkTreeNode 11 72 12 [4,6,0,0,1,8,7,0,2,3] [11] [] t182231 = true := by
  decide +kernel
def t182230 : CertTree := (.branch false t206836 [(2,t206837),(5,t206838)])
theorem t182230_ok : checkTreeNode 11 72 12 [4,6,0,8,1,0,7,11,2,3] [] [] t182230 = true := by
  dsimp only [t182230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206836_ok,t206837_ok,t206838_ok]
  decide +kernel
def t182229 : CertTree := (.advance 4 6 t206835)
theorem t182229_ok : checkTreeNode 11 72 12 [4,6,0,8,1,11,7,0,2,3] [] [] t182229 = true := by
  dsimp only [t182229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206835_ok]
  decide +kernel
def t182228 : CertTree := (.branch false t206832 [(5,t206833),(7,t206834)])
theorem t182228_ok : checkTreeNode 11 72 12 [4,6,11,8,1,0,7,0,2,3] [] [] t182228 = true := by
  dsimp only [t182228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206832_ok,t206833_ok,t206834_ok]
  decide +kernel
def t182227 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182227_ok : checkTreeNode 11 72 12 [4,6,0,8,1,0,7,0,2,3] [11] [] t182227 = true := by
  decide +kernel
def t182226 : CertTree := (.conflictDup 5 7 7 10)
theorem t182226_ok : checkTreeNode 11 72 12 [4,6,0,0,1,7,9,11,2,3] [] [] t182226 = true := by
  decide +kernel
def t182225 : CertTree := (.advance 3 5 t206831)
theorem t182225_ok : checkTreeNode 11 72 12 [4,6,0,11,1,7,9,0,2,3] [] [] t182225 = true := by
  dsimp only [t182225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206831_ok]
  decide +kernel
def t182224 : CertTree := (.conflictDup 1 3 4 7)
theorem t182224_ok : checkTreeNode 11 72 12 [4,6,11,0,1,7,9,0,2,3] [] [] t182224 = true := by
  decide +kernel
def t182223 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182223_ok : checkTreeNode 11 72 12 [4,6,0,0,1,7,9,0,2,3] [11] [] t182223 = true := by
  decide +kernel
def t182222 : CertTree := (.branch false t206828 [(3,t206829),(6,t206830)])
theorem t182222_ok : checkTreeNode 11 72 12 [4,6,9,0,1,7,0,11,2,3] [] [] t182222 = true := by
  dsimp only [t182222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206828_ok,t206829_ok,t206830_ok]
  decide +kernel
def t182221 : CertTree := (.conflictDup 0 3 4 7)
theorem t182221_ok : checkTreeNode 11 72 12 [4,6,9,0,1,7,11,0,2,3] [] [] t182221 = true := by
  decide +kernel
def t182220 : CertTree := (.conflictDup 0 3 3 6)
theorem t182220_ok : checkTreeNode 11 72 12 [4,6,9,11,1,7,0,0,2,3] [] [] t182220 = true := by
  decide +kernel
def t182219 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t182219_ok : checkTreeNode 11 72 12 [4,6,9,0,1,7,0,0,2,3] [11] [] t182219 = true := by
  decide +kernel
def t182218 : CertTree := (.branch false t206825 [(2,t206826),(5,t206827)])
theorem t182218_ok : checkTreeNode 11 72 12 [4,6,0,7,1,0,9,11,2,3] [] [] t182218 = true := by
  dsimp only [t182218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206825_ok,t206826_ok,t206827_ok]
  decide +kernel
def t182217 : CertTree := (.advance 4 6 t206824)
theorem t182217_ok : checkTreeNode 11 72 12 [4,6,0,7,1,11,9,0,2,3] [] [] t182217 = true := by
  dsimp only [t182217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206824_ok]
  decide +kernel
def t182216 : CertTree := (.branch false t206821 [(5,t206822),(7,t206823)])
theorem t182216_ok : checkTreeNode 11 72 12 [4,6,11,7,1,0,9,0,2,3] [] [] t182216 = true := by
  dsimp only [t182216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206821_ok,t206822_ok,t206823_ok]
  decide +kernel
def t182215 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182215_ok : checkTreeNode 11 72 12 [4,6,0,7,1,0,9,0,2,3] [11] [] t182215 = true := by
  decide +kernel
def t182214 : CertTree := (.conflictDup 1 3 7 9)
theorem t182214_ok : checkTreeNode 11 72 12 [4,6,7,0,1,8,0,11,2,3] [] [] t182214 = true := by
  decide +kernel
def t182213 : CertTree := (.branch false t206818 [(3,t206819),(7,t206820)])
theorem t182213_ok : checkTreeNode 11 72 12 [4,6,7,0,1,8,11,0,2,3] [] [] t182213 = true := by
  dsimp only [t182213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206818_ok,t206819_ok,t206820_ok]
  decide +kernel
def t182212 : CertTree := (.advance 3 5 t206817)
theorem t182212_ok : checkTreeNode 11 72 12 [4,6,7,11,1,8,0,0,2,3] [] [] t182212 = true := by
  dsimp only [t182212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206817_ok]
  decide +kernel
def t182211 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39478c41862083102),(858,p 0x2a78e73073943108),(571,p 0x4210)] [])
theorem t182211_ok : checkTreeNode 11 72 12 [4,6,7,0,1,8,0,0,2,3] [11] [] t182211 = true := by
  decide +kernel
def t181841 : CertTree := (.branch false t206521 [(2,t206522),(3,t206523)])
theorem t181841_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,11,7,6,4] [] [] t181841 = true := by
  dsimp only [t181841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206521_ok,t206522_ok,t206523_ok]
  decide +kernel
def t181840 : CertTree := (.advance 3 5 t206520)
theorem t181840_ok : checkTreeNode 11 72 12 [3,2,0,11,1,8,0,7,6,4] [] [] t181840 = true := by
  dsimp only [t181840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206520_ok]
  decide +kernel
def t181839 : CertTree := (.conflictDup 1 3 7 9)
theorem t181839_ok : checkTreeNode 11 72 12 [3,2,11,0,1,8,0,7,6,4] [] [] t181839 = true := by
  decide +kernel
def t181838 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t181838_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,0,7,6,4] [11] [] t181838 = true := by
  decide +kernel
def t181837 : CertTree := (.branch false t206517 [(2,t206518),(5,t206519)])
theorem t181837_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,11,7,6,4] [] [] t181837 = true := by
  dsimp only [t181837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206517_ok,t206518_ok,t206519_ok]
  decide +kernel
def t181836 : CertTree := (.advance 4 6 t206516)
theorem t181836_ok : checkTreeNode 11 72 12 [3,2,0,8,1,11,0,7,6,4] [] [] t181836 = true := by
  dsimp only [t181836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206516_ok]
  decide +kernel
def t181835 : CertTree := (.conflictDup 1 3 7 9)
theorem t181835_ok : checkTreeNode 11 72 12 [3,2,11,8,1,0,0,7,6,4] [] [] t181835 = true := by
  decide +kernel
def t181834 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t181834_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,0,7,6,4] [11] [] t181834 = true := by
  decide +kernel
def t181833 : CertTree := (.branch false t206513 [(2,t206514),(3,t206515)])
theorem t181833_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,7,11,6,4] [] [] t181833 = true := by
  dsimp only [t181833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206513_ok,t206514_ok,t206515_ok]
  decide +kernel
def t181832 : CertTree := (.advance 3 5 t206512)
theorem t181832_ok : checkTreeNode 11 72 12 [3,2,0,11,1,8,7,0,6,4] [] [] t181832 = true := by
  dsimp only [t181832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206512_ok]
  decide +kernel
def t181831 : CertTree := (.conflictDup 0 3 4 7)
theorem t181831_ok : checkTreeNode 11 72 12 [3,2,11,0,1,8,7,0,6,4] [] [] t181831 = true := by
  decide +kernel
def t181830 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t181830_ok : checkTreeNode 11 72 12 [3,2,0,0,1,8,7,0,6,4] [11] [] t181830 = true := by
  decide +kernel
def t181829 : CertTree := (.branch false t206509 [(2,t206510),(5,t206511)])
theorem t181829_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,7,11,6,4] [] [] t181829 = true := by
  dsimp only [t181829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206509_ok,t206510_ok,t206511_ok]
  decide +kernel
def t181828 : CertTree := (.advance 4 6 t206508)
theorem t181828_ok : checkTreeNode 11 72 12 [3,2,0,8,1,11,7,0,6,4] [] [] t181828 = true := by
  dsimp only [t181828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206508_ok]
  decide +kernel
def t181827 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t181827_ok : checkTreeNode 11 72 12 [3,2,11,8,1,0,7,0,6,4] [] [] t181827 = true := by
  decide +kernel
def t181826 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t181826_ok : checkTreeNode 11 72 12 [3,2,0,8,1,0,7,0,6,4] [11] [] t181826 = true := by
  decide +kernel
def t181825 : CertTree := (.conflictDup 4 7 7 10)
theorem t181825_ok : checkTreeNode 11 72 12 [3,2,0,0,1,7,11,9,6,4] [] [] t181825 = true := by
  decide +kernel
def t181824 : CertTree := (.conflictDup 3 6 7 10)
theorem t181824_ok : checkTreeNode 11 72 12 [3,2,0,11,1,7,0,9,6,4] [] [] t181824 = true := by
  decide +kernel
def t181823 : CertTree := (.branch false t206505 [(3,t206506),(6,t206507)])
theorem t181823_ok : checkTreeNode 11 72 12 [3,2,11,0,1,7,0,9,6,4] [] [] t181823 = true := by
  dsimp only [t181823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206505_ok,t206506_ok,t206507_ok]
  decide +kernel
def t181822 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t181822_ok : checkTreeNode 11 72 12 [3,2,0,0,1,7,0,9,6,4] [11] [] t181822 = true := by
  decide +kernel
def t181821 : CertTree := (.conflictDup 4 7 7 9)
theorem t181821_ok : checkTreeNode 11 72 12 [3,2,0,0,1,7,9,11,6,4] [] [] t181821 = true := by
  decide +kernel
def t181820 : CertTree := (.advance 3 5 t206504)
theorem t181820_ok : checkTreeNode 11 72 12 [3,2,0,11,1,7,9,0,6,4] [] [] t181820 = true := by
  dsimp only [t181820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206504_ok]
  decide +kernel
def t181819 : CertTree := (.conflictDup 0 3 5 7)
theorem t181819_ok : checkTreeNode 11 72 12 [3,2,11,0,1,7,9,0,6,4] [] [] t181819 = true := by
  decide +kernel
def t181818 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t181818_ok : checkTreeNode 11 72 12 [3,2,0,0,1,7,9,0,6,4] [11] [] t181818 = true := by
  decide +kernel
def t181817 : CertTree := (.branch false t206501 [(2,t206502),(5,t206503)])
theorem t181817_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,11,9,6,4] [] [] t181817 = true := by
  dsimp only [t181817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206501_ok,t206502_ok,t206503_ok]
  decide +kernel
def t181816 : CertTree := (.conflictDup 3 6 7 10)
theorem t181816_ok : checkTreeNode 11 72 12 [3,2,0,7,1,11,0,9,6,4] [] [] t181816 = true := by
  decide +kernel
def t181815 : CertTree := (.conflictDup 2 5 7 10)
theorem t181815_ok : checkTreeNode 11 72 12 [3,2,11,7,1,0,0,9,6,4] [] [] t181815 = true := by
  decide +kernel
def t181814 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t181814_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,0,9,6,4] [11] [] t181814 = true := by
  decide +kernel
def t181813 : CertTree := (.branch false t206498 [(2,t206499),(5,t206500)])
theorem t181813_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,9,11,6,4] [] [] t181813 = true := by
  dsimp only [t181813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206498_ok,t206499_ok,t206500_ok]
  decide +kernel
def t181812 : CertTree := (.advance 4 6 t206497)
theorem t181812_ok : checkTreeNode 11 72 12 [3,2,0,7,1,11,9,0,6,4] [] [] t181812 = true := by
  dsimp only [t181812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206497_ok]
  decide +kernel
def t181811 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181811_ok : checkTreeNode 11 72 12 [3,2,11,7,1,0,9,0,6,4] [] [] t181811 = true := by
  decide +kernel
def t181810 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t181810_ok : checkTreeNode 11 72 12 [3,2,0,7,1,0,9,0,6,4] [11] [] t181810 = true := by
  decide +kernel
def t181809 : CertTree := (.advance 0 3 t206496)
theorem t181809_ok : checkTreeNode 11 72 12 [3,2,7,0,1,0,8,11,6,4] [] [] t181809 = true := by
  dsimp only [t181809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206496_ok]
  decide +kernel
def t181808 : CertTree := (.conflictDup 0 3 4 6)
theorem t181808_ok : checkTreeNode 11 72 12 [3,2,7,0,1,11,8,0,6,4] [] [] t181808 = true := by
  decide +kernel
def t181807 : CertTree := (.conflictDup 0 3 3 5)
theorem t181807_ok : checkTreeNode 11 72 12 [3,2,7,11,1,0,8,0,6,4] [] [] t181807 = true := by
  decide +kernel
def t181806 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t181806_ok : checkTreeNode 11 72 12 [3,2,7,0,1,0,8,0,6,4] [11] [] t181806 = true := by
  decide +kernel
def t149075 : CertTree := (.branch false t182231 [(2,t182232),(3,t182233),(7,t182234)])
theorem t149075_ok : checkTreeNode 11 72 11 [4,6,0,0,1,8,7,0,2,3] [] [] t149075 = true := by
  dsimp only [t149075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182231_ok,t182232_ok,t182233_ok,t182234_ok]
  decide +kernel
def t149074 : CertTree := (.branch false t182227 [(2,t182228),(5,t182229),(7,t182230)])
theorem t149074_ok : checkTreeNode 11 72 11 [4,6,0,8,1,0,7,0,2,3] [] [] t149074 = true := by
  dsimp only [t149074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182227_ok,t182228_ok,t182229_ok,t182230_ok]
  decide +kernel
def t149073 : CertTree := (.branch false t182223 [(2,t182224),(3,t182225),(7,t182226)])
theorem t149073_ok : checkTreeNode 11 72 11 [4,6,0,0,1,7,9,0,2,3] [] [] t149073 = true := by
  dsimp only [t149073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182223_ok,t182224_ok,t182225_ok,t182226_ok]
  decide +kernel
def t149072 : CertTree := (.branch false t182219 [(3,t182220),(6,t182221),(7,t182222)])
theorem t149072_ok : checkTreeNode 11 72 11 [4,6,9,0,1,7,0,0,2,3] [] [] t149072 = true := by
  dsimp only [t149072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182219_ok,t182220_ok,t182221_ok,t182222_ok]
  decide +kernel
def t149071 : CertTree := (.branch false t182215 [(2,t182216),(5,t182217),(7,t182218)])
theorem t149071_ok : checkTreeNode 11 72 11 [4,6,0,7,1,0,9,0,2,3] [] [] t149071 = true := by
  dsimp only [t149071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182215_ok,t182216_ok,t182217_ok,t182218_ok]
  decide +kernel
def t149070 : CertTree := (.branch false t182211 [(3,t182212),(6,t182213),(7,t182214)])
theorem t149070_ok : checkTreeNode 11 72 11 [4,6,7,0,1,8,0,0,2,3] [] [] t149070 = true := by
  dsimp only [t149070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182211_ok,t182212_ok,t182213_ok,t182214_ok]
  decide +kernel
def t148487 : CertTree := (.branch false t181838 [(2,t181839),(3,t181840),(6,t181841)])
theorem t148487_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,0,7,6,4] [] [] t148487 = true := by
  dsimp only [t148487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181838_ok,t181839_ok,t181840_ok,t181841_ok]
  decide +kernel
def t148486 : CertTree := (.branch false t181834 [(2,t181835),(5,t181836),(6,t181837)])
theorem t148486_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,0,7,6,4] [] [] t148486 = true := by
  dsimp only [t148486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181834_ok,t181835_ok,t181836_ok,t181837_ok]
  decide +kernel
def t148485 : CertTree := (.branch false t181830 [(2,t181831),(3,t181832),(7,t181833)])
theorem t148485_ok : checkTreeNode 11 72 11 [3,2,0,0,1,8,7,0,6,4] [] [] t148485 = true := by
  dsimp only [t148485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181830_ok,t181831_ok,t181832_ok,t181833_ok]
  decide +kernel
def t148484 : CertTree := (.branch false t181826 [(2,t181827),(5,t181828),(7,t181829)])
theorem t148484_ok : checkTreeNode 11 72 11 [3,2,0,8,1,0,7,0,6,4] [] [] t148484 = true := by
  dsimp only [t148484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181826_ok,t181827_ok,t181828_ok,t181829_ok]
  decide +kernel
def t148483 : CertTree := (.branch false t181822 [(2,t181823),(3,t181824),(6,t181825)])
theorem t148483_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,0,9,6,4] [] [] t148483 = true := by
  dsimp only [t148483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181822_ok,t181823_ok,t181824_ok,t181825_ok]
  decide +kernel
def t148482 : CertTree := (.branch false t181818 [(2,t181819),(3,t181820),(7,t181821)])
theorem t148482_ok : checkTreeNode 11 72 11 [3,2,0,0,1,7,9,0,6,4] [] [] t148482 = true := by
  dsimp only [t148482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181818_ok,t181819_ok,t181820_ok,t181821_ok]
  decide +kernel
def t148481 : CertTree := (.branch false t181814 [(2,t181815),(5,t181816),(6,t181817)])
theorem t148481_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,0,9,6,4] [] [] t148481 = true := by
  dsimp only [t148481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181814_ok,t181815_ok,t181816_ok,t181817_ok]
  decide +kernel
def t148480 : CertTree := (.branch false t181810 [(2,t181811),(5,t181812),(7,t181813)])
theorem t148480_ok : checkTreeNode 11 72 11 [3,2,0,7,1,0,9,0,6,4] [] [] t148480 = true := by
  dsimp only [t148480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181810_ok,t181811_ok,t181812_ok,t181813_ok]
  decide +kernel
def t148479 : CertTree := (.branch false t181806 [(3,t181807),(5,t181808),(7,t181809)])
theorem t148479_ok : checkTreeNode 11 72 11 [3,2,7,0,1,0,8,0,6,4] [] [] t148479 = true := by
  dsimp only [t148479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181806_ok,t181807_ok,t181808_ok,t181809_ok]
  decide +kernel
def t109915 : CertTree := (.advance 0 2 t149075)
theorem t109915_ok : checkTreeNode 11 72 10 [4,6,0,0,1,8,7,0,2,3] [] [] t109915 = true := by
  dsimp only [t109915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149075_ok]
  decide +kernel
def t109914 : CertTree := (.advance 0 2 t149074)
theorem t109914_ok : checkTreeNode 11 72 10 [4,6,0,8,1,0,7,0,2,3] [] [] t109914 = true := by
  dsimp only [t109914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149074_ok]
  decide +kernel
def t109913 : CertTree := (.conflictDup 1 3 7 10)
theorem t109913_ok : checkTreeNode 11 72 10 [4,6,8,0,1,0,7,9,2,3] [] [] t109913 = true := by
  decide +kernel
def t109912 : CertTree := (.conflictDup 0 2 4 6)
theorem t109912_ok : checkTreeNode 11 72 10 [4,6,8,0,1,9,7,0,2,3] [] [] t109912 = true := by
  decide +kernel
def t109911 : CertTree := (.conflictDup 0 2 3 5)
theorem t109911_ok : checkTreeNode 11 72 10 [4,6,8,9,1,0,7,0,2,3] [] [] t109911 = true := by
  decide +kernel
def t109910 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109910_ok : checkTreeNode 11 72 10 [4,6,8,0,1,0,7,0,2,3] [9] [] t109910 = true := by
  decide +kernel
def t109909 : CertTree := (.dual 2 [(1,p 0x1ce71618c6),(1,p 0x739c18c6)] [])
theorem t109909_ok : checkTreeNode 11 72 10 [4,6,0,0,1,7,0,9,2,3] [] [] t109909 = true := by
  decide +kernel
def t109908 : CertTree := (.advance 0 2 t149073)
theorem t109908_ok : checkTreeNode 11 72 10 [4,6,0,0,1,7,9,0,2,3] [] [] t109908 = true := by
  dsimp only [t109908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149073_ok]
  decide +kernel
def t109907 : CertTree := (.conflictDup 0 2 3 5)
theorem t109907_ok : checkTreeNode 11 72 10 [4,6,0,9,1,7,0,0,2,3] [] [] t109907 = true := by
  decide +kernel
def t109906 : CertTree := (.advance 0 2 t149072)
theorem t109906_ok : checkTreeNode 11 72 10 [4,6,9,0,1,7,0,0,2,3] [] [] t109906 = true := by
  dsimp only [t109906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149072_ok]
  decide +kernel
def t109905 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109905_ok : checkTreeNode 11 72 10 [4,6,0,0,1,7,0,0,2,3] [9] [] t109905 = true := by
  decide +kernel
def t109904 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t109904_ok : checkTreeNode 11 72 10 [4,6,0,7,1,0,0,9,2,3] [] [] t109904 = true := by
  decide +kernel
def t109903 : CertTree := (.advance 0 2 t149071)
theorem t109903_ok : checkTreeNode 11 72 10 [4,6,0,7,1,0,9,0,2,3] [] [] t109903 = true := by
  dsimp only [t109903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149071_ok]
  decide +kernel
def t109902 : CertTree := (.conflictDup 0 2 4 6)
theorem t109902_ok : checkTreeNode 11 72 10 [4,6,0,7,1,9,0,0,2,3] [] [] t109902 = true := by
  decide +kernel
def t109901 : CertTree := (.dual 11 [(1,p 0xaaa78e62863103186),(1,p 0x5533c73143188)] [])
theorem t109901_ok : checkTreeNode 11 72 10 [4,6,9,7,1,0,0,0,2,3] [] [] t109901 = true := by
  decide +kernel
def t109900 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109900_ok : checkTreeNode 11 72 10 [4,6,0,7,1,0,0,0,2,3] [9] [] t109900 = true := by
  decide +kernel
def t109899 : CertTree := (.conflictDup 0 3 6 8)
theorem t109899_ok : checkTreeNode 11 72 10 [4,6,7,0,1,0,8,9,2,3] [] [] t109899 = true := by
  decide +kernel
def t109898 : CertTree := (.conflictDup 0 3 5 7)
theorem t109898_ok : checkTreeNode 11 72 10 [4,6,7,0,1,9,8,0,2,3] [] [] t109898 = true := by
  decide +kernel
def t109897 : CertTree := (.conflictDup 0 2 3 5)
theorem t109897_ok : checkTreeNode 11 72 10 [4,6,7,9,1,0,8,0,2,3] [] [] t109897 = true := by
  decide +kernel
def t109896 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109896_ok : checkTreeNode 11 72 10 [4,6,7,0,1,0,8,0,2,3] [9] [] t109896 = true := by
  decide +kernel
def t109895 : CertTree := (.advance 0 2 t149070)
theorem t109895_ok : checkTreeNode 11 72 10 [4,6,7,0,1,8,0,0,2,3] [] [] t109895 = true := by
  dsimp only [t109895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149070_ok]
  decide +kernel
def t109141 : CertTree := (.conflictDup 4 6 8 10)
theorem t109141_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,8,7,6,4] [] [] t109141 = true := by
  decide +kernel
def t109140 : CertTree := (.conflictDup 3 5 8 10)
theorem t109140_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,8,7,6,4] [] [] t109140 = true := by
  decide +kernel
def t109139 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t109139_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,8,7,6,4] [] [] t109139 = true := by
  decide +kernel
def t109138 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109138_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,8,7,6,4] [9] [] t109138 = true := by
  decide +kernel
def t109137 : CertTree := (.advance 8 10 t148487)
theorem t109137_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,0,7,6,4] [] [] t109137 = true := by
  dsimp only [t109137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148487_ok]
  decide +kernel
def t109136 : CertTree := (.advance 8 10 t148486)
theorem t109136_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,0,7,6,4] [] [] t109136 = true := by
  dsimp only [t109136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148486_ok]
  decide +kernel
def t109135 : CertTree := (.conflictDup 4 6 8 10)
theorem t109135_ok : checkTreeNode 11 72 10 [3,2,0,0,1,9,7,8,6,4] [] [] t109135 = true := by
  decide +kernel
def t109134 : CertTree := (.conflictDup 3 5 8 10)
theorem t109134_ok : checkTreeNode 11 72 10 [3,2,0,9,1,0,7,8,6,4] [] [] t109134 = true := by
  decide +kernel
def t109133 : CertTree := (.conflictDup 0 3 7 9)
theorem t109133_ok : checkTreeNode 11 72 10 [3,2,9,0,1,0,7,8,6,4] [] [] t109133 = true := by
  decide +kernel
def t109132 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109132_ok : checkTreeNode 11 72 10 [3,2,0,0,1,0,7,8,6,4] [9] [] t109132 = true := by
  decide +kernel
def t109131 : CertTree := (.advance 8 10 t148485)
theorem t109131_ok : checkTreeNode 11 72 10 [3,2,0,0,1,8,7,0,6,4] [] [] t109131 = true := by
  dsimp only [t109131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148485_ok]
  decide +kernel
def t109130 : CertTree := (.advance 8 10 t148484)
theorem t109130_ok : checkTreeNode 11 72 10 [3,2,0,8,1,0,7,0,6,4] [] [] t109130 = true := by
  dsimp only [t109130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148484_ok]
  decide +kernel
def t109129 : CertTree := (.advance 8 10 t148483)
theorem t109129_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,0,9,6,4] [] [] t109129 = true := by
  dsimp only [t109129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148483_ok]
  decide +kernel
def t109128 : CertTree := (.advance 8 10 t148482)
theorem t109128_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,9,0,6,4] [] [] t109128 = true := by
  dsimp only [t109128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148482_ok]
  decide +kernel
def t109127 : CertTree := (.conflictDup 3 5 8 10)
theorem t109127_ok : checkTreeNode 11 72 10 [3,2,0,9,1,7,0,0,6,4] [] [] t109127 = true := by
  decide +kernel
def t109126 : CertTree := (.dual 2 [(1,p 0x44739c2908),(1,p 0x2239ce)] [])
theorem t109126_ok : checkTreeNode 11 72 10 [3,2,9,0,1,7,0,0,6,4] [] [] t109126 = true := by
  decide +kernel
def t109125 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109125_ok : checkTreeNode 11 72 10 [3,2,0,0,1,7,0,0,6,4] [9] [] t109125 = true := by
  decide +kernel
def t109124 : CertTree := (.advance 8 10 t148481)
theorem t109124_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,0,9,6,4] [] [] t109124 = true := by
  dsimp only [t109124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148481_ok]
  decide +kernel
def t109123 : CertTree := (.advance 8 10 t148480)
theorem t109123_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,9,0,6,4] [] [] t109123 = true := by
  dsimp only [t109123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148480_ok]
  decide +kernel
def t109122 : CertTree := (.conflictDup 4 6 8 10)
theorem t109122_ok : checkTreeNode 11 72 10 [3,2,0,7,1,9,0,0,6,4] [] [] t109122 = true := by
  decide +kernel
def t109121 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t109121_ok : checkTreeNode 11 72 10 [3,2,9,7,1,0,0,0,6,4] [] [] t109121 = true := by
  decide +kernel
def t109120 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109120_ok : checkTreeNode 11 72 10 [3,2,0,7,1,0,0,0,6,4] [9] [] t109120 = true := by
  decide +kernel
def t109119 : CertTree := (.advance 8 10 t148479)
theorem t109119_ok : checkTreeNode 11 72 10 [3,2,7,0,1,0,8,0,6,4] [] [] t109119 = true := by
  dsimp only [t109119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148479_ok]
  decide +kernel
def t70309 : CertTree := (.conflictDup 0 2 7 9)
theorem t70309_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,7,8,2,3] [] [] t70309 = true := by
  decide +kernel
def t70308 : CertTree := (.advance 4 6 t109915)
theorem t70308_ok : checkTreeNode 11 72 9 [4,6,0,0,1,8,7,0,2,3] [] [] t70308 = true := by
  dsimp only [t70308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109915_ok]
  decide +kernel
def t70307 : CertTree := (.advance 3 5 t109914)
theorem t70307_ok : checkTreeNode 11 72 9 [4,6,0,8,1,0,7,0,2,3] [] [] t70307 = true := by
  dsimp only [t70307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109914_ok]
  decide +kernel
def t70306 : CertTree := (.branch false t109910 [(3,t109911),(5,t109912),(7,t109913)])
theorem t70306_ok : checkTreeNode 11 72 9 [4,6,8,0,1,0,7,0,2,3] [] [] t70306 = true := by
  dsimp only [t70306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109910_ok,t109911_ok,t109912_ok,t109913_ok]
  decide +kernel
def t70305 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70305_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,7,0,2,3] [8] [] t70305 = true := by
  decide +kernel
def t70304 : CertTree := (.branch false t109905 [(2,t109906),(3,t109907),(6,t109908),(7,t109909)])
theorem t70304_ok : checkTreeNode 11 72 9 [4,6,0,0,1,7,0,0,2,3] [] [] t70304 = true := by
  dsimp only [t70304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109905_ok,t109906_ok,t109907_ok,t109908_ok,t109909_ok]
  decide +kernel
def t70303 : CertTree := (.branch false t109900 [(2,t109901),(5,t109902),(6,t109903),(7,t109904)])
theorem t70303_ok : checkTreeNode 11 72 9 [4,6,0,7,1,0,0,0,2,3] [] [] t70303 = true := by
  dsimp only [t70303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109900_ok,t109901_ok,t109902_ok,t109903_ok,t109904_ok]
  decide +kernel
def t70302 : CertTree := (.conflictDup 1 3 7 10)
theorem t70302_ok : checkTreeNode 11 72 9 [4,6,7,0,1,0,0,8,2,3] [] [] t70302 = true := by
  decide +kernel
def t70301 : CertTree := (.branch false t109896 [(3,t109897),(5,t109898),(7,t109899)])
theorem t70301_ok : checkTreeNode 11 72 9 [4,6,7,0,1,0,8,0,2,3] [] [] t70301 = true := by
  dsimp only [t70301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109896_ok,t109897_ok,t109898_ok,t109899_ok]
  decide +kernel
def t70300 : CertTree := (.advance 4 6 t109895)
theorem t70300_ok : checkTreeNode 11 72 9 [4,6,7,0,1,8,0,0,2,3] [] [] t70300 = true := by
  dsimp only [t70300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109895_ok]
  decide +kernel
def t70299 : CertTree := (.dual 9999 [(1333,p 0xaaa78e62873103186),(667,p 0xa9e318c)] [])
theorem t70299_ok : checkTreeNode 11 72 9 [4,6,7,8,1,0,0,0,2,3] [] [] t70299 = true := by
  decide +kernel
def t70298 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70298_ok : checkTreeNode 11 72 9 [4,6,7,0,1,0,0,0,2,3] [8] [] t70298 = true := by
  decide +kernel
def t69538 : CertTree := (.branch false t109138 [(2,t109139),(3,t109140),(5,t109141)])
theorem t69538_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,8,7,6,4] [] [] t69538 = true := by
  dsimp only [t69538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109138_ok,t109139_ok,t109140_ok,t109141_ok]
  decide +kernel
def t69537 : CertTree := (.advance 4 6 t109137)
theorem t69537_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,0,7,6,4] [] [] t69537 = true := by
  dsimp only [t69537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109137_ok]
  decide +kernel
def t69536 : CertTree := (.advance 3 5 t109136)
theorem t69536_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,0,7,6,4] [] [] t69536 = true := by
  dsimp only [t69536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109136_ok]
  decide +kernel
def t69535 : CertTree := (.conflictDup 1 3 8 10)
theorem t69535_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,0,7,6,4] [] [] t69535 = true := by
  decide +kernel
def t69534 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t69534_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,0,7,6,4] [8] [] t69534 = true := by
  decide +kernel
def t69533 : CertTree := (.branch false t109132 [(2,t109133),(3,t109134),(5,t109135)])
theorem t69533_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,7,8,6,4] [] [] t69533 = true := by
  dsimp only [t69533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109132_ok,t109133_ok,t109134_ok,t109135_ok]
  decide +kernel
def t69532 : CertTree := (.advance 4 6 t109131)
theorem t69532_ok : checkTreeNode 11 72 9 [3,2,0,0,1,8,7,0,6,4] [] [] t69532 = true := by
  dsimp only [t69532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109131_ok]
  decide +kernel
def t69531 : CertTree := (.advance 3 5 t109130)
theorem t69531_ok : checkTreeNode 11 72 9 [3,2,0,8,1,0,7,0,6,4] [] [] t69531 = true := by
  dsimp only [t69531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109130_ok]
  decide +kernel
def t69530 : CertTree := (.conflictDup 1 3 8 10)
theorem t69530_ok : checkTreeNode 11 72 9 [3,2,8,0,1,0,7,0,6,4] [] [] t69530 = true := by
  decide +kernel
def t69529 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69529_ok : checkTreeNode 11 72 9 [3,2,0,0,1,0,7,0,6,4] [8] [] t69529 = true := by
  decide +kernel
def t69528 : CertTree := (.branch false t109125 [(2,t109126),(3,t109127),(6,t109128),(7,t109129)])
theorem t69528_ok : checkTreeNode 11 72 9 [3,2,0,0,1,7,0,0,6,4] [] [] t69528 = true := by
  dsimp only [t69528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109125_ok,t109126_ok,t109127_ok,t109128_ok,t109129_ok]
  decide +kernel
def t69527 : CertTree := (.branch false t109120 [(2,t109121),(5,t109122),(6,t109123),(7,t109124)])
theorem t69527_ok : checkTreeNode 11 72 9 [3,2,0,7,1,0,0,0,6,4] [] [] t69527 = true := by
  dsimp only [t69527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109120_ok,t109121_ok,t109122_ok,t109123_ok,t109124_ok]
  decide +kernel
def t69526 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t69526_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,0,8,6,4] [] [] t69526 = true := by
  decide +kernel
def t69525 : CertTree := (.advance 1 3 t109119)
theorem t69525_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,8,0,6,4] [] [] t69525 = true := by
  dsimp only [t69525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109119_ok]
  decide +kernel
def t69524 : CertTree := (.conflictDup 1 3 4 6)
theorem t69524_ok : checkTreeNode 11 72 9 [3,2,7,0,1,8,0,0,6,4] [] [] t69524 = true := by
  decide +kernel
def t69523 : CertTree := (.conflictDup 1 3 3 5)
theorem t69523_ok : checkTreeNode 11 72 9 [3,2,7,8,1,0,0,0,6,4] [] [] t69523 = true := by
  decide +kernel
def t69522 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t69522_ok : checkTreeNode 11 72 9 [3,2,7,0,1,0,0,0,6,4] [8] [] t69522 = true := by
  decide +kernel
def t38525 : CertTree := (.dual 4 [(1,p 0x1334631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t38525_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,0,7,2,3] [] [] t38525 = true := by
  decide +kernel
def t38524 : CertTree := (.branch false t70305 [(2,t70306),(3,t70307),(5,t70308),(7,t70309)])
theorem t38524_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,7,0,2,3] [] [] t38524 = true := by
  dsimp only [t38524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70305_ok,t70306_ok,t70307_ok,t70308_ok,t70309_ok]
  decide +kernel
def t38523 : CertTree := (.advance 4 6 t70304)
theorem t38523_ok : checkTreeNode 11 72 8 [4,6,0,0,1,7,0,0,2,3] [] [] t38523 = true := by
  dsimp only [t38523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70304_ok]
  decide +kernel
def t38522 : CertTree := (.advance 3 5 t70303)
theorem t38522_ok : checkTreeNode 11 72 8 [4,6,0,7,1,0,0,0,2,3] [] [] t38522 = true := by
  dsimp only [t38522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70303_ok]
  decide +kernel
def t38521 : CertTree := (.branch false t70298 [(3,t70299),(5,t70300),(6,t70301),(7,t70302)])
theorem t38521_ok : checkTreeNode 11 72 8 [4,6,7,0,1,0,0,0,2,3] [] [] t38521 = true := by
  dsimp only [t38521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70298_ok,t70299_ok,t70300_ok,t70301_ok,t70302_ok]
  decide +kernel
def t38520 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38520_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,0,0,2,3] [7] [] t38520 = true := by
  decide +kernel
def t37664 : CertTree := (.branch false t69534 [(2,t69535),(3,t69536),(5,t69537),(6,t69538)])
theorem t37664_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,7,6,4] [] [] t37664 = true := by
  dsimp only [t37664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69534_ok,t69535_ok,t69536_ok,t69537_ok,t69538_ok]
  decide +kernel
def t37663 : CertTree := (.branch false t69529 [(2,t69530),(3,t69531),(5,t69532),(7,t69533)])
theorem t37663_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,7,0,6,4] [] [] t37663 = true := by
  dsimp only [t37663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69529_ok,t69530_ok,t69531_ok,t69532_ok,t69533_ok]
  decide +kernel
def t37662 : CertTree := (.advance 4 6 t69528)
theorem t37662_ok : checkTreeNode 11 72 8 [3,2,0,0,1,7,0,0,6,4] [] [] t37662 = true := by
  dsimp only [t37662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69528_ok]
  decide +kernel
def t37661 : CertTree := (.advance 3 5 t69527)
theorem t37661_ok : checkTreeNode 11 72 8 [3,2,0,7,1,0,0,0,6,4] [] [] t37661 = true := by
  dsimp only [t37661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69527_ok]
  decide +kernel
def t37660 : CertTree := (.branch false t69522 [(3,t69523),(5,t69524),(6,t69525),(7,t69526)])
theorem t37660_ok : checkTreeNode 11 72 8 [3,2,7,0,1,0,0,0,6,4] [] [] t37660 = true := by
  dsimp only [t37660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69522_ok,t69523_ok,t69524_ok,t69525_ok,t69526_ok]
  decide +kernel
def t37659 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37659_ok : checkTreeNode 11 72 8 [3,2,0,0,1,0,0,0,6,4] [7] [] t37659 = true := by
  decide +kernel
def t18482 : CertTree := (.branch false t38520 [(2,t38521),(3,t38522),(5,t38523),(6,t38524),(7,t38525)])
theorem t18482_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,0,0,2,3] [] [] t18482 = true := by
  dsimp only [t18482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38520_ok,t38521_ok,t38522_ok,t38523_ok,t38524_ok,t38525_ok]
  decide +kernel
def t18481 : CertTree := (.dual 30 [(1,p 0x1555520c51e6962882),(2,p 0x155511cc51a5922082),(2,p 0x153cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t18481_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,0,0,2,3] [6] [] t18481 = true := by
  decide +kernel
def t17668 : CertTree := (.branch false t37659 [(2,t37660),(3,t37661),(5,t37662),(6,t37663),(7,t37664)])
theorem t17668_ok : checkTreeNode 11 72 7 [3,2,0,0,1,0,0,0,6,4] [] [] t17668 = true := by
  dsimp only [t17668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37659_ok,t37660_ok,t37661_ok,t37662_ok,t37663_ok,t37664_ok]
  decide +kernel
end Pure11L72
