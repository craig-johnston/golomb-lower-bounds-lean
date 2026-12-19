import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t152739 : CertTree := (.conflictDup 4 6 6 9)
theorem t152739_ok : checkTreeNode 11 72 12 [1,0,2,4,11,9,7,10,3,5] [] [] t152739 = true := by
  decide +kernel
def t152738 : CertTree := (.conflictDup 0 4 7 10)
theorem t152738_ok : checkTreeNode 11 72 12 [1,11,2,4,0,9,7,10,3,5] [] [] t152738 = true := by
  decide +kernel
def t152737 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152737_ok : checkTreeNode 11 72 12 [1,0,2,4,0,9,7,10,3,5] [11] [] t152737 = true := by
  decide +kernel
def t152736 : CertTree := (.conflictDup 4 6 7 10)
theorem t152736_ok : checkTreeNode 11 72 12 [1,0,2,4,11,7,9,10,3,5] [] [] t152736 = true := by
  decide +kernel
def t152735 : CertTree := (.conflictDup 0 4 7 10)
theorem t152735_ok : checkTreeNode 11 72 12 [1,11,2,4,0,7,9,10,3,5] [] [] t152735 = true := by
  decide +kernel
def t152734 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152734_ok : checkTreeNode 11 72 12 [1,0,2,4,0,7,9,10,3,5] [11] [] t152734 = true := by
  decide +kernel
def t114624 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t114624_ok : checkTreeNode 11 72 11 [1,0,2,0,4,7,10,6,3,5] [] [] t114624 = true := by
  decide +kernel
def t114623 : CertTree := (.conflictDup 3 5 7 10)
theorem t114623_ok : checkTreeNode 11 72 11 [1,0,2,10,4,7,0,6,3,5] [] [] t114623 = true := by
  decide +kernel
def t114622 : CertTree := (.conflictDup 0 2 4 6)
theorem t114622_ok : checkTreeNode 11 72 11 [1,10,2,0,4,7,0,6,3,5] [] [] t114622 = true := by
  decide +kernel
def t114621 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114621_ok : checkTreeNode 11 72 11 [1,0,2,0,4,7,0,6,3,5] [10] [] t114621 = true := by
  decide +kernel
def t114620 : CertTree := (.conflictDup 2 5 7 9)
theorem t114620_ok : checkTreeNode 11 72 11 [1,0,2,7,4,0,6,10,3,5] [] [] t114620 = true := by
  decide +kernel
def t114619 : CertTree := (.dual 6 [(1,p 0x152907161882)] [])
theorem t114619_ok : checkTreeNode 11 72 11 [1,0,2,7,4,10,6,0,3,5] [] [] t114619 = true := by
  decide +kernel
def t114618 : CertTree := (.conflictDup 0 2 3 5)
theorem t114618_ok : checkTreeNode 11 72 11 [1,10,2,7,4,0,6,0,3,5] [] [] t114618 = true := by
  decide +kernel
def t114617 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114617_ok : checkTreeNode 11 72 11 [1,0,2,7,4,0,6,0,3,5] [10] [] t114617 = true := by
  decide +kernel
def t114616 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t114616_ok : checkTreeNode 11 72 11 [1,0,2,0,4,7,10,5,3,6] [] [] t114616 = true := by
  decide +kernel
def t114615 : CertTree := (.conflictDup 3 5 7 10)
theorem t114615_ok : checkTreeNode 11 72 11 [1,0,2,10,4,7,0,5,3,6] [] [] t114615 = true := by
  decide +kernel
def t114614 : CertTree := (.conflictDup 0 2 4 6)
theorem t114614_ok : checkTreeNode 11 72 11 [1,10,2,0,4,7,0,5,3,6] [] [] t114614 = true := by
  decide +kernel
def t114613 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114613_ok : checkTreeNode 11 72 11 [1,0,2,0,4,7,0,5,3,6] [10] [] t114613 = true := by
  decide +kernel
def t114612 : CertTree := (.conflictDup 5 7 7 10)
theorem t114612_ok : checkTreeNode 11 72 11 [1,0,2,4,0,10,7,9,3,5] [] [] t114612 = true := by
  decide +kernel
def t114611 : CertTree := (.conflictDup 2 5 6 8)
theorem t114611_ok : checkTreeNode 11 72 11 [1,0,2,4,10,0,7,9,3,5] [] [] t114611 = true := by
  decide +kernel
def t114610 : CertTree := (.conflictDup 0 4 7 10)
theorem t114610_ok : checkTreeNode 11 72 11 [1,10,2,4,0,0,7,9,3,5] [] [] t114610 = true := by
  decide +kernel
def t114609 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t114609_ok : checkTreeNode 11 72 11 [1,0,2,4,0,0,7,9,3,5] [10] [] t114609 = true := by
  decide +kernel
def t114608 : CertTree := (.branch false t152737 [(1,t152738),(4,t152739)])
theorem t114608_ok : checkTreeNode 11 72 11 [1,0,2,4,0,9,7,10,3,5] [] [] t114608 = true := by
  dsimp only [t114608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152737_ok,t152738_ok,t152739_ok]
  decide +kernel
def t114607 : CertTree := (.conflictDup 2 5 5 7)
theorem t114607_ok : checkTreeNode 11 72 11 [1,0,2,4,10,9,7,0,3,5] [] [] t114607 = true := by
  decide +kernel
def t114606 : CertTree := (.conflictDup 1 4 5 7)
theorem t114606_ok : checkTreeNode 11 72 11 [1,10,2,4,0,9,7,0,3,5] [] [] t114606 = true := by
  decide +kernel
def t114605 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114605_ok : checkTreeNode 11 72 11 [1,0,2,4,0,9,7,0,3,5] [10] [] t114605 = true := by
  decide +kernel
def t114604 : CertTree := (.conflictDup 3 5 7 9)
theorem t114604_ok : checkTreeNode 11 72 11 [1,0,2,4,9,0,7,10,3,5] [] [] t114604 = true := by
  decide +kernel
def t114603 : CertTree := (.dual 20 [(1,p 0x2a520e2506162082),(1,p 0x152907162082),(1,p 0x152907122082)] [])
theorem t114603_ok : checkTreeNode 11 72 11 [1,0,2,4,9,10,7,0,3,5] [] [] t114603 = true := by
  decide +kernel
def t114602 : CertTree := (.conflictDup 0 3 3 5)
theorem t114602_ok : checkTreeNode 11 72 11 [1,10,2,4,9,0,7,0,3,5] [] [] t114602 = true := by
  decide +kernel
def t114601 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114601_ok : checkTreeNode 11 72 11 [1,0,2,4,9,0,7,0,3,5] [10] [] t114601 = true := by
  decide +kernel
def t114600 : CertTree := (.conflictDup 5 7 7 10)
theorem t114600_ok : checkTreeNode 11 72 11 [1,0,2,4,0,7,10,9,3,5] [] [] t114600 = true := by
  decide +kernel
def t114599 : CertTree := (.conflictDup 4 6 7 10)
theorem t114599_ok : checkTreeNode 11 72 11 [1,0,2,4,10,7,0,9,3,5] [] [] t114599 = true := by
  decide +kernel
def t114598 : CertTree := (.conflictDup 0 4 7 10)
theorem t114598_ok : checkTreeNode 11 72 11 [1,10,2,4,0,7,0,9,3,5] [] [] t114598 = true := by
  decide +kernel
def t114597 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114597_ok : checkTreeNode 11 72 11 [1,0,2,4,0,7,0,9,3,5] [10] [] t114597 = true := by
  decide +kernel
def t114596 : CertTree := (.branch false t152734 [(1,t152735),(4,t152736)])
theorem t114596_ok : checkTreeNode 11 72 11 [1,0,2,4,0,7,9,10,3,5] [] [] t114596 = true := by
  dsimp only [t114596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152734_ok,t152735_ok,t152736_ok]
  decide +kernel
def t114595 : CertTree := (.conflictDup 2 5 5 7)
theorem t114595_ok : checkTreeNode 11 72 11 [1,0,2,4,10,7,9,0,3,5] [] [] t114595 = true := by
  decide +kernel
def t114594 : CertTree := (.conflictDup 1 4 5 7)
theorem t114594_ok : checkTreeNode 11 72 11 [1,10,2,4,0,7,9,0,3,5] [] [] t114594 = true := by
  decide +kernel
def t114593 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114593_ok : checkTreeNode 11 72 11 [1,0,2,4,0,7,9,0,3,5] [10] [] t114593 = true := by
  decide +kernel
def t75846 : CertTree := (.branch false t114621 [(1,t114622),(3,t114623),(6,t114624)])
theorem t75846_ok : checkTreeNode 11 72 10 [1,0,2,0,4,7,0,6,3,5] [] [] t75846 = true := by
  dsimp only [t75846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114621_ok,t114622_ok,t114623_ok,t114624_ok]
  decide +kernel
def t75845 : CertTree := (.conflictDup 4 7 7 10)
theorem t75845_ok : checkTreeNode 11 72 10 [1,0,2,0,4,7,6,9,3,5] [] [] t75845 = true := by
  decide +kernel
def t75844 : CertTree := (.conflictDup 3 5 5 7)
theorem t75844_ok : checkTreeNode 11 72 10 [1,0,2,9,4,7,6,0,3,5] [] [] t75844 = true := by
  decide +kernel
def t75843 : CertTree := (.conflictDup 1 3 4 6)
theorem t75843_ok : checkTreeNode 11 72 10 [1,9,2,0,4,7,6,0,3,5] [] [] t75843 = true := by
  decide +kernel
def t75842 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75842_ok : checkTreeNode 11 72 10 [1,0,2,0,4,7,6,0,3,5] [9] [] t75842 = true := by
  decide +kernel
def t75841 : CertTree := (.branch false t114617 [(1,t114618),(5,t114619),(7,t114620)])
theorem t75841_ok : checkTreeNode 11 72 10 [1,0,2,7,4,0,6,0,3,5] [] [] t75841 = true := by
  dsimp only [t75841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114617_ok,t114618_ok,t114619_ok,t114620_ok]
  decide +kernel
def t75840 : CertTree := (.conflictDup 4 7 7 10)
theorem t75840_ok : checkTreeNode 11 72 10 [1,0,2,0,4,6,7,9,3,5] [] [] t75840 = true := by
  decide +kernel
def t75839 : CertTree := (.conflictDup 3 5 5 7)
theorem t75839_ok : checkTreeNode 11 72 10 [1,0,2,9,4,6,7,0,3,5] [] [] t75839 = true := by
  decide +kernel
def t75838 : CertTree := (.conflictDup 0 2 4 6)
theorem t75838_ok : checkTreeNode 11 72 10 [1,9,2,0,4,6,7,0,3,5] [] [] t75838 = true := by
  decide +kernel
def t75837 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t75837_ok : checkTreeNode 11 72 10 [1,0,2,0,4,6,7,0,3,5] [9] [] t75837 = true := by
  decide +kernel
def t75836 : CertTree := (.branch false t114613 [(1,t114614),(3,t114615),(6,t114616)])
theorem t75836_ok : checkTreeNode 11 72 10 [1,0,2,0,4,7,0,5,3,6] [] [] t75836 = true := by
  dsimp only [t75836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114613_ok,t114614_ok,t114615_ok,t114616_ok]
  decide +kernel
def t75835 : CertTree := (.branch false t114609 [(1,t114610),(4,t114611),(5,t114612)])
theorem t75835_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,7,9,3,5] [] [] t75835 = true := by
  dsimp only [t75835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114609_ok,t114610_ok,t114611_ok,t114612_ok]
  decide +kernel
def t75834 : CertTree := (.branch false t114605 [(1,t114606),(4,t114607),(7,t114608)])
theorem t75834_ok : checkTreeNode 11 72 10 [1,0,2,4,0,9,7,0,3,5] [] [] t75834 = true := by
  dsimp only [t75834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114605_ok,t114606_ok,t114607_ok,t114608_ok]
  decide +kernel
def t75833 : CertTree := (.branch false t114601 [(1,t114602),(5,t114603),(7,t114604)])
theorem t75833_ok : checkTreeNode 11 72 10 [1,0,2,4,9,0,7,0,3,5] [] [] t75833 = true := by
  dsimp only [t75833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114601_ok,t114602_ok,t114603_ok,t114604_ok]
  decide +kernel
def t75832 : CertTree := (.dual 5 [(1,p 0x990838f2c52902946),(1,p 0x44841c7962948),(1,p 0x318c)] [])
theorem t75832_ok : checkTreeNode 11 72 10 [1,9,2,4,0,0,7,0,3,5] [] [] t75832 = true := by
  decide +kernel
def t75831 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t75831_ok : checkTreeNode 11 72 10 [1,0,2,4,0,0,7,0,3,5] [9] [] t75831 = true := by
  decide +kernel
def t75830 : CertTree := (.branch false t114597 [(1,t114598),(4,t114599),(6,t114600)])
theorem t75830_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,0,9,3,5] [] [] t75830 = true := by
  dsimp only [t75830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114597_ok,t114598_ok,t114599_ok,t114600_ok]
  decide +kernel
def t75829 : CertTree := (.branch false t114593 [(1,t114594),(4,t114595),(7,t114596)])
theorem t75829_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,9,0,3,5] [] [] t75829 = true := by
  dsimp only [t75829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114593_ok,t114594_ok,t114595_ok,t114596_ok]
  decide +kernel
def t75828 : CertTree := (.dual 10002 [(833,p 0xaaa41cc1ce5122082),(834,p 0xaa639cc1ce5122082)] [])
theorem t75828_ok : checkTreeNode 11 72 10 [1,0,2,4,9,7,0,0,3,5] [] [] t75828 = true := by
  decide +kernel
def t75827 : CertTree := (.dual 5 [(1,p 0xaa239cc3462902946),(1,p 0x89e39cc)] [])
theorem t75827_ok : checkTreeNode 11 72 10 [1,9,2,4,0,7,0,0,3,5] [] [] t75827 = true := by
  decide +kernel
def t75826 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t75826_ok : checkTreeNode 11 72 10 [1,0,2,4,0,7,0,0,3,5] [9] [] t75826 = true := by
  decide +kernel
def t42930 : CertTree := (.advance 7 9 t75846)
theorem t42930_ok : checkTreeNode 11 72 9 [1,0,2,0,4,7,0,6,3,5] [] [] t42930 = true := by
  dsimp only [t42930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75846_ok]
  decide +kernel
def t42929 : CertTree := (.branch false t75842 [(1,t75843),(3,t75844),(7,t75845)])
theorem t42929_ok : checkTreeNode 11 72 9 [1,0,2,0,4,7,6,0,3,5] [] [] t42929 = true := by
  dsimp only [t42929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75842_ok,t75843_ok,t75844_ok,t75845_ok]
  decide +kernel
def t42928 : CertTree := (.advance 2 4 t75841)
theorem t42928_ok : checkTreeNode 11 72 9 [1,0,2,7,4,0,6,0,3,5] [] [] t42928 = true := by
  dsimp only [t42928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75841_ok]
  decide +kernel
def t42927 : CertTree := (.branch false t75837 [(1,t75838),(3,t75839),(7,t75840)])
theorem t42927_ok : checkTreeNode 11 72 9 [1,0,2,0,4,6,7,0,3,5] [] [] t42927 = true := by
  dsimp only [t42927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75837_ok,t75838_ok,t75839_ok,t75840_ok]
  decide +kernel
def t42926 : CertTree := (.advance 8 10 t75836)
theorem t42926_ok : checkTreeNode 11 72 9 [1,0,2,0,4,7,0,5,3,6] [] [] t42926 = true := by
  dsimp only [t42926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75836_ok]
  decide +kernel
def t42925 : CertTree := (.conflictDup 4 6 7 9)
theorem t42925_ok : checkTreeNode 11 72 9 [1,0,2,0,4,7,5,8,3,6] [] [] t42925 = true := by
  decide +kernel
def t42924 : CertTree := (.conflictDup 3 5 5 7)
theorem t42924_ok : checkTreeNode 11 72 9 [1,0,2,8,4,7,5,0,3,6] [] [] t42924 = true := by
  decide +kernel
def t42923 : CertTree := (.conflictDup 0 2 8 10)
theorem t42923_ok : checkTreeNode 11 72 9 [1,8,2,0,4,7,5,0,3,6] [] [] t42923 = true := by
  decide +kernel
def t42922 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42922_ok : checkTreeNode 11 72 9 [1,0,2,0,4,7,5,0,3,6] [8] [] t42922 = true := by
  decide +kernel
def t42921 : CertTree := (.conflictDup 5 7 7 9)
theorem t42921_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,6,8,3,7] [] [] t42921 = true := by
  decide +kernel
def t42920 : CertTree := (.conflictDup 2 4 8 10)
theorem t42920_ok : checkTreeNode 11 72 9 [1,0,2,8,4,5,6,0,3,7] [] [] t42920 = true := by
  decide +kernel
def t42919 : CertTree := (.conflictDup 1 3 8 10)
theorem t42919_ok : checkTreeNode 11 72 9 [1,8,2,0,4,5,6,0,3,7] [] [] t42919 = true := by
  decide +kernel
def t42918 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t42918_ok : checkTreeNode 11 72 9 [1,0,2,0,4,5,6,0,3,7] [8] [] t42918 = true := by
  decide +kernel
def t42917 : CertTree := (.branch false t75831 [(1,t75832),(4,t75833),(5,t75834),(7,t75835)])
theorem t42917_ok : checkTreeNode 11 72 9 [1,0,2,4,0,0,7,0,3,5] [] [] t42917 = true := by
  dsimp only [t42917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75831_ok,t75832_ok,t75833_ok,t75834_ok,t75835_ok]
  decide +kernel
def t42916 : CertTree := (.branch false t75826 [(1,t75827),(4,t75828),(6,t75829),(7,t75830)])
theorem t42916_ok : checkTreeNode 11 72 9 [1,0,2,4,0,7,0,0,3,5] [] [] t42916 = true := by
  dsimp only [t42916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75826_ok,t75827_ok,t75828_ok,t75829_ok,t75830_ok]
  decide +kernel
def t20770 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20770_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,7,6,3,5] [] [] t20770 = true := by
  decide +kernel
def t20769 : CertTree := (.advance 8 10 t42930)
theorem t20769_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,0,6,3,5] [] [] t20769 = true := by
  dsimp only [t20769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42930_ok]
  decide +kernel
def t20768 : CertTree := (.conflictDup 2 4 7 9)
theorem t20768_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,0,6,3,5] [] [] t20768 = true := by
  decide +kernel
def t20767 : CertTree := (.conflictDup 0 2 8 10)
theorem t20767_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,0,6,3,5] [] [] t20767 = true := by
  decide +kernel
def t20766 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20766_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,0,6,3,5] [7] [] t20766 = true := by
  decide +kernel
def t20765 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20765_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,6,7,3,5] [] [] t20765 = true := by
  decide +kernel
def t20764 : CertTree := (.advance 8 10 t42929)
theorem t20764_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,6,0,3,5] [] [] t20764 = true := by
  dsimp only [t20764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42929_ok]
  decide +kernel
def t20763 : CertTree := (.advance 8 10 t42928)
theorem t20763_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,6,0,3,5] [] [] t20763 = true := by
  dsimp only [t20763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42928_ok]
  decide +kernel
def t20762 : CertTree := (.conflictDup 0 2 8 10)
theorem t20762_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,6,0,3,5] [] [] t20762 = true := by
  decide +kernel
def t20761 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20761_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,6,0,3,5] [7] [] t20761 = true := by
  decide +kernel
def t20760 : CertTree := (.conflictDup 4 6 7 9)
theorem t20760_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,7,3,5] [] [] t20760 = true := by
  decide +kernel
def t20759 : CertTree := (.advance 8 10 t42927)
theorem t20759_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,7,0,3,5] [] [] t20759 = true := by
  dsimp only [t20759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42927_ok]
  decide +kernel
def t20758 : CertTree := (.dual 10003 [(185,p 0x2aa94730839439c81ce31a3082),(371,p 0x1554a39841ca1ce4162882),(185,p 0x1554939841ca1ce4162882),(926,p 0x54f1ce60e1882)] [])
theorem t20758_ok : checkTreeNode 11 72 8 [1,0,2,7,4,6,0,0,3,5] [] [] t20758 = true := by
  decide +kernel
def t20757 : CertTree := (.conflictDup 0 2 8 10)
theorem t20757_ok : checkTreeNode 11 72 8 [1,7,2,0,4,6,0,0,3,5] [] [] t20757 = true := by
  decide +kernel
def t20756 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t20756_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,0,3,5] [7] [] t20756 = true := by
  decide +kernel
def t20755 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20755_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,7,5,3,6] [] [] t20755 = true := by
  decide +kernel
def t20754 : CertTree := (.advance 7 9 t42926)
theorem t20754_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,0,5,3,6] [] [] t20754 = true := by
  dsimp only [t20754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42926_ok]
  decide +kernel
def t20753 : CertTree := (.conflictDup 2 4 8 10)
theorem t20753_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,0,5,3,6] [] [] t20753 = true := by
  decide +kernel
def t20752 : CertTree := (.conflictDup 1 3 8 10)
theorem t20752_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,0,5,3,6] [] [] t20752 = true := by
  decide +kernel
def t20751 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20751_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,0,5,3,6] [7] [] t20751 = true := by
  decide +kernel
def t20750 : CertTree := (.conflictDup 4 6 8 10)
theorem t20750_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,5,3,7] [] [] t20750 = true := by
  decide +kernel
def t20749 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20749_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,7,5,3,0] [] [] t20749 = true := by
  decide +kernel
def t20748 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t20748_ok : checkTreeNode 11 72 8 [1,0,2,7,4,6,0,5,3,0] [] [] t20748 = true := by
  decide +kernel
def t20747 : CertTree := (.conflictDup 0 2 7 9)
theorem t20747_ok : checkTreeNode 11 72 8 [1,7,2,0,4,6,0,5,3,0] [] [] t20747 = true := by
  decide +kernel
def t20746 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t20746_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,0,5,3,0] [7] [] t20746 = true := by
  decide +kernel
def t20745 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20745_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,5,7,3,6] [] [] t20745 = true := by
  decide +kernel
def t20744 : CertTree := (.branch false t42922 [(1,t42923),(3,t42924),(7,t42925)])
theorem t20744_ok : checkTreeNode 11 72 8 [1,0,2,0,4,7,5,0,3,6] [] [] t20744 = true := by
  dsimp only [t20744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42922_ok,t42923_ok,t42924_ok,t42925_ok]
  decide +kernel
def t20743 : CertTree := (.conflictDup 2 4 8 10)
theorem t20743_ok : checkTreeNode 11 72 8 [1,0,2,7,4,0,5,0,3,6] [] [] t20743 = true := by
  decide +kernel
def t20742 : CertTree := (.conflictDup 1 3 8 10)
theorem t20742_ok : checkTreeNode 11 72 8 [1,7,2,0,4,0,5,0,3,6] [] [] t20742 = true := by
  decide +kernel
def t20741 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t20741_ok : checkTreeNode 11 72 8 [1,0,2,0,4,0,5,0,3,6] [7] [] t20741 = true := by
  decide +kernel
def t20740 : CertTree := (.conflictDup 4 6 8 10)
theorem t20740_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,5,0,3,7] [] [] t20740 = true := by
  decide +kernel
def t20739 : CertTree := (.conflictDup 4 6 7 9)
theorem t20739_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,5,7,3,0] [] [] t20739 = true := by
  decide +kernel
def t20738 : CertTree := (.conflictDup 3 5 5 7)
theorem t20738_ok : checkTreeNode 11 72 8 [1,0,2,7,4,6,5,0,3,0] [] [] t20738 = true := by
  decide +kernel
def t20737 : CertTree := (.conflictDup 0 3 4 6)
theorem t20737_ok : checkTreeNode 11 72 8 [1,7,2,0,4,6,5,0,3,0] [] [] t20737 = true := by
  decide +kernel
def t20736 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20736_ok : checkTreeNode 11 72 8 [1,0,2,0,4,6,5,0,3,0] [7] [] t20736 = true := by
  decide +kernel
def t20735 : CertTree := (.branch false t42918 [(1,t42919),(3,t42920),(7,t42921)])
theorem t20735_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,6,0,3,7] [] [] t20735 = true := by
  dsimp only [t20735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42918_ok,t42919_ok,t42920_ok,t42921_ok]
  decide +kernel
def t20734 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20734_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,6,7,3,0] [] [] t20734 = true := by
  decide +kernel
def t20733 : CertTree := (.conflictDup 3 5 5 7)
theorem t20733_ok : checkTreeNode 11 72 8 [1,0,2,7,4,5,6,0,3,0] [] [] t20733 = true := by
  decide +kernel
def t20732 : CertTree := (.conflictDup 1 3 4 6)
theorem t20732_ok : checkTreeNode 11 72 8 [1,7,2,0,4,5,6,0,3,0] [] [] t20732 = true := by
  decide +kernel
def t20731 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f1883162882),(2,p 0xa94a495290710830d1483122082),(2,p 0x54a524521014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t20731_ok : checkTreeNode 11 72 8 [1,0,2,0,4,5,6,0,3,0] [7] [] t20731 = true := by
  decide +kernel
def t20730 : CertTree := (.dual 6 [(1,p 0x2a89a314818a3122082)] [])
theorem t20730_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,0,7,3,5] [] [] t20730 = true := by
  decide +kernel
def t20729 : CertTree := (.advance 8 10 t42917)
theorem t20729_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,7,0,3,5] [] [] t20729 = true := by
  dsimp only [t20729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42917_ok]
  decide +kernel
def t20728 : CertTree := (.advance 8 10 t42916)
theorem t20728_ok : checkTreeNode 11 72 8 [1,0,2,4,0,7,0,0,3,5] [] [] t20728 = true := by
  dsimp only [t20728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42916_ok]
  decide +kernel
def t20727 : CertTree := (.dual 8 [(1,p 0x5553c7314398818c3162882),(1,p 0x99e318c)] [])
theorem t20727_ok : checkTreeNode 11 72 8 [1,0,2,4,7,0,0,0,3,5] [] [] t20727 = true := by
  decide +kernel
def t20726 : CertTree := (.conflictDup 0 2 8 10)
theorem t20726_ok : checkTreeNode 11 72 8 [1,7,2,4,0,0,0,0,3,5] [] [] t20726 = true := by
  decide +kernel
def t20725 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t20725_ok : checkTreeNode 11 72 8 [1,0,2,4,0,0,0,0,3,5] [7] [] t20725 = true := by
  decide +kernel
def t7595 : CertTree := (.branch false t20766 [(1,t20767),(3,t20768),(5,t20769),(6,t20770)])
theorem t7595_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,6,3,5] [] [] t7595 = true := by
  dsimp only [t7595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20766_ok,t20767_ok,t20768_ok,t20769_ok,t20770_ok]
  decide +kernel
def t7594 : CertTree := (.branch false t20761 [(1,t20762),(3,t20763),(5,t20764),(7,t20765)])
theorem t7594_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,6,0,3,5] [] [] t7594 = true := by
  dsimp only [t7594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20761_ok,t20762_ok,t20763_ok,t20764_ok,t20765_ok]
  decide +kernel
def t7593 : CertTree := (.branch false t20756 [(1,t20757),(3,t20758),(6,t20759),(7,t20760)])
theorem t7593_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,0,0,3,5] [] [] t7593 = true := by
  dsimp only [t7593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20756_ok,t20757_ok,t20758_ok,t20759_ok,t20760_ok]
  decide +kernel
def t7592 : CertTree := (.conflictDup 2 4 8 10)
theorem t7592_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,0,0,3,5] [] [] t7592 = true := by
  decide +kernel
def t7591 : CertTree := (.conflictDup 1 3 8 10)
theorem t7591_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,0,0,3,5] [] [] t7591 = true := by
  decide +kernel
def t7590 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t7590_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,0,3,5] [6] [] t7590 = true := by
  decide +kernel
def t7589 : CertTree := (.branch false t20751 [(1,t20752),(3,t20753),(5,t20754),(6,t20755)])
theorem t7589_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,5,3,6] [] [] t7589 = true := by
  dsimp only [t7589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20751_ok,t20752_ok,t20753_ok,t20754_ok,t20755_ok]
  decide +kernel
def t7588 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7588_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,6,5,3,0] [] [] t7588 = true := by
  decide +kernel
def t7587 : CertTree := (.branch false t20746 [(1,t20747),(3,t20748),(6,t20749),(9,t20750)])
theorem t7587_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,0,5,3,0] [] [] t7587 = true := by
  dsimp only [t7587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20746_ok,t20747_ok,t20748_ok,t20749_ok,t20750_ok]
  decide +kernel
def t7586 : CertTree := (.conflictDup 2 4 7 9)
theorem t7586_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,0,5,3,0] [] [] t7586 = true := by
  decide +kernel
def t7585 : CertTree := (.conflictDup 1 3 7 9)
theorem t7585_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,0,5,3,0] [] [] t7585 = true := by
  decide +kernel
def t7584 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t7584_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,0,5,3,0] [6] [] t7584 = true := by
  decide +kernel
def t7583 : CertTree := (.branch false t20741 [(1,t20742),(3,t20743),(5,t20744),(7,t20745)])
theorem t7583_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,5,0,3,6] [] [] t7583 = true := by
  dsimp only [t7583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20741_ok,t20742_ok,t20743_ok,t20744_ok,t20745_ok]
  decide +kernel
def t7582 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t7582_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,5,6,3,0] [] [] t7582 = true := by
  decide +kernel
def t7581 : CertTree := (.branch false t20736 [(1,t20737),(3,t20738),(7,t20739),(9,t20740)])
theorem t7581_ok : checkTreeNode 11 72 7 [1,0,2,0,4,6,5,0,3,0] [] [] t7581 = true := by
  dsimp only [t7581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20736_ok,t20737_ok,t20738_ok,t20739_ok,t20740_ok]
  decide +kernel
def t7580 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t7580_ok : checkTreeNode 11 72 7 [1,0,2,6,4,0,5,0,3,0] [] [] t7580 = true := by
  decide +kernel
def t7579 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906),(2,p 0x5294)] [])
theorem t7579_ok : checkTreeNode 11 72 7 [1,6,2,0,4,0,5,0,3,0] [] [] t7579 = true := by
  decide +kernel
def t7578 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t7578_ok : checkTreeNode 11 72 7 [1,0,2,0,4,0,5,0,3,0] [6] [] t7578 = true := by
  decide +kernel
def t7577 : CertTree := (.conflictDup 4 6 8 10)
theorem t7577_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,0,0,3,6] [] [] t7577 = true := by
  decide +kernel
def t7576 : CertTree := (.conflictDup 4 6 7 9)
theorem t7576_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,0,6,3,0] [] [] t7576 = true := by
  decide +kernel
def t7575 : CertTree := (.branch false t20731 [(1,t20732),(3,t20733),(7,t20734),(9,t20735)])
theorem t7575_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,6,0,3,0] [] [] t7575 = true := by
  dsimp only [t7575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20731_ok,t20732_ok,t20733_ok,t20734_ok,t20735_ok]
  decide +kernel
def t7574 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t7574_ok : checkTreeNode 11 72 7 [1,0,2,6,4,5,0,0,3,0] [] [] t7574 = true := by
  decide +kernel
def t7573 : CertTree := (.conflictDup 0 3 4 6)
theorem t7573_ok : checkTreeNode 11 72 7 [1,6,2,0,4,5,0,0,3,0] [] [] t7573 = true := by
  decide +kernel
def t7572 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t7572_ok : checkTreeNode 11 72 7 [1,0,2,0,4,5,0,0,3,0] [6] [] t7572 = true := by
  decide +kernel
def t7571 : CertTree := (.branch false t20725 [(1,t20726),(4,t20727),(5,t20728),(6,t20729),(7,t20730)])
theorem t7571_ok : checkTreeNode 11 72 7 [1,0,2,4,0,0,0,0,3,5] [] [] t7571 = true := by
  dsimp only [t7571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20725_ok,t20726_ok,t20727_ok,t20728_ok,t20729_ok,t20730_ok]
  decide +kernel
def t2185 : CertTree := (.branch false t7590 [(1,t7591),(3,t7592),(5,t7593),(6,t7594),(7,t7595)])
theorem t2185_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,0,0,3,5] [] [] t2185 = true := by
  dsimp only [t2185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7590_ok,t7591_ok,t7592_ok,t7593_ok,t7594_ok,t7595_ok]
  decide +kernel
def t2184 : CertTree := (.branch false t7584 [(1,t7585),(3,t7586),(5,t7587),(6,t7588),(9,t7589)])
theorem t2184_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,0,5,3,0] [] [] t2184 = true := by
  dsimp only [t2184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7584_ok,t7585_ok,t7586_ok,t7587_ok,t7588_ok,t7589_ok]
  decide +kernel
def t2183 : CertTree := (.branch false t7578 [(1,t7579),(3,t7580),(5,t7581),(7,t7582),(9,t7583)])
theorem t2183_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,5,0,3,0] [] [] t2183 = true := by
  dsimp only [t2183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7578_ok,t7579_ok,t7580_ok,t7581_ok,t7582_ok,t7583_ok]
  decide +kernel
def t2182 : CertTree := (.branch false t7572 [(1,t7573),(3,t7574),(6,t7575),(7,t7576),(9,t7577)])
theorem t2182_ok : checkTreeNode 11 72 6 [1,0,2,0,4,5,0,0,3,0] [] [] t2182 = true := by
  dsimp only [t2182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7572_ok,t7573_ok,t7574_ok,t7575_ok,t7576_ok,t7577_ok]
  decide +kernel
def t2181 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882)] [])
theorem t2181_ok : checkTreeNode 11 72 6 [1,0,2,5,4,0,0,0,3,0] [] [] t2181 = true := by
  decide +kernel
def t2180 : CertTree := (.dual 9 [(1,p 0x2a52925533c731458a41842082102),(1,p 0xa94a4933cf18c5122106),(1,p 0xa94a4933c63182108),(1,p 0x1529491e318c)] [])
theorem t2180_ok : checkTreeNode 11 72 6 [1,5,2,0,4,0,0,0,3,0] [] [] t2180 = true := by
  decide +kernel
def t2179 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t2179_ok : checkTreeNode 11 72 6 [1,0,2,0,4,0,0,0,3,0] [5] [] t2179 = true := by
  decide +kernel
def t2178 : CertTree := (.advance 2 4 t7571)
theorem t2178_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,0,0,3,5] [] [] t2178 = true := by
  dsimp only [t2178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7571_ok]
  decide +kernel
def t2177 : CertTree := (.dual 10002 [(833,p 0x2a529229482a89e314818a3122082),(834,p 0x2a529229482689a314814a3122082),(416,p 0x5294)] [])
theorem t2177_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,0,5,3,0] [] [] t2177 = true := by
  decide +kernel
def t2176 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t2176_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,5,0,3,0] [] [] t2176 = true := by
  decide +kernel
def t2175 : CertTree := (.dual 10000 [(385,p 0x2a529255524e61e39481ca3162882),(1153,p 0x2a529255320e61a314814a3122082),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t2175_ok : checkTreeNode 11 72 6 [1,0,2,4,0,5,0,0,3,0] [] [] t2175 = true := by
  decide +kernel
def t2174 : CertTree := (.dual 8 [(1,p 0x2a52925553c7314398818c3162882),(1,p 0x1529492239ce)] [])
theorem t2174_ok : checkTreeNode 11 72 6 [1,0,2,4,5,0,0,0,3,0] [] [] t2174 = true := by
  decide +kernel
def t2173 : CertTree := (.conflictDup 0 2 2 4)
theorem t2173_ok : checkTreeNode 11 72 6 [1,5,2,4,0,0,0,0,3,0] [] [] t2173 = true := by
  decide +kernel
def t2172 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394818a3162882),(2,p 0x54a524aaa89e314814a3122082),(2,p 0x2a529254f3cd14a40e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t2172_ok : checkTreeNode 11 72 6 [1,0,2,4,0,0,0,0,3,0] [5] [] t2172 = true := by
  decide +kernel
def t435 : CertTree := (.branch false t2179 [(1,t2180),(3,t2181),(5,t2182),(6,t2183),(7,t2184),(9,t2185)])
theorem t435_ok : checkTreeNode 11 72 5 [1,0,2,0,4,0,0,0,3,0] [] [] t435 = true := by
  dsimp only [t435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2179_ok,t2180_ok,t2181_ok,t2182_ok,t2183_ok,t2184_ok,t2185_ok]
  decide +kernel
def t434 : CertTree := (.branch false t2172 [(1,t2173),(4,t2174),(5,t2175),(6,t2176),(7,t2177),(9,t2178)])
theorem t434_ok : checkTreeNode 11 72 5 [1,0,2,4,0,0,0,0,3,0] [] [] t434 = true := by
  dsimp only [t434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2172_ok,t2173_ok,t2174_ok,t2175_ok,t2176_ok,t2177_ok,t2178_ok]
  decide +kernel
end Pure11L72
