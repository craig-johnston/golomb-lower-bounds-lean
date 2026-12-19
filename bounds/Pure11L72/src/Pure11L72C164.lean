import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230413 : CertTree := (.conflictDup 3 5 5 9)
theorem t230413_ok : checkTreeNode 11 72 19 [1,12,4,18,6,3,11,8,2,5] [] [] t230413 = true := by
  decide +kernel
def t230412 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230412_ok : checkTreeNode 11 72 19 [1,12,4,0,6,3,11,8,2,5] [18] [] t230412 = true := by
  decide +kernel
def t229968 : CertTree := (.branch false t230412 [(3,t230413)])
theorem t229968_ok : checkTreeNode 11 72 18 [1,12,4,0,6,3,11,8,2,5] [] [] t229968 = true := by
  dsimp only [t229968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230412_ok,t230413_ok]
  decide +kernel
def t228908 : CertTree := (.advance 0 3 t229968)
theorem t228908_ok : checkTreeNode 11 72 17 [1,12,4,0,6,3,11,8,2,5] [] [] t228908 = true := by
  dsimp only [t228908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229968_ok]
  decide +kernel
def t226590 : CertTree := (.advance 1 3 t228908)
theorem t226590_ok : checkTreeNode 11 72 16 [1,12,4,0,6,3,11,8,2,5] [] [] t226590 = true := by
  dsimp only [t226590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228908_ok]
  decide +kernel
def t222075 : CertTree := (.advance 7 10 t226590)
theorem t222075_ok : checkTreeNode 11 72 15 [1,12,4,0,6,3,11,8,2,5] [] [] t222075 = true := by
  dsimp only [t222075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226590_ok]
  decide +kernel
def t211507 : CertTree := (.conflictDup 0 3 7 9)
theorem t211507_ok : checkTreeNode 11 72 14 [1,10,4,8,0,3,6,13,2,5] [] [] t211507 = true := by
  decide +kernel
def t211506 : CertTree := (.conflictDup 1 4 4 7)
theorem t211506_ok : checkTreeNode 11 72 14 [1,10,4,8,13,3,6,0,2,5] [] [] t211506 = true := by
  decide +kernel
def t211505 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t211505_ok : checkTreeNode 11 72 14 [1,10,4,8,0,3,6,0,2,5] [13] [] t211505 = true := by
  decide +kernel
def t211504 : CertTree := (.advance 5 7 t222075)
theorem t211504_ok : checkTreeNode 11 72 14 [1,12,4,0,6,3,11,8,2,5] [] [] t211504 = true := by
  dsimp only [t211504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222075_ok]
  decide +kernel
def t211503 : CertTree := (.conflictDup 0 4 7 10)
theorem t211503_ok : checkTreeNode 11 72 14 [1,11,4,5,0,3,7,13,2,6] [] [] t211503 = true := by
  decide +kernel
def t211502 : CertTree := (.conflictDup 0 3 4 6)
theorem t211502_ok : checkTreeNode 11 72 14 [1,11,4,5,13,3,7,0,2,6] [] [] t211502 = true := by
  decide +kernel
def t211501 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t211501_ok : checkTreeNode 11 72 14 [1,11,4,5,0,3,7,0,2,6] [13] [] t211501 = true := by
  decide +kernel
def t190743 : CertTree := (.conflictDup 2 4 7 9)
theorem t190743_ok : checkTreeNode 11 72 13 [1,0,4,10,8,3,6,12,2,5] [] [] t190743 = true := by
  decide +kernel
def t190742 : CertTree := (.conflictDup 0 3 4 7)
theorem t190742_ok : checkTreeNode 11 72 13 [1,12,4,10,8,3,6,0,2,5] [] [] t190742 = true := by
  decide +kernel
def t190741 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t190741_ok : checkTreeNode 11 72 13 [1,0,4,10,8,3,6,0,2,5] [12] [] t190741 = true := by
  decide +kernel
def t190740 : CertTree := (.branch false t211505 [(4,t211506),(7,t211507)])
theorem t190740_ok : checkTreeNode 11 72 13 [1,10,4,8,0,3,6,0,2,5] [] [] t190740 = true := by
  dsimp only [t190740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211505_ok,t211506_ok,t211507_ok]
  decide +kernel
def t190739 : CertTree := (.conflictDup 3 6 6 9)
theorem t190739_ok : checkTreeNode 11 72 13 [1,0,4,12,6,3,11,8,2,5] [] [] t190739 = true := by
  decide +kernel
def t190738 : CertTree := (.advance 0 2 t211504)
theorem t190738_ok : checkTreeNode 11 72 13 [1,12,4,0,6,3,11,8,2,5] [] [] t190738 = true := by
  dsimp only [t190738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211504_ok]
  decide +kernel
def t190737 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t190737_ok : checkTreeNode 11 72 13 [1,0,4,0,6,3,11,8,2,5] [12] [] t190737 = true := by
  decide +kernel
def t190736 : CertTree := (.branch false t211501 [(4,t211502),(7,t211503)])
theorem t190736_ok : checkTreeNode 11 72 13 [1,11,4,5,0,3,7,0,2,6] [] [] t190736 = true := by
  dsimp only [t190736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211501_ok,t211502_ok,t211503_ok]
  decide +kernel
def t161075 : CertTree := (.conflictDup 3 5 6 9)
theorem t161075_ok : checkTreeNode 11 72 12 [1,0,4,10,9,3,11,6,2,5] [] [] t161075 = true := by
  decide +kernel
def t161074 : CertTree := (.conflictDup 0 2 4 6)
theorem t161074_ok : checkTreeNode 11 72 12 [1,11,4,10,9,3,0,6,2,5] [] [] t161074 = true := by
  decide +kernel
def t161073 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t161073_ok : checkTreeNode 11 72 12 [1,0,4,10,9,3,0,6,2,5] [11] [] t161073 = true := by
  decide +kernel
def t161072 : CertTree := (.branch false t190741 [(1,t190742),(7,t190743)])
theorem t161072_ok : checkTreeNode 11 72 12 [1,0,4,10,8,3,6,0,2,5] [] [] t161072 = true := by
  dsimp only [t161072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190741_ok,t190742_ok,t190743_ok]
  decide +kernel
def t161071 : CertTree := (.conflictDup 3 5 7 10)
theorem t161071_ok : checkTreeNode 11 72 12 [1,0,4,8,10,3,6,11,2,5] [] [] t161071 = true := by
  decide +kernel
def t161070 : CertTree := (.conflictDup 0 2 2 4)
theorem t161070_ok : checkTreeNode 11 72 12 [1,11,4,8,10,3,6,0,2,5] [] [] t161070 = true := by
  decide +kernel
def t161069 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161069_ok : checkTreeNode 11 72 12 [1,0,4,8,10,3,6,0,2,5] [11] [] t161069 = true := by
  decide +kernel
def t161068 : CertTree := (.advance 2 4 t190740)
theorem t161068_ok : checkTreeNode 11 72 12 [1,10,4,8,0,3,6,0,2,5] [] [] t161068 = true := by
  dsimp only [t161068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190740_ok]
  decide +kernel
def t161067 : CertTree := (.branch false t190737 [(1,t190738),(3,t190739)])
theorem t161067_ok : checkTreeNode 11 72 12 [1,0,4,0,6,3,11,8,2,5] [] [] t161067 = true := by
  dsimp only [t161067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190737_ok,t190738_ok,t190739_ok]
  decide +kernel
def t161066 : CertTree := (.conflictDup 2 4 7 10)
theorem t161066_ok : checkTreeNode 11 72 12 [1,0,4,11,6,3,0,8,2,5] [] [] t161066 = true := by
  decide +kernel
def t161065 : CertTree := (.conflictDup 1 3 7 10)
theorem t161065_ok : checkTreeNode 11 72 12 [1,11,4,0,6,3,0,8,2,5] [] [] t161065 = true := by
  decide +kernel
def t161064 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t161064_ok : checkTreeNode 11 72 12 [1,0,4,0,6,3,0,8,2,5] [11] [] t161064 = true := by
  decide +kernel
def t161063 : CertTree := (.conflictDup 3 5 5 8)
theorem t161063_ok : checkTreeNode 11 72 12 [1,0,4,10,9,3,11,5,2,6] [] [] t161063 = true := by
  decide +kernel
def t161062 : CertTree := (.conflictDup 0 2 4 6)
theorem t161062_ok : checkTreeNode 11 72 12 [1,11,4,10,9,3,0,5,2,6] [] [] t161062 = true := by
  decide +kernel
def t161061 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t161061_ok : checkTreeNode 11 72 12 [1,0,4,10,9,3,0,5,2,6] [11] [] t161061 = true := by
  decide +kernel
def t161060 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t161060_ok : checkTreeNode 11 72 12 [1,0,4,0,6,3,11,5,2,8] [] [] t161060 = true := by
  decide +kernel
def t161059 : CertTree := (.conflictDup 2 4 7 10)
theorem t161059_ok : checkTreeNode 11 72 12 [1,0,4,11,6,3,0,5,2,8] [] [] t161059 = true := by
  decide +kernel
def t161058 : CertTree := (.conflictDup 1 3 7 10)
theorem t161058_ok : checkTreeNode 11 72 12 [1,11,4,0,6,3,0,5,2,8] [] [] t161058 = true := by
  decide +kernel
def t161057 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t161057_ok : checkTreeNode 11 72 12 [1,0,4,0,6,3,0,5,2,8] [11] [] t161057 = true := by
  decide +kernel
def t161056 : CertTree := (.dual 9218 [(196,p 0x26314814a3122082),(1177,p 0x1e314814a3122082),(196,p 0x1ca50e1882)] [])
theorem t161056_ok : checkTreeNode 11 72 12 [1,0,4,5,0,3,7,11,2,6] [] [] t161056 = true := by
  decide +kernel
def t161055 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t161055_ok : checkTreeNode 11 72 12 [1,0,4,5,11,3,7,0,2,6] [] [] t161055 = true := by
  decide +kernel
def t161054 : CertTree := (.advance 0 2 t190736)
theorem t161054_ok : checkTreeNode 11 72 12 [1,11,4,5,0,3,7,0,2,6] [] [] t161054 = true := by
  dsimp only [t161054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190736_ok]
  decide +kernel
def t161053 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t161053_ok : checkTreeNode 11 72 12 [1,0,4,5,0,3,7,0,2,6] [11] [] t161053 = true := by
  decide +kernel
def t124727 : CertTree := (.conflictDup 5 7 7 10)
theorem t124727_ok : checkTreeNode 11 72 11 [1,0,4,0,9,3,10,6,2,5] [] [] t124727 = true := by
  decide +kernel
def t124726 : CertTree := (.branch false t161073 [(1,t161074),(6,t161075)])
theorem t124726_ok : checkTreeNode 11 72 11 [1,0,4,10,9,3,0,6,2,5] [] [] t124726 = true := by
  dsimp only [t124726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161073_ok,t161074_ok,t161075_ok]
  decide +kernel
def t124725 : CertTree := (.dual 2 [(1,p 0x3c73982108),(1,p 0x2108)] [])
theorem t124725_ok : checkTreeNode 11 72 11 [1,10,4,0,9,3,0,6,2,5] [] [] t124725 = true := by
  decide +kernel
def t124724 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124724_ok : checkTreeNode 11 72 11 [1,0,4,0,9,3,0,6,2,5] [10] [] t124724 = true := by
  decide +kernel
def t124723 : CertTree := (.conflictDup 4 7 7 10)
theorem t124723_ok : checkTreeNode 11 72 11 [1,0,4,0,8,3,6,10,2,5] [] [] t124723 = true := by
  decide +kernel
def t124722 : CertTree := (.advance 4 6 t161072)
theorem t124722_ok : checkTreeNode 11 72 11 [1,0,4,10,8,3,6,0,2,5] [] [] t124722 = true := by
  dsimp only [t124722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161072_ok]
  decide +kernel
def t124721 : CertTree := (.conflictDup 0 2 4 6)
theorem t124721_ok : checkTreeNode 11 72 11 [1,10,4,0,8,3,6,0,2,5] [] [] t124721 = true := by
  decide +kernel
def t124720 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t124720_ok : checkTreeNode 11 72 11 [1,0,4,0,8,3,6,0,2,5] [10] [] t124720 = true := by
  decide +kernel
def t124719 : CertTree := (.conflictDup 2 4 7 9)
theorem t124719_ok : checkTreeNode 11 72 11 [1,0,4,8,0,3,6,10,2,5] [] [] t124719 = true := by
  decide +kernel
def t124718 : CertTree := (.branch false t161069 [(1,t161070),(7,t161071)])
theorem t124718_ok : checkTreeNode 11 72 11 [1,0,4,8,10,3,6,0,2,5] [] [] t124718 = true := by
  dsimp only [t124718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161069_ok,t161070_ok,t161071_ok]
  decide +kernel
def t124717 : CertTree := (.advance 0 2 t161068)
theorem t124717_ok : checkTreeNode 11 72 11 [1,10,4,8,0,3,6,0,2,5] [] [] t124717 = true := by
  dsimp only [t124717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161068_ok]
  decide +kernel
def t124716 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124716_ok : checkTreeNode 11 72 11 [1,0,4,8,0,3,6,0,2,5] [10] [] t124716 = true := by
  decide +kernel
def t124715 : CertTree := (.branch false t161064 [(1,t161065),(3,t161066),(6,t161067)])
theorem t124715_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,0,8,2,5] [] [] t124715 = true := by
  dsimp only [t124715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161064_ok,t161065_ok,t161066_ok,t161067_ok]
  decide +kernel
def t124714 : CertTree := (.conflictDup 4 7 7 10)
theorem t124714_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,8,10,2,5] [] [] t124714 = true := by
  decide +kernel
def t124713 : CertTree := (.dual 9998 [(833,p 0x54a41c520c25051a3082),(417,p 0x25080e1882)] [])
theorem t124713_ok : checkTreeNode 11 72 11 [1,0,4,10,6,3,8,0,2,5] [] [] t124713 = true := by
  decide +kernel
def t124712 : CertTree := (.conflictDup 0 2 5 7)
theorem t124712_ok : checkTreeNode 11 72 11 [1,10,4,0,6,3,8,0,2,5] [] [] t124712 = true := by
  decide +kernel
def t124711 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t124711_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,8,0,2,5] [10] [] t124711 = true := by
  decide +kernel
def t124710 : CertTree := (.conflictDup 3 6 7 10)
theorem t124710_ok : checkTreeNode 11 72 11 [1,0,4,8,6,3,0,10,2,5] [] [] t124710 = true := by
  decide +kernel
def t124709 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051a3082),(715,p 0x25080e1882)] [])
theorem t124709_ok : checkTreeNode 11 72 11 [1,0,4,8,6,3,10,0,2,5] [] [] t124709 = true := by
  decide +kernel
def t124708 : CertTree := (.conflictDup 1 3 3 5)
theorem t124708_ok : checkTreeNode 11 72 11 [1,10,4,8,6,3,0,0,2,5] [] [] t124708 = true := by
  decide +kernel
def t124707 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t124707_ok : checkTreeNode 11 72 11 [1,0,4,8,6,3,0,0,2,5] [10] [] t124707 = true := by
  decide +kernel
def t124706 : CertTree := (.conflictDup 5 7 7 10)
theorem t124706_ok : checkTreeNode 11 72 11 [1,0,4,0,9,3,10,5,2,6] [] [] t124706 = true := by
  decide +kernel
def t124705 : CertTree := (.branch false t161061 [(1,t161062),(6,t161063)])
theorem t124705_ok : checkTreeNode 11 72 11 [1,0,4,10,9,3,0,5,2,6] [] [] t124705 = true := by
  dsimp only [t124705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161061_ok,t161062_ok,t161063_ok]
  decide +kernel
def t124704 : CertTree := (.dual 10000 [(3333,p 0x4473982108),(6667,p 0x2108)] [])
theorem t124704_ok : checkTreeNode 11 72 11 [1,10,4,0,9,3,0,5,2,6] [] [] t124704 = true := by
  decide +kernel
def t124703 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t124703_ok : checkTreeNode 11 72 11 [1,0,4,0,9,3,0,5,2,6] [10] [] t124703 = true := by
  decide +kernel
def t124702 : CertTree := (.branch false t161057 [(1,t161058),(3,t161059),(6,t161060)])
theorem t124702_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,0,5,2,8] [] [] t124702 = true := by
  dsimp only [t124702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161057_ok,t161058_ok,t161059_ok,t161060_ok]
  decide +kernel
def t124701 : CertTree := (.branch false t161053 [(1,t161054),(4,t161055),(7,t161056)])
theorem t124701_ok : checkTreeNode 11 72 11 [1,0,4,5,0,3,7,0,2,6] [] [] t124701 = true := by
  dsimp only [t124701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161053_ok,t161054_ok,t161055_ok,t161056_ok]
  decide +kernel
def t85810 : CertTree := (.dual 10000 [(833,p 0x44d10830e1882),(1667,p 0x3c910830e1882)] [])
theorem t85810_ok : checkTreeNode 11 72 10 [1,0,4,0,0,3,9,6,2,5] [] [] t85810 = true := by
  decide +kernel
def t85809 : CertTree := (.branch false t124724 [(1,t124725),(3,t124726),(6,t124727)])
theorem t85809_ok : checkTreeNode 11 72 10 [1,0,4,0,9,3,0,6,2,5] [] [] t85809 = true := by
  dsimp only [t85809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124724_ok,t124725_ok,t124726_ok,t124727_ok]
  decide +kernel
def t85808 : CertTree := (.conflictDup 2 4 7 10)
theorem t85808_ok : checkTreeNode 11 72 10 [1,0,4,9,0,3,0,6,2,5] [] [] t85808 = true := by
  decide +kernel
def t85807 : CertTree := (.conflictDup 1 3 7 10)
theorem t85807_ok : checkTreeNode 11 72 10 [1,9,4,0,0,3,0,6,2,5] [] [] t85807 = true := by
  decide +kernel
def t85806 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t85806_ok : checkTreeNode 11 72 10 [1,0,4,0,0,3,0,6,2,5] [9] [] t85806 = true := by
  decide +kernel
def t85805 : CertTree := (.branch false t124720 [(1,t124721),(3,t124722),(7,t124723)])
theorem t85805_ok : checkTreeNode 11 72 10 [1,0,4,0,8,3,6,0,2,5] [] [] t85805 = true := by
  dsimp only [t85805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124720_ok,t124721_ok,t124722_ok,t124723_ok]
  decide +kernel
def t85804 : CertTree := (.branch false t124716 [(1,t124717),(4,t124718),(7,t124719)])
theorem t85804_ok : checkTreeNode 11 72 10 [1,0,4,8,0,3,6,0,2,5] [] [] t85804 = true := by
  dsimp only [t85804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124716_ok,t124717_ok,t124718_ok,t124719_ok]
  decide +kernel
def t85803 : CertTree := (.advance 7 9 t124715)
theorem t85803_ok : checkTreeNode 11 72 10 [1,0,4,0,6,3,0,8,2,5] [] [] t85803 = true := by
  dsimp only [t85803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124715_ok]
  decide +kernel
def t85802 : CertTree := (.branch false t124711 [(1,t124712),(3,t124713),(7,t124714)])
theorem t85802_ok : checkTreeNode 11 72 10 [1,0,4,0,6,3,8,0,2,5] [] [] t85802 = true := by
  dsimp only [t85802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124711_ok,t124712_ok,t124713_ok,t124714_ok]
  decide +kernel
def t85801 : CertTree := (.branch false t124707 [(1,t124708),(6,t124709),(7,t124710)])
theorem t85801_ok : checkTreeNode 11 72 10 [1,0,4,8,6,3,0,0,2,5] [] [] t85801 = true := by
  dsimp only [t85801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124707_ok,t124708_ok,t124709_ok,t124710_ok]
  decide +kernel
def t85800 : CertTree := (.conflictDup 5 7 7 9)
theorem t85800_ok : checkTreeNode 11 72 10 [1,0,4,6,0,3,8,9,2,5] [] [] t85800 = true := by
  decide +kernel
def t85799 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t85799_ok : checkTreeNode 11 72 10 [1,0,4,6,9,3,8,0,2,5] [] [] t85799 = true := by
  decide +kernel
def t85798 : CertTree := (.conflictDup 0 2 2 4)
theorem t85798_ok : checkTreeNode 11 72 10 [1,9,4,6,0,3,8,0,2,5] [] [] t85798 = true := by
  decide +kernel
def t85797 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85797_ok : checkTreeNode 11 72 10 [1,0,4,6,0,3,8,0,2,5] [9] [] t85797 = true := by
  decide +kernel
def t85796 : CertTree := (.conflictDup 4 6 7 9)
theorem t85796_ok : checkTreeNode 11 72 10 [1,0,4,6,8,3,0,9,2,5] [] [] t85796 = true := by
  decide +kernel
def t85795 : CertTree := (.dual 10002 [(909,p 0x2a520e2506162882),(455,p 0x152907122082)] [])
theorem t85795_ok : checkTreeNode 11 72 10 [1,0,4,6,8,3,9,0,2,5] [] [] t85795 = true := by
  decide +kernel
def t85794 : CertTree := (.conflictDup 0 3 3 5)
theorem t85794_ok : checkTreeNode 11 72 10 [1,9,4,6,8,3,0,0,2,5] [] [] t85794 = true := by
  decide +kernel
def t85793 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85793_ok : checkTreeNode 11 72 10 [1,0,4,6,8,3,0,0,2,5] [9] [] t85793 = true := by
  decide +kernel
def t85792 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t85792_ok : checkTreeNode 11 72 10 [1,0,4,0,0,3,9,5,2,6] [] [] t85792 = true := by
  decide +kernel
def t85791 : CertTree := (.branch false t124703 [(1,t124704),(3,t124705),(6,t124706)])
theorem t85791_ok : checkTreeNode 11 72 10 [1,0,4,0,9,3,0,5,2,6] [] [] t85791 = true := by
  dsimp only [t85791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124703_ok,t124704_ok,t124705_ok,t124706_ok]
  decide +kernel
def t85790 : CertTree := (.conflictDup 2 4 7 10)
theorem t85790_ok : checkTreeNode 11 72 10 [1,0,4,9,0,3,0,5,2,6] [] [] t85790 = true := by
  decide +kernel
def t85789 : CertTree := (.conflictDup 1 3 7 10)
theorem t85789_ok : checkTreeNode 11 72 10 [1,9,4,0,0,3,0,5,2,6] [] [] t85789 = true := by
  decide +kernel
def t85788 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t85788_ok : checkTreeNode 11 72 10 [1,0,4,0,0,3,0,5,2,6] [9] [] t85788 = true := by
  decide +kernel
def t85787 : CertTree := (.advance 8 10 t124702)
theorem t85787_ok : checkTreeNode 11 72 10 [1,0,4,0,6,3,0,5,2,8] [] [] t85787 = true := by
  dsimp only [t85787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124702_ok]
  decide +kernel
def t85786 : CertTree := (.advance 5 7 t124701)
theorem t85786_ok : checkTreeNode 11 72 10 [1,0,4,5,0,3,7,0,2,6] [] [] t85786 = true := by
  dsimp only [t85786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124701_ok]
  decide +kernel
def t51465 : CertTree := (.branch false t85806 [(1,t85807),(3,t85808),(4,t85809),(6,t85810)])
theorem t51465_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,0,6,2,5] [] [] t51465 = true := by
  dsimp only [t51465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85806_ok,t85807_ok,t85808_ok,t85809_ok,t85810_ok]
  decide +kernel
def t51464 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t51464_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,6,8,2,5] [] [] t51464 = true := by
  decide +kernel
def t51463 : CertTree := (.advance 5 7 t85805)
theorem t51463_ok : checkTreeNode 11 72 9 [1,0,4,0,8,3,6,0,2,5] [] [] t51463 = true := by
  dsimp only [t51463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85805_ok]
  decide +kernel
def t51462 : CertTree := (.advance 5 7 t85804)
theorem t51462_ok : checkTreeNode 11 72 9 [1,0,4,8,0,3,6,0,2,5] [] [] t51462 = true := by
  dsimp only [t51462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85804_ok]
  decide +kernel
def t51461 : CertTree := (.conflictDup 0 2 5 7)
theorem t51461_ok : checkTreeNode 11 72 9 [1,8,4,0,0,3,6,0,2,5] [] [] t51461 = true := by
  decide +kernel
def t51460 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t51460_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,6,0,2,5] [8] [] t51460 = true := by
  decide +kernel
def t51459 : CertTree := (.advance 4 6 t85803)
theorem t51459_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,0,8,2,5] [] [] t51459 = true := by
  dsimp only [t51459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85803_ok]
  decide +kernel
def t51458 : CertTree := (.advance 4 6 t85802)
theorem t51458_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,8,0,2,5] [] [] t51458 = true := by
  dsimp only [t51458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85802_ok]
  decide +kernel
def t51457 : CertTree := (.advance 4 6 t85801)
theorem t51457_ok : checkTreeNode 11 72 9 [1,0,4,8,6,3,0,0,2,5] [] [] t51457 = true := by
  dsimp only [t51457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85801_ok]
  decide +kernel
def t51456 : CertTree := (.conflictDup 0 2 4 6)
theorem t51456_ok : checkTreeNode 11 72 9 [1,8,4,0,6,3,0,0,2,5] [] [] t51456 = true := by
  decide +kernel
def t51455 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t51455_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,0,0,2,5] [8] [] t51455 = true := by
  decide +kernel
def t51454 : CertTree := (.conflictDup 2 4 7 9)
theorem t51454_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,0,8,2,5] [] [] t51454 = true := by
  decide +kernel
def t51453 : CertTree := (.branch false t85797 [(1,t85798),(4,t85799),(7,t85800)])
theorem t51453_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,8,0,2,5] [] [] t51453 = true := by
  dsimp only [t51453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85797_ok,t85798_ok,t85799_ok,t85800_ok]
  decide +kernel
def t51452 : CertTree := (.branch false t85793 [(1,t85794),(6,t85795),(7,t85796)])
theorem t51452_ok : checkTreeNode 11 72 9 [1,0,4,6,8,3,0,0,2,5] [] [] t51452 = true := by
  dsimp only [t51452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85793_ok,t85794_ok,t85795_ok,t85796_ok]
  decide +kernel
def t51451 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t51451_ok : checkTreeNode 11 72 9 [1,8,4,6,0,3,0,0,2,5] [] [] t51451 = true := by
  decide +kernel
def t51450 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51450_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,0,0,2,5] [8] [] t51450 = true := by
  decide +kernel
def t51449 : CertTree := (.branch false t85788 [(1,t85789),(3,t85790),(4,t85791),(6,t85792)])
theorem t51449_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,0,5,2,6] [] [] t51449 = true := by
  dsimp only [t51449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85788_ok,t85789_ok,t85790_ok,t85791_ok,t85792_ok]
  decide +kernel
def t51448 : CertTree := (.advance 4 6 t85787)
theorem t51448_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,0,5,2,8] [] [] t51448 = true := by
  dsimp only [t51448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85787_ok]
  decide +kernel
def t51447 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t51447_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,8,5,2,0] [] [] t51447 = true := by
  decide +kernel
def t51446 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t51446_ok : checkTreeNode 11 72 9 [1,0,4,8,6,3,0,5,2,0] [] [] t51446 = true := by
  decide +kernel
def t51445 : CertTree := (.conflictDup 0 2 4 6)
theorem t51445_ok : checkTreeNode 11 72 9 [1,8,4,0,6,3,0,5,2,0] [] [] t51445 = true := by
  decide +kernel
def t51444 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51444_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,0,5,2,0] [8] [] t51444 = true := by
  decide +kernel
def t51443 : CertTree := (.advance 2 4 t85786)
theorem t51443_ok : checkTreeNode 11 72 9 [1,0,4,5,0,3,7,0,2,6] [] [] t51443 = true := by
  dsimp only [t51443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85786_ok]
  decide +kernel
def t26393 : CertTree := (.advance 7 9 t51465)
theorem t26393_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,0,6,2,5] [] [] t26393 = true := by
  dsimp only [t26393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51465_ok]
  decide +kernel
def t26392 : CertTree := (.branch false t51460 [(1,t51461),(3,t51462),(4,t51463),(7,t51464)])
theorem t26392_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,6,0,2,5] [] [] t26392 = true := by
  dsimp only [t26392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51460_ok,t51461_ok,t51462_ok,t51463_ok,t51464_ok]
  decide +kernel
def t26391 : CertTree := (.branch false t51455 [(1,t51456),(3,t51457),(6,t51458),(7,t51459)])
theorem t26391_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,0,0,2,5] [] [] t26391 = true := by
  dsimp only [t26391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51455_ok,t51456_ok,t51457_ok,t51458_ok,t51459_ok]
  decide +kernel
def t26390 : CertTree := (.branch false t51450 [(1,t51451),(4,t51452),(6,t51453),(7,t51454)])
theorem t26390_ok : checkTreeNode 11 72 8 [1,0,4,6,0,3,0,0,2,5] [] [] t26390 = true := by
  dsimp only [t26390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51450_ok,t51451_ok,t51452_ok,t51453_ok,t51454_ok]
  decide +kernel
def t26389 : CertTree := (.advance 8 10 t51449)
theorem t26389_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,0,5,2,6] [] [] t26389 = true := by
  dsimp only [t26389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51449_ok]
  decide +kernel
def t26388 : CertTree := (.branch false t51444 [(1,t51445),(3,t51446),(6,t51447),(9,t51448)])
theorem t26388_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,0,5,2,0] [] [] t26388 = true := by
  dsimp only [t26388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51444_ok,t51445_ok,t51446_ok,t51447_ok,t51448_ok]
  decide +kernel
def t26387 : CertTree := (.conflictDup 2 4 7 9)
theorem t26387_ok : checkTreeNode 11 72 8 [1,0,4,5,0,3,0,7,2,6] [] [] t26387 = true := by
  decide +kernel
def t26386 : CertTree := (.advance 8 10 t51443)
theorem t26386_ok : checkTreeNode 11 72 8 [1,0,4,5,0,3,7,0,2,6] [] [] t26386 = true := by
  dsimp only [t26386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51443_ok]
  decide +kernel
def t26385 : CertTree := (.dual 10002 [(217,p 0x1554a39841ca1ce4162882),(653,p 0xaaa41cc1ce5122082),(434,p 0xa9e39cc1ce50e1882),(653,p 0x54f1ce60e1882)] [])
theorem t26385_ok : checkTreeNode 11 72 8 [1,0,4,5,7,3,0,0,2,6] [] [] t26385 = true := by
  decide +kernel
def t26384 : CertTree := (.conflictDup 0 2 8 10)
theorem t26384_ok : checkTreeNode 11 72 8 [1,7,4,5,0,3,0,0,2,6] [] [] t26384 = true := by
  decide +kernel
def t26383 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t26383_ok : checkTreeNode 11 72 8 [1,0,4,5,0,3,0,0,2,6] [7] [] t26383 = true := by
  decide +kernel
def t10838 : CertTree := (.advance 8 10 t26393)
theorem t10838_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,6,2,5] [] [] t10838 = true := by
  dsimp only [t10838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26393_ok]
  decide +kernel
def t10837 : CertTree := (.advance 8 10 t26392)
theorem t10837_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,6,0,2,5] [] [] t10837 = true := by
  dsimp only [t10837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26392_ok]
  decide +kernel
def t10836 : CertTree := (.advance 8 10 t26391)
theorem t10836_ok : checkTreeNode 11 72 7 [1,0,4,0,6,3,0,0,2,5] [] [] t10836 = true := by
  dsimp only [t10836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26391_ok]
  decide +kernel
def t10835 : CertTree := (.advance 8 10 t26390)
theorem t10835_ok : checkTreeNode 11 72 7 [1,0,4,6,0,3,0,0,2,5] [] [] t10835 = true := by
  dsimp only [t10835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26390_ok]
  decide +kernel
def t10834 : CertTree := (.conflictDup 0 2 8 10)
theorem t10834_ok : checkTreeNode 11 72 7 [1,6,4,0,0,3,0,0,2,5] [] [] t10834 = true := by
  decide +kernel
def t10833 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t10833_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,0,2,5] [6] [] t10833 = true := by
  decide +kernel
def t10832 : CertTree := (.advance 7 9 t26389)
theorem t10832_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,5,2,6] [] [] t10832 = true := by
  dsimp only [t10832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26389_ok]
  decide +kernel
def t10831 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10831_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,6,5,2,0] [] [] t10831 = true := by
  decide +kernel
def t10830 : CertTree := (.advance 7 9 t26388)
theorem t10830_ok : checkTreeNode 11 72 7 [1,0,4,0,6,3,0,5,2,0] [] [] t10830 = true := by
  dsimp only [t10830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26388_ok]
  decide +kernel
def t10829 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10829_ok : checkTreeNode 11 72 7 [1,0,4,6,0,3,0,5,2,0] [] [] t10829 = true := by
  decide +kernel
def t10828 : CertTree := (.conflictDup 0 2 7 9)
theorem t10828_ok : checkTreeNode 11 72 7 [1,6,4,0,0,3,0,5,2,0] [] [] t10828 = true := by
  decide +kernel
def t10827 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t10827_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,5,2,0] [6] [] t10827 = true := by
  decide +kernel
def t10826 : CertTree := (.conflictDup 5 7 8 10)
theorem t10826_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,5,0,2,6] [] [] t10826 = true := by
  decide +kernel
def t10825 : CertTree := (.conflictDup 5 7 7 9)
theorem t10825_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,5,6,2,0] [] [] t10825 = true := by
  decide +kernel
def t10824 : CertTree := (.dual 9998 [(833,p 0x1529492a520e290614828f1c83162882),(1667,p 0x1529490a1082)] [])
theorem t10824_ok : checkTreeNode 11 72 7 [1,0,4,0,6,3,5,0,2,0] [] [] t10824 = true := by
  decide +kernel
def t10823 : CertTree := (.dual 8 [(1,p 0x1529492a520e25061e394818a3122082),(1,p 0x1529490a1082)] [])
theorem t10823_ok : checkTreeNode 11 72 7 [1,0,4,6,0,3,5,0,2,0] [] [] t10823 = true := by
  decide +kernel
def t10822 : CertTree := (.dual 5001 [(44,p 0x1529492a520e29062678e41862083102),(570,p 0x1529492a4a0e25061e58841842082102),(263,p 0x2a529225081e2108),(1272,p 0x152949162108)] [])
theorem t10822_ok : checkTreeNode 11 72 7 [1,6,4,0,0,3,5,0,2,0] [] [] t10822 = true := by
  decide +kernel
def t10821 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10821_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,5,0,2,0] [6] [] t10821 = true := by
  decide +kernel
def t10820 : CertTree := (.conflictDup 4 6 8 10)
theorem t10820_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,0,0,2,6] [] [] t10820 = true := by
  decide +kernel
def t10819 : CertTree := (.conflictDup 4 6 7 9)
theorem t10819_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,0,6,2,0] [] [] t10819 = true := by
  decide +kernel
def t10818 : CertTree := (.dual 9998 [(833,p 0x1529492a520e290614828f1c83162882),(1667,p 0x1529490a1082)] [])
theorem t10818_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,6,0,2,0] [] [] t10818 = true := by
  decide +kernel
def t10817 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t10817_ok : checkTreeNode 11 72 7 [1,0,4,6,5,3,0,0,2,0] [] [] t10817 = true := by
  decide +kernel
def t10816 : CertTree := (.dual 4 [(1,p 0x2a52924cf1ce6162106),(1,p 0xa94a4933c73982108)] [])
theorem t10816_ok : checkTreeNode 11 72 7 [1,6,4,0,5,3,0,0,2,0] [] [] t10816 = true := by
  decide +kernel
def t10815 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t10815_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,0,0,2,0] [6] [] t10815 = true := by
  decide +kernel
def t10814 : CertTree := (.branch false t26383 [(1,t26384),(4,t26385),(6,t26386),(7,t26387)])
theorem t10814_ok : checkTreeNode 11 72 7 [1,0,4,5,0,3,0,0,2,6] [] [] t10814 = true := by
  dsimp only [t10814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26383_ok,t26384_ok,t26385_ok,t26386_ok,t26387_ok]
  decide +kernel
def t10813 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10813_ok : checkTreeNode 11 72 7 [1,0,4,5,0,3,0,6,2,0] [] [] t10813 = true := by
  decide +kernel
def t10812 : CertTree := (.conflictDup 2 4 5 7)
theorem t10812_ok : checkTreeNode 11 72 7 [1,0,4,5,0,3,6,0,2,0] [] [] t10812 = true := by
  decide +kernel
def t10811 : CertTree := (.conflictDup 2 4 4 6)
theorem t10811_ok : checkTreeNode 11 72 7 [1,0,4,5,6,3,0,0,2,0] [] [] t10811 = true := by
  decide +kernel
def t10810 : CertTree := (.dual 4 [(1,p 0x2a52924cf1ce61a2948),(1,p 0xa94a4933c7398294a)] [])
theorem t10810_ok : checkTreeNode 11 72 7 [1,6,4,5,0,3,0,0,2,0] [] [] t10810 = true := by
  decide +kernel
def t10809 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10809_ok : checkTreeNode 11 72 7 [1,0,4,5,0,3,0,0,2,0] [6] [] t10809 = true := by
  decide +kernel
def t3447 : CertTree := (.branch false t10833 [(1,t10834),(3,t10835),(4,t10836),(6,t10837),(7,t10838)])
theorem t3447_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,0,0,2,5] [] [] t3447 = true := by
  dsimp only [t3447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10833_ok,t10834_ok,t10835_ok,t10836_ok,t10837_ok,t10838_ok]
  decide +kernel
def t3446 : CertTree := (.branch false t10827 [(1,t10828),(3,t10829),(4,t10830),(6,t10831),(9,t10832)])
theorem t3446_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,0,5,2,0] [] [] t3446 = true := by
  dsimp only [t3446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10827_ok,t10828_ok,t10829_ok,t10830_ok,t10831_ok,t10832_ok]
  decide +kernel
def t3445 : CertTree := (.branch false t10821 [(1,t10822),(3,t10823),(4,t10824),(7,t10825),(9,t10826)])
theorem t3445_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,5,0,2,0] [] [] t3445 = true := by
  dsimp only [t3445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10821_ok,t10822_ok,t10823_ok,t10824_ok,t10825_ok,t10826_ok]
  decide +kernel
def t3444 : CertTree := (.branch false t10815 [(1,t10816),(3,t10817),(6,t10818),(7,t10819),(9,t10820)])
theorem t3444_ok : checkTreeNode 11 72 6 [1,0,4,0,5,3,0,0,2,0] [] [] t3444 = true := by
  dsimp only [t3444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10815_ok,t10816_ok,t10817_ok,t10818_ok,t10819_ok,t10820_ok]
  decide +kernel
def t3443 : CertTree := (.branch false t10809 [(1,t10810),(4,t10811),(6,t10812),(7,t10813),(9,t10814)])
theorem t3443_ok : checkTreeNode 11 72 6 [1,0,4,5,0,3,0,0,2,0] [] [] t3443 = true := by
  dsimp only [t3443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10809_ok,t10810_ok,t10811_ok,t10812_ok,t10813_ok,t10814_ok]
  decide +kernel
def t3442 : CertTree := (.dual 2 [(1,p 0xa94a4933c73986922106)] [])
theorem t3442_ok : checkTreeNode 11 72 6 [1,5,4,0,0,3,0,0,2,0] [] [] t3442 = true := by
  decide +kernel
def t3441 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t3441_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,0,0,2,0] [5] [] t3441 = true := by
  decide +kernel
def t760 : CertTree := (.branch false t3441 [(1,t3442),(3,t3443),(4,t3444),(6,t3445),(7,t3446),(9,t3447)])
theorem t760_ok : checkTreeNode 11 72 5 [1,0,4,0,0,3,0,0,2,0] [] [] t760 = true := by
  dsimp only [t760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3441_ok,t3442_ok,t3443_ok,t3444_ok,t3445_ok,t3446_ok,t3447_ok]
  decide +kernel
end Pure11L72
