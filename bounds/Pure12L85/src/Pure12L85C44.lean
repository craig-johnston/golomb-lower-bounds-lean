import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159818 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t159818_ok : checkTreeNode 12 85 13 [1,0,2,7,0,4,6,12,11,5,3] [] [] t159818 = true := by
  decide +kernel
def t159817 : CertTree := (.conflictDup 3 5 8 11)
theorem t159817_ok : checkTreeNode 12 85 13 [1,0,2,7,12,4,6,0,11,5,3] [] [] t159817 = true := by
  decide +kernel
def t159816 : CertTree := (.dual 5 [(1,p 0x26420e21061e3148),(1,p 0x4210)] [])
theorem t159816_ok : checkTreeNode 12 85 13 [1,12,2,7,0,4,6,0,11,5,3] [] [] t159816 = true := by
  decide +kernel
def t159815 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t159815_ok : checkTreeNode 12 85 13 [1,0,2,7,0,4,6,0,11,5,3] [12] [] t159815 = true := by
  decide +kernel
def t159814 : CertTree := (.conflictDup 6 8 8 10)
theorem t159814_ok : checkTreeNode 12 85 13 [1,0,2,7,0,4,6,11,12,5,3] [] [] t159814 = true := by
  decide +kernel
def t159813 : CertTree := (.conflictDup 2 5 5 8)
theorem t159813_ok : checkTreeNode 12 85 13 [1,0,2,7,12,4,6,11,0,5,3] [] [] t159813 = true := by
  decide +kernel
def t159812 : CertTree := (.conflictDup 1 4 5 8)
theorem t159812_ok : checkTreeNode 12 85 13 [1,12,2,7,0,4,6,11,0,5,3] [] [] t159812 = true := by
  decide +kernel
def t159811 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t159811_ok : checkTreeNode 12 85 13 [1,0,2,7,0,4,6,11,0,5,3] [12] [] t159811 = true := by
  decide +kernel
def t121141 : CertTree := (.branch false t159815 [(1,t159816),(4,t159817),(7,t159818)])
theorem t121141_ok : checkTreeNode 12 85 12 [1,0,2,7,0,4,6,0,11,5,3] [] [] t121141 = true := by
  dsimp only [t121141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159815_ok,t159816_ok,t159817_ok,t159818_ok]
  decide +kernel
def t121140 : CertTree := (.branch false t159811 [(1,t159812),(4,t159813),(8,t159814)])
theorem t121140_ok : checkTreeNode 12 85 12 [1,0,2,7,0,4,6,11,0,5,3] [] [] t121140 = true := by
  dsimp only [t121140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159811_ok,t159812_ok,t159813_ok,t159814_ok]
  decide +kernel
def t121139 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t121139_ok : checkTreeNode 12 85 12 [1,0,2,7,11,4,6,0,0,5,3] [] [] t121139 = true := by
  decide +kernel
def t121138 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t121138_ok : checkTreeNode 12 85 12 [1,11,2,7,0,4,6,0,0,5,3] [] [] t121138 = true := by
  decide +kernel
def t121137 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t121137_ok : checkTreeNode 12 85 12 [1,0,2,7,0,4,6,0,0,5,3] [11] [] t121137 = true := by
  decide +kernel
def t83888 : CertTree := (.branch false t121137 [(1,t121138),(4,t121139),(7,t121140),(8,t121141)])
theorem t83888_ok : checkTreeNode 12 85 11 [1,0,2,7,0,4,6,0,0,5,3] [] [] t83888 = true := by
  dsimp only [t83888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121137_ok,t121138_ok,t121139_ok,t121140_ok,t121141_ok]
  decide +kernel
def t47926 : CertTree := (.dual 10001 [(833,p 0x1120e60e728d14830e1882),(625,p 0x1120e60e728b14830e1882),(834,p 0x88e730b14830e1882),(208,p 0x1ce70e1882)] [])
theorem t47926_ok : checkTreeNode 12 85 10 [1,0,2,0,7,4,0,6,9,5,3] [] [] t47926 = true := by
  decide +kernel
def t47925 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2614929120831a3082),(277,p 0xb94940b14830e1882),(834,p 0x25290e1882)] [])
theorem t47925_ok : checkTreeNode 12 85 10 [1,0,2,0,7,4,9,6,0,5,3] [] [] t47925 = true := by
  decide +kernel
def t47924 : CertTree := (.conflictDup 2 4 4 6)
theorem t47924_ok : checkTreeNode 12 85 10 [1,0,2,9,7,4,0,6,0,5,3] [] [] t47924 = true := by
  decide +kernel
def t47923 : CertTree := (.conflictDup 1 3 4 6)
theorem t47923_ok : checkTreeNode 12 85 10 [1,9,2,0,7,4,0,6,0,5,3] [] [] t47923 = true := by
  decide +kernel
def t47922 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47922_ok : checkTreeNode 12 85 10 [1,0,2,0,7,4,0,6,0,5,3] [9] [] t47922 = true := by
  decide +kernel
def t47921 : CertTree := (.advance 5 7 t83888)
theorem t47921_ok : checkTreeNode 12 85 10 [1,0,2,7,0,4,6,0,0,5,3] [] [] t47921 = true := by
  dsimp only [t47921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83888_ok]
  decide +kernel
def t47920 : CertTree := (.dual 10001 [(833,p 0x1120e60e728d14830e1882),(625,p 0x1120e60e728b14830e1882),(834,p 0x88e730b14830e1882),(208,p 0x1ce70e1882)] [])
theorem t47920_ok : checkTreeNode 12 85 10 [1,0,2,0,6,4,0,9,7,5,3] [] [] t47920 = true := by
  decide +kernel
def t47919 : CertTree := (.dual 10006 [(556,p 0x2e5a0e2d0614828f1c831a3082),(277,p 0x990838910830e1882),(834,p 0x10840910830e1882)] [])
theorem t47919_ok : checkTreeNode 12 85 10 [1,0,2,0,6,4,9,0,7,5,3] [] [] t47919 = true := by
  decide +kernel
def t47918 : CertTree := (.conflictDup 3 5 8 11)
theorem t47918_ok : checkTreeNode 12 85 10 [1,0,2,9,6,4,0,0,7,5,3] [] [] t47918 = true := by
  decide +kernel
def t47917 : CertTree := (.conflictDup 0 3 8 10)
theorem t47917_ok : checkTreeNode 12 85 10 [1,9,2,0,6,4,0,0,7,5,3] [] [] t47917 = true := by
  decide +kernel
def t47916 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t47916_ok : checkTreeNode 12 85 10 [1,0,2,0,6,4,0,0,7,5,3] [9] [] t47916 = true := by
  decide +kernel
def t47915 : CertTree := (.dual 10001 [(833,p 0x1120e60e728d14830e1882),(625,p 0x1120e60e728b14830e1882),(834,p 0x88e730b14830e1882),(208,p 0x1ce70e1882)] [])
theorem t47915_ok : checkTreeNode 12 85 10 [1,0,2,0,6,4,0,7,9,5,3] [] [] t47915 = true := by
  decide +kernel
def t47914 : CertTree := (.dual 10004 [(556,p 0x5cb4a05a4e2d2614929120831a3082),(277,p 0xb94940b14830e1882),(834,p 0x25290e1882)] [])
theorem t47914_ok : checkTreeNode 12 85 10 [1,0,2,0,6,4,9,7,0,5,3] [] [] t47914 = true := by
  decide +kernel
def t47913 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t47913_ok : checkTreeNode 12 85 10 [1,0,2,9,6,4,0,7,0,5,3] [] [] t47913 = true := by
  decide +kernel
def t47912 : CertTree := (.conflictDup 0 2 4 6)
theorem t47912_ok : checkTreeNode 12 85 10 [1,9,2,0,6,4,0,7,0,5,3] [] [] t47912 = true := by
  decide +kernel
def t47911 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47911_ok : checkTreeNode 12 85 10 [1,0,2,0,6,4,0,7,0,5,3] [9] [] t47911 = true := by
  decide +kernel
def t24517 : CertTree := (.branch false t47922 [(1,t47923),(3,t47924),(6,t47925),(8,t47926)])
theorem t24517_ok : checkTreeNode 12 85 9 [1,0,2,0,7,4,0,6,0,5,3] [] [] t24517 = true := by
  dsimp only [t24517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47922_ok,t47923_ok,t47924_ok,t47925_ok,t47926_ok]
  decide +kernel
def t24516 : CertTree := (.advance 2 4 t47921)
theorem t24516_ok : checkTreeNode 12 85 9 [1,0,2,7,0,4,6,0,0,5,3] [] [] t24516 = true := by
  dsimp only [t24516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47921_ok]
  decide +kernel
def t24515 : CertTree := (.branch false t47916 [(1,t47917),(3,t47918),(6,t47919),(7,t47920)])
theorem t24515_ok : checkTreeNode 12 85 9 [1,0,2,0,6,4,0,0,7,5,3] [] [] t24515 = true := by
  dsimp only [t24515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47916_ok,t47917_ok,t47918_ok,t47919_ok,t47920_ok]
  decide +kernel
def t24514 : CertTree := (.branch false t47911 [(1,t47912),(3,t47913),(6,t47914),(8,t47915)])
theorem t24514_ok : checkTreeNode 12 85 9 [1,0,2,0,6,4,0,7,0,5,3] [] [] t24514 = true := by
  dsimp only [t24514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47911_ok,t47912_ok,t47913_ok,t47914_ok,t47915_ok]
  decide +kernel
def t24513 : CertTree := (.dual 20 [(4,p 0x1120e60e728d14830e1882),(1,p 0xe1882)] [])
theorem t24513_ok : checkTreeNode 12 85 9 [1,0,2,0,7,4,0,5,8,6,3] [] [] t24513 = true := by
  decide +kernel
def t24512 : CertTree := (.dual 10006 [(179,p 0x5cb4a05a4e2d2614929120831e3882),(357,p 0x2e5a502d2714930f1c83162882),(1071,p 0x16948910830e1882),(179,p 0x14948910830e1882)] [])
theorem t24512_ok : checkTreeNode 12 85 9 [1,0,2,0,7,4,8,5,0,6,3] [] [] t24512 = true := by
  decide +kernel
def t24511 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t24511_ok : checkTreeNode 12 85 9 [1,0,2,8,7,4,0,5,0,6,3] [] [] t24511 = true := by
  decide +kernel
def t24510 : CertTree := (.conflictDup 0 2 9 11)
theorem t24510_ok : checkTreeNode 12 85 9 [1,8,2,0,7,4,0,5,0,6,3] [] [] t24510 = true := by
  decide +kernel
def t24509 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24509_ok : checkTreeNode 12 85 9 [1,0,2,0,7,4,0,5,0,6,3] [8] [] t24509 = true := by
  decide +kernel
def t24508 : CertTree := (.dual 20 [(4,p 0x1120e60e728d14830e1882),(1,p 0xe1882)] [])
theorem t24508_ok : checkTreeNode 12 85 9 [1,0,2,0,5,4,0,8,6,7,3] [] [] t24508 = true := by
  decide +kernel
def t24507 : CertTree := (.dual 10000 [(510,p 0x2e5a0e2d0614828f1c831a3082),(102,p 0x12840d18830e1882),(1021,p 0x12840910830e1882),(102,p 0x10840910830e1882)] [])
theorem t24507_ok : checkTreeNode 12 85 9 [1,0,2,0,5,4,8,0,6,7,3] [] [] t24507 = true := by
  decide +kernel
def t24506 : CertTree := (.conflictDup 2 4 9 11)
theorem t24506_ok : checkTreeNode 12 85 9 [1,0,2,8,5,4,0,0,6,7,3] [] [] t24506 = true := by
  decide +kernel
def t24505 : CertTree := (.conflictDup 1 3 9 11)
theorem t24505_ok : checkTreeNode 12 85 9 [1,8,2,0,5,4,0,0,6,7,3] [] [] t24505 = true := by
  decide +kernel
def t24504 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t24504_ok : checkTreeNode 12 85 9 [1,0,2,0,5,4,0,0,6,7,3] [8] [] t24504 = true := by
  decide +kernel
def t24503 : CertTree := (.dual 20 [(4,p 0x1120e60e728d14830e1882),(1,p 0xe1882)] [])
theorem t24503_ok : checkTreeNode 12 85 9 [1,0,2,0,5,4,0,6,8,7,3] [] [] t24503 = true := by
  decide +kernel
def t24502 : CertTree := (.dual 10006 [(179,p 0x5cb4a05a4e2d2614929120831e3882),(357,p 0x2e5a502d2714930f1c83162882),(1071,p 0x16948910830e1882),(179,p 0x14948910830e1882)] [])
theorem t24502_ok : checkTreeNode 12 85 9 [1,0,2,0,5,4,8,6,0,7,3] [] [] t24502 = true := by
  decide +kernel
def t24501 : CertTree := (.conflictDup 2 4 9 11)
theorem t24501_ok : checkTreeNode 12 85 9 [1,0,2,8,5,4,0,6,0,7,3] [] [] t24501 = true := by
  decide +kernel
def t24500 : CertTree := (.conflictDup 1 3 9 11)
theorem t24500_ok : checkTreeNode 12 85 9 [1,8,2,0,5,4,0,6,0,7,3] [] [] t24500 = true := by
  decide +kernel
def t24499 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t24499_ok : checkTreeNode 12 85 9 [1,0,2,0,5,4,0,6,0,7,3] [8] [] t24499 = true := by
  decide +kernel
def t11817 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11817_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,7,6,5,3] [] [] t11817 = true := by
  decide +kernel
def t11816 : CertTree := (.conflictDup 5 7 8 10)
theorem t11816_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,7,0,6,5,3] [] [] t11816 = true := by
  decide +kernel
def t11815 : CertTree := (.conflictDup 4 6 8 10)
theorem t11815_ok : checkTreeNode 12 85 8 [1,0,2,0,7,4,0,0,6,5,3] [] [] t11815 = true := by
  decide +kernel
def t11814 : CertTree := (.dual 10003 [(455,p 0x5d324e61e394818a3122082),(909,p 0x5d120e61e314818a3122082),(909,p 0x44f1ce60a1082)] [])
theorem t11814_ok : checkTreeNode 12 85 8 [1,0,2,7,0,4,0,0,6,5,3] [] [] t11814 = true := by
  decide +kernel
def t11813 : CertTree := (.conflictDup 0 2 9 11)
theorem t11813_ok : checkTreeNode 12 85 8 [1,7,2,0,0,4,0,0,6,5,3] [] [] t11813 = true := by
  decide +kernel
def t11812 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t11812_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,0,6,5,3] [7] [] t11812 = true := by
  decide +kernel
def t11811 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11811_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,6,7,5,3] [] [] t11811 = true := by
  decide +kernel
def t11810 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11810_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,7,6,0,5,3] [] [] t11810 = true := by
  decide +kernel
def t11809 : CertTree := (.advance 9 11 t24517)
theorem t11809_ok : checkTreeNode 12 85 8 [1,0,2,0,7,4,0,6,0,5,3] [] [] t11809 = true := by
  dsimp only [t11809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24517_ok]
  decide +kernel
def t11808 : CertTree := (.dual 10002 [(1111,p 0xb96941320e61e314818a3122082),(556,p 0xb92941120e61a294814a3122082),(1111,p 0x39ce)] [])
theorem t11808_ok : checkTreeNode 12 85 8 [1,0,2,7,0,4,0,6,0,5,3] [] [] t11808 = true := by
  decide +kernel
def t11807 : CertTree := (.conflictDup 0 2 9 11)
theorem t11807_ok : checkTreeNode 12 85 8 [1,7,2,0,0,4,0,6,0,5,3] [] [] t11807 = true := by
  decide +kernel
def t11806 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11806_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,6,0,5,3] [7] [] t11806 = true := by
  decide +kernel
def t11805 : CertTree := (.dual 10004 [(333,p 0x5cb41c5a0c44f1c83162882),(334,p 0x5cb41c5a0c44f1c83122082),(1333,p 0x421034910830e1882)] [])
theorem t11805_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,6,0,7,5,3] [] [] t11805 = true := by
  decide +kernel
def t11804 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11804_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,6,7,0,5,3] [] [] t11804 = true := by
  decide +kernel
def t11803 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t11803_ok : checkTreeNode 12 85 8 [1,0,2,0,7,4,6,0,0,5,3] [] [] t11803 = true := by
  decide +kernel
def t11802 : CertTree := (.advance 9 11 t24516)
theorem t11802_ok : checkTreeNode 12 85 8 [1,0,2,7,0,4,6,0,0,5,3] [] [] t11802 = true := by
  dsimp only [t11802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24516_ok]
  decide +kernel
def t11801 : CertTree := (.conflictDup 0 2 9 11)
theorem t11801_ok : checkTreeNode 12 85 8 [1,7,2,0,0,4,6,0,0,5,3] [] [] t11801 = true := by
  decide +kernel
def t11800 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t11800_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,6,0,0,5,3] [7] [] t11800 = true := by
  decide +kernel
def t11799 : CertTree := (.advance 9 11 t24515)
theorem t11799_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,0,7,5,3] [] [] t11799 = true := by
  dsimp only [t11799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24515_ok]
  decide +kernel
def t11798 : CertTree := (.advance 9 11 t24514)
theorem t11798_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,7,0,5,3] [] [] t11798 = true := by
  dsimp only [t11798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24514_ok]
  decide +kernel
def t11797 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t11797_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,7,0,0,5,3] [] [] t11797 = true := by
  decide +kernel
def t11796 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t11796_ok : checkTreeNode 12 85 8 [1,0,2,7,6,4,0,0,0,5,3] [] [] t11796 = true := by
  decide +kernel
def t11795 : CertTree := (.conflictDup 0 2 9 11)
theorem t11795_ok : checkTreeNode 12 85 8 [1,7,2,0,6,4,0,0,0,5,3] [] [] t11795 = true := by
  decide +kernel
def t11794 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t11794_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,0,0,5,3] [7] [] t11794 = true := by
  decide +kernel
def t11793 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11793_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,7,5,6,3] [] [] t11793 = true := by
  decide +kernel
def t11792 : CertTree := (.conflictDup 5 7 8 10)
theorem t11792_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,7,0,5,6,3] [] [] t11792 = true := by
  decide +kernel
def t11791 : CertTree := (.conflictDup 4 6 8 10)
theorem t11791_ok : checkTreeNode 12 85 8 [1,0,2,0,7,4,0,0,5,6,3] [] [] t11791 = true := by
  decide +kernel
def t11790 : CertTree := (.conflictDup 2 4 9 11)
theorem t11790_ok : checkTreeNode 12 85 8 [1,0,2,7,0,4,0,0,5,6,3] [] [] t11790 = true := by
  decide +kernel
def t11789 : CertTree := (.conflictDup 1 3 9 11)
theorem t11789_ok : checkTreeNode 12 85 8 [1,7,2,0,0,4,0,0,5,6,3] [] [] t11789 = true := by
  decide +kernel
def t11788 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t11788_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,0,5,6,3] [7] [] t11788 = true := by
  decide +kernel
def t11787 : CertTree := (.conflictDup 5 7 9 11)
theorem t11787_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,6,0,5,7,3] [] [] t11787 = true := by
  decide +kernel
def t11786 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t11786_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,6,7,5,0,3] [] [] t11786 = true := by
  decide +kernel
def t11785 : CertTree := (.dual 10006 [(111,p 0x172d492e5a0e2d0616828f1c831a3082),(445,p 0x172d492e520e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11785_ok : checkTreeNode 12 85 8 [1,0,2,0,7,4,6,0,5,0,3] [] [] t11785 = true := by
  decide +kernel
def t11784 : CertTree := (.dual 10004 [(313,p 0x172d492e4a0e21061e394818a3122082),(937,p 0x172d492e4a0e21061e314814a3122082),(313,p 0x172d4926420e21061e314814a3122082),(312,p 0x1729490a1082)] [])
theorem t11784_ok : checkTreeNode 12 85 8 [1,0,2,7,0,4,6,0,5,0,3] [] [] t11784 = true := by
  decide +kernel
def t11783 : CertTree := (.conflictDup 0 3 5 7)
theorem t11783_ok : checkTreeNode 12 85 8 [1,7,2,0,0,4,6,0,5,0,3] [] [] t11783 = true := by
  decide +kernel
def t11782 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t11782_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,6,0,5,0,3] [7] [] t11782 = true := by
  decide +kernel
def t11781 : CertTree := (.conflictDup 4 6 9 11)
theorem t11781_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,0,5,7,3] [] [] t11781 = true := by
  decide +kernel
def t11780 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t11780_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,7,5,0,3] [] [] t11780 = true := by
  decide +kernel
def t11779 : CertTree := (.dual 10006 [(111,p 0x172d492e5a0e2d0616828f1c831a3082),(445,p 0x172d492e520e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11779_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,7,0,5,0,3] [] [] t11779 = true := by
  decide +kernel
def t11778 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t11778_ok : checkTreeNode 12 85 8 [1,0,2,7,6,4,0,0,5,0,3] [] [] t11778 = true := by
  decide +kernel
def t11777 : CertTree := (.conflictDup 0 3 4 6)
theorem t11777_ok : checkTreeNode 12 85 8 [1,7,2,0,6,4,0,0,5,0,3] [] [] t11777 = true := by
  decide +kernel
def t11776 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t11776_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,0,5,0,3] [7] [] t11776 = true := by
  decide +kernel
def t11775 : CertTree := (.dual 10000 [(357,p 0x2e59cc4cf1c831a3082),(357,p 0x2649cc3cd1883122082),(1072,p 0x1e39cc34910830e1882)] [])
theorem t11775_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,5,7,6,3] [] [] t11775 = true := by
  decide +kernel
def t11774 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11774_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,7,5,0,6,3] [] [] t11774 = true := by
  decide +kernel
def t11773 : CertTree := (.branch false t24509 [(1,t24510),(3,t24511),(6,t24512),(8,t24513)])
theorem t11773_ok : checkTreeNode 12 85 8 [1,0,2,0,7,4,0,5,0,6,3] [] [] t11773 = true := by
  dsimp only [t11773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24509_ok,t24510_ok,t24511_ok,t24512_ok,t24513_ok]
  decide +kernel
def t11772 : CertTree := (.conflictDup 2 4 9 11)
theorem t11772_ok : checkTreeNode 12 85 8 [1,0,2,7,0,4,0,5,0,6,3] [] [] t11772 = true := by
  decide +kernel
def t11771 : CertTree := (.conflictDup 1 3 9 11)
theorem t11771_ok : checkTreeNode 12 85 8 [1,7,2,0,0,4,0,5,0,6,3] [] [] t11771 = true := by
  decide +kernel
def t11770 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t11770_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,0,5,0,6,3] [7] [] t11770 = true := by
  decide +kernel
def t11769 : CertTree := (.conflictDup 4 6 9 11)
theorem t11769_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,5,0,7,3] [] [] t11769 = true := by
  decide +kernel
def t11768 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t11768_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,5,7,0,3] [] [] t11768 = true := by
  decide +kernel
def t11767 : CertTree := (.dual 40 [(1,p 0x175cb4a05a4e2d2614929120831e3882),(2,p 0x5d72d2812938d1483122082),(4,p 0x2e5a5214840e1882)] [])
theorem t11767_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,7,5,0,0,3] [] [] t11767 = true := by
  decide +kernel
def t11766 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t11766_ok : checkTreeNode 12 85 8 [1,0,2,7,6,4,0,5,0,0,3] [] [] t11766 = true := by
  decide +kernel
def t11765 : CertTree := (.conflictDup 0 3 4 6)
theorem t11765_ok : checkTreeNode 12 85 8 [1,7,2,0,6,4,0,5,0,0,3] [] [] t11765 = true := by
  decide +kernel
def t11764 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t11764_ok : checkTreeNode 12 85 8 [1,0,2,0,6,4,0,5,0,0,3] [7] [] t11764 = true := by
  decide +kernel
def t11763 : CertTree := (.dual 10004 [(333,p 0x5cb41c5a0c44f1c83162882),(334,p 0x5cb41c5a0c44f1c83122082),(1333,p 0x421034910830e1882)] [])
theorem t11763_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,5,0,6,7,3] [] [] t11763 = true := by
  decide +kernel
def t11762 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t11762_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,5,7,6,0,3] [] [] t11762 = true := by
  decide +kernel
def t11761 : CertTree := (.dual 10006 [(111,p 0x172d492e5a0e2d0616828f1c831a3082),(445,p 0x172d492e520e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11761_ok : checkTreeNode 12 85 8 [1,0,2,0,7,4,5,0,6,0,3] [] [] t11761 = true := by
  decide +kernel
def t11760 : CertTree := (.conflictDup 2 4 5 7)
theorem t11760_ok : checkTreeNode 12 85 8 [1,0,2,7,0,4,5,0,6,0,3] [] [] t11760 = true := by
  decide +kernel
def t11759 : CertTree := (.conflictDup 1 3 5 7)
theorem t11759_ok : checkTreeNode 12 85 8 [1,7,2,0,0,4,5,0,6,0,3] [] [] t11759 = true := by
  decide +kernel
def t11758 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t11758_ok : checkTreeNode 12 85 8 [1,0,2,0,0,4,5,0,6,0,3] [7] [] t11758 = true := by
  decide +kernel
def t11757 : CertTree := (.branch false t24504 [(1,t24505),(3,t24506),(6,t24507),(7,t24508)])
theorem t11757_ok : checkTreeNode 12 85 8 [1,0,2,0,5,4,0,0,6,7,3] [] [] t11757 = true := by
  dsimp only [t11757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24504_ok,t24505_ok,t24506_ok,t24507_ok,t24508_ok]
  decide +kernel
def t11756 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t11756_ok : checkTreeNode 12 85 8 [1,0,2,0,5,4,0,7,6,0,3] [] [] t11756 = true := by
  decide +kernel
def t11755 : CertTree := (.dual 10006 [(111,p 0x172d492e5a0e2d0616828f1c831a3082),(445,p 0x172d492e520e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11755_ok : checkTreeNode 12 85 8 [1,0,2,0,5,4,7,0,6,0,3] [] [] t11755 = true := by
  decide +kernel
def t11754 : CertTree := (.conflictDup 2 4 4 6)
theorem t11754_ok : checkTreeNode 12 85 8 [1,0,2,7,5,4,0,0,6,0,3] [] [] t11754 = true := by
  decide +kernel
def t11753 : CertTree := (.conflictDup 1 3 4 6)
theorem t11753_ok : checkTreeNode 12 85 8 [1,7,2,0,5,4,0,0,6,0,3] [] [] t11753 = true := by
  decide +kernel
def t11752 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t11752_ok : checkTreeNode 12 85 8 [1,0,2,0,5,4,0,0,6,0,3] [7] [] t11752 = true := by
  decide +kernel
def t11751 : CertTree := (.branch false t24499 [(1,t24500),(3,t24501),(6,t24502),(8,t24503)])
theorem t11751_ok : checkTreeNode 12 85 8 [1,0,2,0,5,4,0,6,0,7,3] [] [] t11751 = true := by
  dsimp only [t11751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24499_ok,t24500_ok,t24501_ok,t24502_ok,t24503_ok]
  decide +kernel
def t11750 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t11750_ok : checkTreeNode 12 85 8 [1,0,2,0,5,4,0,6,7,0,3] [] [] t11750 = true := by
  decide +kernel
def t11749 : CertTree := (.dual 40 [(1,p 0x175cb4a05a4e2d2614929120831e3882),(2,p 0x5d72d2812938d1483122082),(4,p 0x2e5a5214840e1882)] [])
theorem t11749_ok : checkTreeNode 12 85 8 [1,0,2,0,5,4,7,6,0,0,3] [] [] t11749 = true := by
  decide +kernel
def t11748 : CertTree := (.conflictDup 2 4 4 6)
theorem t11748_ok : checkTreeNode 12 85 8 [1,0,2,7,5,4,0,6,0,0,3] [] [] t11748 = true := by
  decide +kernel
def t11747 : CertTree := (.conflictDup 1 3 4 6)
theorem t11747_ok : checkTreeNode 12 85 8 [1,7,2,0,5,4,0,6,0,0,3] [] [] t11747 = true := by
  decide +kernel
def t11746 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t11746_ok : checkTreeNode 12 85 8 [1,0,2,0,5,4,0,6,0,0,3] [7] [] t11746 = true := by
  decide +kernel
def t4841 : CertTree := (.branch false t11812 [(1,t11813),(3,t11814),(4,t11815),(6,t11816),(7,t11817)])
theorem t4841_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,0,6,5,3] [] [] t4841 = true := by
  dsimp only [t4841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11812_ok,t11813_ok,t11814_ok,t11815_ok,t11816_ok,t11817_ok]
  decide +kernel
def t4840 : CertTree := (.branch false t11806 [(1,t11807),(3,t11808),(4,t11809),(6,t11810),(8,t11811)])
theorem t4840_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,6,0,5,3] [] [] t4840 = true := by
  dsimp only [t4840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11806_ok,t11807_ok,t11808_ok,t11809_ok,t11810_ok,t11811_ok]
  decide +kernel
def t4839 : CertTree := (.branch false t11800 [(1,t11801),(3,t11802),(4,t11803),(7,t11804),(8,t11805)])
theorem t4839_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,6,0,0,5,3] [] [] t4839 = true := by
  dsimp only [t4839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11800_ok,t11801_ok,t11802_ok,t11803_ok,t11804_ok,t11805_ok]
  decide +kernel
def t4838 : CertTree := (.branch false t11794 [(1,t11795),(3,t11796),(6,t11797),(7,t11798),(8,t11799)])
theorem t4838_ok : checkTreeNode 12 85 7 [1,0,2,0,6,4,0,0,0,5,3] [] [] t4838 = true := by
  dsimp only [t4838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11794_ok,t11795_ok,t11796_ok,t11797_ok,t11798_ok,t11799_ok]
  decide +kernel
def t4837 : CertTree := (.conflictDup 2 4 9 11)
theorem t4837_ok : checkTreeNode 12 85 7 [1,0,2,6,0,4,0,0,0,5,3] [] [] t4837 = true := by
  decide +kernel
def t4836 : CertTree := (.conflictDup 1 3 9 11)
theorem t4836_ok : checkTreeNode 12 85 7 [1,6,2,0,0,4,0,0,0,5,3] [] [] t4836 = true := by
  decide +kernel
def t4835 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t4835_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,0,0,5,3] [6] [] t4835 = true := by
  decide +kernel
def t4834 : CertTree := (.branch false t11788 [(1,t11789),(3,t11790),(4,t11791),(6,t11792),(7,t11793)])
theorem t4834_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,0,5,6,3] [] [] t4834 = true := by
  dsimp only [t4834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11788_ok,t11789_ok,t11790_ok,t11791_ok,t11792_ok,t11793_ok]
  decide +kernel
def t4833 : CertTree := (.dual 10002 [(280,p 0x2e5a922d482649cc44d1883122082),(1055,p 0x2e5a922d482641cc3cd1483122082),(187,p 0x2e5a922d482641cc3c910830e1882),(310,p 0xb52839ce18a50e1882),(249,p 0xa528294a)] [])
theorem t4833_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,6,5,0,3] [] [] t4833 = true := by
  decide +kernel
def t4832 : CertTree := (.branch false t11782 [(1,t11783),(3,t11784),(4,t11785),(7,t11786),(9,t11787)])
theorem t4832_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,6,0,5,0,3] [] [] t4832 = true := by
  dsimp only [t4832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11782_ok,t11783_ok,t11784_ok,t11785_ok,t11786_ok,t11787_ok]
  decide +kernel
def t4831 : CertTree := (.branch false t11776 [(1,t11777),(3,t11778),(6,t11779),(7,t11780),(9,t11781)])
theorem t4831_ok : checkTreeNode 12 85 7 [1,0,2,0,6,4,0,0,5,0,3] [] [] t4831 = true := by
  dsimp only [t4831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11776_ok,t11777_ok,t11778_ok,t11779_ok,t11780_ok,t11781_ok]
  decide +kernel
def t4830 : CertTree := (.dual 10006 [(26,p 0x2e5a925d72ce62e39481ca31e3082),(25,p 0x2e5a925d72ce62639481ca31e3082),(26,p 0x2e5a925d72ce62639481ca31a3082),(969,p 0x2e5a925d324e61e314818a3122082),(281,p 0x5cb52499e39cc1ca50e1882),(561,p 0x5cb52489e39cc18a50e1882)] [])
theorem t4830_ok : checkTreeNode 12 85 7 [1,0,2,6,0,4,0,0,5,0,3] [] [] t4830 = true := by
  decide +kernel
def t4829 : CertTree := (.dual 10000 [(476,p 0x2e5a925d324e62268c41842082102),(476,p 0x2e5a9255324e61e68c41842082102),(1191,p 0xb96a4933c73986922106),(476,p 0x739c294a)] [])
theorem t4829_ok : checkTreeNode 12 85 7 [1,6,2,0,0,4,0,0,5,0,3] [] [] t4829 = true := by
  decide +kernel
def t4828 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t4828_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,0,5,0,3] [6] [] t4828 = true := by
  decide +kernel
def t4827 : CertTree := (.branch false t11770 [(1,t11771),(3,t11772),(4,t11773),(6,t11774),(8,t11775)])
theorem t4827_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,5,0,6,3] [] [] t4827 = true := by
  dsimp only [t4827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11770_ok,t11771_ok,t11772_ok,t11773_ok,t11774_ok,t11775_ok]
  decide +kernel
def t4826 : CertTree := (.dual 10002 [(280,p 0x2e5a922d482649cc44d1883122082),(1055,p 0x2e5a922d482641cc3cd1483122082),(187,p 0x2e5a922d482641cc3c910830e1882),(310,p 0xb52839ce18a50e1882),(249,p 0xa528294a)] [])
theorem t4826_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,5,6,0,3] [] [] t4826 = true := by
  decide +kernel
def t4825 : CertTree := (.dual 10000 [(588,p 0x2eb96940b49c5a4c44f1c831a2882),(588,p 0x2e5a5234910830e1882),(589,p 0x2e525234910830e1882)] [])
theorem t4825_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,6,5,0,0,3] [] [] t4825 = true := by
  decide +kernel
def t4824 : CertTree := (.branch false t11764 [(1,t11765),(3,t11766),(6,t11767),(8,t11768),(9,t11769)])
theorem t4824_ok : checkTreeNode 12 85 7 [1,0,2,0,6,4,0,5,0,0,3] [] [] t4824 = true := by
  dsimp only [t4824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11764_ok,t11765_ok,t11766_ok,t11767_ok,t11768_ok,t11769_ok]
  decide +kernel
def t4823 : CertTree := (.dual 10000 [(84,p 0x2eb9694172ce622414820a31e3882),(64,p 0x2eb96941320e62239481ca31a3082),(1139,p 0x2eb96941320e61e314814a3122082),(63,p 0x2eb96941120e61e314814a3122082),(190,p 0x1725292241cc18a5122082)] [])
theorem t4823_ok : checkTreeNode 12 85 7 [1,0,2,6,0,4,0,5,0,0,3] [] [] t4823 = true := by
  decide +kernel
def t4822 : CertTree := (.dual 4 [(1,p 0xba64a504473986922106),(1,p 0x2e992940739c6922106)] [])
theorem t4822_ok : checkTreeNode 12 85 7 [1,6,2,0,0,4,0,5,0,0,3] [] [] t4822 = true := by
  decide +kernel
def t4821 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t4821_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,0,5,0,0,3] [6] [] t4821 = true := by
  decide +kernel
def t4820 : CertTree := (.conflictDup 5 7 9 11)
theorem t4820_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,5,0,0,6,3] [] [] t4820 = true := by
  decide +kernel
def t4819 : CertTree := (.branch false t11758 [(1,t11759),(3,t11760),(4,t11761),(7,t11762),(9,t11763)])
theorem t4819_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,5,0,6,0,3] [] [] t4819 = true := by
  dsimp only [t4819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11758_ok,t11759_ok,t11760_ok,t11761_ok,t11762_ok,t11763_ok]
  decide +kernel
def t4818 : CertTree := (.dual 10000 [(588,p 0x2eb96940b49c5a4c44f1c831a2882),(588,p 0x2e5a5234910830e1882),(589,p 0x2e525234910830e1882)] [])
theorem t4818_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,5,6,0,0,3] [] [] t4818 = true := by
  decide +kernel
def t4817 : CertTree := (.dual 10000 [(588,p 0x2ebae5a0e2d0610828f1c831a2882),(588,p 0xbae890838910830e1882),(589,p 0xbaa890838910830e1882)] [])
theorem t4817_ok : checkTreeNode 12 85 7 [1,0,2,0,6,4,5,0,0,0,3] [] [] t4817 = true := by
  decide +kernel
def t4816 : CertTree := (.dual 10003 [(417,p 0x2ebae520e25061e39481ca3122082),(625,p 0x2ebaa4a0e21061e314818a3122082),(625,p 0x175d3210710830d14a4122082)] [])
theorem t4816_ok : checkTreeNode 12 85 7 [1,0,2,6,0,4,5,0,0,0,3] [] [] t4816 = true := by
  decide +kernel
def t4815 : CertTree := (.conflictDup 0 3 5 7)
theorem t4815_ok : checkTreeNode 12 85 7 [1,6,2,0,0,4,5,0,0,0,3] [] [] t4815 = true := by
  decide +kernel
def t4814 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t4814_ok : checkTreeNode 12 85 7 [1,0,2,0,0,4,5,0,0,0,3] [6] [] t4814 = true := by
  decide +kernel
def t4813 : CertTree := (.conflictDup 4 6 9 11)
theorem t4813_ok : checkTreeNode 12 85 7 [1,0,2,0,5,4,0,0,0,6,3] [] [] t4813 = true := by
  decide +kernel
def t4812 : CertTree := (.branch false t11752 [(1,t11753),(3,t11754),(6,t11755),(7,t11756),(9,t11757)])
theorem t4812_ok : checkTreeNode 12 85 7 [1,0,2,0,5,4,0,0,6,0,3] [] [] t4812 = true := by
  dsimp only [t4812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11752_ok,t11753_ok,t11754_ok,t11755_ok,t11756_ok,t11757_ok]
  decide +kernel
def t4811 : CertTree := (.branch false t11746 [(1,t11747),(3,t11748),(6,t11749),(8,t11750),(9,t11751)])
theorem t4811_ok : checkTreeNode 12 85 7 [1,0,2,0,5,4,0,6,0,0,3] [] [] t4811 = true := by
  dsimp only [t4811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11746_ok,t11747_ok,t11748_ok,t11749_ok,t11750_ok,t11751_ok]
  decide +kernel
def t4810 : CertTree := (.dual 10000 [(588,p 0x2ebae5a0e2d0610828f1c831a2882),(588,p 0xbae890838910830e1882),(589,p 0xbaa890838910830e1882)] [])
theorem t4810_ok : checkTreeNode 12 85 7 [1,0,2,0,5,4,6,0,0,0,3] [] [] t4810 = true := by
  decide +kernel
def t4809 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t4809_ok : checkTreeNode 12 85 7 [1,0,2,6,5,4,0,0,0,0,3] [] [] t4809 = true := by
  decide +kernel
def t4808 : CertTree := (.conflictDup 0 3 4 6)
theorem t4808_ok : checkTreeNode 12 85 7 [1,6,2,0,5,4,0,0,0,0,3] [] [] t4808 = true := by
  decide +kernel
def t4807 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t4807_ok : checkTreeNode 12 85 7 [1,0,2,0,5,4,0,0,0,0,3] [6] [] t4807 = true := by
  decide +kernel
def t1701 : CertTree := (.branch false t4835 [(1,t4836),(3,t4837),(4,t4838),(6,t4839),(7,t4840),(8,t4841)])
theorem t1701_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,0,0,0,5,3] [] [] t1701 = true := by
  dsimp only [t1701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4835_ok,t4836_ok,t4837_ok,t4838_ok,t4839_ok,t4840_ok,t4841_ok]
  decide +kernel
def t1700 : CertTree := (.branch false t4828 [(1,t4829),(3,t4830),(4,t4831),(6,t4832),(7,t4833),(9,t4834)])
theorem t1700_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,0,0,5,0,3] [] [] t1700 = true := by
  dsimp only [t1700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4828_ok,t4829_ok,t4830_ok,t4831_ok,t4832_ok,t4833_ok,t4834_ok]
  decide +kernel
def t1699 : CertTree := (.branch false t4821 [(1,t4822),(3,t4823),(4,t4824),(6,t4825),(8,t4826),(9,t4827)])
theorem t1699_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,0,5,0,0,3] [] [] t1699 = true := by
  dsimp only [t1699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4821_ok,t4822_ok,t4823_ok,t4824_ok,t4825_ok,t4826_ok,t4827_ok]
  decide +kernel
def t1698 : CertTree := (.branch false t4814 [(1,t4815),(3,t4816),(4,t4817),(7,t4818),(8,t4819),(9,t4820)])
theorem t1698_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,5,0,0,0,3] [] [] t1698 = true := by
  dsimp only [t1698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4814_ok,t4815_ok,t4816_ok,t4817_ok,t4818_ok,t4819_ok,t4820_ok]
  decide +kernel
def t1697 : CertTree := (.branch false t4807 [(1,t4808),(3,t4809),(6,t4810),(7,t4811),(8,t4812),(9,t4813)])
theorem t1697_ok : checkTreeNode 12 85 6 [1,0,2,0,5,4,0,0,0,0,3] [] [] t1697 = true := by
  dsimp only [t1697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4807_ok,t4808_ok,t4809_ok,t4810_ok,t4811_ok,t4812_ok,t4813_ok]
  decide +kernel
def t1696 : CertTree := (.dual 10001 [(60,p 0x5d75d320e61e39481ca3162882),(181,p 0x5d75d320e61e39481ca3122082),(964,p 0x5d75d320e61e314814a3122082),(60,p 0x5d755320e61e314814a3122082),(181,p 0x5d74d120e61e314814a3122082),(120,p 0x2eba288e730d14a4122082),(121,p 0xba68a239cc14a50e1882)] [])
theorem t1696_ok : checkTreeNode 12 85 6 [1,0,2,5,0,4,0,0,0,0,3] [] [] t1696 = true := by
  decide +kernel
def t1695 : CertTree := (.dual 2 [(1,p 0x174d13c73986922106),(1,p 0x264210)] [])
theorem t1695_ok : checkTreeNode 12 85 6 [1,5,2,0,0,4,0,0,0,0,3] [] [] t1695 = true := by
  decide +kernel
def t1694 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t1694_ok : checkTreeNode 12 85 6 [1,0,2,0,0,4,0,0,0,0,3] [5] [] t1694 = true := by
  decide +kernel
def t439 : CertTree := (.branch false t1694 [(1,t1695),(3,t1696),(4,t1697),(6,t1698),(7,t1699),(8,t1700),(9,t1701)])
theorem t439_ok : checkTreeNode 12 85 5 [1,0,2,0,0,4,0,0,0,0,3] [] [] t439 = true := by
  dsimp only [t439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1694_ok,t1695_ok,t1696_ok,t1697_ok,t1698_ok,t1699_ok,t1700_ok,t1701_ok]
  decide +kernel
end Pure12L85
