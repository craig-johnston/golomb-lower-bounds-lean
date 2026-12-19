import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t93470 : CertTree := (.conflictDup 2 4 7 9)
theorem t93470_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,0,10,6,2,3] [] [] t93470 = true := by
  decide +kernel
def t93469 : CertTree := (.dual 16 [(1,p 0x2e5a0e29061e394818a3122082),(3,p 0x421018a50a1082),(2,p 0x421014a50a1082)] [])
theorem t93469_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,10,0,6,2,3] [] [] t93469 = true := by
  decide +kernel
def t93468 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t93468_ok : checkTreeNode 12 85 11 [1,0,9,7,10,4,0,0,6,2,3] [] [] t93468 = true := by
  decide +kernel
def t93467 : CertTree := (.conflictDup 0 2 8 11)
theorem t93467_ok : checkTreeNode 12 85 11 [1,10,9,7,0,4,0,0,6,2,3] [] [] t93467 = true := by
  decide +kernel
def t93466 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t93466_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,0,0,6,2,3] [10] [] t93466 = true := by
  decide +kernel
def t93465 : CertTree := (.conflictDup 2 4 7 9)
theorem t93465_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,0,10,6,2,3] [] [] t93465 = true := by
  decide +kernel
def t93464 : CertTree := (.dual 16 [(1,p 0x2e5a0e29061e394818a3122082),(3,p 0x421018a50a1082),(2,p 0x421014a50a1082)] [])
theorem t93464_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,10,0,6,2,3] [] [] t93464 = true := by
  decide +kernel
def t93463 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t93463_ok : checkTreeNode 12 85 11 [1,0,7,9,10,4,0,0,6,2,3] [] [] t93463 = true := by
  decide +kernel
def t93462 : CertTree := (.conflictDup 0 2 8 11)
theorem t93462_ok : checkTreeNode 12 85 11 [1,10,7,9,0,4,0,0,6,2,3] [] [] t93462 = true := by
  decide +kernel
def t93461 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t93461_ok : checkTreeNode 12 85 11 [1,0,7,9,0,4,0,0,6,2,3] [10] [] t93461 = true := by
  decide +kernel
def t56817 : CertTree := (.dual 10000 [(833,p 0x2239cc34629048e1882),(834,p 0x2239cc34529048e1882),(833,p 0x2239cc34529048a1082),(833,p 0x2239cc2c529048a1082)] [])
theorem t56817_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,0,9,6,2,3] [] [] t56817 = true := by
  decide +kernel
def t56816 : CertTree := (.dual 10005 [(556,p 0x5cb41c5a0c3c72906922082),(1111,p 0x10840629448a1082),(1111,p 0x10840629438a1082),(1111,p 0x10840529438a1082)] [])
theorem t56816_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,9,0,6,2,3] [] [] t56816 = true := by
  decide +kernel
def t56815 : CertTree := (.dual 4 [(1,p 0x153c739848a1082),(1,p 0x113c739838a1082)] [])
theorem t56815_ok : checkTreeNode 12 85 10 [1,0,0,7,9,4,0,0,6,2,3] [] [] t56815 = true := by
  decide +kernel
def t56814 : CertTree := (.branch false t93466 [(1,t93467),(4,t93468),(6,t93469),(7,t93470)])
theorem t56814_ok : checkTreeNode 12 85 10 [1,0,9,7,0,4,0,0,6,2,3] [] [] t56814 = true := by
  dsimp only [t56814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93466_ok,t93467_ok,t93468_ok,t93469_ok,t93470_ok]
  decide +kernel
def t56813 : CertTree := (.dual 1 [(1,p 0x88e738529418c6)] [])
theorem t56813_ok : checkTreeNode 12 85 10 [1,9,0,7,0,4,0,0,6,2,3] [] [] t56813 = true := by
  decide +kernel
def t56812 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t56812_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,0,0,6,2,3] [9] [] t56812 = true := by
  decide +kernel
def t56811 : CertTree := (.dual 16 [(1,p 0x2241cc34d10830e1882),(1,p 0x2241cc34b10830e1882),(1,p 0x2239cc34b10830e1882),(1,p 0x2239cc34b10830a1082),(1,p 0x1e39cc34b10830a1082)] [])
theorem t56811_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,0,9,6,2,3] [] [] t56811 = true := by
  decide +kernel
def t56810 : CertTree := (.dual 10005 [(556,p 0x5cb41c5a0c3cf1883122082),(1666,p 0x421034910830a1082),(556,p 0x10840d10840a1082),(1111,p 0x10840b10840a1082)] [])
theorem t56810_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,9,0,6,2,3] [] [] t56810 = true := by
  decide +kernel
def t56809 : CertTree := (.dual 10001 [(1667,p 0x5d11ce60e728d14830e1882),(1666,p 0x89e39cc10840a1082)] [])
theorem t56809_ok : checkTreeNode 12 85 10 [1,0,7,0,9,4,0,0,6,2,3] [] [] t56809 = true := by
  decide +kernel
def t56808 : CertTree := (.branch false t93461 [(1,t93462),(4,t93463),(6,t93464),(7,t93465)])
theorem t56808_ok : checkTreeNode 12 85 10 [1,0,7,9,0,4,0,0,6,2,3] [] [] t56808 = true := by
  dsimp only [t56808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93461_ok,t93462_ok,t93463_ok,t93464_ok,t93465_ok]
  decide +kernel
def t56807 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t56807_ok : checkTreeNode 12 85 10 [1,9,7,0,0,4,0,0,6,2,3] [] [] t56807 = true := by
  decide +kernel
def t56806 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t56806_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,0,0,6,2,3] [9] [] t56806 = true := by
  decide +kernel
def t30371 : CertTree := (.branch false t56812 [(1,t56813),(2,t56814),(4,t56815),(6,t56816),(7,t56817)])
theorem t30371_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,0,0,6,2,3] [] [] t30371 = true := by
  dsimp only [t30371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56812_ok,t56813_ok,t56814_ok,t56815_ok,t56816_ok,t56817_ok]
  decide +kernel
def t30370 : CertTree := (.branch false t56806 [(1,t56807),(3,t56808),(4,t56809),(6,t56810),(7,t56811)])
theorem t30370_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,0,0,6,2,3] [] [] t30370 = true := by
  dsimp only [t30370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56806_ok,t56807_ok,t56808_ok,t56809_ok,t56810_ok,t56811_ok]
  decide +kernel
def t15334 : CertTree := (.dual 10001 [(234,p 0x5cb39879e6922082),(351,p 0x54739879a5922082),(351,p 0x4c739879a58e1882),(204,p 0x4c739879a48e1882),(410,p 0x3c739869648e1882),(146,p 0x3c739869648a1082),(29,p 0x3c739869638a1082),(1140,p 0x739c59238a1082)] [])
theorem t15334_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,0,7,6,2,3] [] [] t15334 = true := by
  decide +kernel
def t15333 : CertTree := (.conflictDup 5 7 8 11)
theorem t15333_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,7,0,6,2,3] [] [] t15333 = true := by
  decide +kernel
def t15332 : CertTree := (.conflictDup 4 6 8 11)
theorem t15332_ok : checkTreeNode 12 85 8 [1,0,0,0,7,4,0,0,6,2,3] [] [] t15332 = true := by
  decide +kernel
def t15331 : CertTree := (.advance 8 10 t30371)
theorem t15331_ok : checkTreeNode 12 85 8 [1,0,0,7,0,4,0,0,6,2,3] [] [] t15331 = true := by
  dsimp only [t15331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30371_ok]
  decide +kernel
def t15330 : CertTree := (.advance 8 10 t30370)
theorem t15330_ok : checkTreeNode 12 85 8 [1,0,7,0,0,4,0,0,6,2,3] [] [] t15330 = true := by
  dsimp only [t15330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30370_ok]
  decide +kernel
def t15329 : CertTree := (.conflictDup 0 2 8 10)
theorem t15329_ok : checkTreeNode 12 85 8 [1,7,0,0,0,4,0,0,6,2,3] [] [] t15329 = true := by
  decide +kernel
def t15328 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t15328_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,0,0,6,2,3] [7] [] t15328 = true := by
  decide +kernel
def t7177 : CertTree := (.dual 48 [(2,p 0x5d72d072689e6962882),(1,p 0x5d725072279a5922082),(2,p 0x5d721072279a4922082),(3,p 0x5d121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t7177_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,4,0,0,2,3] [6] [] t7177 = true := by
  decide +kernel
def t7176 : CertTree := (.branch false t15328 [(1,t15329),(2,t15330),(3,t15331),(4,t15332),(6,t15333),(7,t15334)])
theorem t7176_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,0,6,2,3] [] [] t7176 = true := by
  dsimp only [t7176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15328_ok,t15329_ok,t15330_ok,t15331_ok,t15332_ok,t15333_ok,t15334_ok]
  decide +kernel
end Pure12L85
