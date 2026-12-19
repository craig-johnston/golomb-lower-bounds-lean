import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t191149 : CertTree := (.conflictDup 2 5 6 10)
theorem t191149_ok : checkTreeNode 11 72 13 [1,0,4,10,9,7,12,3,2,6] [] [] t191149 = true := by
  decide +kernel
def t191148 : CertTree := (.conflictDup 1 3 4 6)
theorem t191148_ok : checkTreeNode 11 72 13 [1,12,4,10,9,7,0,3,2,6] [] [] t191148 = true := by
  decide +kernel
def t191147 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191147_ok : checkTreeNode 11 72 13 [1,0,4,10,9,7,0,3,2,6] [12] [] t191147 = true := by
  decide +kernel
def t191146 : CertTree := (.conflictDup 2 5 6 10)
theorem t191146_ok : checkTreeNode 11 72 13 [1,0,4,9,10,7,12,3,2,6] [] [] t191146 = true := by
  decide +kernel
def t191145 : CertTree := (.conflictDup 0 3 4 6)
theorem t191145_ok : checkTreeNode 11 72 13 [1,12,4,9,10,7,0,3,2,6] [] [] t191145 = true := by
  decide +kernel
def t191144 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191144_ok : checkTreeNode 11 72 13 [1,0,4,9,10,7,0,3,2,6] [12] [] t191144 = true := by
  decide +kernel
def t191143 : CertTree := (.conflictDup 3 5 6 9)
theorem t191143_ok : checkTreeNode 11 72 13 [1,0,4,10,7,9,12,3,2,6] [] [] t191143 = true := by
  decide +kernel
def t191142 : CertTree := (.conflictDup 1 3 4 6)
theorem t191142_ok : checkTreeNode 11 72 13 [1,12,4,10,7,9,0,3,2,6] [] [] t191142 = true := by
  decide +kernel
def t191141 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191141_ok : checkTreeNode 11 72 13 [1,0,4,10,7,9,0,3,2,6] [12] [] t191141 = true := by
  decide +kernel
def t191140 : CertTree := (.conflictDup 4 6 6 9)
theorem t191140_ok : checkTreeNode 11 72 13 [1,0,4,9,7,10,12,3,2,6] [] [] t191140 = true := by
  decide +kernel
def t191139 : CertTree := (.conflictDup 0 3 4 6)
theorem t191139_ok : checkTreeNode 11 72 13 [1,12,4,9,7,10,0,3,2,6] [] [] t191139 = true := by
  decide +kernel
def t191138 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191138_ok : checkTreeNode 11 72 13 [1,0,4,9,7,10,0,3,2,6] [12] [] t191138 = true := by
  decide +kernel
def t161608 : CertTree := (.branch false t191147 [(1,t191148),(6,t191149)])
theorem t161608_ok : checkTreeNode 11 72 12 [1,0,4,10,9,7,0,3,2,6] [] [] t161608 = true := by
  dsimp only [t161608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191147_ok,t191148_ok,t191149_ok]
  decide +kernel
def t161607 : CertTree := (.branch false t191144 [(1,t191145),(6,t191146)])
theorem t161607_ok : checkTreeNode 11 72 12 [1,0,4,9,10,7,0,3,2,6] [] [] t161607 = true := by
  dsimp only [t161607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191144_ok,t191145_ok,t191146_ok]
  decide +kernel
def t161606 : CertTree := (.branch false t191141 [(1,t191142),(6,t191143)])
theorem t161606_ok : checkTreeNode 11 72 12 [1,0,4,10,7,9,0,3,2,6] [] [] t161606 = true := by
  dsimp only [t161606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191141_ok,t191142_ok,t191143_ok]
  decide +kernel
def t161605 : CertTree := (.branch false t191138 [(1,t191139),(6,t191140)])
theorem t161605_ok : checkTreeNode 11 72 12 [1,0,4,9,7,10,0,3,2,6] [] [] t161605 = true := by
  dsimp only [t161605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191138_ok,t191139_ok,t191140_ok]
  decide +kernel
def t125247 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t125247_ok : checkTreeNode 11 72 11 [1,0,4,0,9,7,10,3,2,6] [] [] t125247 = true := by
  decide +kernel
def t125246 : CertTree := (.advance 7 10 t161608)
theorem t125246_ok : checkTreeNode 11 72 11 [1,0,4,10,9,7,0,3,2,6] [] [] t125246 = true := by
  dsimp only [t125246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161608_ok]
  decide +kernel
def t125245 : CertTree := (.conflictDup 0 2 7 10)
theorem t125245_ok : checkTreeNode 11 72 11 [1,10,4,0,9,7,0,3,2,6] [] [] t125245 = true := by
  decide +kernel
def t125244 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t125244_ok : checkTreeNode 11 72 11 [1,0,4,0,9,7,0,3,2,6] [10] [] t125244 = true := by
  decide +kernel
def t125243 : CertTree := (.conflictDup 2 4 6 8)
theorem t125243_ok : checkTreeNode 11 72 11 [1,0,4,9,0,7,10,3,2,6] [] [] t125243 = true := by
  decide +kernel
def t125242 : CertTree := (.advance 7 10 t161607)
theorem t125242_ok : checkTreeNode 11 72 11 [1,0,4,9,10,7,0,3,2,6] [] [] t125242 = true := by
  dsimp only [t125242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161607_ok]
  decide +kernel
def t125241 : CertTree := (.conflictDup 0 2 7 10)
theorem t125241_ok : checkTreeNode 11 72 11 [1,10,4,9,0,7,0,3,2,6] [] [] t125241 = true := by
  decide +kernel
def t125240 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t125240_ok : checkTreeNode 11 72 11 [1,0,4,9,0,7,0,3,2,6] [10] [] t125240 = true := by
  decide +kernel
def t125239 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(476,p 0xd14830e1882),(953,p 0x910830e1882)] [])
theorem t125239_ok : checkTreeNode 11 72 11 [1,0,4,0,7,9,10,3,2,6] [] [] t125239 = true := by
  decide +kernel
def t125238 : CertTree := (.advance 7 10 t161606)
theorem t125238_ok : checkTreeNode 11 72 11 [1,0,4,10,7,9,0,3,2,6] [] [] t125238 = true := by
  dsimp only [t125238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161606_ok]
  decide +kernel
def t125237 : CertTree := (.conflictDup 0 2 7 10)
theorem t125237_ok : checkTreeNode 11 72 11 [1,10,4,0,7,9,0,3,2,6] [] [] t125237 = true := by
  decide +kernel
def t125236 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t125236_ok : checkTreeNode 11 72 11 [1,0,4,0,7,9,0,3,2,6] [10] [] t125236 = true := by
  decide +kernel
def t125235 : CertTree := (.conflictDup 2 4 6 8)
theorem t125235_ok : checkTreeNode 11 72 11 [1,0,4,9,7,0,10,3,2,6] [] [] t125235 = true := by
  decide +kernel
def t125234 : CertTree := (.advance 7 10 t161605)
theorem t125234_ok : checkTreeNode 11 72 11 [1,0,4,9,7,10,0,3,2,6] [] [] t125234 = true := by
  dsimp only [t125234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161605_ok]
  decide +kernel
def t125233 : CertTree := (.conflictDup 0 2 7 10)
theorem t125233_ok : checkTreeNode 11 72 11 [1,10,4,9,7,0,0,3,2,6] [] [] t125233 = true := by
  decide +kernel
def t125232 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t125232_ok : checkTreeNode 11 72 11 [1,0,4,9,7,0,0,3,2,6] [10] [] t125232 = true := by
  decide +kernel
def t125231 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t125231_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,10,3,2,7] [] [] t125231 = true := by
  decide +kernel
def t125230 : CertTree := (.conflictDup 2 4 4 6)
theorem t125230_ok : checkTreeNode 11 72 11 [1,0,4,10,8,6,0,3,2,7] [] [] t125230 = true := by
  decide +kernel
def t125229 : CertTree := (.conflictDup 1 3 4 6)
theorem t125229_ok : checkTreeNode 11 72 11 [1,10,4,0,8,6,0,3,2,7] [] [] t125229 = true := by
  decide +kernel
def t125228 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t125228_ok : checkTreeNode 11 72 11 [1,0,4,0,8,6,0,3,2,7] [10] [] t125228 = true := by
  decide +kernel
def t125227 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t125227_ok : checkTreeNode 11 72 11 [1,0,4,0,6,8,10,3,2,7] [] [] t125227 = true := by
  decide +kernel
def t125226 : CertTree := (.conflictDup 2 4 4 6)
theorem t125226_ok : checkTreeNode 11 72 11 [1,0,4,10,6,8,0,3,2,7] [] [] t125226 = true := by
  decide +kernel
def t125225 : CertTree := (.conflictDup 1 3 4 6)
theorem t125225_ok : checkTreeNode 11 72 11 [1,10,4,0,6,8,0,3,2,7] [] [] t125225 = true := by
  decide +kernel
def t125224 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t125224_ok : checkTreeNode 11 72 11 [1,0,4,0,6,8,0,3,2,7] [10] [] t125224 = true := by
  decide +kernel
def t86325 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t86325_ok : checkTreeNode 11 72 10 [1,0,4,0,0,7,9,3,2,6] [] [] t86325 = true := by
  decide +kernel
def t86324 : CertTree := (.branch false t125244 [(1,t125245),(3,t125246),(6,t125247)])
theorem t86324_ok : checkTreeNode 11 72 10 [1,0,4,0,9,7,0,3,2,6] [] [] t86324 = true := by
  dsimp only [t86324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125244_ok,t125245_ok,t125246_ok,t125247_ok]
  decide +kernel
def t86323 : CertTree := (.branch false t125240 [(1,t125241),(4,t125242),(6,t125243)])
theorem t86323_ok : checkTreeNode 11 72 10 [1,0,4,9,0,7,0,3,2,6] [] [] t86323 = true := by
  dsimp only [t86323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125240_ok,t125241_ok,t125242_ok,t125243_ok]
  decide +kernel
def t86322 : CertTree := (.dual 5 [(1,p 0x4c83986922106),(3,p 0x162108)] [])
theorem t86322_ok : checkTreeNode 11 72 10 [1,9,4,0,0,7,0,3,2,6] [] [] t86322 = true := by
  decide +kernel
def t86321 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t86321_ok : checkTreeNode 11 72 10 [1,0,4,0,0,7,0,3,2,6] [9] [] t86321 = true := by
  decide +kernel
def t86320 : CertTree := (.dual 10001 [(1667,p 0x88e628b14830e1882),(833,p 0x68c628b14830e1882)] [])
theorem t86320_ok : checkTreeNode 11 72 10 [1,0,4,0,7,0,9,3,2,6] [] [] t86320 = true := by
  decide +kernel
def t86319 : CertTree := (.branch false t125236 [(1,t125237),(3,t125238),(6,t125239)])
theorem t86319_ok : checkTreeNode 11 72 10 [1,0,4,0,7,9,0,3,2,6] [] [] t86319 = true := by
  dsimp only [t86319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125236_ok,t125237_ok,t125238_ok,t125239_ok]
  decide +kernel
def t86318 : CertTree := (.branch false t125232 [(1,t125233),(5,t125234),(6,t125235)])
theorem t86318_ok : checkTreeNode 11 72 10 [1,0,4,9,7,0,0,3,2,6] [] [] t86318 = true := by
  dsimp only [t86318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125232_ok,t125233_ok,t125234_ok,t125235_ok]
  decide +kernel
def t86317 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t86317_ok : checkTreeNode 11 72 10 [1,9,4,0,7,0,0,3,2,6] [] [] t86317 = true := by
  decide +kernel
def t86316 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t86316_ok : checkTreeNode 11 72 10 [1,0,4,0,7,0,0,3,2,6] [9] [] t86316 = true := by
  decide +kernel
def t86315 : CertTree := (.branch false t125228 [(1,t125229),(3,t125230),(6,t125231)])
theorem t86315_ok : checkTreeNode 11 72 10 [1,0,4,0,8,6,0,3,2,7] [] [] t86315 = true := by
  dsimp only [t86315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125228_ok,t125229_ok,t125230_ok,t125231_ok]
  decide +kernel
def t86314 : CertTree := (.branch false t125224 [(1,t125225),(3,t125226),(6,t125227)])
theorem t86314_ok : checkTreeNode 11 72 10 [1,0,4,0,6,8,0,3,2,7] [] [] t86314 = true := by
  dsimp only [t86314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125224_ok,t125225_ok,t125226_ok,t125227_ok]
  decide +kernel
def t51849 : CertTree := (.branch false t86321 [(1,t86322),(3,t86323),(4,t86324),(6,t86325)])
theorem t51849_ok : checkTreeNode 11 72 9 [1,0,4,0,0,7,0,3,2,6] [] [] t51849 = true := by
  dsimp only [t51849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86321_ok,t86322_ok,t86323_ok,t86324_ok,t86325_ok]
  decide +kernel
def t51848 : CertTree := (.branch false t86316 [(1,t86317),(3,t86318),(5,t86319),(6,t86320)])
theorem t51848_ok : checkTreeNode 11 72 9 [1,0,4,0,7,0,0,3,2,6] [] [] t51848 = true := by
  dsimp only [t51848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86316_ok,t86317_ok,t86318_ok,t86319_ok,t86320_ok]
  decide +kernel
def t51847 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t51847_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,8,3,2,7] [] [] t51847 = true := by
  decide +kernel
def t51846 : CertTree := (.advance 8 10 t86315)
theorem t51846_ok : checkTreeNode 11 72 9 [1,0,4,0,8,6,0,3,2,7] [] [] t51846 = true := by
  dsimp only [t51846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86315_ok]
  decide +kernel
def t51845 : CertTree := (.conflictDup 2 4 7 10)
theorem t51845_ok : checkTreeNode 11 72 9 [1,0,4,8,0,6,0,3,2,7] [] [] t51845 = true := by
  decide +kernel
def t51844 : CertTree := (.conflictDup 0 2 8 10)
theorem t51844_ok : checkTreeNode 11 72 9 [1,8,4,0,0,6,0,3,2,7] [] [] t51844 = true := by
  decide +kernel
def t51843 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t51843_ok : checkTreeNode 11 72 9 [1,0,4,0,0,6,0,3,2,7] [8] [] t51843 = true := by
  decide +kernel
def t51842 : CertTree := (.conflictDup 4 6 7 10)
theorem t51842_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,0,3,2,8] [] [] t51842 = true := by
  decide +kernel
def t51841 : CertTree := (.conflictDup 4 6 6 9)
theorem t51841_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,8,3,2,0] [] [] t51841 = true := by
  decide +kernel
def t51840 : CertTree := (.dual 10003 [(1429,p 0x2a529229482649cc1ce5122082),(714,p 0x2a529229480a1082)] [])
theorem t51840_ok : checkTreeNode 11 72 9 [1,0,4,8,7,6,0,3,2,0] [] [] t51840 = true := by
  decide +kernel
def t51839 : CertTree := (.conflictDup 0 3 4 6)
theorem t51839_ok : checkTreeNode 11 72 9 [1,8,4,0,7,6,0,3,2,0] [] [] t51839 = true := by
  decide +kernel
def t51838 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51838_ok : checkTreeNode 11 72 9 [1,0,4,0,7,6,0,3,2,0] [8] [] t51838 = true := by
  decide +kernel
def t51837 : CertTree := (.dual 10000 [(294,p 0x990628d14830e1882),(1177,p 0x78c628b10830e1882),(882,p 0x68c628b10830a1082),(1176,p 0x1a318a14840a1082)] [])
theorem t51837_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,8,3,2,7] [] [] t51837 = true := by
  decide +kernel
def t51836 : CertTree := (.advance 8 10 t86314)
theorem t51836_ok : checkTreeNode 11 72 9 [1,0,4,0,6,8,0,3,2,7] [] [] t51836 = true := by
  dsimp only [t51836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86314_ok]
  decide +kernel
def t51835 : CertTree := (.conflictDup 2 4 7 10)
theorem t51835_ok : checkTreeNode 11 72 9 [1,0,4,8,6,0,0,3,2,7] [] [] t51835 = true := by
  decide +kernel
def t51834 : CertTree := (.conflictDup 0 2 8 10)
theorem t51834_ok : checkTreeNode 11 72 9 [1,8,4,0,6,0,0,3,2,7] [] [] t51834 = true := by
  decide +kernel
def t51833 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t51833_ok : checkTreeNode 11 72 9 [1,0,4,0,6,0,0,3,2,7] [8] [] t51833 = true := by
  decide +kernel
def t51832 : CertTree := (.conflictDup 4 6 7 10)
theorem t51832_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,0,3,2,8] [] [] t51832 = true := by
  decide +kernel
def t51831 : CertTree := (.conflictDup 4 6 6 9)
theorem t51831_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,8,3,2,0] [] [] t51831 = true := by
  decide +kernel
def t51830 : CertTree := (.dual 10003 [(1429,p 0x2a529229482649cc1ce5122082),(714,p 0x2a529229480a1082)] [])
theorem t51830_ok : checkTreeNode 11 72 9 [1,0,4,8,6,7,0,3,2,0] [] [] t51830 = true := by
  decide +kernel
def t51829 : CertTree := (.conflictDup 0 3 4 6)
theorem t51829_ok : checkTreeNode 11 72 9 [1,8,4,0,6,7,0,3,2,0] [] [] t51829 = true := by
  decide +kernel
def t51828 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51828_ok : checkTreeNode 11 72 9 [1,0,4,0,6,7,0,3,2,0] [8] [] t51828 = true := by
  decide +kernel
def t26603 : CertTree := (.dual 40 [(1,p 0x1544b1483122082),(1,p 0x153cb1483122082),(1,p 0x153cb14830e1882),(6,p 0xf34b14830e1882)] [])
theorem t26603_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,7,3,2,6] [] [] t26603 = true := by
  decide +kernel
def t26602 : CertTree := (.advance 8 10 t51849)
theorem t26602_ok : checkTreeNode 11 72 8 [1,0,4,0,0,7,0,3,2,6] [] [] t26602 = true := by
  dsimp only [t26602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51849_ok]
  decide +kernel
def t26601 : CertTree := (.advance 8 10 t51848)
theorem t26601_ok : checkTreeNode 11 72 8 [1,0,4,0,7,0,0,3,2,6] [] [] t26601 = true := by
  dsimp only [t26601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51848_ok]
  decide +kernel
def t26600 : CertTree := (.conflictDup 2 4 7 10)
theorem t26600_ok : checkTreeNode 11 72 8 [1,0,4,7,0,0,0,3,2,6] [] [] t26600 = true := by
  decide +kernel
def t26599 : CertTree := (.conflictDup 0 2 8 10)
theorem t26599_ok : checkTreeNode 11 72 8 [1,7,4,0,0,0,0,3,2,6] [] [] t26599 = true := by
  decide +kernel
def t26598 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t26598_ok : checkTreeNode 11 72 8 [1,0,4,0,0,0,0,3,2,6] [7] [] t26598 = true := by
  decide +kernel
def t26597 : CertTree := (.branch false t51843 [(1,t51844),(3,t51845),(4,t51846),(6,t51847)])
theorem t26597_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,3,2,7] [] [] t26597 = true := by
  dsimp only [t26597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51843_ok,t51844_ok,t51845_ok,t51846_ok,t51847_ok]
  decide +kernel
def t26596 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t26596_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,7,3,2,0] [] [] t26596 = true := by
  decide +kernel
def t26595 : CertTree := (.branch false t51838 [(1,t51839),(3,t51840),(6,t51841),(9,t51842)])
theorem t26595_ok : checkTreeNode 11 72 8 [1,0,4,0,7,6,0,3,2,0] [] [] t26595 = true := by
  dsimp only [t26595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51838_ok,t51839_ok,t51840_ok,t51841_ok,t51842_ok]
  decide +kernel
def t26594 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t26594_ok : checkTreeNode 11 72 8 [1,0,4,7,0,6,0,3,2,0] [] [] t26594 = true := by
  decide +kernel
def t26593 : CertTree := (.dual 10002 [(556,p 0x15294914a41324e62268c41842082102),(1388,p 0x54a52452904473986922106),(1389,p 0x15294914a40739c6922106)] [])
theorem t26593_ok : checkTreeNode 11 72 8 [1,7,4,0,0,6,0,3,2,0] [] [] t26593 = true := by
  decide +kernel
def t26592 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t26592_ok : checkTreeNode 11 72 8 [1,0,4,0,0,6,0,3,2,0] [7] [] t26592 = true := by
  decide +kernel
def t26591 : CertTree := (.branch false t51833 [(1,t51834),(3,t51835),(5,t51836),(6,t51837)])
theorem t26591_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,3,2,7] [] [] t26591 = true := by
  dsimp only [t26591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51833_ok,t51834_ok,t51835_ok,t51836_ok,t51837_ok]
  decide +kernel
def t26590 : CertTree := (.dual 20 [(2,p 0x15294914a40a51c990628b14830e1882),(3,p 0x15294914a40a51c68c628b14830e1882)] [])
theorem t26590_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,7,3,2,0] [] [] t26590 = true := by
  decide +kernel
def t26589 : CertTree := (.branch false t51828 [(1,t51829),(3,t51830),(6,t51831),(9,t51832)])
theorem t26589_ok : checkTreeNode 11 72 8 [1,0,4,0,6,7,0,3,2,0] [] [] t26589 = true := by
  dsimp only [t26589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51828_ok,t51829_ok,t51830_ok,t51831_ok,t51832_ok]
  decide +kernel
def t26588 : CertTree := (.dual 10002 [(833,p 0x15294914a4154c6314318818c3122082),(834,p 0xa94a48a5209a2318a18c4122082)] [])
theorem t26588_ok : checkTreeNode 11 72 8 [1,0,4,7,6,0,0,3,2,0] [] [] t26588 = true := by
  decide +kernel
def t26587 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t26587_ok : checkTreeNode 11 72 8 [1,7,4,0,6,0,0,3,2,0] [] [] t26587 = true := by
  decide +kernel
def t26586 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t26586_ok : checkTreeNode 11 72 8 [1,0,4,0,6,0,0,3,2,0] [7] [] t26586 = true := by
  decide +kernel
def t10992 : CertTree := (.branch false t26598 [(1,t26599),(3,t26600),(4,t26601),(5,t26602),(6,t26603)])
theorem t10992_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,3,2,6] [] [] t10992 = true := by
  dsimp only [t10992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26598_ok,t26599_ok,t26600_ok,t26601_ok,t26602_ok,t26603_ok]
  decide +kernel
def t10991 : CertTree := (.dual 9998 [(247,p 0x2a5292294814a39344d1483162882),(185,p 0x2a5292294814a39344b1483162882),(617,p 0x2a5292294814a39344b1483122082),(247,p 0x2a5292294814a39144b1483122082),(185,p 0x2a5292294814a3913cb1483122082),(62,p 0x529414a50e1882)] [])
theorem t10991_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,6,3,2,0] [] [] t10991 = true := by
  decide +kernel
def t10990 : CertTree := (.branch false t26592 [(1,t26593),(3,t26594),(4,t26595),(6,t26596),(9,t26597)])
theorem t10990_ok : checkTreeNode 11 72 7 [1,0,4,0,0,6,0,3,2,0] [] [] t10990 = true := by
  dsimp only [t10990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26592_ok,t26593_ok,t26594_ok,t26595_ok,t26596_ok,t26597_ok]
  decide +kernel
def t10989 : CertTree := (.branch false t26586 [(1,t26587),(3,t26588),(5,t26589),(6,t26590),(9,t26591)])
theorem t10989_ok : checkTreeNode 11 72 7 [1,0,4,0,6,0,0,3,2,0] [] [] t10989 = true := by
  dsimp only [t10989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26586_ok,t26587_ok,t26588_ok,t26589_ok,t26590_ok,t26591_ok]
  decide +kernel
def t10988 : CertTree := (.dual 10002 [(833,p 0x2a529229482a99a314818a3122082),(834,p 0x2a529229482689a314814a3122082)] [])
theorem t10988_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,0,3,2,0] [] [] t10988 = true := by
  decide +kernel
def t10987 : CertTree := (.dual 10002 [(417,p 0x2a529229482a99a68c41842082102),(625,p 0xa94a48a520aa26962906),(833,p 0xa94a48a52099a6962906),(417,p 0xa94a48a52089a6922106),(833,p 0x294a1a294a),(1250,p 0xa528318c)] [])
theorem t10987_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,0,3,2,0] [] [] t10987 = true := by
  decide +kernel
def t10986 : CertTree := (.dual 30 [(1,p 0x54a524529055544f1883162882),(2,p 0x54a52452905513cd1483122082),(2,p 0x15294914a40f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t10986_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,3,2,0] [6] [] t10986 = true := by
  decide +kernel
def t3519 : CertTree := (.branch false t10986 [(1,t10987),(3,t10988),(4,t10989),(5,t10990),(6,t10991),(9,t10992)])
theorem t3519_ok : checkTreeNode 11 72 6 [1,0,4,0,0,0,0,3,2,0] [] [] t3519 = true := by
  dsimp only [t3519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10986_ok,t10987_ok,t10988_ok,t10989_ok,t10990_ok,t10991_ok,t10992_ok]
  decide +kernel
def t776 : CertTree := (.advance 7 9 t3519)
theorem t776_ok : checkTreeNode 11 72 5 [1,0,4,0,0,0,0,3,2,0] [] [] t776 = true := by
  dsimp only [t776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3519_ok]
  decide +kernel
end Pure11L72
