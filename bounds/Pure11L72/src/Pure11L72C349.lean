import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t182058 : CertTree := (.conflictDup 0 3 7 9)
theorem t182058_ok : checkTreeNode 11 72 12 [3,6,4,0,1,7,0,2,11,5] [] [] t182058 = true := by
  decide +kernel
def t182057 : CertTree := (.conflictDup 0 3 6 8)
theorem t182057_ok : checkTreeNode 11 72 12 [3,6,4,0,1,7,11,2,0,5] [] [] t182057 = true := by
  decide +kernel
def t182056 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182056_ok : checkTreeNode 11 72 12 [3,6,4,11,1,7,0,2,0,5] [] [] t182056 = true := by
  decide +kernel
def t182055 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182055_ok : checkTreeNode 11 72 12 [3,6,4,0,1,7,0,2,0,5] [11] [] t182055 = true := by
  decide +kernel
def t182054 : CertTree := (.conflictDup 0 3 7 9)
theorem t182054_ok : checkTreeNode 11 72 12 [3,4,6,0,1,8,0,2,11,5] [] [] t182054 = true := by
  decide +kernel
def t182053 : CertTree := (.conflictDup 0 3 6 8)
theorem t182053_ok : checkTreeNode 11 72 12 [3,4,6,0,1,8,11,2,0,5] [] [] t182053 = true := by
  decide +kernel
def t182052 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t182052_ok : checkTreeNode 11 72 12 [3,4,6,11,1,8,0,2,0,5] [] [] t182052 = true := by
  decide +kernel
def t182051 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t182051_ok : checkTreeNode 11 72 12 [3,4,6,0,1,8,0,2,0,5] [11] [] t182051 = true := by
  decide +kernel
def t148848 : CertTree := (.branch false t182055 [(3,t182056),(6,t182057),(8,t182058)])
theorem t148848_ok : checkTreeNode 11 72 11 [3,6,4,0,1,7,0,2,0,5] [] [] t148848 = true := by
  dsimp only [t148848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182055_ok,t182056_ok,t182057_ok,t182058_ok]
  decide +kernel
def t148847 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t148847_ok : checkTreeNode 11 72 11 [3,0,4,0,1,8,10,2,5,6] [] [] t148847 = true := by
  decide +kernel
def t148846 : CertTree := (.conflictDup 3 5 8 10)
theorem t148846_ok : checkTreeNode 11 72 11 [3,0,4,10,1,8,0,2,5,6] [] [] t148846 = true := by
  decide +kernel
def t148845 : CertTree := (.conflictDup 0 2 7 10)
theorem t148845_ok : checkTreeNode 11 72 11 [3,10,4,0,1,8,0,2,5,6] [] [] t148845 = true := by
  decide +kernel
def t148844 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148844_ok : checkTreeNode 11 72 11 [3,0,4,0,1,8,0,2,5,6] [10] [] t148844 = true := by
  decide +kernel
def t148843 : CertTree := (.conflictDup 5 7 7 10)
theorem t148843_ok : checkTreeNode 11 72 11 [3,4,0,0,1,10,6,2,9,5] [] [] t148843 = true := by
  decide +kernel
def t148842 : CertTree := (.conflictDup 3 5 7 9)
theorem t148842_ok : checkTreeNode 11 72 11 [3,4,0,10,1,0,6,2,9,5] [] [] t148842 = true := by
  decide +kernel
def t148841 : CertTree := (.conflictDup 1 3 8 10)
theorem t148841_ok : checkTreeNode 11 72 11 [3,4,10,0,1,0,6,2,9,5] [] [] t148841 = true := by
  decide +kernel
def t148840 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148840_ok : checkTreeNode 11 72 11 [3,4,0,0,1,0,6,2,9,5] [10] [] t148840 = true := by
  decide +kernel
def t148839 : CertTree := (.branch false t182051 [(3,t182052),(6,t182053),(8,t182054)])
theorem t148839_ok : checkTreeNode 11 72 11 [3,4,6,0,1,8,0,2,0,5] [] [] t148839 = true := by
  dsimp only [t148839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182051_ok,t182052_ok,t182053_ok,t182054_ok]
  decide +kernel
def t109592 : CertTree := (.conflictDup 5 7 7 10)
theorem t109592_ok : checkTreeNode 11 72 10 [3,0,4,0,1,6,9,2,8,5] [] [] t109592 = true := by
  decide +kernel
def t109591 : CertTree := (.conflictDup 2 4 8 10)
theorem t109591_ok : checkTreeNode 11 72 10 [3,0,4,9,1,6,0,2,8,5] [] [] t109591 = true := by
  decide +kernel
def t109590 : CertTree := (.conflictDup 1 3 8 10)
theorem t109590_ok : checkTreeNode 11 72 10 [3,9,4,0,1,6,0,2,8,5] [] [] t109590 = true := by
  decide +kernel
def t109589 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109589_ok : checkTreeNode 11 72 10 [3,0,4,0,1,6,0,2,8,5] [9] [] t109589 = true := by
  decide +kernel
def t109588 : CertTree := (.conflictDup 0 2 7 9)
theorem t109588_ok : checkTreeNode 11 72 10 [3,8,4,0,1,6,0,2,9,5] [] [] t109588 = true := by
  decide +kernel
def t109587 : CertTree := (.conflictDup 0 2 6 8)
theorem t109587_ok : checkTreeNode 11 72 10 [3,8,4,0,1,6,9,2,0,5] [] [] t109587 = true := by
  decide +kernel
def t109586 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t109586_ok : checkTreeNode 11 72 10 [3,8,4,9,1,6,0,2,0,5] [] [] t109586 = true := by
  decide +kernel
def t109585 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109585_ok : checkTreeNode 11 72 10 [3,8,4,0,1,6,0,2,0,5] [9] [] t109585 = true := by
  decide +kernel
def t109584 : CertTree := (.advance 1 3 t148848)
theorem t109584_ok : checkTreeNode 11 72 10 [3,6,4,0,1,7,0,2,0,5] [] [] t109584 = true := by
  dsimp only [t109584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148848_ok]
  decide +kernel
def t109583 : CertTree := (.branch false t148844 [(1,t148845),(3,t148846),(6,t148847)])
theorem t109583_ok : checkTreeNode 11 72 10 [3,0,4,0,1,8,0,2,5,6] [] [] t109583 = true := by
  dsimp only [t109583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148844_ok,t148845_ok,t148846_ok,t148847_ok]
  decide +kernel
def t109582 : CertTree := (.branch false t148840 [(2,t148841),(3,t148842),(5,t148843)])
theorem t109582_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,6,2,9,5] [] [] t109582 = true := by
  dsimp only [t109582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148840_ok,t148841_ok,t148842_ok,t148843_ok]
  decide +kernel
def t109581 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t109581_ok : checkTreeNode 11 72 10 [3,4,0,0,1,9,6,2,0,5] [] [] t109581 = true := by
  decide +kernel
def t109580 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t109580_ok : checkTreeNode 11 72 10 [3,4,0,9,1,0,6,2,0,5] [] [] t109580 = true := by
  decide +kernel
def t109579 : CertTree := (.dual 13 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x15292814939120c5162906)] [])
theorem t109579_ok : checkTreeNode 11 72 10 [3,4,9,0,1,0,6,2,0,5] [] [] t109579 = true := by
  decide +kernel
def t109578 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t109578_ok : checkTreeNode 11 72 10 [3,4,0,0,1,0,6,2,0,5] [9] [] t109578 = true := by
  decide +kernel
def t109577 : CertTree := (.advance 1 3 t148839)
theorem t109577_ok : checkTreeNode 11 72 10 [3,4,6,0,1,8,0,2,0,5] [] [] t109577 = true := by
  dsimp only [t109577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148839_ok]
  decide +kernel
def t70017 : CertTree := (.dual 16 [(1,p 0x992628d1883162882),(2,p 0x1a318a14840e1082),(1,p 0x1a318a14840a1082)] [])
theorem t70017_ok : checkTreeNode 11 72 9 [3,0,7,0,1,0,8,2,4,5] [] [] t70017 = true := by
  decide +kernel
def t70016 : CertTree := (.conflictDup 4 6 8 10)
theorem t70016_ok : checkTreeNode 11 72 9 [3,0,7,0,1,8,0,2,4,5] [] [] t70016 = true := by
  decide +kernel
def t70015 : CertTree := (.conflictDup 3 5 8 10)
theorem t70015_ok : checkTreeNode 11 72 9 [3,0,7,8,1,0,0,2,4,5] [] [] t70015 = true := by
  decide +kernel
def t70014 : CertTree := (.conflictDup 0 2 7 10)
theorem t70014_ok : checkTreeNode 11 72 9 [3,8,7,0,1,0,0,2,4,5] [] [] t70014 = true := by
  decide +kernel
def t70013 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70013_ok : checkTreeNode 11 72 9 [3,0,7,0,1,0,0,2,4,5] [8] [] t70013 = true := by
  decide +kernel
def t70012 : CertTree := (.branch false t109589 [(1,t109590),(3,t109591),(6,t109592)])
theorem t70012_ok : checkTreeNode 11 72 9 [3,0,4,0,1,6,0,2,8,5] [] [] t70012 = true := by
  dsimp only [t70012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109589_ok,t109590_ok,t109591_ok,t109592_ok]
  decide +kernel
def t70011 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t70011_ok : checkTreeNode 11 72 9 [3,0,4,0,1,6,8,2,0,5] [] [] t70011 = true := by
  decide +kernel
def t70010 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t70010_ok : checkTreeNode 11 72 9 [3,0,4,8,1,6,0,2,0,5] [] [] t70010 = true := by
  decide +kernel
def t70009 : CertTree := (.branch false t109585 [(3,t109586),(6,t109587),(8,t109588)])
theorem t70009_ok : checkTreeNode 11 72 9 [3,8,4,0,1,6,0,2,0,5] [] [] t70009 = true := by
  dsimp only [t70009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109585_ok,t109586_ok,t109587_ok,t109588_ok]
  decide +kernel
def t70008 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t70008_ok : checkTreeNode 11 72 9 [3,0,4,0,1,6,0,2,0,5] [8] [] t70008 = true := by
  decide +kernel
def t70007 : CertTree := (.advance 0 2 t109584)
theorem t70007_ok : checkTreeNode 11 72 9 [3,6,4,0,1,7,0,2,0,5] [] [] t70007 = true := by
  dsimp only [t70007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109584_ok]
  decide +kernel
def t70006 : CertTree := (.dual 9998 [(247,p 0x990628d1483162882),(185,p 0x990628b1483162882),(617,p 0x990628b1483122082),(247,p 0x890628b1483122082),(185,p 0x88e628b1483122082),(62,p 0xe1882)] [])
theorem t70006_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,8,2,5,6] [] [] t70006 = true := by
  decide +kernel
def t70005 : CertTree := (.advance 4 6 t109583)
theorem t70005_ok : checkTreeNode 11 72 9 [3,0,4,0,1,8,0,2,5,6] [] [] t70005 = true := by
  dsimp only [t70005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109583_ok]
  decide +kernel
def t70004 : CertTree := (.conflictDup 2 5 7 10)
theorem t70004_ok : checkTreeNode 11 72 9 [3,0,4,8,1,0,0,2,5,6] [] [] t70004 = true := by
  decide +kernel
def t70003 : CertTree := (.conflictDup 0 2 8 10)
theorem t70003_ok : checkTreeNode 11 72 9 [3,8,4,0,1,0,0,2,5,6] [] [] t70003 = true := by
  decide +kernel
def t70002 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70002_ok : checkTreeNode 11 72 9 [3,0,4,0,1,0,0,2,5,6] [8] [] t70002 = true := by
  decide +kernel
def t70001 : CertTree := (.branch false t109578 [(2,t109579),(3,t109580),(5,t109581),(8,t109582)])
theorem t70001_ok : checkTreeNode 11 72 9 [3,4,0,0,1,0,6,2,0,5] [] [] t70001 = true := by
  dsimp only [t70001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109578_ok,t109579_ok,t109580_ok,t109581_ok,t109582_ok]
  decide +kernel
def t70000 : CertTree := (.conflictDup 0 3 8 10)
theorem t70000_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,0,2,8,5] [] [] t70000 = true := by
  decide +kernel
def t69999 : CertTree := (.conflictDup 1 3 6 8)
theorem t69999_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,8,2,0,5] [] [] t69999 = true := by
  decide +kernel
def t69998 : CertTree := (.advance 4 6 t109577)
theorem t69998_ok : checkTreeNode 11 72 9 [3,4,6,0,1,8,0,2,0,5] [] [] t69998 = true := by
  dsimp only [t69998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109577_ok]
  decide +kernel
def t69997 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t69997_ok : checkTreeNode 11 72 9 [3,4,6,8,1,0,0,2,0,5] [] [] t69997 = true := by
  decide +kernel
def t69996 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69996_ok : checkTreeNode 11 72 9 [3,4,6,0,1,0,0,2,0,5] [8] [] t69996 = true := by
  decide +kernel
def t38236 : CertTree := (.conflictDup 6 8 8 10)
theorem t38236_ok : checkTreeNode 11 72 8 [3,0,0,0,1,0,7,2,4,5] [] [] t38236 = true := by
  decide +kernel
def t38235 : CertTree := (.dual 10000 [(952,p 0x2a49cc24e51a58e1882),(477,p 0x1ce71638a1082),(2142,p 0x1638a1082),(477,p 0x38a1082)] [])
theorem t38235_ok : checkTreeNode 11 72 8 [3,0,0,0,1,7,0,2,4,5] [] [] t38235 = true := by
  decide +kernel
def t38234 : CertTree := (.dual 8 [(1,p 0x2668c628631048a1082),(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082),(1,p 0x3c631848a1082)] [])
theorem t38234_ok : checkTreeNode 11 72 8 [3,0,0,7,1,0,0,2,4,5] [] [] t38234 = true := by
  decide +kernel
def t38233 : CertTree := (.branch false t70013 [(1,t70014),(3,t70015),(5,t70016),(6,t70017)])
theorem t38233_ok : checkTreeNode 11 72 8 [3,0,7,0,1,0,0,2,4,5] [] [] t38233 = true := by
  dsimp only [t38233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70013_ok,t70014_ok,t70015_ok,t70016_ok,t70017_ok]
  decide +kernel
def t38232 : CertTree := (.dual 4 [(1,p 0x2668c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t38232_ok : checkTreeNode 11 72 8 [3,7,0,0,1,0,0,2,4,5] [] [] t38232 = true := by
  decide +kernel
def t38231 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38231_ok : checkTreeNode 11 72 8 [3,0,0,0,1,0,0,2,4,5] [7] [] t38231 = true := by
  decide +kernel
def t38230 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38230_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,7,2,6,5] [] [] t38230 = true := by
  decide +kernel
def t38229 : CertTree := (.conflictDup 4 6 7 9)
theorem t38229_ok : checkTreeNode 11 72 8 [3,0,4,0,1,7,0,2,6,5] [] [] t38229 = true := by
  decide +kernel
def t38228 : CertTree := (.conflictDup 2 4 8 10)
theorem t38228_ok : checkTreeNode 11 72 8 [3,0,4,7,1,0,0,2,6,5] [] [] t38228 = true := by
  decide +kernel
def t38227 : CertTree := (.conflictDup 1 3 8 10)
theorem t38227_ok : checkTreeNode 11 72 8 [3,7,4,0,1,0,0,2,6,5] [] [] t38227 = true := by
  decide +kernel
def t38226 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38226_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,0,2,6,5] [7] [] t38226 = true := by
  decide +kernel
def t38225 : CertTree := (.branch false t70008 [(1,t70009),(3,t70010),(6,t70011),(8,t70012)])
theorem t38225_ok : checkTreeNode 11 72 8 [3,0,4,0,1,6,0,2,0,5] [] [] t38225 = true := by
  dsimp only [t38225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70008_ok,t70009_ok,t70010_ok,t70011_ok,t70012_ok]
  decide +kernel
def t38224 : CertTree := (.conflictDup 0 2 7 9)
theorem t38224_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,0,2,7,5] [] [] t38224 = true := by
  decide +kernel
def t38223 : CertTree := (.conflictDup 0 2 6 8)
theorem t38223_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,7,2,0,5] [] [] t38223 = true := by
  decide +kernel
def t38222 : CertTree := (.advance 4 6 t70007)
theorem t38222_ok : checkTreeNode 11 72 8 [3,6,4,0,1,7,0,2,0,5] [] [] t38222 = true := by
  dsimp only [t38222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70007_ok]
  decide +kernel
def t38221 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t38221_ok : checkTreeNode 11 72 8 [3,6,4,7,1,0,0,2,0,5] [] [] t38221 = true := by
  decide +kernel
def t38220 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t38220_ok : checkTreeNode 11 72 8 [3,6,4,0,1,0,0,2,0,5] [7] [] t38220 = true := by
  decide +kernel
def t38219 : CertTree := (.branch false t70002 [(1,t70003),(3,t70004),(5,t70005),(6,t70006)])
theorem t38219_ok : checkTreeNode 11 72 8 [3,0,4,0,1,0,0,2,5,6] [] [] t38219 = true := by
  dsimp only [t38219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70002_ok,t70003_ok,t70004_ok,t70005_ok,t70006_ok]
  decide +kernel
def t38218 : CertTree := (.advance 6 8 t70001)
theorem t38218_ok : checkTreeNode 11 72 8 [3,4,0,0,1,0,6,2,0,5] [] [] t38218 = true := by
  dsimp only [t38218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70001_ok]
  decide +kernel
def t38217 : CertTree := (.branch false t69996 [(3,t69997),(5,t69998),(6,t69999),(8,t70000)])
theorem t38217_ok : checkTreeNode 11 72 8 [3,4,6,0,1,0,0,2,0,5] [] [] t38217 = true := by
  dsimp only [t38217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69996_ok,t69997_ok,t69998_ok,t69999_ok,t70000_ok]
  decide +kernel
def t18238 : CertTree := (.branch false t38231 [(1,t38232),(2,t38233),(3,t38234),(5,t38235),(6,t38236)])
theorem t18238_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,0,2,4,5] [] [] t18238 = true := by
  dsimp only [t18238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38231_ok,t38232_ok,t38233_ok,t38234_ok,t38235_ok,t38236_ok]
  decide +kernel
def t18237 : CertTree := (.branch false t38226 [(1,t38227),(3,t38228),(5,t38229),(6,t38230)])
theorem t18237_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,2,6,5] [] [] t18237 = true := by
  dsimp only [t18237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38226_ok,t38227_ok,t38228_ok,t38229_ok,t38230_ok]
  decide +kernel
def t18236 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18236_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,6,2,0,5] [] [] t18236 = true := by
  decide +kernel
def t18235 : CertTree := (.advance 4 6 t38225)
theorem t18235_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,0,2,0,5] [] [] t18235 = true := by
  dsimp only [t18235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38225_ok]
  decide +kernel
def t18234 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t18234_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,0,2,0,5] [] [] t18234 = true := by
  decide +kernel
def t18233 : CertTree := (.branch false t38220 [(3,t38221),(5,t38222),(6,t38223),(8,t38224)])
theorem t18233_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,0,2,0,5] [] [] t18233 = true := by
  dsimp only [t18233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38220_ok,t38221_ok,t38222_ok,t38223_ok,t38224_ok]
  decide +kernel
def t18232 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t18232_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,2,0,5] [6] [] t18232 = true := by
  decide +kernel
def t18231 : CertTree := (.advance 7 9 t38219)
theorem t18231_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,2,5,6] [] [] t18231 = true := by
  dsimp only [t18231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38219_ok]
  decide +kernel
def t18230 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f1883162882),(2,p 0x15294914a40a51c88e628d1483122082),(2,p 0x2a529229481e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t18230_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,6,2,5,0] [] [] t18230 = true := by
  decide +kernel
def t18229 : CertTree := (.conflictDup 4 6 7 9)
theorem t18229_ok : checkTreeNode 11 72 7 [3,0,4,0,1,6,0,2,5,0] [] [] t18229 = true := by
  decide +kernel
def t18228 : CertTree := (.conflictDup 3 5 7 9)
theorem t18228_ok : checkTreeNode 11 72 7 [3,0,4,6,1,0,0,2,5,0] [] [] t18228 = true := by
  decide +kernel
def t18227 : CertTree := (.dual 9999 [(769,p 0x15294914a41544831468a41852082902),(1539,p 0xa94a4913463142908),(769,p 0xa52879a318a)] [])
theorem t18227_ok : checkTreeNode 11 72 7 [3,6,4,0,1,0,0,2,5,0] [] [] t18227 = true := by
  decide +kernel
def t18226 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t18226_ok : checkTreeNode 11 72 7 [3,0,4,0,1,0,0,2,5,0] [6] [] t18226 = true := by
  decide +kernel
def t18225 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t18225_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,0,2,6,5] [] [] t18225 = true := by
  decide +kernel
def t18224 : CertTree := (.advance 0 2 t38218)
theorem t18224_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,6,2,0,5] [] [] t18224 = true := by
  dsimp only [t18224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38218_ok]
  decide +kernel
def t18223 : CertTree := (.conflictDup 0 2 4 6)
theorem t18223_ok : checkTreeNode 11 72 7 [3,4,0,0,1,6,0,2,0,5] [] [] t18223 = true := by
  decide +kernel
def t18222 : CertTree := (.conflictDup 0 2 3 5)
theorem t18222_ok : checkTreeNode 11 72 7 [3,4,0,6,1,0,0,2,0,5] [] [] t18222 = true := by
  decide +kernel
def t18221 : CertTree := (.advance 0 2 t38217)
theorem t18221_ok : checkTreeNode 11 72 7 [3,4,6,0,1,0,0,2,0,5] [] [] t18221 = true := by
  dsimp only [t18221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38217_ok]
  decide +kernel
def t18220 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t18220_ok : checkTreeNode 11 72 7 [3,4,0,0,1,0,0,2,0,5] [6] [] t18220 = true := by
  decide +kernel
def t6587 : CertTree := (.advance 7 9 t18238)
theorem t6587_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,2,4,5] [] [] t6587 = true := by
  dsimp only [t6587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18238_ok]
  decide +kernel
def t6586 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e6962882),(2,p 0x2a5292294814a3911cc51a5922082),(2,p 0x15294914a40f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t6586_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,5,2,4,0] [] [] t6586 = true := by
  decide +kernel
def t6585 : CertTree := (.conflictDup 4 6 7 9)
theorem t6585_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,0,2,4,0] [] [] t6585 = true := by
  decide +kernel
def t6584 : CertTree := (.conflictDup 3 5 7 9)
theorem t6584_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,0,2,4,0] [] [] t6584 = true := by
  decide +kernel
def t6583 : CertTree := (.dual 10000 [(833,p 0x2a529229482a992628d1883162882),(417,p 0xa94a48a52099a318a14840e1882),(417,p 0xa94a48a52079a318a14840e1882),(4166,p 0x5294)] [])
theorem t6583_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,0,2,4,0] [] [] t6583 = true := by
  decide +kernel
def t6582 : CertTree := (.dual 10003 [(213,p 0x2a529229482a992628f34618828c2),(213,p 0x2a529229482a992628d2c518828c2),(212,p 0x2a529229482268c628b1c318818c2),(2553,p 0x15294914a41134631458e18c4)] [])
theorem t6582_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,0,2,4,0] [] [] t6582 = true := by
  decide +kernel
def t6581 : CertTree := (.dual 30 [(1,p 0x54a524529055520c51e6962882),(2,p 0x54a52452905511cc51a5922082),(2,p 0x54a52452903cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6581_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,2,4,0] [5] [] t6581 = true := by
  decide +kernel
def t6580 : CertTree := (.branch false t18232 [(1,t18233),(3,t18234),(5,t18235),(6,t18236),(8,t18237)])
theorem t6580_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,0,2,0,5] [] [] t6580 = true := by
  dsimp only [t6580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18232_ok,t18233_ok,t18234_ok,t18235_ok,t18236_ok,t18237_ok]
  decide +kernel
def t6579 : CertTree := (.branch false t18226 [(1,t18227),(3,t18228),(5,t18229),(6,t18230),(9,t18231)])
theorem t6579_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,0,2,5,0] [] [] t6579 = true := by
  dsimp only [t6579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18226_ok,t18227_ok,t18228_ok,t18229_ok,t18230_ok,t18231_ok]
  decide +kernel
def t6578 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6578_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,5,2,0,0] [] [] t6578 = true := by
  decide +kernel
def t6577 : CertTree := (.dual 10005 [(667,p 0x2aa94941528e61472911c831a3082),(3333,p 0x5494a41084),(2667,p 0x5294)] [])
theorem t6577_ok : checkTreeNode 11 72 6 [3,0,4,0,1,5,0,2,0,0] [] [] t6577 = true := by
  decide +kernel
def t6576 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t6576_ok : checkTreeNode 11 72 6 [3,0,4,5,1,0,0,2,0,0] [] [] t6576 = true := by
  decide +kernel
def t6575 : CertTree := (.dual 10000 [(833,p 0x2aa94941544831468c41852082902),(834,p 0x2aa9494113463142908),(833,p 0x154c94a089a318a)] [])
theorem t6575_ok : checkTreeNode 11 72 6 [3,5,4,0,1,0,0,2,0,0] [] [] t6575 = true := by
  decide +kernel
def t6574 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t6574_ok : checkTreeNode 11 72 6 [3,0,4,0,1,0,0,2,0,0] [5] [] t6574 = true := by
  decide +kernel
def t6573 : CertTree := (.branch false t18220 [(2,t18221),(3,t18222),(5,t18223),(6,t18224),(8,t18225)])
theorem t6573_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,0,2,0,5] [] [] t6573 = true := by
  dsimp only [t6573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18220_ok,t18221_ok,t18222_ok,t18223_ok,t18224_ok,t18225_ok]
  decide +kernel
def t6572 : CertTree := (.conflictDup 0 2 7 9)
theorem t6572_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,0,2,5,0] [] [] t6572 = true := by
  decide +kernel
def t6571 : CertTree := (.conflictDup 0 2 6 8)
theorem t6571_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,5,2,0,0] [] [] t6571 = true := by
  decide +kernel
def t6570 : CertTree := (.dual 10005 [(667,p 0x2aa94941528e61472913c618830c2),(1333,p 0x5494a418c6),(2000,p 0x2a4a52)] [])
theorem t6570_ok : checkTreeNode 11 72 6 [3,4,0,0,1,5,0,2,0,0] [] [] t6570 = true := by
  decide +kernel
def t6569 : CertTree := (.dual 9998 [(816,p 0x2aa9494154c8314418834518828c2),(102,p 0x2aa94941544731439882c518828c2),(102,p 0x2aa94941134631431882c518828c2),(3266,p 0x2a4a52)] [])
theorem t6569_ok : checkTreeNode 11 72 6 [3,4,0,5,1,0,0,2,0,0] [] [] t6569 = true := by
  decide +kernel
def t6568 : CertTree := (.dual 10000 [(833,p 0x2aa94941544831468c41852082902),(834,p 0x2aa9494113463142908),(833,p 0x154c94a089a318a)] [])
theorem t6568_ok : checkTreeNode 11 72 6 [3,4,5,0,1,0,0,2,0,0] [] [] t6568 = true := by
  decide +kernel
def t6567 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t6567_ok : checkTreeNode 11 72 6 [3,4,0,0,1,0,0,2,0,0] [5] [] t6567 = true := by
  decide +kernel
def t1859 : CertTree := (.branch false t6581 [(1,t6582),(2,t6583),(3,t6584),(5,t6585),(6,t6586),(9,t6587)])
theorem t1859_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,0,2,4,0] [] [] t1859 = true := by
  dsimp only [t1859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6581_ok,t6582_ok,t6583_ok,t6584_ok,t6585_ok,t6586_ok,t6587_ok]
  decide +kernel
def t1858 : CertTree := (.dual 10003 [(268,p 0x555292814939524c5225962882),(982,p 0x555292814939120c5165922082),(179,p 0x55529281493911cc51648e1882),(625,p 0x2a4a5210840a1082),(3392,p 0x5294)] [])
theorem t1858_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,4,2,0,0] [] [] t1858 = true := by
  decide +kernel
def t1857 : CertTree := (.dual 9999 [(714,p 0x55529282a51cc28e52269a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t1857_ok : checkTreeNode 11 72 5 [3,0,0,0,1,4,0,2,0,0] [] [] t1857 = true := by
  decide +kernel
def t1856 : CertTree := (.dual 10002 [(870,p 0x55529282a99062883106962882),(144,p 0x55529282668c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t1856_ok : checkTreeNode 11 72 5 [3,0,0,4,1,0,0,2,0,0] [] [] t1856 = true := by
  decide +kernel
def t1855 : CertTree := (.branch false t6574 [(1,t6575),(3,t6576),(5,t6577),(6,t6578),(8,t6579),(9,t6580)])
theorem t1855_ok : checkTreeNode 11 72 5 [3,0,4,0,1,0,0,2,0,0] [] [] t1855 = true := by
  dsimp only [t1855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6574_ok,t6575_ok,t6576_ok,t6577_ok,t6578_ok,t6579_ok,t6580_ok]
  decide +kernel
def t1854 : CertTree := (.branch false t6567 [(2,t6568),(3,t6569),(5,t6570),(6,t6571),(8,t6572),(9,t6573)])
theorem t1854_ok : checkTreeNode 11 72 5 [3,4,0,0,1,0,0,2,0,0] [] [] t1854 = true := by
  dsimp only [t1854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6567_ok,t6568_ok,t6569_ok,t6570_ok,t6571_ok,t6572_ok,t6573_ok]
  decide +kernel
end Pure11L72
