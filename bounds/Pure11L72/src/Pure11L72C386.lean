import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207681 : CertTree := (.conflictDup 2 6 6 9)
theorem t207681_ok : checkTreeNode 11 72 14 [1,2,13,7,5,4,11,10,8,6] [] [] t207681 = true := by
  decide +kernel
def t207680 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207680_ok : checkTreeNode 11 72 14 [1,2,0,7,5,4,11,10,8,6] [13] [] t207680 = true := by
  decide +kernel
def t183425 : CertTree := (.conflictDup 0 3 7 9)
theorem t183425_ok : checkTreeNode 11 72 13 [1,2,12,11,5,4,10,8,7,6] [] [] t183425 = true := by
  decide +kernel
def t183424 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183424_ok : checkTreeNode 11 72 13 [1,2,0,11,5,4,10,8,7,6] [12] [] t183424 = true := by
  decide +kernel
def t183423 : CertTree := (.conflictDup 3 5 6 8)
theorem t183423_ok : checkTreeNode 11 72 13 [1,2,0,12,5,4,7,10,8,6] [] [] t183423 = true := by
  decide +kernel
def t183422 : CertTree := (.conflictDup 1 3 8 10)
theorem t183422_ok : checkTreeNode 11 72 13 [1,2,12,0,5,4,7,10,8,6] [] [] t183422 = true := by
  decide +kernel
def t183421 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t183421_ok : checkTreeNode 11 72 13 [1,2,0,0,5,4,7,10,8,6] [12] [] t183421 = true := by
  decide +kernel
def t183420 : CertTree := (.conflictDup 3 7 7 10)
theorem t183420_ok : checkTreeNode 11 72 13 [1,2,0,10,5,4,7,12,8,6] [] [] t183420 = true := by
  decide +kernel
def t183419 : CertTree := (.conflictDup 1 3 8 10)
theorem t183419_ok : checkTreeNode 11 72 13 [1,2,12,10,5,4,7,0,8,6] [] [] t183419 = true := by
  decide +kernel
def t183418 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183418_ok : checkTreeNode 11 72 13 [1,2,0,10,5,4,7,0,8,6] [12] [] t183418 = true := by
  decide +kernel
def t183417 : CertTree := (.branch false t207680 [(2,t207681)])
theorem t183417_ok : checkTreeNode 11 72 13 [1,2,0,7,5,4,11,10,8,6] [] [] t183417 = true := by
  dsimp only [t183417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207680_ok,t207681_ok]
  decide +kernel
def t183416 : CertTree := (.conflictDup 3 7 7 10)
theorem t183416_ok : checkTreeNode 11 72 13 [1,2,0,10,5,4,7,12,6,8] [] [] t183416 = true := by
  decide +kernel
def t183415 : CertTree := (.conflictDup 1 3 8 10)
theorem t183415_ok : checkTreeNode 11 72 13 [1,2,12,10,5,4,7,0,6,8] [] [] t183415 = true := by
  decide +kernel
def t183414 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183414_ok : checkTreeNode 11 72 13 [1,2,0,10,5,4,7,0,6,8] [12] [] t183414 = true := by
  decide +kernel
def t150862 : CertTree := (.branch false t183424 [(2,t183425)])
theorem t150862_ok : checkTreeNode 11 72 12 [1,2,0,11,5,4,10,8,7,6] [] [] t150862 = true := by
  dsimp only [t150862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183424_ok,t183425_ok]
  decide +kernel
def t150861 : CertTree := (.conflictDup 1 3 8 10)
theorem t150861_ok : checkTreeNode 11 72 12 [1,2,11,0,5,4,10,8,7,6] [] [] t150861 = true := by
  decide +kernel
def t150860 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150860_ok : checkTreeNode 11 72 12 [1,2,0,0,5,4,10,8,7,6] [11] [] t150860 = true := by
  decide +kernel
def t150859 : CertTree := (.conflictDup 3 6 6 8)
theorem t150859_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,8,11,7,6] [] [] t150859 = true := by
  decide +kernel
def t150858 : CertTree := (.conflictDup 1 3 8 10)
theorem t150858_ok : checkTreeNode 11 72 12 [1,2,11,10,5,4,8,0,7,6] [] [] t150858 = true := by
  decide +kernel
def t150857 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150857_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,8,0,7,6] [11] [] t150857 = true := by
  decide +kernel
def t150856 : CertTree := (.conflictDup 5 7 7 9)
theorem t150856_ok : checkTreeNode 11 72 12 [1,2,10,0,5,4,11,7,8,6] [] [] t150856 = true := by
  decide +kernel
def t150855 : CertTree := (.conflictDup 2 4 7 10)
theorem t150855_ok : checkTreeNode 11 72 12 [1,2,10,11,5,4,0,7,8,6] [] [] t150855 = true := by
  decide +kernel
def t150854 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t150854_ok : checkTreeNode 11 72 12 [1,2,10,0,5,4,0,7,8,6] [11] [] t150854 = true := by
  decide +kernel
def t150853 : CertTree := (.branch false t183421 [(2,t183422),(3,t183423)])
theorem t150853_ok : checkTreeNode 11 72 12 [1,2,0,0,5,4,7,10,8,6] [] [] t150853 = true := by
  dsimp only [t150853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183421_ok,t183422_ok,t183423_ok]
  decide +kernel
def t150852 : CertTree := (.branch false t183418 [(2,t183419),(7,t183420)])
theorem t150852_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,7,0,8,6] [] [] t150852 = true := by
  dsimp only [t150852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183418_ok,t183419_ok,t183420_ok]
  decide +kernel
def t150851 : CertTree := (.advance 3 5 t183417)
theorem t150851_ok : checkTreeNode 11 72 12 [1,2,0,7,5,4,11,10,8,6] [] [] t150851 = true := by
  dsimp only [t150851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183417_ok]
  decide +kernel
def t150850 : CertTree := (.conflictDup 0 3 8 10)
theorem t150850_ok : checkTreeNode 11 72 12 [1,2,11,7,5,4,0,10,8,6] [] [] t150850 = true := by
  decide +kernel
def t150849 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150849_ok : checkTreeNode 11 72 12 [1,2,0,7,5,4,0,10,8,6] [11] [] t150849 = true := by
  decide +kernel
def t150848 : CertTree := (.conflictDup 3 6 6 8)
theorem t150848_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,11,8,6,7] [] [] t150848 = true := by
  decide +kernel
def t150847 : CertTree := (.conflictDup 1 3 8 10)
theorem t150847_ok : checkTreeNode 11 72 12 [1,2,11,10,5,4,0,8,6,7] [] [] t150847 = true := by
  decide +kernel
def t150846 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150846_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,0,8,6,7] [11] [] t150846 = true := by
  decide +kernel
def t150845 : CertTree := (.conflictDup 3 5 7 9)
theorem t150845_ok : checkTreeNode 11 72 12 [1,2,0,11,5,4,8,10,6,7] [] [] t150845 = true := by
  decide +kernel
def t150844 : CertTree := (.conflictDup 1 3 8 10)
theorem t150844_ok : checkTreeNode 11 72 12 [1,2,11,0,5,4,8,10,6,7] [] [] t150844 = true := by
  decide +kernel
def t150843 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150843_ok : checkTreeNode 11 72 12 [1,2,0,0,5,4,8,10,6,7] [11] [] t150843 = true := by
  decide +kernel
def t150842 : CertTree := (.conflictDup 4 7 7 9)
theorem t150842_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,8,11,6,7] [] [] t150842 = true := by
  decide +kernel
def t150841 : CertTree := (.conflictDup 1 3 8 10)
theorem t150841_ok : checkTreeNode 11 72 12 [1,2,11,10,5,4,8,0,6,7] [] [] t150841 = true := by
  decide +kernel
def t150840 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150840_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,8,0,6,7] [11] [] t150840 = true := by
  decide +kernel
def t150839 : CertTree := (.conflictDup 3 5 5 7)
theorem t150839_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,11,7,6,8] [] [] t150839 = true := by
  decide +kernel
def t150838 : CertTree := (.conflictDup 0 3 8 10)
theorem t150838_ok : checkTreeNode 11 72 12 [1,2,11,10,5,4,0,7,6,8] [] [] t150838 = true := by
  decide +kernel
def t150837 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t150837_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,0,7,6,8] [11] [] t150837 = true := by
  decide +kernel
def t150836 : CertTree := (.branch false t183414 [(2,t183415),(7,t183416)])
theorem t150836_ok : checkTreeNode 11 72 12 [1,2,0,10,5,4,7,0,6,8] [] [] t150836 = true := by
  dsimp only [t150836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183414_ok,t183415_ok,t183416_ok]
  decide +kernel
def t150835 : CertTree := (.conflictDup 5 7 8 10)
theorem t150835_ok : checkTreeNode 11 72 12 [1,2,10,0,5,4,11,6,8,7] [] [] t150835 = true := by
  decide +kernel
def t150834 : CertTree := (.conflictDup 2 4 7 10)
theorem t150834_ok : checkTreeNode 11 72 12 [1,2,10,11,5,4,0,6,8,7] [] [] t150834 = true := by
  decide +kernel
def t150833 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t150833_ok : checkTreeNode 11 72 12 [1,2,10,0,5,4,0,6,8,7] [11] [] t150833 = true := by
  decide +kernel
def t112103 : CertTree := (.branch false t150860 [(2,t150861),(3,t150862)])
theorem t112103_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,10,8,7,6] [] [] t112103 = true := by
  dsimp only [t112103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150860_ok,t150861_ok,t150862_ok]
  decide +kernel
def t112102 : CertTree := (.conflictDup 3 5 7 9)
theorem t112102_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,0,8,7,6] [] [] t112102 = true := by
  decide +kernel
def t112101 : CertTree := (.conflictDup 0 3 8 10)
theorem t112101_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,0,8,7,6] [] [] t112101 = true := by
  decide +kernel
def t112100 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112100_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,0,8,7,6] [10] [] t112100 = true := by
  decide +kernel
def t112099 : CertTree := (.conflictDup 4 7 7 9)
theorem t112099_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,8,10,7,6] [] [] t112099 = true := by
  decide +kernel
def t112098 : CertTree := (.branch false t150857 [(2,t150858),(7,t150859)])
theorem t112098_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,8,0,7,6] [] [] t112098 = true := by
  dsimp only [t112098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150857_ok,t150858_ok,t150859_ok]
  decide +kernel
def t112097 : CertTree := (.conflictDup 0 3 8 10)
theorem t112097_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,8,0,7,6] [] [] t112097 = true := by
  decide +kernel
def t112096 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112096_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,8,0,7,6] [10] [] t112096 = true := by
  decide +kernel
def t112095 : CertTree := (.conflictDup 5 7 8 10)
theorem t112095_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,10,7,8,6] [] [] t112095 = true := by
  decide +kernel
def t112094 : CertTree := (.conflictDup 3 5 7 9)
theorem t112094_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,0,7,8,6] [] [] t112094 = true := by
  decide +kernel
def t112093 : CertTree := (.branch false t150854 [(3,t150855),(6,t150856)])
theorem t112093_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,0,7,8,6] [] [] t112093 = true := by
  dsimp only [t112093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150854_ok,t150855_ok,t150856_ok]
  decide +kernel
def t112092 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112092_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,0,7,8,6] [10] [] t112092 = true := by
  decide +kernel
def t112091 : CertTree := (.conflictDup 4 7 7 9)
theorem t112091_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,8,7,10,6] [] [] t112091 = true := by
  decide +kernel
def t112090 : CertTree := (.conflictDup 3 5 6 8)
theorem t112090_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,8,7,0,6] [] [] t112090 = true := by
  decide +kernel
def t112089 : CertTree := (.conflictDup 1 3 5 7)
theorem t112089_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,8,7,0,6] [] [] t112089 = true := by
  decide +kernel
def t112088 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t112088_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,8,7,0,6] [10] [] t112088 = true := by
  decide +kernel
def t112087 : CertTree := (.conflictDup 3 6 7 9)
theorem t112087_ok : checkTreeNode 11 72 11 [1,2,0,8,5,4,0,7,10,6] [] [] t112087 = true := by
  decide +kernel
def t112086 : CertTree := (.conflictDup 3 6 6 8)
theorem t112086_ok : checkTreeNode 11 72 11 [1,2,0,8,5,4,10,7,0,6] [] [] t112086 = true := by
  decide +kernel
def t112085 : CertTree := (.conflictDup 0 3 3 5)
theorem t112085_ok : checkTreeNode 11 72 11 [1,2,10,8,5,4,0,7,0,6] [] [] t112085 = true := by
  decide +kernel
def t112084 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t112084_ok : checkTreeNode 11 72 11 [1,2,0,8,5,4,0,7,0,6] [10] [] t112084 = true := by
  decide +kernel
def t112083 : CertTree := (.advance 5 7 t150853)
theorem t112083_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,7,10,8,6] [] [] t112083 = true := by
  dsimp only [t112083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150853_ok]
  decide +kernel
def t112082 : CertTree := (.advance 5 7 t150852)
theorem t112082_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,7,0,8,6] [] [] t112082 = true := by
  dsimp only [t112082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150852_ok]
  decide +kernel
def t112081 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t112081_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,7,0,8,6] [] [] t112081 = true := by
  decide +kernel
def t112080 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112080_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,7,0,8,6] [10] [] t112080 = true := by
  decide +kernel
def t112079 : CertTree := (.conflictDup 4 7 8 10)
theorem t112079_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,7,8,10,6] [] [] t112079 = true := by
  decide +kernel
def t112078 : CertTree := (.conflictDup 3 5 6 8)
theorem t112078_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,7,8,0,6] [] [] t112078 = true := by
  decide +kernel
def t112077 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t112077_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,7,8,0,6] [] [] t112077 = true := by
  decide +kernel
def t112076 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t112076_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,7,8,0,6] [10] [] t112076 = true := by
  decide +kernel
def t112075 : CertTree := (.branch false t150849 [(2,t150850),(6,t150851)])
theorem t112075_ok : checkTreeNode 11 72 11 [1,2,0,7,5,4,0,10,8,6] [] [] t112075 = true := by
  dsimp only [t112075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150849_ok,t150850_ok,t150851_ok]
  decide +kernel
def t112074 : CertTree := (.conflictDup 5 7 8 10)
theorem t112074_ok : checkTreeNode 11 72 11 [1,2,0,7,5,4,10,0,8,6] [] [] t112074 = true := by
  decide +kernel
def t112073 : CertTree := (.conflictDup 1 3 3 5)
theorem t112073_ok : checkTreeNode 11 72 11 [1,2,10,7,5,4,0,0,8,6] [] [] t112073 = true := by
  decide +kernel
def t112072 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112072_ok : checkTreeNode 11 72 11 [1,2,0,7,5,4,0,0,8,6] [10] [] t112072 = true := by
  decide +kernel
def t112071 : CertTree := (.conflictDup 3 6 8 10)
theorem t112071_ok : checkTreeNode 11 72 11 [1,2,0,7,5,4,0,8,10,6] [] [] t112071 = true := by
  decide +kernel
def t112070 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t112070_ok : checkTreeNode 11 72 11 [1,2,0,7,5,4,10,8,0,6] [] [] t112070 = true := by
  decide +kernel
def t112069 : CertTree := (.conflictDup 1 3 3 5)
theorem t112069_ok : checkTreeNode 11 72 11 [1,2,10,7,5,4,0,8,0,6] [] [] t112069 = true := by
  decide +kernel
def t112068 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t112068_ok : checkTreeNode 11 72 11 [1,2,0,7,5,4,0,8,0,6] [10] [] t112068 = true := by
  decide +kernel
def t112067 : CertTree := (.conflictDup 5 7 7 9)
theorem t112067_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,10,8,6,7] [] [] t112067 = true := by
  decide +kernel
def t112066 : CertTree := (.branch false t150846 [(2,t150847),(6,t150848)])
theorem t112066_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,0,8,6,7] [] [] t112066 = true := by
  dsimp only [t112066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150846_ok,t150847_ok,t150848_ok]
  decide +kernel
def t112065 : CertTree := (.conflictDup 0 3 8 10)
theorem t112065_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,0,8,6,7] [] [] t112065 = true := by
  decide +kernel
def t112064 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112064_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,0,8,6,7] [10] [] t112064 = true := by
  decide +kernel
def t112063 : CertTree := (.branch false t150843 [(2,t150844),(3,t150845)])
theorem t112063_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,8,10,6,7] [] [] t112063 = true := by
  dsimp only [t112063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150843_ok,t150844_ok,t150845_ok]
  decide +kernel
def t112062 : CertTree := (.branch false t150840 [(2,t150841),(7,t150842)])
theorem t112062_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,8,0,6,7] [] [] t112062 = true := by
  dsimp only [t112062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150840_ok,t150841_ok,t150842_ok]
  decide +kernel
def t112061 : CertTree := (.conflictDup 0 3 8 10)
theorem t112061_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,8,0,6,7] [] [] t112061 = true := by
  decide +kernel
def t112060 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112060_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,8,0,6,7] [10] [] t112060 = true := by
  decide +kernel
def t112059 : CertTree := (.conflictDup 5 7 8 10)
theorem t112059_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,10,7,6,8] [] [] t112059 = true := by
  decide +kernel
def t112058 : CertTree := (.branch false t150837 [(2,t150838),(6,t150839)])
theorem t112058_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,0,7,6,8] [] [] t112058 = true := by
  dsimp only [t112058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150837_ok,t150838_ok,t150839_ok]
  decide +kernel
def t112057 : CertTree := (.conflictDup 0 3 7 9)
theorem t112057_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,0,7,6,8] [] [] t112057 = true := by
  decide +kernel
def t112056 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112056_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,0,7,6,8] [10] [] t112056 = true := by
  decide +kernel
def t112055 : CertTree := (.conflictDup 4 7 7 9)
theorem t112055_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,7,10,6,8] [] [] t112055 = true := by
  decide +kernel
def t112054 : CertTree := (.advance 5 7 t150836)
theorem t112054_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,7,0,6,8] [] [] t112054 = true := by
  dsimp only [t112054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150836_ok]
  decide +kernel
def t112053 : CertTree := (.dual 4 [(2,p 0x94202908)] [])
theorem t112053_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,7,0,6,8] [] [] t112053 = true := by
  decide +kernel
def t112052 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t112052_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,7,0,6,8] [10] [] t112052 = true := by
  decide +kernel
def t112051 : CertTree := (.conflictDup 3 6 7 9)
theorem t112051_ok : checkTreeNode 11 72 11 [1,2,0,7,5,4,0,10,6,8] [] [] t112051 = true := by
  decide +kernel
def t112050 : CertTree := (.conflictDup 5 7 8 10)
theorem t112050_ok : checkTreeNode 11 72 11 [1,2,0,7,5,4,10,0,6,8] [] [] t112050 = true := by
  decide +kernel
def t112049 : CertTree := (.conflictDup 1 3 3 5)
theorem t112049_ok : checkTreeNode 11 72 11 [1,2,10,7,5,4,0,0,6,8] [] [] t112049 = true := by
  decide +kernel
def t112048 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t112048_ok : checkTreeNode 11 72 11 [1,2,0,7,5,4,0,0,6,8] [10] [] t112048 = true := by
  decide +kernel
def t112047 : CertTree := (.conflictDup 5 7 7 9)
theorem t112047_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,10,6,8,7] [] [] t112047 = true := by
  decide +kernel
def t112046 : CertTree := (.conflictDup 3 5 8 10)
theorem t112046_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,0,6,8,7] [] [] t112046 = true := by
  decide +kernel
def t112045 : CertTree := (.branch false t150833 [(3,t150834),(6,t150835)])
theorem t112045_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,0,6,8,7] [] [] t112045 = true := by
  dsimp only [t112045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150833_ok,t150834_ok,t150835_ok]
  decide +kernel
def t112044 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112044_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,0,6,8,7] [10] [] t112044 = true := by
  decide +kernel
def t112043 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t112043_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,10,6,7,8] [] [] t112043 = true := by
  decide +kernel
def t112042 : CertTree := (.conflictDup 3 5 8 10)
theorem t112042_ok : checkTreeNode 11 72 11 [1,2,0,10,5,4,0,6,7,8] [] [] t112042 = true := by
  decide +kernel
def t112041 : CertTree := (.conflictDup 0 3 7 9)
theorem t112041_ok : checkTreeNode 11 72 11 [1,2,10,0,5,4,0,6,7,8] [] [] t112041 = true := by
  decide +kernel
def t112040 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112040_ok : checkTreeNode 11 72 11 [1,2,0,0,5,4,0,6,7,8] [10] [] t112040 = true := by
  decide +kernel
def t72632 : CertTree := (.branch false t112100 [(2,t112101),(3,t112102),(6,t112103)])
theorem t72632_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,0,8,7,6] [] [] t72632 = true := by
  dsimp only [t72632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112100_ok,t112101_ok,t112102_ok,t112103_ok]
  decide +kernel
def t72631 : CertTree := (.branch false t112096 [(2,t112097),(3,t112098),(7,t112099)])
theorem t72631_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,8,0,7,6] [] [] t72631 = true := by
  dsimp only [t72631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112096_ok,t112097_ok,t112098_ok,t112099_ok]
  decide +kernel
def t72630 : CertTree := (.branch false t112092 [(2,t112093),(3,t112094),(6,t112095)])
theorem t72630_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,0,7,8,6] [] [] t72630 = true := by
  dsimp only [t72630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112092_ok,t112093_ok,t112094_ok,t112095_ok]
  decide +kernel
def t72629 : CertTree := (.branch false t112088 [(2,t112089),(3,t112090),(8,t112091)])
theorem t72629_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,8,7,0,6] [] [] t72629 = true := by
  dsimp only [t72629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112088_ok,t112089_ok,t112090_ok,t112091_ok]
  decide +kernel
def t72628 : CertTree := (.branch false t112084 [(2,t112085),(6,t112086),(8,t112087)])
theorem t72628_ok : checkTreeNode 11 72 10 [1,2,0,8,5,4,0,7,0,6] [] [] t72628 = true := by
  dsimp only [t72628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112084_ok,t112085_ok,t112086_ok,t112087_ok]
  decide +kernel
def t72627 : CertTree := (.branch false t112080 [(2,t112081),(3,t112082),(7,t112083)])
theorem t72627_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,7,0,8,6] [] [] t72627 = true := by
  dsimp only [t72627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112080_ok,t112081_ok,t112082_ok,t112083_ok]
  decide +kernel
def t72626 : CertTree := (.branch false t112076 [(2,t112077),(3,t112078),(8,t112079)])
theorem t72626_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,7,8,0,6] [] [] t72626 = true := by
  dsimp only [t72626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112076_ok,t112077_ok,t112078_ok,t112079_ok]
  decide +kernel
def t72625 : CertTree := (.branch false t112072 [(2,t112073),(6,t112074),(7,t112075)])
theorem t72625_ok : checkTreeNode 11 72 10 [1,2,0,7,5,4,0,0,8,6] [] [] t72625 = true := by
  dsimp only [t72625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112072_ok,t112073_ok,t112074_ok,t112075_ok]
  decide +kernel
def t72624 : CertTree := (.branch false t112068 [(2,t112069),(6,t112070),(8,t112071)])
theorem t72624_ok : checkTreeNode 11 72 10 [1,2,0,7,5,4,0,8,0,6] [] [] t72624 = true := by
  dsimp only [t72624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112068_ok,t112069_ok,t112070_ok,t112071_ok]
  decide +kernel
def t72623 : CertTree := (.branch false t112064 [(2,t112065),(3,t112066),(6,t112067)])
theorem t72623_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,0,8,6,7] [] [] t72623 = true := by
  dsimp only [t72623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112064_ok,t112065_ok,t112066_ok,t112067_ok]
  decide +kernel
def t72622 : CertTree := (.branch false t112060 [(2,t112061),(3,t112062),(7,t112063)])
theorem t72622_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,8,0,6,7] [] [] t72622 = true := by
  dsimp only [t72622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112060_ok,t112061_ok,t112062_ok,t112063_ok]
  decide +kernel
def t72621 : CertTree := (.branch false t112056 [(2,t112057),(3,t112058),(6,t112059)])
theorem t72621_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,0,7,6,8] [] [] t72621 = true := by
  dsimp only [t72621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112056_ok,t112057_ok,t112058_ok,t112059_ok]
  decide +kernel
def t72620 : CertTree := (.branch false t112052 [(2,t112053),(3,t112054),(7,t112055)])
theorem t72620_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,7,0,6,8] [] [] t72620 = true := by
  dsimp only [t72620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112052_ok,t112053_ok,t112054_ok,t112055_ok]
  decide +kernel
def t72619 : CertTree := (.branch false t112048 [(2,t112049),(6,t112050),(7,t112051)])
theorem t72619_ok : checkTreeNode 11 72 10 [1,2,0,7,5,4,0,0,6,8] [] [] t72619 = true := by
  dsimp only [t72619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112048_ok,t112049_ok,t112050_ok,t112051_ok]
  decide +kernel
def t72618 : CertTree := (.branch false t112044 [(2,t112045),(3,t112046),(6,t112047)])
theorem t72618_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,0,6,8,7] [] [] t72618 = true := by
  dsimp only [t72618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112044_ok,t112045_ok,t112046_ok,t112047_ok]
  decide +kernel
def t72617 : CertTree := (.branch false t112040 [(2,t112041),(3,t112042),(6,t112043)])
theorem t72617_ok : checkTreeNode 11 72 10 [1,2,0,0,5,4,0,6,7,8] [] [] t72617 = true := by
  dsimp only [t72617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112040_ok,t112041_ok,t112042_ok,t112043_ok]
  decide +kernel
def t40355 : CertTree := (.advance 4 6 t72632)
theorem t40355_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,8,7,6] [] [] t40355 = true := by
  dsimp only [t40355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72632_ok]
  decide +kernel
def t40354 : CertTree := (.advance 4 6 t72631)
theorem t40354_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,8,0,7,6] [] [] t40354 = true := by
  dsimp only [t40354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72631_ok]
  decide +kernel
def t40353 : CertTree := (.conflictDup 3 5 8 10)
theorem t40353_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,0,0,7,6] [] [] t40353 = true := by
  decide +kernel
def t40352 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t40352_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,0,0,7,6] [] [] t40352 = true := by
  decide +kernel
def t40351 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t40351_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,0,7,6] [8] [] t40351 = true := by
  decide +kernel
def t40350 : CertTree := (.advance 4 6 t72630)
theorem t40350_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,7,8,6] [] [] t40350 = true := by
  dsimp only [t40350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72630_ok]
  decide +kernel
def t40349 : CertTree := (.advance 4 6 t72629)
theorem t40349_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,8,7,0,6] [] [] t40349 = true := by
  dsimp only [t40349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72629_ok]
  decide +kernel
def t40348 : CertTree := (.advance 4 6 t72628)
theorem t40348_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,0,7,0,6] [] [] t40348 = true := by
  dsimp only [t40348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72628_ok]
  decide +kernel
def t40347 : CertTree := (.dual 9999 [(714,p 0x54a4a0990730839468c41862083102),(1429,p 0x12948739c2108),(3571,p 0x94a439ce),(1429,p 0x4a52)] [])
theorem t40347_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,0,7,0,6] [] [] t40347 = true := by
  decide +kernel
def t40346 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t40346_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,7,0,6] [8] [] t40346 = true := by
  decide +kernel
def t40345 : CertTree := (.advance 4 6 t72627)
theorem t40345_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,7,0,8,6] [] [] t40345 = true := by
  dsimp only [t40345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72627_ok]
  decide +kernel
def t40344 : CertTree := (.advance 4 6 t72626)
theorem t40344_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,7,8,0,6] [] [] t40344 = true := by
  dsimp only [t40344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72626_ok]
  decide +kernel
def t40343 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t40343_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,7,0,0,6] [] [] t40343 = true := by
  decide +kernel
def t40342 : CertTree := (.conflictDup 0 3 5 7)
theorem t40342_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,7,0,0,6] [] [] t40342 = true := by
  decide +kernel
def t40341 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40341_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,7,0,0,6] [8] [] t40341 = true := by
  decide +kernel
def t40340 : CertTree := (.advance 4 6 t72625)
theorem t40340_ok : checkTreeNode 11 72 9 [1,2,0,7,5,4,0,0,8,6] [] [] t40340 = true := by
  dsimp only [t40340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72625_ok]
  decide +kernel
def t40339 : CertTree := (.advance 4 6 t72624)
theorem t40339_ok : checkTreeNode 11 72 9 [1,2,0,7,5,4,0,8,0,6] [] [] t40339 = true := by
  dsimp only [t40339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72624_ok]
  decide +kernel
def t40338 : CertTree := (.conflictDup 3 5 5 7)
theorem t40338_ok : checkTreeNode 11 72 9 [1,2,0,7,5,4,8,0,0,6] [] [] t40338 = true := by
  decide +kernel
def t40337 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t40337_ok : checkTreeNode 11 72 9 [1,2,8,7,5,4,0,0,0,6] [] [] t40337 = true := by
  decide +kernel
def t40336 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t40336_ok : checkTreeNode 11 72 9 [1,2,0,7,5,4,0,0,0,6] [8] [] t40336 = true := by
  decide +kernel
def t40335 : CertTree := (.advance 4 6 t72623)
theorem t40335_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,8,6,7] [] [] t40335 = true := by
  dsimp only [t40335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72623_ok]
  decide +kernel
def t40334 : CertTree := (.advance 4 6 t72622)
theorem t40334_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,8,0,6,7] [] [] t40334 = true := by
  dsimp only [t40334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72622_ok]
  decide +kernel
def t40333 : CertTree := (.conflictDup 3 5 8 10)
theorem t40333_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,0,0,6,7] [] [] t40333 = true := by
  decide +kernel
def t40332 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t40332_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,0,0,6,7] [] [] t40332 = true := by
  decide +kernel
def t40331 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t40331_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,0,6,7] [8] [] t40331 = true := by
  decide +kernel
def t40330 : CertTree := (.advance 4 6 t72621)
theorem t40330_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,7,6,8] [] [] t40330 = true := by
  dsimp only [t40330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72621_ok]
  decide +kernel
def t40329 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40329_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,8,7,6,0] [] [] t40329 = true := by
  decide +kernel
def t40328 : CertTree := (.conflictDup 3 5 7 9)
theorem t40328_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,0,7,6,0] [] [] t40328 = true := by
  decide +kernel
def t40327 : CertTree := (.dual 10000 [(909,p 0xa94a48a520a92730939468c41862082902),(6364,p 0x5294)] [])
theorem t40327_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,0,7,6,0] [] [] t40327 = true := by
  decide +kernel
def t40326 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t40326_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,7,6,0] [8] [] t40326 = true := by
  decide +kernel
def t40325 : CertTree := (.advance 4 6 t72620)
theorem t40325_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,7,0,6,8] [] [] t40325 = true := by
  dsimp only [t40325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72620_ok]
  decide +kernel
def t40324 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40324_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,7,8,6,0] [] [] t40324 = true := by
  decide +kernel
def t40323 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40323_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,7,0,6,0] [] [] t40323 = true := by
  decide +kernel
def t40322 : CertTree := (.conflictDup 0 3 5 7)
theorem t40322_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,7,0,6,0] [] [] t40322 = true := by
  decide +kernel
def t40321 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40321_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,7,0,6,0] [8] [] t40321 = true := by
  decide +kernel
def t40320 : CertTree := (.advance 4 6 t72619)
theorem t40320_ok : checkTreeNode 11 72 9 [1,2,0,7,5,4,0,0,6,8] [] [] t40320 = true := by
  dsimp only [t40320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72619_ok]
  decide +kernel
def t40319 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t40319_ok : checkTreeNode 11 72 9 [1,2,0,7,5,4,0,8,6,0] [] [] t40319 = true := by
  decide +kernel
def t40318 : CertTree := (.conflictDup 3 5 5 7)
theorem t40318_ok : checkTreeNode 11 72 9 [1,2,0,7,5,4,8,0,6,0] [] [] t40318 = true := by
  decide +kernel
def t40317 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c8),(2,p 0xa94a49554839839ca),(2,p 0x54a524a9e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t40317_ok : checkTreeNode 11 72 9 [1,2,8,7,5,4,0,0,6,0] [] [] t40317 = true := by
  decide +kernel
def t40316 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t40316_ok : checkTreeNode 11 72 9 [1,2,0,7,5,4,0,0,6,0] [8] [] t40316 = true := by
  decide +kernel
def t40315 : CertTree := (.advance 4 6 t72618)
theorem t40315_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,6,8,7] [] [] t40315 = true := by
  dsimp only [t40315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72618_ok]
  decide +kernel
def t40314 : CertTree := (.dual 9998 [(444,p 0x54a4a0524e292612929134618830c2),(667,p 0x15292812938d1c318818c2),(889,p 0xa92940b1c318818c2)] [])
theorem t40314_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,8,6,0,7] [] [] t40314 = true := by
  decide +kernel
def t40313 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t40313_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,0,6,0,7] [] [] t40313 = true := by
  decide +kernel
def t40312 : CertTree := (.dual 9999 [(714,p 0x54a4a0990730839468c41862083102),(1429,p 0x12948739c2108),(3571,p 0x94a439ce),(1429,p 0x4a52)] [])
theorem t40312_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,0,6,0,7] [] [] t40312 = true := by
  decide +kernel
def t40311 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t40311_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,6,0,7] [8] [] t40311 = true := by
  decide +kernel
def t40310 : CertTree := (.advance 4 6 t72617)
theorem t40310_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,6,7,8] [] [] t40310 = true := by
  dsimp only [t40310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72617_ok]
  decide +kernel
def t40309 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40309_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,8,6,7,0] [] [] t40309 = true := by
  decide +kernel
def t40308 : CertTree := (.conflictDup 3 5 7 9)
theorem t40308_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,0,6,7,0] [] [] t40308 = true := by
  decide +kernel
def t40307 : CertTree := (.dual 10000 [(909,p 0xa94a48a520a92730939468c41862082902),(6364,p 0x5294)] [])
theorem t40307_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,0,6,7,0] [] [] t40307 = true := by
  decide +kernel
def t40306 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t40306_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,0,6,7,0] [8] [] t40306 = true := by
  decide +kernel
def t40305 : CertTree := (.conflictDup 4 7 8 10)
theorem t40305_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,6,0,8,7] [] [] t40305 = true := by
  decide +kernel
def t40304 : CertTree := (.dual 10003 [(667,p 0x54a4a0524e29261292912c518828c2),(1333,p 0xa92940b1c318818c2)] [])
theorem t40304_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,6,8,0,7] [] [] t40304 = true := by
  decide +kernel
def t40303 : CertTree := (.dual 12 [(1,p 0x5552907148309414420834618830c2)] [])
theorem t40303_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,6,0,0,7] [] [] t40303 = true := by
  decide +kernel
def t40302 : CertTree := (.conflictDup 1 3 5 7)
theorem t40302_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,6,0,0,7] [] [] t40302 = true := by
  decide +kernel
def t40301 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t40301_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,6,0,0,7] [8] [] t40301 = true := by
  decide +kernel
def t40300 : CertTree := (.conflictDup 4 7 8 10)
theorem t40300_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,6,0,7,8] [] [] t40300 = true := by
  decide +kernel
def t40299 : CertTree := (.conflictDup 4 7 7 9)
theorem t40299_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,6,8,7,0] [] [] t40299 = true := by
  decide +kernel
def t40298 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40298_ok : checkTreeNode 11 72 9 [1,2,0,8,5,4,6,0,7,0] [] [] t40298 = true := by
  decide +kernel
def t40297 : CertTree := (.conflictDup 1 3 5 7)
theorem t40297_ok : checkTreeNode 11 72 9 [1,2,8,0,5,4,6,0,7,0] [] [] t40297 = true := by
  decide +kernel
def t40296 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40296_ok : checkTreeNode 11 72 9 [1,2,0,0,5,4,6,0,7,0] [8] [] t40296 = true := by
  decide +kernel
def t19391 : CertTree := (.branch false t40351 [(2,t40352),(3,t40353),(6,t40354),(7,t40355)])
theorem t19391_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,0,0,7,6] [] [] t19391 = true := by
  dsimp only [t19391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40351_ok,t40352_ok,t40353_ok,t40354_ok,t40355_ok]
  decide +kernel
def t19390 : CertTree := (.branch false t40346 [(2,t40347),(3,t40348),(6,t40349),(8,t40350)])
theorem t19390_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,0,7,0,6] [] [] t19390 = true := by
  dsimp only [t19390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40346_ok,t40347_ok,t40348_ok,t40349_ok,t40350_ok]
  decide +kernel
def t19389 : CertTree := (.branch false t40341 [(2,t40342),(3,t40343),(7,t40344),(8,t40345)])
theorem t19389_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,7,0,0,6] [] [] t19389 = true := by
  dsimp only [t19389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40341_ok,t40342_ok,t40343_ok,t40344_ok,t40345_ok]
  decide +kernel
def t19388 : CertTree := (.branch false t40336 [(2,t40337),(6,t40338),(7,t40339),(8,t40340)])
theorem t19388_ok : checkTreeNode 11 72 8 [1,2,0,7,5,4,0,0,0,6] [] [] t19388 = true := by
  dsimp only [t19388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40336_ok,t40337_ok,t40338_ok,t40339_ok,t40340_ok]
  decide +kernel
def t19387 : CertTree := (.conflictDup 1 3 4 6)
theorem t19387_ok : checkTreeNode 11 72 8 [1,2,7,0,5,4,0,0,0,6] [] [] t19387 = true := by
  decide +kernel
def t19386 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t19386_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,0,0,0,6] [7] [] t19386 = true := by
  decide +kernel
def t19385 : CertTree := (.branch false t40331 [(2,t40332),(3,t40333),(6,t40334),(7,t40335)])
theorem t19385_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,0,0,6,7] [] [] t19385 = true := by
  dsimp only [t19385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40331_ok,t40332_ok,t40333_ok,t40334_ok,t40335_ok]
  decide +kernel
def t19384 : CertTree := (.branch false t40326 [(2,t40327),(3,t40328),(6,t40329),(9,t40330)])
theorem t19384_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,0,7,6,0] [] [] t19384 = true := by
  dsimp only [t19384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40326_ok,t40327_ok,t40328_ok,t40329_ok,t40330_ok]
  decide +kernel
def t19383 : CertTree := (.branch false t40321 [(2,t40322),(3,t40323),(7,t40324),(9,t40325)])
theorem t19383_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,7,0,6,0] [] [] t19383 = true := by
  dsimp only [t19383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40321_ok,t40322_ok,t40323_ok,t40324_ok,t40325_ok]
  decide +kernel
def t19382 : CertTree := (.branch false t40316 [(2,t40317),(6,t40318),(7,t40319),(9,t40320)])
theorem t19382_ok : checkTreeNode 11 72 8 [1,2,0,7,5,4,0,0,6,0] [] [] t19382 = true := by
  dsimp only [t19382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40316_ok,t40317_ok,t40318_ok,t40319_ok,t40320_ok]
  decide +kernel
def t19381 : CertTree := (.conflictDup 1 3 4 6)
theorem t19381_ok : checkTreeNode 11 72 8 [1,2,7,0,5,4,0,0,6,0] [] [] t19381 = true := by
  decide +kernel
def t19380 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t19380_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,0,0,6,0] [7] [] t19380 = true := by
  decide +kernel
def t19379 : CertTree := (.branch false t40311 [(2,t40312),(3,t40313),(6,t40314),(8,t40315)])
theorem t19379_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,0,6,0,7] [] [] t19379 = true := by
  dsimp only [t19379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40311_ok,t40312_ok,t40313_ok,t40314_ok,t40315_ok]
  decide +kernel
def t19378 : CertTree := (.branch false t40306 [(2,t40307),(3,t40308),(6,t40309),(9,t40310)])
theorem t19378_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,0,6,7,0] [] [] t19378 = true := by
  dsimp only [t19378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40306_ok,t40307_ok,t40308_ok,t40309_ok,t40310_ok]
  decide +kernel
def t19377 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t19377_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,7,6,0,0] [] [] t19377 = true := by
  decide +kernel
def t19376 : CertTree := (.dual 9999 [(278,p 0x1554a4a0a94730939449c834618830c2),(555,p 0x1554a4a0a92730839441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t19376_ok : checkTreeNode 11 72 8 [1,2,0,7,5,4,0,6,0,0] [] [] t19376 = true := by
  decide +kernel
def t19375 : CertTree := (.conflictDup 1 3 4 6)
theorem t19375_ok : checkTreeNode 11 72 8 [1,2,7,0,5,4,0,6,0,0] [] [] t19375 = true := by
  decide +kernel
def t19374 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t19374_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,0,6,0,0] [7] [] t19374 = true := by
  decide +kernel
def t19373 : CertTree := (.branch false t40301 [(2,t40302),(3,t40303),(7,t40304),(8,t40305)])
theorem t19373_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,6,0,0,7] [] [] t19373 = true := by
  dsimp only [t19373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40301_ok,t40302_ok,t40303_ok,t40304_ok,t40305_ok]
  decide +kernel
def t19372 : CertTree := (.branch false t40296 [(2,t40297),(3,t40298),(7,t40299),(9,t40300)])
theorem t19372_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,6,0,7,0] [] [] t19372 = true := by
  dsimp only [t19372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40296_ok,t40297_ok,t40298_ok,t40299_ok,t40300_ok]
  decide +kernel
def t19371 : CertTree := (.dual 9998 [(571,p 0x1554a4a0524e292614928f34618830c2),(858,p 0x2aa94940d1c318818c2),(285,p 0x1529290e18c4),(286,p 0x2a4a52),(2857,p 0x5294)] [])
theorem t19371_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,6,7,0,0] [] [] t19371 = true := by
  decide +kernel
def t19370 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19370_ok : checkTreeNode 11 72 8 [1,2,0,7,5,4,6,0,0,0] [] [] t19370 = true := by
  decide +kernel
def t19369 : CertTree := (.conflictDup 0 3 5 7)
theorem t19369_ok : checkTreeNode 11 72 8 [1,2,7,0,5,4,6,0,0,0] [] [] t19369 = true := by
  decide +kernel
def t19368 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t19368_ok : checkTreeNode 11 72 8 [1,2,0,0,5,4,6,0,0,0] [7] [] t19368 = true := by
  decide +kernel
def t7016 : CertTree := (.branch false t19386 [(2,t19387),(3,t19388),(6,t19389),(7,t19390),(8,t19391)])
theorem t7016_ok : checkTreeNode 11 72 7 [1,2,0,0,5,4,0,0,0,6] [] [] t7016 = true := by
  dsimp only [t7016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19386_ok,t19387_ok,t19388_ok,t19389_ok,t19390_ok,t19391_ok]
  decide +kernel
def t7015 : CertTree := (.branch false t19380 [(2,t19381),(3,t19382),(6,t19383),(7,t19384),(9,t19385)])
theorem t7015_ok : checkTreeNode 11 72 7 [1,2,0,0,5,4,0,0,6,0] [] [] t7015 = true := by
  dsimp only [t7015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19380_ok,t19381_ok,t19382_ok,t19383_ok,t19384_ok,t19385_ok]
  decide +kernel
def t7014 : CertTree := (.branch false t19374 [(2,t19375),(3,t19376),(6,t19377),(8,t19378),(9,t19379)])
theorem t7014_ok : checkTreeNode 11 72 7 [1,2,0,0,5,4,0,6,0,0] [] [] t7014 = true := by
  dsimp only [t7014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19374_ok,t19375_ok,t19376_ok,t19377_ok,t19378_ok,t19379_ok]
  decide +kernel
def t7013 : CertTree := (.branch false t19368 [(2,t19369),(3,t19370),(7,t19371),(8,t19372),(9,t19373)])
theorem t7013_ok : checkTreeNode 11 72 7 [1,2,0,0,5,4,6,0,0,0] [] [] t7013 = true := by
  dsimp only [t7013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19368_ok,t19369_ok,t19370_ok,t19371_ok,t19372_ok,t19373_ok]
  decide +kernel
def t7012 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t7012_ok : checkTreeNode 11 72 7 [1,2,0,6,5,4,0,0,0,0] [] [] t7012 = true := by
  decide +kernel
def t7011 : CertTree := (.conflictDup 0 3 4 6)
theorem t7011_ok : checkTreeNode 11 72 7 [1,2,6,0,5,4,0,0,0,0] [] [] t7011 = true := by
  decide +kernel
def t7010 : CertTree := (.dual 30 [(1,p 0x55555528e610728f34518828c2),(2,p 0x55555520e60e728d2c418820c2),(2,p 0x2aaaa78e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t7010_ok : checkTreeNode 11 72 7 [1,2,0,0,5,4,0,0,0,0] [6] [] t7010 = true := by
  decide +kernel
def t1994 : CertTree := (.branch false t7010 [(2,t7011),(3,t7012),(6,t7013),(7,t7014),(8,t7015),(9,t7016)])
theorem t1994_ok : checkTreeNode 11 72 6 [1,2,0,0,5,4,0,0,0,0] [] [] t1994 = true := by
  dsimp only [t1994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7010_ok,t7011_ok,t7012_ok,t7013_ok,t7014_ok,t7015_ok,t7016_ok]
  decide +kernel
end Pure11L72
