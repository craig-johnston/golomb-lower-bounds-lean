import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203385 : CertTree := (.conflictDup 4 7 8 11)
theorem t203385_ok : checkTreeNode 12 85 15 [1,4,0,11,10,3,9,7,14,2,6] [] [] t203385 = true := by
  decide +kernel
def t203384 : CertTree := (.conflictDup 0 3 5 8)
theorem t203384_ok : checkTreeNode 12 85 15 [1,4,14,11,10,3,9,7,0,2,6] [] [] t203384 = true := by
  decide +kernel
def t203383 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203383_ok : checkTreeNode 12 85 15 [1,4,0,11,10,3,9,7,0,2,6] [14] [] t203383 = true := by
  decide +kernel
def t190933 : CertTree := (.conflictDup 5 7 8 11)
theorem t190933_ok : checkTreeNode 12 85 14 [1,7,0,11,5,10,9,3,13,2,4] [] [] t190933 = true := by
  decide +kernel
def t190932 : CertTree := (.conflictDup 2 4 4 7)
theorem t190932_ok : checkTreeNode 12 85 14 [1,7,13,11,5,10,9,3,0,2,4] [] [] t190932 = true := by
  decide +kernel
def t190931 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190931_ok : checkTreeNode 12 85 14 [1,7,0,11,5,10,9,3,0,2,4] [13] [] t190931 = true := by
  decide +kernel
def t190930 : CertTree := (.conflictDup 3 5 8 10)
theorem t190930_ok : checkTreeNode 12 85 14 [1,7,0,10,5,11,9,3,13,2,4] [] [] t190930 = true := by
  decide +kernel
def t190929 : CertTree := (.conflictDup 2 4 5 8)
theorem t190929_ok : checkTreeNode 12 85 14 [1,7,13,10,5,11,9,3,0,2,4] [] [] t190929 = true := by
  decide +kernel
def t190928 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190928_ok : checkTreeNode 12 85 14 [1,7,0,10,5,11,9,3,0,2,4] [13] [] t190928 = true := by
  decide +kernel
def t190927 : CertTree := (.conflictDup 0 3 8 11)
theorem t190927_ok : checkTreeNode 12 85 14 [1,7,11,10,5,0,9,3,13,2,4] [] [] t190927 = true := by
  decide +kernel
def t190926 : CertTree := (.conflictDup 1 3 4 6)
theorem t190926_ok : checkTreeNode 12 85 14 [1,7,11,10,5,13,9,3,0,2,4] [] [] t190926 = true := by
  decide +kernel
def t190925 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190925_ok : checkTreeNode 12 85 14 [1,7,11,10,5,0,9,3,0,2,4] [13] [] t190925 = true := by
  decide +kernel
def t190924 : CertTree := (.conflictDup 0 3 7 10)
theorem t190924_ok : checkTreeNode 12 85 14 [1,7,10,0,5,11,9,3,13,2,4] [] [] t190924 = true := by
  decide +kernel
def t190923 : CertTree := (.conflictDup 2 4 5 8)
theorem t190923_ok : checkTreeNode 12 85 14 [1,7,10,13,5,11,9,3,0,2,4] [] [] t190923 = true := by
  decide +kernel
def t190922 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190922_ok : checkTreeNode 12 85 14 [1,7,10,0,5,11,9,3,0,2,4] [13] [] t190922 = true := by
  decide +kernel
def t190921 : CertTree := (.conflictDup 0 3 7 10)
theorem t190921_ok : checkTreeNode 12 85 14 [1,7,10,11,5,0,9,3,13,2,4] [] [] t190921 = true := by
  decide +kernel
def t190920 : CertTree := (.conflictDup 0 3 4 6)
theorem t190920_ok : checkTreeNode 12 85 14 [1,7,10,11,5,13,9,3,0,2,4] [] [] t190920 = true := by
  decide +kernel
def t190919 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190919_ok : checkTreeNode 12 85 14 [1,7,10,11,5,0,9,3,0,2,4] [13] [] t190919 = true := by
  decide +kernel
def t190721 : CertTree := (.branch false t203383 [(2,t203384),(8,t203385)])
theorem t190721_ok : checkTreeNode 12 85 14 [1,4,0,11,10,3,9,7,0,2,6] [] [] t190721 = true := by
  dsimp only [t190721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203383_ok,t203384_ok,t203385_ok]
  decide +kernel
def t190720 : CertTree := (.conflictDup 3 5 8 11)
theorem t190720_ok : checkTreeNode 12 85 14 [1,4,0,10,11,3,9,7,13,2,6] [] [] t190720 = true := by
  decide +kernel
def t190719 : CertTree := (.conflictDup 2 4 4 7)
theorem t190719_ok : checkTreeNode 12 85 14 [1,4,13,10,11,3,9,7,0,2,6] [] [] t190719 = true := by
  decide +kernel
def t190718 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190718_ok : checkTreeNode 12 85 14 [1,4,0,10,11,3,9,7,0,2,6] [13] [] t190718 = true := by
  decide +kernel
def t190717 : CertTree := (.conflictDup 5 8 8 11)
theorem t190717_ok : checkTreeNode 12 85 14 [1,4,0,10,9,3,11,7,13,2,6] [] [] t190717 = true := by
  decide +kernel
def t190716 : CertTree := (.conflictDup 0 3 6 8)
theorem t190716_ok : checkTreeNode 12 85 14 [1,4,13,10,9,3,11,7,0,2,6] [] [] t190716 = true := by
  decide +kernel
def t190715 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190715_ok : checkTreeNode 12 85 14 [1,4,0,10,9,3,11,7,0,2,6] [13] [] t190715 = true := by
  decide +kernel
def t190714 : CertTree := (.conflictDup 2 4 8 11)
theorem t190714_ok : checkTreeNode 12 85 14 [1,4,11,10,9,3,0,7,13,2,6] [] [] t190714 = true := by
  decide +kernel
def t190713 : CertTree := (.conflictDup 0 3 5 7)
theorem t190713_ok : checkTreeNode 12 85 14 [1,4,11,10,9,3,13,7,0,2,6] [] [] t190713 = true := by
  decide +kernel
def t190712 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190712_ok : checkTreeNode 12 85 14 [1,4,11,10,9,3,0,7,0,2,6] [13] [] t190712 = true := by
  decide +kernel
def t190711 : CertTree := (.conflictDup 2 4 8 11)
theorem t190711_ok : checkTreeNode 12 85 14 [1,4,10,11,9,3,0,7,13,2,6] [] [] t190711 = true := by
  decide +kernel
def t190710 : CertTree := (.conflictDup 3 5 6 8)
theorem t190710_ok : checkTreeNode 12 85 14 [1,4,10,11,9,3,13,7,0,2,6] [] [] t190710 = true := by
  decide +kernel
def t190709 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190709_ok : checkTreeNode 12 85 14 [1,4,10,11,9,3,0,7,0,2,6] [13] [] t190709 = true := by
  decide +kernel
def t165991 : CertTree := (.conflictDup 0 3 7 10)
theorem t165991_ok : checkTreeNode 12 85 13 [1,9,7,0,5,0,8,3,12,2,4] [] [] t165991 = true := by
  decide +kernel
def t165990 : CertTree := (.conflictDup 0 3 4 6)
theorem t165990_ok : checkTreeNode 12 85 13 [1,9,7,0,5,12,8,3,0,2,4] [] [] t165990 = true := by
  decide +kernel
def t165989 : CertTree := (.conflictDup 0 3 3 5)
theorem t165989_ok : checkTreeNode 12 85 13 [1,9,7,12,5,0,8,3,0,2,4] [] [] t165989 = true := by
  decide +kernel
def t165988 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t165988_ok : checkTreeNode 12 85 13 [1,9,7,0,5,0,8,3,0,2,4] [12] [] t165988 = true := by
  decide +kernel
def t165987 : CertTree := (.conflictDup 6 8 8 10)
theorem t165987_ok : checkTreeNode 12 85 13 [1,9,7,0,5,8,11,3,12,2,4] [] [] t165987 = true := by
  decide +kernel
def t165986 : CertTree := (.conflictDup 2 4 5 7)
theorem t165986_ok : checkTreeNode 12 85 13 [1,9,7,12,5,8,11,3,0,2,4] [] [] t165986 = true := by
  decide +kernel
def t165985 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t165985_ok : checkTreeNode 12 85 13 [1,9,7,0,5,8,11,3,0,2,4] [12] [] t165985 = true := by
  decide +kernel
def t165984 : CertTree := (.branch false t190931 [(2,t190932),(8,t190933)])
theorem t165984_ok : checkTreeNode 12 85 13 [1,7,0,11,5,10,9,3,0,2,4] [] [] t165984 = true := by
  dsimp only [t165984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190931_ok,t190932_ok,t190933_ok]
  decide +kernel
def t165983 : CertTree := (.branch false t190928 [(2,t190929),(8,t190930)])
theorem t165983_ok : checkTreeNode 12 85 13 [1,7,0,10,5,11,9,3,0,2,4] [] [] t165983 = true := by
  dsimp only [t165983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190928_ok,t190929_ok,t190930_ok]
  decide +kernel
def t165982 : CertTree := (.branch false t190925 [(5,t190926),(8,t190927)])
theorem t165982_ok : checkTreeNode 12 85 13 [1,7,11,10,5,0,9,3,0,2,4] [] [] t165982 = true := by
  dsimp only [t165982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190925_ok,t190926_ok,t190927_ok]
  decide +kernel
def t165981 : CertTree := (.branch false t190922 [(3,t190923),(8,t190924)])
theorem t165981_ok : checkTreeNode 12 85 13 [1,7,10,0,5,11,9,3,0,2,4] [] [] t165981 = true := by
  dsimp only [t165981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190922_ok,t190923_ok,t190924_ok]
  decide +kernel
def t165980 : CertTree := (.branch false t190919 [(5,t190920),(8,t190921)])
theorem t165980_ok : checkTreeNode 12 85 13 [1,7,10,11,5,0,9,3,0,2,4] [] [] t165980 = true := by
  dsimp only [t165980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190919_ok,t190920_ok,t190921_ok]
  decide +kernel
def t165979 : CertTree := (.conflictDup 4 6 8 10)
theorem t165979_ok : checkTreeNode 12 85 13 [1,7,0,11,5,9,10,3,12,2,4] [] [] t165979 = true := by
  decide +kernel
def t165978 : CertTree := (.conflictDup 1 3 5 7)
theorem t165978_ok : checkTreeNode 12 85 13 [1,7,12,11,5,9,10,3,0,2,4] [] [] t165978 = true := by
  decide +kernel
def t165977 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165977_ok : checkTreeNode 12 85 13 [1,7,0,11,5,9,10,3,0,2,4] [12] [] t165977 = true := by
  decide +kernel
def t165976 : CertTree := (.conflictDup 1 3 8 11)
theorem t165976_ok : checkTreeNode 12 85 13 [1,7,11,10,5,9,0,3,12,2,4] [] [] t165976 = true := by
  decide +kernel
def t165975 : CertTree := (.conflictDup 3 5 6 8)
theorem t165975_ok : checkTreeNode 12 85 13 [1,7,11,10,5,9,12,3,0,2,4] [] [] t165975 = true := by
  decide +kernel
def t165974 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165974_ok : checkTreeNode 12 85 13 [1,7,11,10,5,9,0,3,0,2,4] [12] [] t165974 = true := by
  decide +kernel
def t165973 : CertTree := (.conflictDup 0 3 8 11)
theorem t165973_ok : checkTreeNode 12 85 13 [1,7,10,11,5,9,0,3,12,2,4] [] [] t165973 = true := by
  decide +kernel
def t165972 : CertTree := (.conflictDup 2 4 5 7)
theorem t165972_ok : checkTreeNode 12 85 13 [1,7,10,11,5,9,12,3,0,2,4] [] [] t165972 = true := by
  decide +kernel
def t165971 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165971_ok : checkTreeNode 12 85 13 [1,7,10,11,5,9,0,3,0,2,4] [12] [] t165971 = true := by
  decide +kernel
def t165970 : CertTree := (.conflictDup 3 5 8 10)
theorem t165970_ok : checkTreeNode 12 85 13 [1,7,0,9,5,11,10,3,12,2,4] [] [] t165970 = true := by
  decide +kernel
def t165969 : CertTree := (.conflictDup 2 4 5 7)
theorem t165969_ok : checkTreeNode 12 85 13 [1,7,12,9,5,11,10,3,0,2,4] [] [] t165969 = true := by
  decide +kernel
def t165968 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165968_ok : checkTreeNode 12 85 13 [1,7,0,9,5,11,10,3,0,2,4] [12] [] t165968 = true := by
  decide +kernel
def t165967 : CertTree := (.conflictDup 1 3 8 11)
theorem t165967_ok : checkTreeNode 12 85 13 [1,7,11,9,5,10,0,3,12,2,4] [] [] t165967 = true := by
  decide +kernel
def t165966 : CertTree := (.conflictDup 4 6 6 8)
theorem t165966_ok : checkTreeNode 12 85 13 [1,7,11,9,5,10,12,3,0,2,4] [] [] t165966 = true := by
  decide +kernel
def t165965 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165965_ok : checkTreeNode 12 85 13 [1,7,11,9,5,10,0,3,0,2,4] [12] [] t165965 = true := by
  decide +kernel
def t165964 : CertTree := (.conflictDup 6 8 8 10)
theorem t165964_ok : checkTreeNode 12 85 13 [1,7,9,0,5,10,11,3,12,2,4] [] [] t165964 = true := by
  decide +kernel
def t165963 : CertTree := (.conflictDup 2 4 5 7)
theorem t165963_ok : checkTreeNode 12 85 13 [1,7,9,12,5,10,11,3,0,2,4] [] [] t165963 = true := by
  decide +kernel
def t165962 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t165962_ok : checkTreeNode 12 85 13 [1,7,9,0,5,10,11,3,0,2,4] [12] [] t165962 = true := by
  decide +kernel
def t165537 : CertTree := (.advance 4 6 t190721)
theorem t165537_ok : checkTreeNode 12 85 13 [1,4,0,11,10,3,9,7,0,2,6] [] [] t165537 = true := by
  dsimp only [t165537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190721_ok]
  decide +kernel
def t165536 : CertTree := (.branch false t190718 [(2,t190719),(8,t190720)])
theorem t165536_ok : checkTreeNode 12 85 13 [1,4,0,10,11,3,9,7,0,2,6] [] [] t165536 = true := by
  dsimp only [t165536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190718_ok,t190719_ok,t190720_ok]
  decide +kernel
def t165535 : CertTree := (.branch false t190715 [(2,t190716),(8,t190717)])
theorem t165535_ok : checkTreeNode 12 85 13 [1,4,0,10,9,3,11,7,0,2,6] [] [] t165535 = true := by
  dsimp only [t165535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190715_ok,t190716_ok,t190717_ok]
  decide +kernel
def t165534 : CertTree := (.branch false t190712 [(6,t190713),(8,t190714)])
theorem t165534_ok : checkTreeNode 12 85 13 [1,4,11,10,9,3,0,7,0,2,6] [] [] t165534 = true := by
  dsimp only [t165534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190712_ok,t190713_ok,t190714_ok]
  decide +kernel
def t165533 : CertTree := (.branch false t190709 [(6,t190710),(8,t190711)])
theorem t165533_ok : checkTreeNode 12 85 13 [1,4,10,11,9,3,0,7,0,2,6] [] [] t165533 = true := by
  dsimp only [t165533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190709_ok,t190710_ok,t190711_ok]
  decide +kernel
def t165532 : CertTree := (.conflictDup 5 7 8 10)
theorem t165532_ok : checkTreeNode 12 85 13 [1,4,0,9,10,3,11,7,12,2,6] [] [] t165532 = true := by
  decide +kernel
def t165531 : CertTree := (.conflictDup 2 4 5 8)
theorem t165531_ok : checkTreeNode 12 85 13 [1,4,12,9,10,3,11,7,0,2,6] [] [] t165531 = true := by
  decide +kernel
def t165530 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165530_ok : checkTreeNode 12 85 13 [1,4,0,9,10,3,11,7,0,2,6] [12] [] t165530 = true := by
  decide +kernel
def t129776 : CertTree := (.conflictDup 4 6 8 10)
theorem t129776_ok : checkTreeNode 12 85 12 [1,9,0,7,5,8,0,3,11,2,4] [] [] t129776 = true := by
  decide +kernel
def t129775 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c2c518828c2),(1,p 0x18c6)] [])
theorem t129775_ok : checkTreeNode 12 85 12 [1,9,0,7,5,8,11,3,0,2,4] [] [] t129775 = true := by
  decide +kernel
def t129774 : CertTree := (.conflictDup 1 3 3 6)
theorem t129774_ok : checkTreeNode 12 85 12 [1,9,11,7,5,8,0,3,0,2,4] [] [] t129774 = true := by
  decide +kernel
def t129773 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129773_ok : checkTreeNode 12 85 12 [1,9,0,7,5,8,0,3,0,2,4] [11] [] t129773 = true := by
  decide +kernel
def t129772 : CertTree := (.dual 2 [(1,p 0x839c20c6)] [])
theorem t129772_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,0,3,11,2,4] [] [] t129772 = true := by
  decide +kernel
def t129771 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t129771_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,11,3,0,2,4] [] [] t129771 = true := by
  decide +kernel
def t129770 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t129770_ok : checkTreeNode 12 85 12 [1,8,11,7,5,10,0,3,0,2,4] [] [] t129770 = true := by
  decide +kernel
def t129769 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129769_ok : checkTreeNode 12 85 12 [1,8,0,7,5,10,0,3,0,2,4] [11] [] t129769 = true := by
  decide +kernel
def t129768 : CertTree := (.branch false t165988 [(3,t165989),(5,t165990),(8,t165991)])
theorem t129768_ok : checkTreeNode 12 85 12 [1,9,7,0,5,0,8,3,0,2,4] [] [] t129768 = true := by
  dsimp only [t129768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165988_ok,t165989_ok,t165990_ok,t165991_ok]
  decide +kernel
def t129767 : CertTree := (.conflictDup 0 3 8 11)
theorem t129767_ok : checkTreeNode 12 85 12 [1,9,7,0,5,8,0,3,11,2,4] [] [] t129767 = true := by
  decide +kernel
def t129766 : CertTree := (.branch false t165985 [(3,t165986),(8,t165987)])
theorem t129766_ok : checkTreeNode 12 85 12 [1,9,7,0,5,8,11,3,0,2,4] [] [] t129766 = true := by
  dsimp only [t129766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165985_ok,t165986_ok,t165987_ok]
  decide +kernel
def t129765 : CertTree := (.conflictDup 1 3 3 5)
theorem t129765_ok : checkTreeNode 12 85 12 [1,9,7,11,5,8,0,3,0,2,4] [] [] t129765 = true := by
  decide +kernel
def t129764 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129764_ok : checkTreeNode 12 85 12 [1,9,7,0,5,8,0,3,0,2,4] [11] [] t129764 = true := by
  decide +kernel
def t129763 : CertTree := (.conflictDup 6 8 8 10)
theorem t129763_ok : checkTreeNode 12 85 12 [1,8,7,0,5,0,10,3,11,2,4] [] [] t129763 = true := by
  decide +kernel
def t129762 : CertTree := (.conflictDup 0 3 4 6)
theorem t129762_ok : checkTreeNode 12 85 12 [1,8,7,0,5,11,10,3,0,2,4] [] [] t129762 = true := by
  decide +kernel
def t129761 : CertTree := (.conflictDup 0 3 3 5)
theorem t129761_ok : checkTreeNode 12 85 12 [1,8,7,11,5,0,10,3,0,2,4] [] [] t129761 = true := by
  decide +kernel
def t129760 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129760_ok : checkTreeNode 12 85 12 [1,8,7,0,5,0,10,3,0,2,4] [11] [] t129760 = true := by
  decide +kernel
def t129759 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t129759_ok : checkTreeNode 12 85 12 [1,7,0,0,5,10,9,3,11,2,4] [] [] t129759 = true := by
  decide +kernel
def t129758 : CertTree := (.advance 6 8 t165984)
theorem t129758_ok : checkTreeNode 12 85 12 [1,7,0,11,5,10,9,3,0,2,4] [] [] t129758 = true := by
  dsimp only [t129758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165984_ok]
  decide +kernel
def t129757 : CertTree := (.conflictDup 0 3 5 7)
theorem t129757_ok : checkTreeNode 12 85 12 [1,7,11,0,5,10,9,3,0,2,4] [] [] t129757 = true := by
  decide +kernel
def t129756 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129756_ok : checkTreeNode 12 85 12 [1,7,0,0,5,10,9,3,0,2,4] [11] [] t129756 = true := by
  decide +kernel
def t129755 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t129755_ok : checkTreeNode 12 85 12 [1,7,0,10,5,0,9,3,11,2,4] [] [] t129755 = true := by
  decide +kernel
def t129754 : CertTree := (.advance 6 8 t165983)
theorem t129754_ok : checkTreeNode 12 85 12 [1,7,0,10,5,11,9,3,0,2,4] [] [] t129754 = true := by
  dsimp only [t129754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165983_ok]
  decide +kernel
def t129753 : CertTree := (.advance 6 8 t165982)
theorem t129753_ok : checkTreeNode 12 85 12 [1,7,11,10,5,0,9,3,0,2,4] [] [] t129753 = true := by
  dsimp only [t129753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165982_ok]
  decide +kernel
def t129752 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t129752_ok : checkTreeNode 12 85 12 [1,7,0,10,5,0,9,3,0,2,4] [11] [] t129752 = true := by
  decide +kernel
def t129751 : CertTree := (.conflictDup 1 3 8 11)
theorem t129751_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,9,3,11,2,4] [] [] t129751 = true := by
  decide +kernel
def t129750 : CertTree := (.advance 6 8 t165981)
theorem t129750_ok : checkTreeNode 12 85 12 [1,7,10,0,5,11,9,3,0,2,4] [] [] t129750 = true := by
  dsimp only [t129750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165981_ok]
  decide +kernel
def t129749 : CertTree := (.advance 6 8 t165980)
theorem t129749_ok : checkTreeNode 12 85 12 [1,7,10,11,5,0,9,3,0,2,4] [] [] t129749 = true := by
  dsimp only [t129749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165980_ok]
  decide +kernel
def t129748 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129748_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,9,3,0,2,4] [11] [] t129748 = true := by
  decide +kernel
def t129747 : CertTree := (.conflictDup 6 8 8 10)
theorem t129747_ok : checkTreeNode 12 85 12 [1,7,0,0,5,9,10,3,11,2,4] [] [] t129747 = true := by
  decide +kernel
def t129746 : CertTree := (.branch false t165977 [(2,t165978),(8,t165979)])
theorem t129746_ok : checkTreeNode 12 85 12 [1,7,0,11,5,9,10,3,0,2,4] [] [] t129746 = true := by
  dsimp only [t129746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165977_ok,t165978_ok,t165979_ok]
  decide +kernel
def t129745 : CertTree := (.conflictDup 0 3 5 7)
theorem t129745_ok : checkTreeNode 12 85 12 [1,7,11,0,5,9,10,3,0,2,4] [] [] t129745 = true := by
  decide +kernel
def t129744 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129744_ok : checkTreeNode 12 85 12 [1,7,0,0,5,9,10,3,0,2,4] [11] [] t129744 = true := by
  decide +kernel
def t129743 : CertTree := (.conflictDup 4 6 7 9)
theorem t129743_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,0,3,11,2,4] [] [] t129743 = true := by
  decide +kernel
def t129742 : CertTree := (.conflictDup 4 6 6 8)
theorem t129742_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,11,3,0,2,4] [] [] t129742 = true := by
  decide +kernel
def t129741 : CertTree := (.branch false t165974 [(6,t165975),(8,t165976)])
theorem t129741_ok : checkTreeNode 12 85 12 [1,7,11,10,5,9,0,3,0,2,4] [] [] t129741 = true := by
  dsimp only [t129741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165974_ok,t165975_ok,t165976_ok]
  decide +kernel
def t129740 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129740_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,0,3,0,2,4] [11] [] t129740 = true := by
  decide +kernel
def t129739 : CertTree := (.conflictDup 1 3 8 11)
theorem t129739_ok : checkTreeNode 12 85 12 [1,7,10,0,5,9,0,3,11,2,4] [] [] t129739 = true := by
  decide +kernel
def t129738 : CertTree := (.conflictDup 4 6 6 8)
theorem t129738_ok : checkTreeNode 12 85 12 [1,7,10,0,5,9,11,3,0,2,4] [] [] t129738 = true := by
  decide +kernel
def t129737 : CertTree := (.branch false t165971 [(6,t165972),(8,t165973)])
theorem t129737_ok : checkTreeNode 12 85 12 [1,7,10,11,5,9,0,3,0,2,4] [] [] t129737 = true := by
  dsimp only [t129737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165971_ok,t165972_ok,t165973_ok]
  decide +kernel
def t129736 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129736_ok : checkTreeNode 12 85 12 [1,7,10,0,5,9,0,3,0,2,4] [11] [] t129736 = true := by
  decide +kernel
def t129735 : CertTree := (.conflictDup 6 8 8 10)
theorem t129735_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,10,3,11,2,4] [] [] t129735 = true := by
  decide +kernel
def t129734 : CertTree := (.branch false t165968 [(2,t165969),(8,t165970)])
theorem t129734_ok : checkTreeNode 12 85 12 [1,7,0,9,5,11,10,3,0,2,4] [] [] t129734 = true := by
  dsimp only [t129734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165968_ok,t165969_ok,t165970_ok]
  decide +kernel
def t129733 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t129733_ok : checkTreeNode 12 85 12 [1,7,11,9,5,0,10,3,0,2,4] [] [] t129733 = true := by
  decide +kernel
def t129732 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t129732_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,10,3,0,2,4] [11] [] t129732 = true := by
  decide +kernel
def t129731 : CertTree := (.conflictDup 3 5 7 9)
theorem t129731_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,0,3,11,2,4] [] [] t129731 = true := by
  decide +kernel
def t129730 : CertTree := (.conflictDup 3 5 6 8)
theorem t129730_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,11,3,0,2,4] [] [] t129730 = true := by
  decide +kernel
def t129729 : CertTree := (.branch false t165965 [(6,t165966),(8,t165967)])
theorem t129729_ok : checkTreeNode 12 85 12 [1,7,11,9,5,10,0,3,0,2,4] [] [] t129729 = true := by
  dsimp only [t129729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165965_ok,t165966_ok,t165967_ok]
  decide +kernel
def t129728 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129728_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,0,3,0,2,4] [11] [] t129728 = true := by
  decide +kernel
def t129727 : CertTree := (.conflictDup 0 3 8 11)
theorem t129727_ok : checkTreeNode 12 85 12 [1,7,9,0,5,0,10,3,11,2,4] [] [] t129727 = true := by
  decide +kernel
def t129726 : CertTree := (.conflictDup 1 3 4 6)
theorem t129726_ok : checkTreeNode 12 85 12 [1,7,9,0,5,11,10,3,0,2,4] [] [] t129726 = true := by
  decide +kernel
def t129725 : CertTree := (.conflictDup 1 3 3 5)
theorem t129725_ok : checkTreeNode 12 85 12 [1,7,9,11,5,0,10,3,0,2,4] [] [] t129725 = true := by
  decide +kernel
def t129724 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129724_ok : checkTreeNode 12 85 12 [1,7,9,0,5,0,10,3,0,2,4] [11] [] t129724 = true := by
  decide +kernel
def t129723 : CertTree := (.conflictDup 0 3 8 11)
theorem t129723_ok : checkTreeNode 12 85 12 [1,7,9,0,5,10,0,3,11,2,4] [] [] t129723 = true := by
  decide +kernel
def t129722 : CertTree := (.branch false t165962 [(3,t165963),(8,t165964)])
theorem t129722_ok : checkTreeNode 12 85 12 [1,7,9,0,5,10,11,3,0,2,4] [] [] t129722 = true := by
  dsimp only [t129722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165962_ok,t165963_ok,t165964_ok]
  decide +kernel
def t129721 : CertTree := (.conflictDup 1 3 3 5)
theorem t129721_ok : checkTreeNode 12 85 12 [1,7,9,11,5,10,0,3,0,2,4] [] [] t129721 = true := by
  decide +kernel
def t129720 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129720_ok : checkTreeNode 12 85 12 [1,7,9,0,5,10,0,3,0,2,4] [11] [] t129720 = true := by
  decide +kernel
def t129051 : CertTree := (.conflictDup 5 8 8 11)
theorem t129051_ok : checkTreeNode 12 85 12 [1,4,0,0,10,3,9,7,11,2,6] [] [] t129051 = true := by
  decide +kernel
def t129050 : CertTree := (.advance 5 7 t165537)
theorem t129050_ok : checkTreeNode 12 85 12 [1,4,0,11,10,3,9,7,0,2,6] [] [] t129050 = true := by
  dsimp only [t129050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165537_ok]
  decide +kernel
def t129049 : CertTree := (.conflictDup 0 3 6 8)
theorem t129049_ok : checkTreeNode 12 85 12 [1,4,11,0,10,3,9,7,0,2,6] [] [] t129049 = true := by
  decide +kernel
def t129048 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129048_ok : checkTreeNode 12 85 12 [1,4,0,0,10,3,9,7,0,2,6] [11] [] t129048 = true := by
  decide +kernel
def t129047 : CertTree := (.conflictDup 5 8 8 11)
theorem t129047_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,9,7,11,2,6] [] [] t129047 = true := by
  decide +kernel
def t129046 : CertTree := (.advance 5 7 t165536)
theorem t129046_ok : checkTreeNode 12 85 12 [1,4,0,10,11,3,9,7,0,2,6] [] [] t129046 = true := by
  dsimp only [t129046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165536_ok]
  decide +kernel
def t129045 : CertTree := (.conflictDup 0 3 6 8)
theorem t129045_ok : checkTreeNode 12 85 12 [1,4,11,10,0,3,9,7,0,2,6] [] [] t129045 = true := by
  decide +kernel
def t129044 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129044_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,9,7,0,2,6] [11] [] t129044 = true := by
  decide +kernel
def t129043 : CertTree := (.conflictDup 5 7 8 10)
theorem t129043_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,10,7,11,2,6] [] [] t129043 = true := by
  decide +kernel
def t129042 : CertTree := (.conflictDup 3 5 5 8)
theorem t129042_ok : checkTreeNode 12 85 12 [1,4,0,11,9,3,10,7,0,2,6] [] [] t129042 = true := by
  decide +kernel
def t129041 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t129041_ok : checkTreeNode 12 85 12 [1,4,11,0,9,3,10,7,0,2,6] [] [] t129041 = true := by
  decide +kernel
def t129040 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129040_ok : checkTreeNode 12 85 12 [1,4,0,0,9,3,10,7,0,2,6] [11] [] t129040 = true := by
  decide +kernel
def t129039 : CertTree := (.conflictDup 3 5 8 11)
theorem t129039_ok : checkTreeNode 12 85 12 [1,4,0,10,9,3,0,7,11,2,6] [] [] t129039 = true := by
  decide +kernel
def t129038 : CertTree := (.advance 4 6 t165535)
theorem t129038_ok : checkTreeNode 12 85 12 [1,4,0,10,9,3,11,7,0,2,6] [] [] t129038 = true := by
  dsimp only [t129038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165535_ok]
  decide +kernel
def t129037 : CertTree := (.advance 4 6 t165534)
theorem t129037_ok : checkTreeNode 12 85 12 [1,4,11,10,9,3,0,7,0,2,6] [] [] t129037 = true := by
  dsimp only [t129037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165534_ok]
  decide +kernel
def t129036 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129036_ok : checkTreeNode 12 85 12 [1,4,0,10,9,3,0,7,0,2,6] [11] [] t129036 = true := by
  decide +kernel
def t129035 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t129035_ok : checkTreeNode 12 85 12 [1,4,10,0,9,3,0,7,11,2,6] [] [] t129035 = true := by
  decide +kernel
def t129034 : CertTree := (.conflictDup 1 3 5 7)
theorem t129034_ok : checkTreeNode 12 85 12 [1,4,10,0,9,3,11,7,0,2,6] [] [] t129034 = true := by
  decide +kernel
def t129033 : CertTree := (.advance 4 6 t165533)
theorem t129033_ok : checkTreeNode 12 85 12 [1,4,10,11,9,3,0,7,0,2,6] [] [] t129033 = true := by
  dsimp only [t129033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165533_ok]
  decide +kernel
def t129032 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t129032_ok : checkTreeNode 12 85 12 [1,4,10,0,9,3,0,7,0,2,6] [11] [] t129032 = true := by
  decide +kernel
def t129031 : CertTree := (.conflictDup 5 7 8 10)
theorem t129031_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,10,7,11,2,6] [] [] t129031 = true := by
  decide +kernel
def t129030 : CertTree := (.conflictDup 3 5 5 8)
theorem t129030_ok : checkTreeNode 12 85 12 [1,4,0,9,11,3,10,7,0,2,6] [] [] t129030 = true := by
  decide +kernel
def t129029 : CertTree := (.conflictDup 2 4 5 8)
theorem t129029_ok : checkTreeNode 12 85 12 [1,4,11,9,0,3,10,7,0,2,6] [] [] t129029 = true := by
  decide +kernel
def t129028 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129028_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,10,7,0,2,6] [11] [] t129028 = true := by
  decide +kernel
def t129027 : CertTree := (.conflictDup 3 5 8 11)
theorem t129027_ok : checkTreeNode 12 85 12 [1,4,0,9,10,3,0,7,11,2,6] [] [] t129027 = true := by
  decide +kernel
def t129026 : CertTree := (.branch false t165530 [(2,t165531),(8,t165532)])
theorem t129026_ok : checkTreeNode 12 85 12 [1,4,0,9,10,3,11,7,0,2,6] [] [] t129026 = true := by
  dsimp only [t129026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165530_ok,t165531_ok,t165532_ok]
  decide +kernel
def t129025 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t129025_ok : checkTreeNode 12 85 12 [1,4,11,9,10,3,0,7,0,2,6] [] [] t129025 = true := by
  decide +kernel
def t129024 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129024_ok : checkTreeNode 12 85 12 [1,4,0,9,10,3,0,7,0,2,6] [11] [] t129024 = true := by
  decide +kernel
def t92133 : CertTree := (.branch false t129773 [(2,t129774),(6,t129775),(8,t129776)])
theorem t92133_ok : checkTreeNode 12 85 11 [1,9,0,7,5,8,0,3,0,2,4] [] [] t92133 = true := by
  dsimp only [t92133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129773_ok,t129774_ok,t129775_ok,t129776_ok]
  decide +kernel
def t92132 : CertTree := (.conflictDup 3 5 8 10)
theorem t92132_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,0,3,10,2,4] [] [] t92132 = true := by
  decide +kernel
def t92131 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t92131_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,10,3,0,2,4] [] [] t92131 = true := by
  decide +kernel
def t92130 : CertTree := (.branch false t129769 [(2,t129770),(6,t129771),(8,t129772)])
theorem t92130_ok : checkTreeNode 12 85 11 [1,8,0,7,5,10,0,3,0,2,4] [] [] t92130 = true := by
  dsimp only [t92130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129769_ok,t129770_ok,t129771_ok,t129772_ok]
  decide +kernel
def t92129 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t92129_ok : checkTreeNode 12 85 11 [1,8,10,7,5,0,0,3,0,2,4] [] [] t92129 = true := by
  decide +kernel
def t92128 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92128_ok : checkTreeNode 12 85 11 [1,8,0,7,5,0,0,3,0,2,4] [10] [] t92128 = true := by
  decide +kernel
def t92127 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t92127_ok : checkTreeNode 12 85 11 [1,0,7,0,5,9,8,3,10,2,4] [] [] t92127 = true := by
  decide +kernel
def t92126 : CertTree := (.conflictDup 2 4 5 7)
theorem t92126_ok : checkTreeNode 12 85 11 [1,0,7,10,5,9,8,3,0,2,4] [] [] t92126 = true := by
  decide +kernel
def t92125 : CertTree := (.conflictDup 0 2 6 8)
theorem t92125_ok : checkTreeNode 12 85 11 [1,10,7,0,5,9,8,3,0,2,4] [] [] t92125 = true := by
  decide +kernel
def t92124 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92124_ok : checkTreeNode 12 85 11 [1,0,7,0,5,9,8,3,0,2,4] [10] [] t92124 = true := by
  decide +kernel
def t92123 : CertTree := (.advance 6 8 t129768)
theorem t92123_ok : checkTreeNode 12 85 11 [1,9,7,0,5,0,8,3,0,2,4] [] [] t92123 = true := by
  dsimp only [t92123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129768_ok]
  decide +kernel
def t92122 : CertTree := (.conflictDup 6 8 8 10)
theorem t92122_ok : checkTreeNode 12 85 11 [1,0,7,0,5,8,9,3,10,2,4] [] [] t92122 = true := by
  decide +kernel
def t92121 : CertTree := (.conflictDup 2 4 5 7)
theorem t92121_ok : checkTreeNode 12 85 11 [1,0,7,10,5,8,9,3,0,2,4] [] [] t92121 = true := by
  decide +kernel
def t92120 : CertTree := (.conflictDup 1 3 5 7)
theorem t92120_ok : checkTreeNode 12 85 11 [1,10,7,0,5,8,9,3,0,2,4] [] [] t92120 = true := by
  decide +kernel
def t92119 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t92119_ok : checkTreeNode 12 85 11 [1,0,7,0,5,8,9,3,0,2,4] [10] [] t92119 = true := by
  decide +kernel
def t92118 : CertTree := (.branch false t129764 [(3,t129765),(6,t129766),(8,t129767)])
theorem t92118_ok : checkTreeNode 12 85 11 [1,9,7,0,5,8,0,3,0,2,4] [] [] t92118 = true := by
  dsimp only [t92118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129764_ok,t129765_ok,t129766_ok,t129767_ok]
  decide +kernel
def t92117 : CertTree := (.conflictDup 0 3 8 11)
theorem t92117_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,0,3,10,2,4] [] [] t92117 = true := by
  decide +kernel
def t92116 : CertTree := (.branch false t129760 [(3,t129761),(5,t129762),(8,t129763)])
theorem t92116_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,10,3,0,2,4] [] [] t92116 = true := by
  dsimp only [t92116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129760_ok,t129761_ok,t129762_ok,t129763_ok]
  decide +kernel
def t92115 : CertTree := (.conflictDup 1 3 4 6)
theorem t92115_ok : checkTreeNode 12 85 11 [1,8,7,0,5,10,0,3,0,2,4] [] [] t92115 = true := by
  decide +kernel
def t92114 : CertTree := (.conflictDup 1 3 3 5)
theorem t92114_ok : checkTreeNode 12 85 11 [1,8,7,10,5,0,0,3,0,2,4] [] [] t92114 = true := by
  decide +kernel
def t92113 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92113_ok : checkTreeNode 12 85 11 [1,8,7,0,5,0,0,3,0,2,4] [10] [] t92113 = true := by
  decide +kernel
def t92112 : CertTree := (.conflictDup 6 8 8 10)
theorem t92112_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,9,3,10,2,4] [] [] t92112 = true := by
  decide +kernel
def t92111 : CertTree := (.branch false t129756 [(2,t129757),(3,t129758),(8,t129759)])
theorem t92111_ok : checkTreeNode 12 85 11 [1,7,0,0,5,10,9,3,0,2,4] [] [] t92111 = true := by
  dsimp only [t92111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129756_ok,t129757_ok,t129758_ok,t129759_ok]
  decide +kernel
def t92110 : CertTree := (.branch false t129752 [(2,t129753),(5,t129754),(8,t129755)])
theorem t92110_ok : checkTreeNode 12 85 11 [1,7,0,10,5,0,9,3,0,2,4] [] [] t92110 = true := by
  dsimp only [t92110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129752_ok,t129753_ok,t129754_ok,t129755_ok]
  decide +kernel
def t92109 : CertTree := (.branch false t129748 [(3,t129749),(5,t129750),(8,t129751)])
theorem t92109_ok : checkTreeNode 12 85 11 [1,7,10,0,5,0,9,3,0,2,4] [] [] t92109 = true := by
  dsimp only [t92109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129748_ok,t129749_ok,t129750_ok,t129751_ok]
  decide +kernel
def t92108 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t92108_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,9,3,0,2,4] [10] [] t92108 = true := by
  decide +kernel
def t92107 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t92107_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,0,3,10,2,4] [] [] t92107 = true := by
  decide +kernel
def t92106 : CertTree := (.branch false t129744 [(2,t129745),(3,t129746),(8,t129747)])
theorem t92106_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,10,3,0,2,4] [] [] t92106 = true := by
  dsimp only [t92106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129744_ok,t129745_ok,t129746_ok,t129747_ok]
  decide +kernel
def t92105 : CertTree := (.branch false t129740 [(2,t129741),(6,t129742),(8,t129743)])
theorem t92105_ok : checkTreeNode 12 85 11 [1,7,0,10,5,9,0,3,0,2,4] [] [] t92105 = true := by
  dsimp only [t92105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129740_ok,t129741_ok,t129742_ok,t129743_ok]
  decide +kernel
def t92104 : CertTree := (.branch false t129736 [(3,t129737),(6,t129738),(8,t129739)])
theorem t92104_ok : checkTreeNode 12 85 11 [1,7,10,0,5,9,0,3,0,2,4] [] [] t92104 = true := by
  dsimp only [t92104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129736_ok,t129737_ok,t129738_ok,t129739_ok]
  decide +kernel
def t92103 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t92103_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,0,3,0,2,4] [10] [] t92103 = true := by
  decide +kernel
def t92102 : CertTree := (.dual 3 [(1,p 0x89e318a1c318818c2)] [])
theorem t92102_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,0,3,10,2,4] [] [] t92102 = true := by
  decide +kernel
def t92101 : CertTree := (.branch false t129732 [(2,t129733),(5,t129734),(8,t129735)])
theorem t92101_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,10,3,0,2,4] [] [] t92101 = true := by
  dsimp only [t92101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129732_ok,t129733_ok,t129734_ok,t129735_ok]
  decide +kernel
def t92100 : CertTree := (.branch false t129728 [(2,t129729),(6,t129730),(8,t129731)])
theorem t92100_ok : checkTreeNode 12 85 11 [1,7,0,9,5,10,0,3,0,2,4] [] [] t92100 = true := by
  dsimp only [t92100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129728_ok,t129729_ok,t129730_ok,t129731_ok]
  decide +kernel
def t92099 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t92099_ok : checkTreeNode 12 85 11 [1,7,10,9,5,0,0,3,0,2,4] [] [] t92099 = true := by
  decide +kernel
def t92098 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92098_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,0,3,0,2,4] [10] [] t92098 = true := by
  decide +kernel
def t92097 : CertTree := (.conflictDup 1 3 8 11)
theorem t92097_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,0,3,10,2,4] [] [] t92097 = true := by
  decide +kernel
def t92096 : CertTree := (.branch false t129724 [(3,t129725),(5,t129726),(8,t129727)])
theorem t92096_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,10,3,0,2,4] [] [] t92096 = true := by
  dsimp only [t92096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129724_ok,t129725_ok,t129726_ok,t129727_ok]
  decide +kernel
def t92095 : CertTree := (.branch false t129720 [(3,t129721),(6,t129722),(8,t129723)])
theorem t92095_ok : checkTreeNode 12 85 11 [1,7,9,0,5,10,0,3,0,2,4] [] [] t92095 = true := by
  dsimp only [t92095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129720_ok,t129721_ok,t129722_ok,t129723_ok]
  decide +kernel
def t92094 : CertTree := (.dual 8 [(1,p 0x172d282a89062863103186)] [])
theorem t92094_ok : checkTreeNode 12 85 11 [1,7,9,10,5,0,0,3,0,2,4] [] [] t92094 = true := by
  decide +kernel
def t92093 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t92093_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,0,3,0,2,4] [10] [] t92093 = true := by
  decide +kernel
def t91576 : CertTree := (.conflictDup 5 7 8 10)
theorem t91576_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,9,7,10,2,6] [] [] t91576 = true := by
  decide +kernel
def t91575 : CertTree := (.branch false t129048 [(2,t129049),(3,t129050),(8,t129051)])
theorem t91575_ok : checkTreeNode 12 85 11 [1,4,0,0,10,3,9,7,0,2,6] [] [] t91575 = true := by
  dsimp only [t91575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129048_ok,t129049_ok,t129050_ok,t129051_ok]
  decide +kernel
def t91574 : CertTree := (.branch false t129044 [(2,t129045),(4,t129046),(8,t129047)])
theorem t91574_ok : checkTreeNode 12 85 11 [1,4,0,10,0,3,9,7,0,2,6] [] [] t91574 = true := by
  dsimp only [t91574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129044_ok,t129045_ok,t129046_ok,t129047_ok]
  decide +kernel
def t91573 : CertTree := (.dual 2 [(1,p 0x29291a2108)] [])
theorem t91573_ok : checkTreeNode 12 85 11 [1,4,10,0,0,3,9,7,0,2,6] [] [] t91573 = true := by
  decide +kernel
def t91572 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t91572_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,9,7,0,2,6] [10] [] t91572 = true := by
  decide +kernel
def t91571 : CertTree := (.conflictDup 4 6 8 10)
theorem t91571_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,0,7,10,2,6] [] [] t91571 = true := by
  decide +kernel
def t91570 : CertTree := (.branch false t129040 [(2,t129041),(3,t129042),(8,t129043)])
theorem t91570_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,10,7,0,2,6] [] [] t91570 = true := by
  dsimp only [t91570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129040_ok,t129041_ok,t129042_ok,t129043_ok]
  decide +kernel
def t91569 : CertTree := (.branch false t129036 [(2,t129037),(6,t129038),(8,t129039)])
theorem t91569_ok : checkTreeNode 12 85 11 [1,4,0,10,9,3,0,7,0,2,6] [] [] t91569 = true := by
  dsimp only [t91569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129036_ok,t129037_ok,t129038_ok,t129039_ok]
  decide +kernel
def t91568 : CertTree := (.branch false t129032 [(3,t129033),(6,t129034),(8,t129035)])
theorem t91568_ok : checkTreeNode 12 85 11 [1,4,10,0,9,3,0,7,0,2,6] [] [] t91568 = true := by
  dsimp only [t91568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129032_ok,t129033_ok,t129034_ok,t129035_ok]
  decide +kernel
def t91567 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t91567_ok : checkTreeNode 12 85 11 [1,4,0,0,9,3,0,7,0,2,6] [10] [] t91567 = true := by
  decide +kernel
def t91566 : CertTree := (.dual 5 [(1,p 0x1120e61e314824418818c2)] [])
theorem t91566_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,0,7,10,2,6] [] [] t91566 = true := by
  decide +kernel
def t91565 : CertTree := (.branch false t129028 [(2,t129029),(4,t129030),(8,t129031)])
theorem t91565_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,10,7,0,2,6] [] [] t91565 = true := by
  dsimp only [t91565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129028_ok,t129029_ok,t129030_ok,t129031_ok]
  decide +kernel
def t91564 : CertTree := (.branch false t129024 [(2,t129025),(6,t129026),(8,t129027)])
theorem t91564_ok : checkTreeNode 12 85 11 [1,4,0,9,10,3,0,7,0,2,6] [] [] t91564 = true := by
  dsimp only [t91564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129024_ok,t129025_ok,t129026_ok,t129027_ok]
  decide +kernel
def t91563 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t91563_ok : checkTreeNode 12 85 11 [1,4,10,9,0,3,0,7,0,2,6] [] [] t91563 = true := by
  decide +kernel
def t91562 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91562_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,0,7,0,2,6] [10] [] t91562 = true := by
  decide +kernel
def t91561 : CertTree := (.dual 8 [(1,p 0x1120e61a68841842082102),(2,p 0xf1ce61a2108)] [])
theorem t91561_ok : checkTreeNode 12 85 11 [1,4,9,0,0,3,0,7,10,2,6] [] [] t91561 = true := by
  decide +kernel
def t91560 : CertTree := (.conflictDup 1 3 5 7)
theorem t91560_ok : checkTreeNode 12 85 11 [1,4,9,0,0,3,10,7,0,2,6] [] [] t91560 = true := by
  decide +kernel
def t91559 : CertTree := (.conflictDup 1 3 4 6)
theorem t91559_ok : checkTreeNode 12 85 11 [1,4,9,0,10,3,0,7,0,2,6] [] [] t91559 = true := by
  decide +kernel
def t91558 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t91558_ok : checkTreeNode 12 85 11 [1,4,9,10,0,3,0,7,0,2,6] [] [] t91558 = true := by
  decide +kernel
def t91557 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91557_ok : checkTreeNode 12 85 11 [1,4,9,0,0,3,0,7,0,2,6] [10] [] t91557 = true := by
  decide +kernel
def t55637 : CertTree := (.conflictDup 3 5 7 9)
theorem t55637_ok : checkTreeNode 12 85 10 [1,0,0,7,5,8,0,3,9,2,4] [] [] t55637 = true := by
  decide +kernel
def t55636 : CertTree := (.conflictDup 3 5 6 8)
theorem t55636_ok : checkTreeNode 12 85 10 [1,0,0,7,5,8,9,3,0,2,4] [] [] t55636 = true := by
  decide +kernel
def t55635 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55635_ok : checkTreeNode 12 85 10 [1,0,9,7,5,8,0,3,0,2,4] [] [] t55635 = true := by
  decide +kernel
def t55634 : CertTree := (.advance 0 2 t92133)
theorem t55634_ok : checkTreeNode 12 85 10 [1,9,0,7,5,8,0,3,0,2,4] [] [] t55634 = true := by
  dsimp only [t55634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92133_ok]
  decide +kernel
def t55633 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t55633_ok : checkTreeNode 12 85 10 [1,0,0,7,5,8,0,3,0,2,4] [9] [] t55633 = true := by
  decide +kernel
def t55632 : CertTree := (.branch false t92128 [(2,t92129),(5,t92130),(6,t92131),(8,t92132)])
theorem t55632_ok : checkTreeNode 12 85 10 [1,8,0,7,5,0,0,3,0,2,4] [] [] t55632 = true := by
  dsimp only [t55632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92128_ok,t92129_ok,t92130_ok,t92131_ok,t92132_ok]
  decide +kernel
def t55631 : CertTree := (.conflictDup 6 8 8 10)
theorem t55631_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,8,3,9,2,4] [] [] t55631 = true := by
  decide +kernel
def t55630 : CertTree := (.branch false t92124 [(1,t92125),(3,t92126),(8,t92127)])
theorem t55630_ok : checkTreeNode 12 85 10 [1,0,7,0,5,9,8,3,0,2,4] [] [] t55630 = true := by
  dsimp only [t55630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92124_ok,t92125_ok,t92126_ok,t92127_ok]
  decide +kernel
def t55629 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55629_ok : checkTreeNode 12 85 10 [1,0,7,9,5,0,8,3,0,2,4] [] [] t55629 = true := by
  decide +kernel
def t55628 : CertTree := (.advance 0 2 t92123)
theorem t55628_ok : checkTreeNode 12 85 10 [1,9,7,0,5,0,8,3,0,2,4] [] [] t55628 = true := by
  dsimp only [t55628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92123_ok]
  decide +kernel
def t55627 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55627_ok : checkTreeNode 12 85 10 [1,0,7,0,5,0,8,3,0,2,4] [9] [] t55627 = true := by
  decide +kernel
def t55626 : CertTree := (.dual 10001 [(1667,p 0x1120e60e728d10830e1882),(833,p 0x1e39cc18840a1082),(833,p 0x10840a1082)] [])
theorem t55626_ok : checkTreeNode 12 85 10 [1,0,7,0,5,8,0,3,9,2,4] [] [] t55626 = true := by
  decide +kernel
def t55625 : CertTree := (.branch false t92119 [(1,t92120),(3,t92121),(8,t92122)])
theorem t55625_ok : checkTreeNode 12 85 10 [1,0,7,0,5,8,9,3,0,2,4] [] [] t55625 = true := by
  dsimp only [t55625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92119_ok,t92120_ok,t92121_ok,t92122_ok]
  decide +kernel
def t55624 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55624_ok : checkTreeNode 12 85 10 [1,0,7,9,5,8,0,3,0,2,4] [] [] t55624 = true := by
  decide +kernel
def t55623 : CertTree := (.advance 0 2 t92118)
theorem t55623_ok : checkTreeNode 12 85 10 [1,9,7,0,5,8,0,3,0,2,4] [] [] t55623 = true := by
  dsimp only [t55623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92118_ok]
  decide +kernel
def t55622 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55622_ok : checkTreeNode 12 85 10 [1,0,7,0,5,8,0,3,0,2,4] [9] [] t55622 = true := by
  decide +kernel
def t55621 : CertTree := (.branch false t92113 [(3,t92114),(5,t92115),(6,t92116),(8,t92117)])
theorem t55621_ok : checkTreeNode 12 85 10 [1,8,7,0,5,0,0,3,0,2,4] [] [] t55621 = true := by
  dsimp only [t55621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92113_ok,t92114_ok,t92115_ok,t92116_ok,t92117_ok]
  decide +kernel
def t55620 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t55620_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,0,3,9,2,4] [] [] t55620 = true := by
  decide +kernel
def t55619 : CertTree := (.branch false t92108 [(2,t92109),(3,t92110),(5,t92111),(8,t92112)])
theorem t55619_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,9,3,0,2,4] [] [] t55619 = true := by
  dsimp only [t55619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92108_ok,t92109_ok,t92110_ok,t92111_ok,t92112_ok]
  decide +kernel
def t55618 : CertTree := (.branch false t92103 [(2,t92104),(3,t92105),(6,t92106),(8,t92107)])
theorem t55618_ok : checkTreeNode 12 85 10 [1,7,0,0,5,9,0,3,0,2,4] [] [] t55618 = true := by
  dsimp only [t55618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92103_ok,t92104_ok,t92105_ok,t92106_ok,t92107_ok]
  decide +kernel
def t55617 : CertTree := (.branch false t92098 [(2,t92099),(5,t92100),(6,t92101),(8,t92102)])
theorem t55617_ok : checkTreeNode 12 85 10 [1,7,0,9,5,0,0,3,0,2,4] [] [] t55617 = true := by
  dsimp only [t55617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92098_ok,t92099_ok,t92100_ok,t92101_ok,t92102_ok]
  decide +kernel
def t55616 : CertTree := (.branch false t92093 [(3,t92094),(5,t92095),(6,t92096),(8,t92097)])
theorem t55616_ok : checkTreeNode 12 85 10 [1,7,9,0,5,0,0,3,0,2,4] [] [] t55616 = true := by
  dsimp only [t55616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92093_ok,t92094_ok,t92095_ok,t92096_ok,t92097_ok]
  decide +kernel
def t55615 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t55615_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,0,3,0,2,4] [9] [] t55615 = true := by
  decide +kernel
def t55145 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t55145_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,7,9,2,6] [] [] t55145 = true := by
  decide +kernel
def t55144 : CertTree := (.branch false t91572 [(2,t91573),(3,t91574),(4,t91575),(8,t91576)])
theorem t55144_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,9,7,0,2,6] [] [] t55144 = true := by
  dsimp only [t55144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91572_ok,t91573_ok,t91574_ok,t91575_ok,t91576_ok]
  decide +kernel
def t55143 : CertTree := (.branch false t91567 [(2,t91568),(3,t91569),(6,t91570),(8,t91571)])
theorem t55143_ok : checkTreeNode 12 85 10 [1,4,0,0,9,3,0,7,0,2,6] [] [] t55143 = true := by
  dsimp only [t55143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91567_ok,t91568_ok,t91569_ok,t91570_ok,t91571_ok]
  decide +kernel
def t55142 : CertTree := (.branch false t91562 [(2,t91563),(4,t91564),(6,t91565),(8,t91566)])
theorem t55142_ok : checkTreeNode 12 85 10 [1,4,0,9,0,3,0,7,0,2,6] [] [] t55142 = true := by
  dsimp only [t55142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91562_ok,t91563_ok,t91564_ok,t91565_ok,t91566_ok]
  decide +kernel
def t55141 : CertTree := (.branch false t91557 [(3,t91558),(4,t91559),(6,t91560),(8,t91561)])
theorem t55141_ok : checkTreeNode 12 85 10 [1,4,9,0,0,3,0,7,0,2,6] [] [] t55141 = true := by
  dsimp only [t55141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91557_ok,t91558_ok,t91559_ok,t91560_ok,t91561_ok]
  decide +kernel
def t55140 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t55140_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,7,0,2,6] [9] [] t55140 = true := by
  decide +kernel
def t29795 : CertTree := (.dual 48 [(2,p 0x2e99062873106962882),(1,p 0x2688e62863105922082),(2,p 0x2288e62863104922082),(3,p 0x113c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t29795_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,0,3,8,2,4] [] [] t29795 = true := by
  decide +kernel
def t29794 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29794_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,8,3,0,2,4] [] [] t29794 = true := by
  decide +kernel
def t29793 : CertTree := (.branch false t55633 [(1,t55634),(2,t55635),(6,t55636),(8,t55637)])
theorem t29793_ok : checkTreeNode 12 85 9 [1,0,0,7,5,8,0,3,0,2,4] [] [] t29793 = true := by
  dsimp only [t29793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55633_ok,t55634_ok,t55635_ok,t55636_ok,t55637_ok]
  decide +kernel
def t29792 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29792_ok : checkTreeNode 12 85 9 [1,0,8,7,5,0,0,3,0,2,4] [] [] t29792 = true := by
  decide +kernel
def t29791 : CertTree := (.advance 0 2 t55632)
theorem t29791_ok : checkTreeNode 12 85 9 [1,8,0,7,5,0,0,3,0,2,4] [] [] t29791 = true := by
  dsimp only [t29791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55632_ok]
  decide +kernel
def t29790 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t29790_ok : checkTreeNode 12 85 9 [1,0,0,7,5,0,0,3,0,2,4] [8] [] t29790 = true := by
  decide +kernel
def t29789 : CertTree := (.dual 48 [(2,p 0x2e990628f1883162882),(1,p 0x2688e628d1483122082),(2,p 0x2288e628d1083122082),(3,p 0x89e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29789_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,0,3,8,2,4] [] [] t29789 = true := by
  decide +kernel
def t29788 : CertTree := (.branch false t55627 [(1,t55628),(3,t55629),(5,t55630),(8,t55631)])
theorem t29788_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,8,3,0,2,4] [] [] t29788 = true := by
  dsimp only [t29788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55627_ok,t55628_ok,t55629_ok,t55630_ok,t55631_ok]
  decide +kernel
def t29787 : CertTree := (.branch false t55622 [(1,t55623),(3,t55624),(6,t55625),(8,t55626)])
theorem t29787_ok : checkTreeNode 12 85 9 [1,0,7,0,5,8,0,3,0,2,4] [] [] t29787 = true := by
  dsimp only [t29787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55622_ok,t55623_ok,t55624_ok,t55625_ok,t55626_ok]
  decide +kernel
def t29786 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29786_ok : checkTreeNode 12 85 9 [1,0,7,8,5,0,0,3,0,2,4] [] [] t29786 = true := by
  decide +kernel
def t29785 : CertTree := (.advance 0 2 t55621)
theorem t29785_ok : checkTreeNode 12 85 9 [1,8,7,0,5,0,0,3,0,2,4] [] [] t29785 = true := by
  dsimp only [t29785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55621_ok]
  decide +kernel
def t29784 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t29784_ok : checkTreeNode 12 85 9 [1,0,7,0,5,0,0,3,0,2,4] [8] [] t29784 = true := by
  decide +kernel
def t29783 : CertTree := (.branch false t55615 [(2,t55616),(3,t55617),(5,t55618),(6,t55619),(8,t55620)])
theorem t29783_ok : checkTreeNode 12 85 9 [1,7,0,0,5,0,0,3,0,2,4] [] [] t29783 = true := by
  dsimp only [t29783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55615_ok,t55616_ok,t55617_ok,t55618_ok,t55619_ok,t55620_ok]
  decide +kernel
def t29455 : CertTree := (.branch false t55140 [(2,t55141),(3,t55142),(4,t55143),(6,t55144),(8,t55145)])
theorem t29455_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,7,0,2,6] [] [] t29455 = true := by
  dsimp only [t29455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55140_ok,t55141_ok,t55142_ok,t55143_ok,t55144_ok,t55145_ok]
  decide +kernel
def t15153 : CertTree := (.branch false t29790 [(1,t29791),(2,t29792),(5,t29793),(6,t29794),(8,t29795)])
theorem t15153_ok : checkTreeNode 12 85 8 [1,0,0,7,5,0,0,3,0,2,4] [] [] t15153 = true := by
  dsimp only [t15153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29790_ok,t29791_ok,t29792_ok,t29793_ok,t29794_ok,t29795_ok]
  decide +kernel
def t15152 : CertTree := (.branch false t29784 [(1,t29785),(3,t29786),(5,t29787),(6,t29788),(8,t29789)])
theorem t15152_ok : checkTreeNode 12 85 8 [1,0,7,0,5,0,0,3,0,2,4] [] [] t15152 = true := by
  dsimp only [t15152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29784_ok,t29785_ok,t29786_ok,t29787_ok,t29788_ok,t29789_ok]
  decide +kernel
def t15151 : CertTree := (.advance 0 2 t29783)
theorem t15151_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,0,3,0,2,4] [] [] t15151 = true := by
  dsimp only [t15151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29783_ok]
  decide +kernel
def t15150 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t15150_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,0,3,0,2,4] [7] [] t15150 = true := by
  decide +kernel
def t15001 : CertTree := (.dual 10000 [(3333,p 0x99e39cc3491c318818c2),(3334,p 0x111ce7162108),(3333,p 0x2108)] [])
theorem t15001_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,0,7,2,6] [] [] t15001 = true := by
  decide +kernel
def t15000 : CertTree := (.advance 9 11 t29455)
theorem t15000_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,7,0,2,6] [] [] t15000 = true := by
  dsimp only [t15000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29455_ok]
  decide +kernel
end Pure12L85
