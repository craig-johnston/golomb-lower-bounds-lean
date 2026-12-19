import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221126 : CertTree := (.conflictDup 0 5 6 10)
theorem t221126_ok : checkTreeNode 11 72 15 [1,3,14,10,6,2,9,13,7,5] [] [] t221126 = true := by
  decide +kernel
def t221125 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221125_ok : checkTreeNode 11 72 15 [1,3,0,10,6,2,9,13,7,5] [14] [] t221125 = true := by
  decide +kernel
def t209470 : CertTree := (.conflictDup 3 5 6 8)
theorem t209470_ok : checkTreeNode 11 72 14 [1,3,0,10,9,2,6,13,7,5] [] [] t209470 = true := by
  decide +kernel
def t209469 : CertTree := (.conflictDup 0 3 4 7)
theorem t209469_ok : checkTreeNode 11 72 14 [1,3,13,10,9,2,6,0,7,5] [] [] t209469 = true := by
  decide +kernel
def t209468 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209468_ok : checkTreeNode 11 72 14 [1,3,0,10,9,2,6,0,7,5] [13] [] t209468 = true := by
  decide +kernel
def t209467 : CertTree := (.conflictDup 1 3 8 10)
theorem t209467_ok : checkTreeNode 11 72 14 [1,3,13,10,7,2,6,12,11,5] [] [] t209467 = true := by
  decide +kernel
def t209466 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209466_ok : checkTreeNode 11 72 14 [1,3,0,10,7,2,6,12,11,5] [13] [] t209466 = true := by
  decide +kernel
def t209465 : CertTree := (.branch false t221125 [(2,t221126)])
theorem t209465_ok : checkTreeNode 11 72 14 [1,3,0,10,6,2,9,13,7,5] [] [] t209465 = true := by
  dsimp only [t209465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221125_ok,t221126_ok]
  decide +kernel
def t209464 : CertTree := (.conflictDup 0 3 4 7)
theorem t209464_ok : checkTreeNode 11 72 14 [1,3,13,10,6,2,9,0,7,5] [] [] t209464 = true := by
  decide +kernel
def t209463 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209463_ok : checkTreeNode 11 72 14 [1,3,0,10,6,2,9,0,7,5] [13] [] t209463 = true := by
  decide +kernel
def t209462 : CertTree := (.conflictDup 1 3 8 10)
theorem t209462_ok : checkTreeNode 11 72 14 [1,3,13,12,6,2,7,10,11,5] [] [] t209462 = true := by
  decide +kernel
def t209461 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209461_ok : checkTreeNode 11 72 14 [1,3,0,12,6,2,7,10,11,5] [13] [] t209461 = true := by
  decide +kernel
def t187097 : CertTree := (.branch false t209468 [(2,t209469),(7,t209470)])
theorem t187097_ok : checkTreeNode 11 72 13 [1,3,0,10,9,2,6,0,7,5] [] [] t187097 = true := by
  dsimp only [t187097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209468_ok,t209469_ok,t209470_ok]
  decide +kernel
def t187096 : CertTree := (.conflictDup 4 7 8 10)
theorem t187096_ok : checkTreeNode 11 72 13 [1,3,0,10,9,2,6,7,12,5] [] [] t187096 = true := by
  decide +kernel
def t187095 : CertTree := (.conflictDup 1 3 5 8)
theorem t187095_ok : checkTreeNode 11 72 13 [1,3,12,10,9,2,6,7,0,5] [] [] t187095 = true := by
  decide +kernel
def t187094 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t187094_ok : checkTreeNode 11 72 13 [1,3,0,10,9,2,6,7,0,5] [12] [] t187094 = true := by
  decide +kernel
def t187093 : CertTree := (.branch false t209466 [(2,t209467)])
theorem t187093_ok : checkTreeNode 11 72 13 [1,3,0,10,7,2,6,12,11,5] [] [] t187093 = true := by
  dsimp only [t187093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209466_ok,t209467_ok]
  decide +kernel
def t187092 : CertTree := (.conflictDup 0 3 8 10)
theorem t187092_ok : checkTreeNode 11 72 13 [1,3,12,10,7,2,6,0,11,5] [] [] t187092 = true := by
  decide +kernel
def t187091 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187091_ok : checkTreeNode 11 72 13 [1,3,0,10,7,2,6,0,11,5] [12] [] t187091 = true := by
  decide +kernel
def t187090 : CertTree := (.conflictDup 3 6 6 8)
theorem t187090_ok : checkTreeNode 11 72 13 [1,3,0,7,9,2,6,12,10,5] [] [] t187090 = true := by
  decide +kernel
def t187089 : CertTree := (.conflictDup 1 3 8 10)
theorem t187089_ok : checkTreeNode 11 72 13 [1,3,12,7,9,2,6,0,10,5] [] [] t187089 = true := by
  decide +kernel
def t187088 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187088_ok : checkTreeNode 11 72 13 [1,3,0,7,9,2,6,0,10,5] [12] [] t187088 = true := by
  decide +kernel
def t187087 : CertTree := (.branch false t209463 [(2,t209464),(7,t209465)])
theorem t187087_ok : checkTreeNode 11 72 13 [1,3,0,10,6,2,9,0,7,5] [] [] t187087 = true := by
  dsimp only [t187087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209463_ok,t209464_ok,t209465_ok]
  decide +kernel
def t187086 : CertTree := (.conflictDup 4 7 8 10)
theorem t187086_ok : checkTreeNode 11 72 13 [1,3,10,0,6,2,9,7,12,5] [] [] t187086 = true := by
  decide +kernel
def t187085 : CertTree := (.conflictDup 3 5 5 8)
theorem t187085_ok : checkTreeNode 11 72 13 [1,3,10,12,6,2,9,7,0,5] [] [] t187085 = true := by
  decide +kernel
def t187084 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t187084_ok : checkTreeNode 11 72 13 [1,3,10,0,6,2,9,7,0,5] [12] [] t187084 = true := by
  decide +kernel
def t187083 : CertTree := (.branch false t209461 [(2,t209462)])
theorem t187083_ok : checkTreeNode 11 72 13 [1,3,0,12,6,2,7,10,11,5] [] [] t187083 = true := by
  dsimp only [t187083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209461_ok,t209462_ok]
  decide +kernel
def t187082 : CertTree := (.conflictDup 0 3 8 10)
theorem t187082_ok : checkTreeNode 11 72 13 [1,3,12,0,6,2,7,10,11,5] [] [] t187082 = true := by
  decide +kernel
def t187081 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187081_ok : checkTreeNode 11 72 13 [1,3,0,0,6,2,7,10,11,5] [12] [] t187081 = true := by
  decide +kernel
def t156042 : CertTree := (.conflictDup 3 5 7 10)
theorem t156042_ok : checkTreeNode 11 72 12 [1,3,0,10,11,2,6,9,7,5] [] [] t156042 = true := by
  decide +kernel
def t156041 : CertTree := (.conflictDup 2 4 7 10)
theorem t156041_ok : checkTreeNode 11 72 12 [1,3,11,10,0,2,6,9,7,5] [] [] t156041 = true := by
  decide +kernel
def t156040 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156040_ok : checkTreeNode 11 72 12 [1,3,0,10,0,2,6,9,7,5] [11] [] t156040 = true := by
  decide +kernel
def t156039 : CertTree := (.advance 8 10 t187097)
theorem t156039_ok : checkTreeNode 11 72 12 [1,3,0,10,9,2,6,0,7,5] [] [] t156039 = true := by
  dsimp only [t156039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187097_ok]
  decide +kernel
def t156038 : CertTree := (.conflictDup 3 6 7 10)
theorem t156038_ok : checkTreeNode 11 72 12 [1,3,0,9,11,2,6,10,7,5] [] [] t156038 = true := by
  decide +kernel
def t156037 : CertTree := (.conflictDup 1 4 6 9)
theorem t156037_ok : checkTreeNode 11 72 12 [1,3,11,9,0,2,6,10,7,5] [] [] t156037 = true := by
  decide +kernel
def t156036 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156036_ok : checkTreeNode 11 72 12 [1,3,0,9,0,2,6,10,7,5] [11] [] t156036 = true := by
  decide +kernel
def t156035 : CertTree := (.conflictDup 0 4 7 10)
theorem t156035_ok : checkTreeNode 11 72 12 [1,3,10,9,0,2,6,11,7,5] [] [] t156035 = true := by
  decide +kernel
def t156034 : CertTree := (.conflictDup 2 4 4 7)
theorem t156034_ok : checkTreeNode 11 72 12 [1,3,10,9,11,2,6,0,7,5] [] [] t156034 = true := by
  decide +kernel
def t156033 : CertTree := (.dual 9 [(1,p 0xa94838a41878e520628c2944)] [])
theorem t156033_ok : checkTreeNode 11 72 12 [1,3,10,9,0,2,6,0,7,5] [11] [] t156033 = true := by
  decide +kernel
def t156032 : CertTree := (.branch false t187094 [(2,t187095),(8,t187096)])
theorem t156032_ok : checkTreeNode 11 72 12 [1,3,0,10,9,2,6,7,0,5] [] [] t156032 = true := by
  dsimp only [t156032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187094_ok,t187095_ok,t187096_ok]
  decide +kernel
def t156031 : CertTree := (.conflictDup 4 7 7 9)
theorem t156031_ok : checkTreeNode 11 72 12 [1,3,0,9,10,2,6,7,11,5] [] [] t156031 = true := by
  decide +kernel
def t156030 : CertTree := (.conflictDup 0 3 5 8)
theorem t156030_ok : checkTreeNode 11 72 12 [1,3,11,9,10,2,6,7,0,5] [] [] t156030 = true := by
  decide +kernel
def t156029 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156029_ok : checkTreeNode 11 72 12 [1,3,0,9,10,2,6,7,0,5] [11] [] t156029 = true := by
  decide +kernel
def t156028 : CertTree := (.conflictDup 6 8 8 10)
theorem t156028_ok : checkTreeNode 11 72 12 [1,3,0,0,7,2,6,10,11,5] [] [] t156028 = true := by
  decide +kernel
def t156027 : CertTree := (.conflictDup 3 5 5 8)
theorem t156027_ok : checkTreeNode 11 72 12 [1,3,0,11,7,2,6,10,0,5] [] [] t156027 = true := by
  decide +kernel
def t156026 : CertTree := (.conflictDup 0 3 4 7)
theorem t156026_ok : checkTreeNode 11 72 12 [1,3,11,0,7,2,6,10,0,5] [] [] t156026 = true := by
  decide +kernel
def t156025 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t156025_ok : checkTreeNode 11 72 12 [1,3,0,0,7,2,6,10,0,5] [11] [] t156025 = true := by
  decide +kernel
def t156024 : CertTree := (.branch false t187091 [(2,t187092),(7,t187093)])
theorem t156024_ok : checkTreeNode 11 72 12 [1,3,0,10,7,2,6,0,11,5] [] [] t156024 = true := by
  dsimp only [t156024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187091_ok,t187092_ok,t187093_ok]
  decide +kernel
def t156023 : CertTree := (.conflictDup 3 5 6 8)
theorem t156023_ok : checkTreeNode 11 72 12 [1,3,0,10,7,2,6,11,0,5] [] [] t156023 = true := by
  decide +kernel
def t156022 : CertTree := (.conflictDup 0 3 4 7)
theorem t156022_ok : checkTreeNode 11 72 12 [1,3,11,10,7,2,6,0,0,5] [] [] t156022 = true := by
  decide +kernel
def t156021 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t156021_ok : checkTreeNode 11 72 12 [1,3,0,10,7,2,6,0,0,5] [11] [] t156021 = true := by
  decide +kernel
def t156020 : CertTree := (.conflictDup 4 7 7 9)
theorem t156020_ok : checkTreeNode 11 72 12 [1,3,0,7,11,2,6,10,9,5] [] [] t156020 = true := by
  decide +kernel
def t156019 : CertTree := (.conflictDup 1 3 8 10)
theorem t156019_ok : checkTreeNode 11 72 12 [1,3,11,7,0,2,6,10,9,5] [] [] t156019 = true := by
  decide +kernel
def t156018 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156018_ok : checkTreeNode 11 72 12 [1,3,0,7,0,2,6,10,9,5] [11] [] t156018 = true := by
  decide +kernel
def t156017 : CertTree := (.conflictDup 3 7 7 10)
theorem t156017_ok : checkTreeNode 11 72 12 [1,3,0,7,10,2,6,11,9,5] [] [] t156017 = true := by
  decide +kernel
def t156016 : CertTree := (.conflictDup 1 3 8 10)
theorem t156016_ok : checkTreeNode 11 72 12 [1,3,11,7,10,2,6,0,9,5] [] [] t156016 = true := by
  decide +kernel
def t156015 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t156015_ok : checkTreeNode 11 72 12 [1,3,0,7,10,2,6,0,9,5] [11] [] t156015 = true := by
  decide +kernel
def t156014 : CertTree := (.branch false t187088 [(2,t187089),(7,t187090)])
theorem t156014_ok : checkTreeNode 11 72 12 [1,3,0,7,9,2,6,0,10,5] [] [] t156014 = true := by
  dsimp only [t156014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187088_ok,t187089_ok,t187090_ok]
  decide +kernel
def t156013 : CertTree := (.conflictDup 1 4 5 8)
theorem t156013_ok : checkTreeNode 11 72 12 [1,3,9,7,0,2,6,11,10,5] [] [] t156013 = true := by
  decide +kernel
def t156012 : CertTree := (.conflictDup 1 4 4 7)
theorem t156012_ok : checkTreeNode 11 72 12 [1,3,9,7,11,2,6,0,10,5] [] [] t156012 = true := by
  decide +kernel
def t156011 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t156011_ok : checkTreeNode 11 72 12 [1,3,9,7,0,2,6,0,10,5] [11] [] t156011 = true := by
  decide +kernel
def t156010 : CertTree := (.conflictDup 1 3 5 7)
theorem t156010_ok : checkTreeNode 11 72 12 [1,3,10,0,6,2,11,9,7,5] [] [] t156010 = true := by
  decide +kernel
def t156009 : CertTree := (.conflictDup 2 4 7 10)
theorem t156009_ok : checkTreeNode 11 72 12 [1,3,10,11,6,2,0,9,7,5] [] [] t156009 = true := by
  decide +kernel
def t156008 : CertTree := (.dual 9 [(1,p 0x1e39cc1ce51a2906),(2,p 0x3c73982908)] [])
theorem t156008_ok : checkTreeNode 11 72 12 [1,3,10,0,6,2,0,9,7,5] [11] [] t156008 = true := by
  decide +kernel
def t156007 : CertTree := (.advance 8 10 t187087)
theorem t156007_ok : checkTreeNode 11 72 12 [1,3,0,10,6,2,9,0,7,5] [] [] t156007 = true := by
  dsimp only [t156007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187087_ok]
  decide +kernel
def t156006 : CertTree := (.conflictDup 0 4 7 10)
theorem t156006_ok : checkTreeNode 11 72 12 [1,3,10,9,6,2,0,11,7,5] [] [] t156006 = true := by
  decide +kernel
def t156005 : CertTree := (.conflictDup 1 3 5 7)
theorem t156005_ok : checkTreeNode 11 72 12 [1,3,10,9,6,2,11,0,7,5] [] [] t156005 = true := by
  decide +kernel
def t156004 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t156004_ok : checkTreeNode 11 72 12 [1,3,10,9,6,2,0,0,7,5] [11] [] t156004 = true := by
  decide +kernel
def t156003 : CertTree := (.conflictDup 3 5 6 8)
theorem t156003_ok : checkTreeNode 11 72 12 [1,3,0,11,6,2,10,7,9,5] [] [] t156003 = true := by
  decide +kernel
def t156002 : CertTree := (.conflictDup 1 3 8 10)
theorem t156002_ok : checkTreeNode 11 72 12 [1,3,11,0,6,2,10,7,9,5] [] [] t156002 = true := by
  decide +kernel
def t156001 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t156001_ok : checkTreeNode 11 72 12 [1,3,0,0,6,2,10,7,9,5] [11] [] t156001 = true := by
  decide +kernel
def t156000 : CertTree := (.branch false t187084 [(3,t187085),(8,t187086)])
theorem t156000_ok : checkTreeNode 11 72 12 [1,3,10,0,6,2,9,7,0,5] [] [] t156000 = true := by
  dsimp only [t156000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187084_ok,t187085_ok,t187086_ok]
  decide +kernel
def t155999 : CertTree := (.conflictDup 0 3 5 7)
theorem t155999_ok : checkTreeNode 11 72 12 [1,3,9,0,6,2,11,7,10,5] [] [] t155999 = true := by
  decide +kernel
def t155998 : CertTree := (.conflictDup 3 5 7 9)
theorem t155998_ok : checkTreeNode 11 72 12 [1,3,9,11,6,2,0,7,10,5] [] [] t155998 = true := by
  decide +kernel
def t155997 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t155997_ok : checkTreeNode 11 72 12 [1,3,9,0,6,2,0,7,10,5] [11] [] t155997 = true := by
  decide +kernel
def t155996 : CertTree := (.branch false t187081 [(2,t187082),(3,t187083)])
theorem t155996_ok : checkTreeNode 11 72 12 [1,3,0,0,6,2,7,10,11,5] [] [] t155996 = true := by
  dsimp only [t155996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187081_ok,t187082_ok,t187083_ok]
  decide +kernel
def t155995 : CertTree := (.conflictDup 3 5 6 8)
theorem t155995_ok : checkTreeNode 11 72 12 [1,3,0,11,6,2,7,10,0,5] [] [] t155995 = true := by
  decide +kernel
def t155994 : CertTree := (.conflictDup 0 3 4 7)
theorem t155994_ok : checkTreeNode 11 72 12 [1,3,11,0,6,2,7,10,0,5] [] [] t155994 = true := by
  decide +kernel
def t155993 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t155993_ok : checkTreeNode 11 72 12 [1,3,0,0,6,2,7,10,0,5] [11] [] t155993 = true := by
  decide +kernel
def t155992 : CertTree := (.conflictDup 3 5 8 10)
theorem t155992_ok : checkTreeNode 11 72 12 [1,3,0,10,6,2,7,0,11,5] [] [] t155992 = true := by
  decide +kernel
def t155991 : CertTree := (.conflictDup 3 6 6 8)
theorem t155991_ok : checkTreeNode 11 72 12 [1,3,0,10,6,2,7,11,0,5] [] [] t155991 = true := by
  decide +kernel
def t155990 : CertTree := (.conflictDup 0 3 4 7)
theorem t155990_ok : checkTreeNode 11 72 12 [1,3,11,10,6,2,7,0,0,5] [] [] t155990 = true := by
  decide +kernel
def t155989 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t155989_ok : checkTreeNode 11 72 12 [1,3,0,10,6,2,7,0,0,5] [11] [] t155989 = true := by
  decide +kernel
def t155988 : CertTree := (.conflictDup 4 7 7 9)
theorem t155988_ok : checkTreeNode 11 72 12 [1,3,0,7,6,2,11,10,9,5] [] [] t155988 = true := by
  decide +kernel
def t155987 : CertTree := (.conflictDup 1 3 8 10)
theorem t155987_ok : checkTreeNode 11 72 12 [1,3,11,7,6,2,0,10,9,5] [] [] t155987 = true := by
  decide +kernel
def t155986 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t155986_ok : checkTreeNode 11 72 12 [1,3,0,7,6,2,0,10,9,5] [11] [] t155986 = true := by
  decide +kernel
def t155985 : CertTree := (.conflictDup 3 7 7 10)
theorem t155985_ok : checkTreeNode 11 72 12 [1,3,0,7,6,2,10,11,9,5] [] [] t155985 = true := by
  decide +kernel
def t155984 : CertTree := (.conflictDup 1 3 8 10)
theorem t155984_ok : checkTreeNode 11 72 12 [1,3,11,7,6,2,10,0,9,5] [] [] t155984 = true := by
  decide +kernel
def t155983 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t155983_ok : checkTreeNode 11 72 12 [1,3,0,7,6,2,10,0,9,5] [11] [] t155983 = true := by
  decide +kernel
def t155982 : CertTree := (.conflictDup 3 7 7 10)
theorem t155982_ok : checkTreeNode 11 72 12 [1,3,0,7,6,2,10,9,11,5] [] [] t155982 = true := by
  decide +kernel
def t155981 : CertTree := (.conflictDup 1 4 5 8)
theorem t155981_ok : checkTreeNode 11 72 12 [1,3,11,7,6,2,10,9,0,5] [] [] t155981 = true := by
  decide +kernel
def t155980 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t155980_ok : checkTreeNode 11 72 12 [1,3,0,7,6,2,10,9,0,5] [11] [] t155980 = true := by
  decide +kernel
def t118775 : CertTree := (.conflictDup 4 6 8 10)
theorem t118775_ok : checkTreeNode 11 72 11 [1,3,0,0,10,2,6,9,7,5] [] [] t118775 = true := by
  decide +kernel
def t118774 : CertTree := (.branch false t156040 [(2,t156041),(4,t156042)])
theorem t118774_ok : checkTreeNode 11 72 11 [1,3,0,10,0,2,6,9,7,5] [] [] t118774 = true := by
  dsimp only [t118774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156040_ok,t156041_ok,t156042_ok]
  decide +kernel
def t118773 : CertTree := (.dual 10001 [(1667,p 0x1a48841842082102),(3333,p 0x1a2108)] [])
theorem t118773_ok : checkTreeNode 11 72 11 [1,3,10,0,0,2,6,9,7,5] [] [] t118773 = true := by
  decide +kernel
def t118772 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t118772_ok : checkTreeNode 11 72 11 [1,3,0,0,0,2,6,9,7,5] [10] [] t118772 = true := by
  decide +kernel
def t118771 : CertTree := (.conflictDup 4 7 7 9)
theorem t118771_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,6,10,7,5] [] [] t118771 = true := by
  decide +kernel
def t118770 : CertTree := (.advance 4 6 t156039)
theorem t118770_ok : checkTreeNode 11 72 11 [1,3,0,10,9,2,6,0,7,5] [] [] t118770 = true := by
  dsimp only [t118770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156039_ok]
  decide +kernel
def t118769 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t118769_ok : checkTreeNode 11 72 11 [1,3,10,0,9,2,6,0,7,5] [] [] t118769 = true := by
  decide +kernel
def t118768 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t118768_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,6,0,7,5] [10] [] t118768 = true := by
  decide +kernel
def t118767 : CertTree := (.branch false t156036 [(2,t156037),(4,t156038)])
theorem t118767_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,6,10,7,5] [] [] t118767 = true := by
  dsimp only [t118767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156036_ok,t156037_ok,t156038_ok]
  decide +kernel
def t118766 : CertTree := (.conflictDup 4 6 8 10)
theorem t118766_ok : checkTreeNode 11 72 11 [1,3,0,9,10,2,6,0,7,5] [] [] t118766 = true := by
  decide +kernel
def t118765 : CertTree := (.branch false t156033 [(4,t156034),(7,t156035)])
theorem t118765_ok : checkTreeNode 11 72 11 [1,3,10,9,0,2,6,0,7,5] [] [] t118765 = true := by
  dsimp only [t118765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156033_ok,t156034_ok,t156035_ok]
  decide +kernel
def t118764 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118764_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,6,0,7,5] [10] [] t118764 = true := by
  decide +kernel
def t118763 : CertTree := (.conflictDup 5 8 8 10)
theorem t118763_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,6,7,10,5] [] [] t118763 = true := by
  decide +kernel
def t118762 : CertTree := (.advance 4 6 t156032)
theorem t118762_ok : checkTreeNode 11 72 11 [1,3,0,10,9,2,6,7,0,5] [] [] t118762 = true := by
  dsimp only [t118762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156032_ok]
  decide +kernel
def t118761 : CertTree := (.conflictDup 1 3 6 8)
theorem t118761_ok : checkTreeNode 11 72 11 [1,3,10,0,9,2,6,7,0,5] [] [] t118761 = true := by
  decide +kernel
def t118760 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t118760_ok : checkTreeNode 11 72 11 [1,3,0,0,9,2,6,7,0,5] [10] [] t118760 = true := by
  decide +kernel
def t118759 : CertTree := (.conflictDup 5 8 8 10)
theorem t118759_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,6,7,10,5] [] [] t118759 = true := by
  decide +kernel
def t118758 : CertTree := (.branch false t156029 [(2,t156030),(8,t156031)])
theorem t118758_ok : checkTreeNode 11 72 11 [1,3,0,9,10,2,6,7,0,5] [] [] t118758 = true := by
  dsimp only [t118758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156029_ok,t156030_ok,t156031_ok]
  decide +kernel
def t118757 : CertTree := (.conflictDup 1 3 6 8)
theorem t118757_ok : checkTreeNode 11 72 11 [1,3,10,9,0,2,6,7,0,5] [] [] t118757 = true := by
  decide +kernel
def t118756 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t118756_ok : checkTreeNode 11 72 11 [1,3,0,9,0,2,6,7,0,5] [10] [] t118756 = true := by
  decide +kernel
def t118755 : CertTree := (.conflictDup 4 7 8 10)
theorem t118755_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,6,0,10,5] [] [] t118755 = true := by
  decide +kernel
def t118754 : CertTree := (.branch false t156025 [(2,t156026),(3,t156027),(8,t156028)])
theorem t118754_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,6,10,0,5] [] [] t118754 = true := by
  dsimp only [t118754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156025_ok,t156026_ok,t156027_ok,t156028_ok]
  decide +kernel
def t118753 : CertTree := (.branch false t156021 [(2,t156022),(7,t156023),(8,t156024)])
theorem t118753_ok : checkTreeNode 11 72 11 [1,3,0,10,7,2,6,0,0,5] [] [] t118753 = true := by
  dsimp only [t118753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156021_ok,t156022_ok,t156023_ok,t156024_ok]
  decide +kernel
def t118752 : CertTree := (.dual 10007 [(313,p 0x555290714830a41488e41872083902),(1249,p 0x2a89083884182908),(2188,p 0x5484202108)] [])
theorem t118752_ok : checkTreeNode 11 72 11 [1,3,10,0,7,2,6,0,0,5] [] [] t118752 = true := by
  decide +kernel
def t118751 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t118751_ok : checkTreeNode 11 72 11 [1,3,0,0,7,2,6,0,0,5] [10] [] t118751 = true := by
  decide +kernel
def t118750 : CertTree := (.branch false t156018 [(2,t156019),(4,t156020)])
theorem t118750_ok : checkTreeNode 11 72 11 [1,3,0,7,0,2,6,10,9,5] [] [] t118750 = true := by
  dsimp only [t118750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156018_ok,t156019_ok,t156020_ok]
  decide +kernel
def t118749 : CertTree := (.branch false t156015 [(2,t156016),(7,t156017)])
theorem t118749_ok : checkTreeNode 11 72 11 [1,3,0,7,10,2,6,0,9,5] [] [] t118749 = true := by
  dsimp only [t118749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156015_ok,t156016_ok,t156017_ok]
  decide +kernel
def t118748 : CertTree := (.conflictDup 0 3 8 10)
theorem t118748_ok : checkTreeNode 11 72 11 [1,3,10,7,0,2,6,0,9,5] [] [] t118748 = true := by
  decide +kernel
def t118747 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t118747_ok : checkTreeNode 11 72 11 [1,3,0,7,0,2,6,0,9,5] [10] [] t118747 = true := by
  decide +kernel
def t118746 : CertTree := (.conflictDup 6 8 8 10)
theorem t118746_ok : checkTreeNode 11 72 11 [1,3,0,7,0,2,6,9,10,5] [] [] t118746 = true := by
  decide +kernel
def t118745 : CertTree := (.conflictDup 3 5 5 8)
theorem t118745_ok : checkTreeNode 11 72 11 [1,3,0,7,10,2,6,9,0,5] [] [] t118745 = true := by
  decide +kernel
def t118744 : CertTree := (.conflictDup 2 4 5 8)
theorem t118744_ok : checkTreeNode 11 72 11 [1,3,10,7,0,2,6,9,0,5] [] [] t118744 = true := by
  decide +kernel
def t118743 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t118743_ok : checkTreeNode 11 72 11 [1,3,0,7,0,2,6,9,0,5] [10] [] t118743 = true := by
  decide +kernel
def t118742 : CertTree := (.advance 4 6 t156014)
theorem t118742_ok : checkTreeNode 11 72 11 [1,3,0,7,9,2,6,0,10,5] [] [] t118742 = true := by
  dsimp only [t118742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156014_ok]
  decide +kernel
def t118741 : CertTree := (.conflictDup 3 5 6 8)
theorem t118741_ok : checkTreeNode 11 72 11 [1,3,0,7,9,2,6,10,0,5] [] [] t118741 = true := by
  decide +kernel
def t118740 : CertTree := (.conflictDup 2 4 4 7)
theorem t118740_ok : checkTreeNode 11 72 11 [1,3,10,7,9,2,6,0,0,5] [] [] t118740 = true := by
  decide +kernel
def t118739 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t118739_ok : checkTreeNode 11 72 11 [1,3,0,7,9,2,6,0,0,5] [10] [] t118739 = true := by
  decide +kernel
def t118738 : CertTree := (.branch false t156011 [(4,t156012),(7,t156013)])
theorem t118738_ok : checkTreeNode 11 72 11 [1,3,9,7,0,2,6,0,10,5] [] [] t118738 = true := by
  dsimp only [t118738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156011_ok,t156012_ok,t156013_ok]
  decide +kernel
def t118737 : CertTree := (.conflictDup 2 4 6 8)
theorem t118737_ok : checkTreeNode 11 72 11 [1,3,9,7,0,2,6,10,0,5] [] [] t118737 = true := by
  decide +kernel
def t118736 : CertTree := (.conflictDup 1 3 4 6)
theorem t118736_ok : checkTreeNode 11 72 11 [1,3,9,7,10,2,6,0,0,5] [] [] t118736 = true := by
  decide +kernel
def t118735 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t118735_ok : checkTreeNode 11 72 11 [1,3,9,7,0,2,6,0,0,5] [10] [] t118735 = true := by
  decide +kernel
def t118734 : CertTree := (.conflictDup 5 7 8 10)
theorem t118734_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,10,9,7,5] [] [] t118734 = true := by
  decide +kernel
def t118733 : CertTree := (.conflictDup 3 5 7 9)
theorem t118733_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,0,9,7,5] [] [] t118733 = true := by
  decide +kernel
def t118732 : CertTree := (.branch false t156008 [(3,t156009),(6,t156010)])
theorem t118732_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,0,9,7,5] [] [] t118732 = true := by
  dsimp only [t118732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156008_ok,t156009_ok,t156010_ok]
  decide +kernel
def t118731 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t118731_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,0,9,7,5] [10] [] t118731 = true := by
  decide +kernel
def t118730 : CertTree := (.conflictDup 4 7 7 9)
theorem t118730_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,9,10,7,5] [] [] t118730 = true := by
  decide +kernel
def t118729 : CertTree := (.advance 5 7 t156007)
theorem t118729_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,9,0,7,5] [] [] t118729 = true := by
  dsimp only [t118729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156007_ok]
  decide +kernel
def t118728 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t118728_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,9,0,7,5] [] [] t118728 = true := by
  decide +kernel
def t118727 : CertTree := (.dual 4 [(1,p 0x14840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t118727_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,9,0,7,5] [10] [] t118727 = true := by
  decide +kernel
def t118726 : CertTree := (.conflictDup 3 6 7 9)
theorem t118726_ok : checkTreeNode 11 72 11 [1,3,0,9,6,2,0,10,7,5] [] [] t118726 = true := by
  decide +kernel
def t118725 : CertTree := (.conflictDup 5 7 8 10)
theorem t118725_ok : checkTreeNode 11 72 11 [1,3,0,9,6,2,10,0,7,5] [] [] t118725 = true := by
  decide +kernel
def t118724 : CertTree := (.branch false t156004 [(6,t156005),(7,t156006)])
theorem t118724_ok : checkTreeNode 11 72 11 [1,3,10,9,6,2,0,0,7,5] [] [] t118724 = true := by
  dsimp only [t118724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156004_ok,t156005_ok,t156006_ok]
  decide +kernel
def t118723 : CertTree := (.dual 10005 [(667,p 0x2aa94730a39441c83c618830c2),(1333,p 0x842018c6)] [])
theorem t118723_ok : checkTreeNode 11 72 11 [1,3,0,9,6,2,0,0,7,5] [10] [] t118723 = true := by
  decide +kernel
def t118722 : CertTree := (.branch false t156001 [(2,t156002),(3,t156003)])
theorem t118722_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,10,7,9,5] [] [] t118722 = true := by
  dsimp only [t118722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156001_ok,t156002_ok,t156003_ok]
  decide +kernel
def t118721 : CertTree := (.conflictDup 3 5 7 9)
theorem t118721_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,0,7,9,5] [] [] t118721 = true := by
  decide +kernel
def t118720 : CertTree := (.conflictDup 0 3 8 10)
theorem t118720_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,0,7,9,5] [] [] t118720 = true := by
  decide +kernel
def t118719 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t118719_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,0,7,9,5] [10] [] t118719 = true := by
  decide +kernel
def t118718 : CertTree := (.conflictDup 4 7 7 9)
theorem t118718_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,9,7,10,5] [] [] t118718 = true := by
  decide +kernel
def t118717 : CertTree := (.conflictDup 3 5 6 8)
theorem t118717_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,9,7,0,5] [] [] t118717 = true := by
  decide +kernel
def t118716 : CertTree := (.advance 5 7 t156000)
theorem t118716_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,9,7,0,5] [] [] t118716 = true := by
  dsimp only [t118716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156000_ok]
  decide +kernel
def t118715 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t118715_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,9,7,0,5] [10] [] t118715 = true := by
  decide +kernel
def t118714 : CertTree := (.conflictDup 3 5 8 10)
theorem t118714_ok : checkTreeNode 11 72 11 [1,3,0,9,6,2,0,7,10,5] [] [] t118714 = true := by
  decide +kernel
def t118713 : CertTree := (.conflictDup 3 6 6 8)
theorem t118713_ok : checkTreeNode 11 72 11 [1,3,0,9,6,2,10,7,0,5] [] [] t118713 = true := by
  decide +kernel
def t118712 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8),(3,p 0x4a52)] [])
theorem t118712_ok : checkTreeNode 11 72 11 [1,3,10,9,6,2,0,7,0,5] [] [] t118712 = true := by
  decide +kernel
def t118711 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t118711_ok : checkTreeNode 11 72 11 [1,3,0,9,6,2,0,7,0,5] [10] [] t118711 = true := by
  decide +kernel
def t118710 : CertTree := (.branch false t155997 [(3,t155998),(6,t155999)])
theorem t118710_ok : checkTreeNode 11 72 11 [1,3,9,0,6,2,0,7,10,5] [] [] t118710 = true := by
  dsimp only [t118710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155997_ok,t155998_ok,t155999_ok]
  decide +kernel
def t118709 : CertTree := (.conflictDup 1 3 5 7)
theorem t118709_ok : checkTreeNode 11 72 11 [1,3,9,0,6,2,10,7,0,5] [] [] t118709 = true := by
  decide +kernel
def t118708 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8),(3,p 0x4a52)] [])
theorem t118708_ok : checkTreeNode 11 72 11 [1,3,9,10,6,2,0,7,0,5] [] [] t118708 = true := by
  decide +kernel
def t118707 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t118707_ok : checkTreeNode 11 72 11 [1,3,9,0,6,2,0,7,0,5] [10] [] t118707 = true := by
  decide +kernel
def t118706 : CertTree := (.conflictDup 4 7 8 10)
theorem t118706_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,7,0,10,5] [] [] t118706 = true := by
  decide +kernel
def t118705 : CertTree := (.branch false t155993 [(2,t155994),(3,t155995),(8,t155996)])
theorem t118705_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,7,10,0,5] [] [] t118705 = true := by
  dsimp only [t118705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155993_ok,t155994_ok,t155995_ok,t155996_ok]
  decide +kernel
def t118704 : CertTree := (.branch false t155989 [(2,t155990),(7,t155991),(8,t155992)])
theorem t118704_ok : checkTreeNode 11 72 11 [1,3,0,10,6,2,7,0,0,5] [] [] t118704 = true := by
  dsimp only [t118704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155989_ok,t155990_ok,t155991_ok,t155992_ok]
  decide +kernel
def t118703 : CertTree := (.dual 10007 [(313,p 0x555290714830a41488e41872083902),(1249,p 0x2a89083884182908),(2188,p 0x5484202108)] [])
theorem t118703_ok : checkTreeNode 11 72 11 [1,3,10,0,6,2,7,0,0,5] [] [] t118703 = true := by
  decide +kernel
def t118702 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t118702_ok : checkTreeNode 11 72 11 [1,3,0,0,6,2,7,0,0,5] [10] [] t118702 = true := by
  decide +kernel
def t118701 : CertTree := (.branch false t155986 [(2,t155987),(6,t155988)])
theorem t118701_ok : checkTreeNode 11 72 11 [1,3,0,7,6,2,0,10,9,5] [] [] t118701 = true := by
  dsimp only [t118701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155986_ok,t155987_ok,t155988_ok]
  decide +kernel
def t118700 : CertTree := (.branch false t155983 [(2,t155984),(7,t155985)])
theorem t118700_ok : checkTreeNode 11 72 11 [1,3,0,7,6,2,10,0,9,5] [] [] t118700 = true := by
  dsimp only [t118700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155983_ok,t155984_ok,t155985_ok]
  decide +kernel
def t118699 : CertTree := (.conflictDup 0 3 8 10)
theorem t118699_ok : checkTreeNode 11 72 11 [1,3,10,7,6,2,0,0,9,5] [] [] t118699 = true := by
  decide +kernel
def t118698 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t118698_ok : checkTreeNode 11 72 11 [1,3,0,7,6,2,0,0,9,5] [10] [] t118698 = true := by
  decide +kernel
def t118697 : CertTree := (.conflictDup 3 6 8 10)
theorem t118697_ok : checkTreeNode 11 72 11 [1,3,0,7,6,2,0,9,10,5] [] [] t118697 = true := by
  decide +kernel
def t118696 : CertTree := (.branch false t155980 [(2,t155981),(8,t155982)])
theorem t118696_ok : checkTreeNode 11 72 11 [1,3,0,7,6,2,10,9,0,5] [] [] t118696 = true := by
  dsimp only [t118696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155980_ok,t155981_ok,t155982_ok]
  decide +kernel
def t118695 : CertTree := (.conflictDup 1 3 3 5)
theorem t118695_ok : checkTreeNode 11 72 11 [1,3,10,7,6,2,0,9,0,5] [] [] t118695 = true := by
  decide +kernel
def t118694 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t118694_ok : checkTreeNode 11 72 11 [1,3,0,7,6,2,0,9,0,5] [10] [] t118694 = true := by
  decide +kernel
def t118693 : CertTree := (.conflictDup 3 6 8 10)
theorem t118693_ok : checkTreeNode 11 72 11 [1,3,0,7,6,2,9,0,10,5] [] [] t118693 = true := by
  decide +kernel
def t118692 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t118692_ok : checkTreeNode 11 72 11 [1,3,0,7,6,2,9,10,0,5] [] [] t118692 = true := by
  decide +kernel
def t118691 : CertTree := (.conflictDup 2 4 4 7)
theorem t118691_ok : checkTreeNode 11 72 11 [1,3,10,7,6,2,9,0,0,5] [] [] t118691 = true := by
  decide +kernel
def t118690 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t118690_ok : checkTreeNode 11 72 11 [1,3,0,7,6,2,9,0,0,5] [10] [] t118690 = true := by
  decide +kernel
def t80176 : CertTree := (.branch false t118772 [(2,t118773),(3,t118774),(4,t118775)])
theorem t80176_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,6,9,7,5] [] [] t80176 = true := by
  dsimp only [t80176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118772_ok,t118773_ok,t118774_ok,t118775_ok]
  decide +kernel
def t80175 : CertTree := (.branch false t118768 [(2,t118769),(3,t118770),(7,t118771)])
theorem t80175_ok : checkTreeNode 11 72 10 [1,3,0,0,9,2,6,0,7,5] [] [] t80175 = true := by
  dsimp only [t80175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118768_ok,t118769_ok,t118770_ok,t118771_ok]
  decide +kernel
def t80174 : CertTree := (.branch false t118764 [(2,t118765),(4,t118766),(7,t118767)])
theorem t80174_ok : checkTreeNode 11 72 10 [1,3,0,9,0,2,6,0,7,5] [] [] t80174 = true := by
  dsimp only [t80174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118764_ok,t118765_ok,t118766_ok,t118767_ok]
  decide +kernel
def t80173 : CertTree := (.conflictDup 1 3 8 10)
theorem t80173_ok : checkTreeNode 11 72 10 [1,3,9,0,0,2,6,0,7,5] [] [] t80173 = true := by
  decide +kernel
def t80172 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd2c418820c2),(1,p 0x842069218c6)] [])
theorem t80172_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,6,0,7,5] [9] [] t80172 = true := by
  decide +kernel
def t80171 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t80171_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,6,7,9,5] [] [] t80171 = true := by
  decide +kernel
def t80170 : CertTree := (.branch false t118760 [(2,t118761),(3,t118762),(8,t118763)])
theorem t80170_ok : checkTreeNode 11 72 10 [1,3,0,0,9,2,6,7,0,5] [] [] t80170 = true := by
  dsimp only [t80170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118760_ok,t118761_ok,t118762_ok,t118763_ok]
  decide +kernel
def t80169 : CertTree := (.branch false t118756 [(2,t118757),(4,t118758),(8,t118759)])
theorem t80169_ok : checkTreeNode 11 72 10 [1,3,0,9,0,2,6,7,0,5] [] [] t80169 = true := by
  dsimp only [t80169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118756_ok,t118757_ok,t118758_ok,t118759_ok]
  decide +kernel
def t80168 : CertTree := (.conflictDup 0 3 6 8)
theorem t80168_ok : checkTreeNode 11 72 10 [1,3,9,0,0,2,6,7,0,5] [] [] t80168 = true := by
  decide +kernel
def t80167 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t80167_ok : checkTreeNode 11 72 10 [1,3,0,0,0,2,6,7,0,5] [9] [] t80167 = true := by
  decide +kernel
def t80166 : CertTree := (.branch false t118751 [(2,t118752),(3,t118753),(7,t118754),(8,t118755)])
theorem t80166_ok : checkTreeNode 11 72 10 [1,3,0,0,7,2,6,0,0,5] [] [] t80166 = true := by
  dsimp only [t80166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118751_ok,t118752_ok,t118753_ok,t118754_ok,t118755_ok]
  decide +kernel
def t80165 : CertTree := (.branch false t118747 [(2,t118748),(4,t118749),(7,t118750)])
theorem t80165_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,6,0,9,5] [] [] t80165 = true := by
  dsimp only [t80165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118747_ok,t118748_ok,t118749_ok,t118750_ok]
  decide +kernel
def t80164 : CertTree := (.branch false t118743 [(2,t118744),(4,t118745),(8,t118746)])
theorem t80164_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,6,9,0,5] [] [] t80164 = true := by
  dsimp only [t80164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118743_ok,t118744_ok,t118745_ok,t118746_ok]
  decide +kernel
def t80163 : CertTree := (.branch false t118739 [(2,t118740),(7,t118741),(8,t118742)])
theorem t80163_ok : checkTreeNode 11 72 10 [1,3,0,7,9,2,6,0,0,5] [] [] t80163 = true := by
  dsimp only [t80163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118739_ok,t118740_ok,t118741_ok,t118742_ok]
  decide +kernel
def t80162 : CertTree := (.branch false t118735 [(4,t118736),(7,t118737),(8,t118738)])
theorem t80162_ok : checkTreeNode 11 72 10 [1,3,9,7,0,2,6,0,0,5] [] [] t80162 = true := by
  dsimp only [t80162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118735_ok,t118736_ok,t118737_ok,t118738_ok]
  decide +kernel
def t80161 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t80161_ok : checkTreeNode 11 72 10 [1,3,0,7,0,2,6,0,0,5] [9] [] t80161 = true := by
  decide +kernel
def t80160 : CertTree := (.branch false t118731 [(2,t118732),(3,t118733),(6,t118734)])
theorem t80160_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,9,7,5] [] [] t80160 = true := by
  dsimp only [t80160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118731_ok,t118732_ok,t118733_ok,t118734_ok]
  decide +kernel
def t80159 : CertTree := (.branch false t118727 [(2,t118728),(3,t118729),(7,t118730)])
theorem t80159_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,9,0,7,5] [] [] t80159 = true := by
  dsimp only [t80159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118727_ok,t118728_ok,t118729_ok,t118730_ok]
  decide +kernel
def t80158 : CertTree := (.branch false t118723 [(2,t118724),(6,t118725),(7,t118726)])
theorem t80158_ok : checkTreeNode 11 72 10 [1,3,0,9,6,2,0,0,7,5] [] [] t80158 = true := by
  dsimp only [t80158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118723_ok,t118724_ok,t118725_ok,t118726_ok]
  decide +kernel
def t80157 : CertTree := (.conflictDup 1 3 8 10)
theorem t80157_ok : checkTreeNode 11 72 10 [1,3,9,0,6,2,0,0,7,5] [] [] t80157 = true := by
  decide +kernel
def t80156 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t80156_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,0,7,5] [9] [] t80156 = true := by
  decide +kernel
def t80155 : CertTree := (.branch false t118719 [(2,t118720),(3,t118721),(6,t118722)])
theorem t80155_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,7,9,5] [] [] t80155 = true := by
  dsimp only [t80155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118719_ok,t118720_ok,t118721_ok,t118722_ok]
  decide +kernel
def t80154 : CertTree := (.branch false t118715 [(2,t118716),(3,t118717),(8,t118718)])
theorem t80154_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,9,7,0,5] [] [] t80154 = true := by
  dsimp only [t80154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118715_ok,t118716_ok,t118717_ok,t118718_ok]
  decide +kernel
def t80153 : CertTree := (.branch false t118711 [(2,t118712),(6,t118713),(8,t118714)])
theorem t80153_ok : checkTreeNode 11 72 10 [1,3,0,9,6,2,0,7,0,5] [] [] t80153 = true := by
  dsimp only [t80153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118711_ok,t118712_ok,t118713_ok,t118714_ok]
  decide +kernel
def t80152 : CertTree := (.branch false t118707 [(3,t118708),(6,t118709),(8,t118710)])
theorem t80152_ok : checkTreeNode 11 72 10 [1,3,9,0,6,2,0,7,0,5] [] [] t80152 = true := by
  dsimp only [t80152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118707_ok,t118708_ok,t118709_ok,t118710_ok]
  decide +kernel
def t80151 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t80151_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,0,7,0,5] [9] [] t80151 = true := by
  decide +kernel
def t80150 : CertTree := (.branch false t118702 [(2,t118703),(3,t118704),(7,t118705),(8,t118706)])
theorem t80150_ok : checkTreeNode 11 72 10 [1,3,0,0,6,2,7,0,0,5] [] [] t80150 = true := by
  dsimp only [t80150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118702_ok,t118703_ok,t118704_ok,t118705_ok,t118706_ok]
  decide +kernel
def t80149 : CertTree := (.branch false t118698 [(2,t118699),(6,t118700),(7,t118701)])
theorem t80149_ok : checkTreeNode 11 72 10 [1,3,0,7,6,2,0,0,9,5] [] [] t80149 = true := by
  dsimp only [t80149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118698_ok,t118699_ok,t118700_ok,t118701_ok]
  decide +kernel
def t80148 : CertTree := (.branch false t118694 [(2,t118695),(6,t118696),(8,t118697)])
theorem t80148_ok : checkTreeNode 11 72 10 [1,3,0,7,6,2,0,9,0,5] [] [] t80148 = true := by
  dsimp only [t80148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118694_ok,t118695_ok,t118696_ok,t118697_ok]
  decide +kernel
def t80147 : CertTree := (.branch false t118690 [(2,t118691),(7,t118692),(8,t118693)])
theorem t80147_ok : checkTreeNode 11 72 10 [1,3,0,7,6,2,9,0,0,5] [] [] t80147 = true := by
  dsimp only [t80147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118690_ok,t118691_ok,t118692_ok,t118693_ok]
  decide +kernel
def t80146 : CertTree := (.conflictDup 0 3 3 5)
theorem t80146_ok : checkTreeNode 11 72 10 [1,3,9,7,6,2,0,0,0,5] [] [] t80146 = true := by
  decide +kernel
def t80145 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80145_ok : checkTreeNode 11 72 10 [1,3,0,7,6,2,0,0,0,5] [9] [] t80145 = true := by
  decide +kernel
def t46522 : CertTree := (.branch false t80172 [(2,t80173),(3,t80174),(4,t80175),(7,t80176)])
theorem t46522_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,6,0,7,5] [] [] t46522 = true := by
  dsimp only [t46522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80172_ok,t80173_ok,t80174_ok,t80175_ok,t80176_ok]
  decide +kernel
def t46521 : CertTree := (.branch false t80167 [(2,t80168),(3,t80169),(4,t80170),(8,t80171)])
theorem t46521_ok : checkTreeNode 11 72 9 [1,3,0,0,0,2,6,7,0,5] [] [] t46521 = true := by
  dsimp only [t46521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80167_ok,t80168_ok,t80169_ok,t80170_ok,t80171_ok]
  decide +kernel
def t46520 : CertTree := (.advance 4 6 t80166)
theorem t46520_ok : checkTreeNode 11 72 9 [1,3,0,0,7,2,6,0,0,5] [] [] t46520 = true := by
  dsimp only [t46520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80166_ok]
  decide +kernel
def t46519 : CertTree := (.branch false t80161 [(2,t80162),(4,t80163),(7,t80164),(8,t80165)])
theorem t46519_ok : checkTreeNode 11 72 9 [1,3,0,7,0,2,6,0,0,5] [] [] t46519 = true := by
  dsimp only [t46519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80161_ok,t80162_ok,t80163_ok,t80164_ok,t80165_ok]
  decide +kernel
def t46518 : CertTree := (.branch false t80156 [(2,t80157),(3,t80158),(6,t80159),(7,t80160)])
theorem t46518_ok : checkTreeNode 11 72 9 [1,3,0,0,6,2,0,0,7,5] [] [] t46518 = true := by
  dsimp only [t46518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80156_ok,t80157_ok,t80158_ok,t80159_ok,t80160_ok]
  decide +kernel
def t46517 : CertTree := (.branch false t80151 [(2,t80152),(3,t80153),(6,t80154),(8,t80155)])
theorem t46517_ok : checkTreeNode 11 72 9 [1,3,0,0,6,2,0,7,0,5] [] [] t46517 = true := by
  dsimp only [t46517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80151_ok,t80152_ok,t80153_ok,t80154_ok,t80155_ok]
  decide +kernel
def t46516 : CertTree := (.advance 5 7 t80150)
theorem t46516_ok : checkTreeNode 11 72 9 [1,3,0,0,6,2,7,0,0,5] [] [] t46516 = true := by
  dsimp only [t46516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80150_ok]
  decide +kernel
def t46515 : CertTree := (.branch false t80145 [(2,t80146),(6,t80147),(7,t80148),(8,t80149)])
theorem t46515_ok : checkTreeNode 11 72 9 [1,3,0,7,6,2,0,0,0,5] [] [] t46515 = true := by
  dsimp only [t46515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80145_ok,t80146_ok,t80147_ok,t80148_ok,t80149_ok]
  decide +kernel
def t23129 : CertTree := (.advance 5 7 t46522)
theorem t23129_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,6,0,7,5] [] [] t23129 = true := by
  dsimp only [t23129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46522_ok]
  decide +kernel
def t23128 : CertTree := (.advance 5 7 t46521)
theorem t23128_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,6,7,0,5] [] [] t23128 = true := by
  dsimp only [t23128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46521_ok]
  decide +kernel
def t23127 : CertTree := (.advance 5 7 t46520)
theorem t23127_ok : checkTreeNode 11 72 8 [1,3,0,0,7,2,6,0,0,5] [] [] t23127 = true := by
  dsimp only [t23127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46520_ok]
  decide +kernel
def t23126 : CertTree := (.advance 5 7 t46519)
theorem t23126_ok : checkTreeNode 11 72 8 [1,3,0,7,0,2,6,0,0,5] [] [] t23126 = true := by
  dsimp only [t23126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46519_ok]
  decide +kernel
def t23125 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t23125_ok : checkTreeNode 11 72 8 [1,3,7,0,0,2,6,0,0,5] [] [] t23125 = true := by
  decide +kernel
def t23124 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t23124_ok : checkTreeNode 11 72 8 [1,3,0,0,0,2,6,0,0,5] [7] [] t23124 = true := by
  decide +kernel
def t23123 : CertTree := (.advance 4 6 t46518)
theorem t23123_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,0,0,7,5] [] [] t23123 = true := by
  dsimp only [t23123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46518_ok]
  decide +kernel
def t23122 : CertTree := (.advance 4 6 t46517)
theorem t23122_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,0,7,0,5] [] [] t23122 = true := by
  dsimp only [t23122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46517_ok]
  decide +kernel
def t23121 : CertTree := (.advance 4 6 t46516)
theorem t23121_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,7,0,0,5] [] [] t23121 = true := by
  dsimp only [t23121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46516_ok]
  decide +kernel
def t23120 : CertTree := (.advance 4 6 t46515)
theorem t23120_ok : checkTreeNode 11 72 8 [1,3,0,7,6,2,0,0,0,5] [] [] t23120 = true := by
  dsimp only [t23120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46515_ok]
  decide +kernel
def t23119 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t23119_ok : checkTreeNode 11 72 8 [1,3,7,0,6,2,0,0,0,5] [] [] t23119 = true := by
  decide +kernel
def t23118 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t23118_ok : checkTreeNode 11 72 8 [1,3,0,0,6,2,0,0,0,5] [7] [] t23118 = true := by
  decide +kernel
def t8937 : CertTree := (.branch false t23124 [(2,t23125),(3,t23126),(4,t23127),(7,t23128),(8,t23129)])
theorem t8937_ok : checkTreeNode 11 72 7 [1,3,0,0,0,2,6,0,0,5] [] [] t8937 = true := by
  dsimp only [t8937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23124_ok,t23125_ok,t23126_ok,t23127_ok,t23128_ok,t23129_ok]
  decide +kernel
def t8936 : CertTree := (.branch false t23118 [(2,t23119),(3,t23120),(6,t23121),(7,t23122),(8,t23123)])
theorem t8936_ok : checkTreeNode 11 72 7 [1,3,0,0,6,2,0,0,0,5] [] [] t8936 = true := by
  dsimp only [t8936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23118_ok,t23119_ok,t23120_ok,t23121_ok,t23122_ok,t23123_ok]
  decide +kernel
end Pure11L72
