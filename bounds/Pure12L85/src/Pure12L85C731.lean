import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207761 : CertTree := (.conflictDup 5 7 8 10)
theorem t207761_ok : checkTreeNode 12 85 15 [4,8,1,0,11,7,10,6,14,3,2] [] [] t207761 = true := by
  decide +kernel
def t207760 : CertTree := (.conflictDup 1 4 5 8)
theorem t207760_ok : checkTreeNode 12 85 15 [4,8,1,14,11,7,10,6,0,3,2] [] [] t207760 = true := by
  decide +kernel
def t207759 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207759_ok : checkTreeNode 12 85 15 [4,8,1,0,11,7,10,6,0,3,2] [14] [] t207759 = true := by
  decide +kernel
def t207758 : CertTree := (.dual 5 [(1,p 0x2c520c2104)] [])
theorem t207758_ok : checkTreeNode 12 85 15 [4,8,1,0,7,11,10,6,14,3,2] [] [] t207758 = true := by
  decide +kernel
def t207757 : CertTree := (.conflictDup 0 4 5 8)
theorem t207757_ok : checkTreeNode 12 85 15 [4,8,1,14,7,11,10,6,0,3,2] [] [] t207757 = true := by
  decide +kernel
def t207756 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207756_ok : checkTreeNode 12 85 15 [4,8,1,0,7,11,10,6,0,3,2] [14] [] t207756 = true := by
  decide +kernel
def t200944 : CertTree := (.branch false t207759 [(3,t207760),(8,t207761)])
theorem t200944_ok : checkTreeNode 12 85 14 [4,8,1,0,11,7,10,6,0,3,2] [] [] t200944 = true := by
  dsimp only [t200944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207759_ok,t207760_ok,t207761_ok]
  decide +kernel
def t200943 : CertTree := (.branch false t207756 [(3,t207757),(8,t207758)])
theorem t200943_ok : checkTreeNode 12 85 14 [4,8,1,0,7,11,10,6,0,3,2] [] [] t200943 = true := by
  dsimp only [t200943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207756_ok,t207757_ok,t207758_ok]
  decide +kernel
def t185016 : CertTree := (.conflictDup 6 8 8 11)
theorem t185016_ok : checkTreeNode 12 85 13 [4,9,1,0,8,7,11,6,12,3,2] [] [] t185016 = true := by
  decide +kernel
def t185015 : CertTree := (.conflictDup 0 4 4 7)
theorem t185015_ok : checkTreeNode 12 85 13 [4,9,1,12,8,7,11,6,0,3,2] [] [] t185015 = true := by
  decide +kernel
def t185014 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t185014_ok : checkTreeNode 12 85 13 [4,9,1,0,8,7,11,6,0,3,2] [12] [] t185014 = true := by
  decide +kernel
def t185013 : CertTree := (.advance 0 3 t200944)
theorem t185013_ok : checkTreeNode 12 85 13 [4,8,1,0,11,7,10,6,0,3,2] [] [] t185013 = true := by
  dsimp only [t185013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200944_ok]
  decide +kernel
def t185012 : CertTree := (.conflictDup 6 8 8 11)
theorem t185012_ok : checkTreeNode 12 85 13 [4,9,1,0,7,8,11,6,12,3,2] [] [] t185012 = true := by
  decide +kernel
def t185011 : CertTree := (.conflictDup 3 5 5 7)
theorem t185011_ok : checkTreeNode 12 85 13 [4,9,1,12,7,8,11,6,0,3,2] [] [] t185011 = true := by
  decide +kernel
def t185010 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t185010_ok : checkTreeNode 12 85 13 [4,9,1,0,7,8,11,6,0,3,2] [12] [] t185010 = true := by
  decide +kernel
def t185009 : CertTree := (.advance 0 3 t200943)
theorem t185009_ok : checkTreeNode 12 85 13 [4,8,1,0,7,11,10,6,0,3,2] [] [] t185009 = true := by
  dsimp only [t185009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200943_ok]
  decide +kernel
def t155903 : CertTree := (.conflictDup 0 3 8 10)
theorem t155903_ok : checkTreeNode 12 85 12 [4,9,1,0,8,7,0,6,11,3,2] [] [] t155903 = true := by
  decide +kernel
def t155902 : CertTree := (.branch false t185014 [(3,t185015),(8,t185016)])
theorem t155902_ok : checkTreeNode 12 85 12 [4,9,1,0,8,7,11,6,0,3,2] [] [] t155902 = true := by
  dsimp only [t155902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185014_ok,t185015_ok,t185016_ok]
  decide +kernel
def t155901 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t155901_ok : checkTreeNode 12 85 12 [4,9,1,11,8,7,0,6,0,3,2] [] [] t155901 = true := by
  decide +kernel
def t155900 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155900_ok : checkTreeNode 12 85 12 [4,9,1,0,8,7,0,6,0,3,2] [11] [] t155900 = true := by
  decide +kernel
def t155899 : CertTree := (.conflictDup 6 8 8 11)
theorem t155899_ok : checkTreeNode 12 85 12 [4,8,1,0,0,7,10,6,11,3,2] [] [] t155899 = true := by
  decide +kernel
def t155898 : CertTree := (.advance 0 2 t185013)
theorem t155898_ok : checkTreeNode 12 85 12 [4,8,1,0,11,7,10,6,0,3,2] [] [] t155898 = true := by
  dsimp only [t155898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185013_ok]
  decide +kernel
def t155897 : CertTree := (.conflictDup 0 2 2 4)
theorem t155897_ok : checkTreeNode 12 85 12 [4,8,1,11,0,7,10,6,0,3,2] [] [] t155897 = true := by
  decide +kernel
def t155896 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t155896_ok : checkTreeNode 12 85 12 [4,8,1,0,0,7,10,6,0,3,2] [11] [] t155896 = true := by
  decide +kernel
def t155895 : CertTree := (.conflictDup 4 6 7 9)
theorem t155895_ok : checkTreeNode 12 85 12 [4,8,1,0,10,7,0,6,11,3,2] [] [] t155895 = true := by
  decide +kernel
def t155894 : CertTree := (.conflictDup 4 6 6 8)
theorem t155894_ok : checkTreeNode 12 85 12 [4,8,1,0,10,7,11,6,0,3,2] [] [] t155894 = true := by
  decide +kernel
def t155893 : CertTree := (.conflictDup 0 2 2 4)
theorem t155893_ok : checkTreeNode 12 85 12 [4,8,1,11,10,7,0,6,0,3,2] [] [] t155893 = true := by
  decide +kernel
def t155892 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155892_ok : checkTreeNode 12 85 12 [4,8,1,0,10,7,0,6,0,3,2] [11] [] t155892 = true := by
  decide +kernel
def t155891 : CertTree := (.conflictDup 0 3 8 10)
theorem t155891_ok : checkTreeNode 12 85 12 [4,9,1,0,7,8,0,6,11,3,2] [] [] t155891 = true := by
  decide +kernel
def t155890 : CertTree := (.branch false t185010 [(3,t185011),(8,t185012)])
theorem t155890_ok : checkTreeNode 12 85 12 [4,9,1,0,7,8,11,6,0,3,2] [] [] t155890 = true := by
  dsimp only [t155890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185010_ok,t185011_ok,t185012_ok]
  decide +kernel
def t155889 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t155889_ok : checkTreeNode 12 85 12 [4,9,1,11,7,8,0,6,0,3,2] [] [] t155889 = true := by
  decide +kernel
def t155888 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155888_ok : checkTreeNode 12 85 12 [4,9,1,0,7,8,0,6,0,3,2] [11] [] t155888 = true := by
  decide +kernel
def t155887 : CertTree := (.conflictDup 6 8 8 11)
theorem t155887_ok : checkTreeNode 12 85 12 [4,8,1,0,7,0,10,6,11,3,2] [] [] t155887 = true := by
  decide +kernel
def t155886 : CertTree := (.advance 0 2 t185009)
theorem t155886_ok : checkTreeNode 12 85 12 [4,8,1,0,7,11,10,6,0,3,2] [] [] t155886 = true := by
  dsimp only [t155886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185009_ok]
  decide +kernel
def t155885 : CertTree := (.conflictDup 0 2 2 4)
theorem t155885_ok : checkTreeNode 12 85 12 [4,8,1,11,7,0,10,6,0,3,2] [] [] t155885 = true := by
  decide +kernel
def t155884 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155884_ok : checkTreeNode 12 85 12 [4,8,1,0,7,0,10,6,0,3,2] [11] [] t155884 = true := by
  decide +kernel
def t155883 : CertTree := (.conflictDup 4 6 7 9)
theorem t155883_ok : checkTreeNode 12 85 12 [4,8,1,0,7,10,0,6,11,3,2] [] [] t155883 = true := by
  decide +kernel
def t155882 : CertTree := (.conflictDup 4 6 6 8)
theorem t155882_ok : checkTreeNode 12 85 12 [4,8,1,0,7,10,11,6,0,3,2] [] [] t155882 = true := by
  decide +kernel
def t155881 : CertTree := (.conflictDup 0 2 2 4)
theorem t155881_ok : checkTreeNode 12 85 12 [4,8,1,11,7,10,0,6,0,3,2] [] [] t155881 = true := by
  decide +kernel
def t155880 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155880_ok : checkTreeNode 12 85 12 [4,8,1,0,7,10,0,6,0,3,2] [11] [] t155880 = true := by
  decide +kernel
def t116038 : CertTree := (.conflictDup 6 8 8 10)
theorem t116038_ok : checkTreeNode 12 85 11 [2,3,0,1,0,8,6,10,9,7,4] [] [] t116038 = true := by
  decide +kernel
def t116037 : CertTree := (.conflictDup 3 5 9 11)
theorem t116037_ok : checkTreeNode 12 85 11 [2,3,0,1,10,8,6,0,9,7,4] [] [] t116037 = true := by
  decide +kernel
def t116036 : CertTree := (.conflictDup 2 4 9 11)
theorem t116036_ok : checkTreeNode 12 85 11 [2,3,10,1,0,8,6,0,9,7,4] [] [] t116036 = true := by
  decide +kernel
def t116035 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116035_ok : checkTreeNode 12 85 11 [2,3,0,1,0,8,6,0,9,7,4] [10] [] t116035 = true := by
  decide +kernel
def t116034 : CertTree := (.dual 10002 [(390,p 0x22414834618828c2),(129,p 0x1e39482c518820c2),(780,p 0x1e314824418820c2)] [])
theorem t116034_ok : checkTreeNode 12 85 11 [2,3,0,1,0,8,6,9,10,7,4] [] [] t116034 = true := by
  decide +kernel
def t116033 : CertTree := (.conflictDup 3 5 9 11)
theorem t116033_ok : checkTreeNode 12 85 11 [2,3,0,1,10,8,6,9,0,7,4] [] [] t116033 = true := by
  decide +kernel
def t116032 : CertTree := (.conflictDup 2 4 9 11)
theorem t116032_ok : checkTreeNode 12 85 11 [2,3,10,1,0,8,6,9,0,7,4] [] [] t116032 = true := by
  decide +kernel
def t116031 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116031_ok : checkTreeNode 12 85 11 [2,3,0,1,0,8,6,9,0,7,4] [10] [] t116031 = true := by
  decide +kernel
def t116030 : CertTree := (.conflictDup 6 8 8 11)
theorem t116030_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,10,9,8,7,4] [] [] t116030 = true := by
  decide +kernel
def t116029 : CertTree := (.conflictDup 3 5 9 11)
theorem t116029_ok : checkTreeNode 12 85 11 [2,3,0,1,10,6,0,9,8,7,4] [] [] t116029 = true := by
  decide +kernel
def t116028 : CertTree := (.conflictDup 2 4 9 11)
theorem t116028_ok : checkTreeNode 12 85 11 [2,3,10,1,0,6,0,9,8,7,4] [] [] t116028 = true := by
  decide +kernel
def t116027 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116027_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,0,9,8,7,4] [10] [] t116027 = true := by
  decide +kernel
def t116026 : CertTree := (.conflictDup 5 7 8 10)
theorem t116026_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,10,8,9,7,4] [] [] t116026 = true := by
  decide +kernel
def t116025 : CertTree := (.conflictDup 3 5 9 11)
theorem t116025_ok : checkTreeNode 12 85 11 [2,3,0,1,10,6,0,8,9,7,4] [] [] t116025 = true := by
  decide +kernel
def t116024 : CertTree := (.conflictDup 2 4 9 11)
theorem t116024_ok : checkTreeNode 12 85 11 [2,3,10,1,0,6,0,8,9,7,4] [] [] t116024 = true := by
  decide +kernel
def t116023 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116023_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,0,8,9,7,4] [10] [] t116023 = true := by
  decide +kernel
def t116022 : CertTree := (.conflictDup 6 8 8 10)
theorem t116022_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,9,8,10,7,4] [] [] t116022 = true := by
  decide +kernel
def t116021 : CertTree := (.conflictDup 3 5 9 11)
theorem t116021_ok : checkTreeNode 12 85 11 [2,3,0,1,10,6,9,8,0,7,4] [] [] t116021 = true := by
  decide +kernel
def t116020 : CertTree := (.conflictDup 2 4 9 11)
theorem t116020_ok : checkTreeNode 12 85 11 [2,3,10,1,0,6,9,8,0,7,4] [] [] t116020 = true := by
  decide +kernel
def t116019 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116019_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,9,8,0,7,4] [10] [] t116019 = true := by
  decide +kernel
def t116018 : CertTree := (.dual 9999 [(244,p 0x22414834618828c2),(732,p 0x1e394824418820c2),(487,p 0x1e314824418820c2)] [])
theorem t116018_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,8,10,9,7,4] [] [] t116018 = true := by
  decide +kernel
def t116017 : CertTree := (.conflictDup 3 5 9 11)
theorem t116017_ok : checkTreeNode 12 85 11 [2,3,0,1,10,6,8,0,9,7,4] [] [] t116017 = true := by
  decide +kernel
def t116016 : CertTree := (.conflictDup 2 4 9 11)
theorem t116016_ok : checkTreeNode 12 85 11 [2,3,10,1,0,6,8,0,9,7,4] [] [] t116016 = true := by
  decide +kernel
def t116015 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116015_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,8,0,9,7,4] [10] [] t116015 = true := by
  decide +kernel
def t116014 : CertTree := (.conflictDup 6 8 8 10)
theorem t116014_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,8,9,10,7,4] [] [] t116014 = true := by
  decide +kernel
def t116013 : CertTree := (.conflictDup 3 5 9 11)
theorem t116013_ok : checkTreeNode 12 85 11 [2,3,0,1,10,6,8,9,0,7,4] [] [] t116013 = true := by
  decide +kernel
def t116012 : CertTree := (.conflictDup 2 4 9 11)
theorem t116012_ok : checkTreeNode 12 85 11 [2,3,10,1,0,6,8,9,0,7,4] [] [] t116012 = true := by
  decide +kernel
def t116011 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116011_ok : checkTreeNode 12 85 11 [2,3,0,1,0,6,8,9,0,7,4] [10] [] t116011 = true := by
  decide +kernel
def t116010 : CertTree := (.conflictDup 5 7 8 11)
theorem t116010_ok : checkTreeNode 12 85 11 [4,0,1,0,9,8,7,6,10,3,2] [] [] t116010 = true := by
  decide +kernel
def t116009 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t116009_ok : checkTreeNode 12 85 11 [4,0,1,10,9,8,7,6,0,3,2] [] [] t116009 = true := by
  decide +kernel
def t116008 : CertTree := (.conflictDup 0 3 5 7)
theorem t116008_ok : checkTreeNode 12 85 11 [4,10,1,0,9,8,7,6,0,3,2] [] [] t116008 = true := by
  decide +kernel
def t116007 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t116007_ok : checkTreeNode 12 85 11 [4,0,1,0,9,8,7,6,0,3,2] [10] [] t116007 = true := by
  decide +kernel
def t116006 : CertTree := (.conflictDup 5 7 8 11)
theorem t116006_ok : checkTreeNode 12 85 11 [4,0,1,0,9,7,8,6,10,3,2] [] [] t116006 = true := by
  decide +kernel
def t116005 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t116005_ok : checkTreeNode 12 85 11 [4,0,1,10,9,7,8,6,0,3,2] [] [] t116005 = true := by
  decide +kernel
def t116004 : CertTree := (.conflictDup 0 2 6 8)
theorem t116004_ok : checkTreeNode 12 85 11 [4,10,1,0,9,7,8,6,0,3,2] [] [] t116004 = true := by
  decide +kernel
def t116003 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t116003_ok : checkTreeNode 12 85 11 [4,0,1,0,9,7,8,6,0,3,2] [10] [] t116003 = true := by
  decide +kernel
def t116002 : CertTree := (.branch false t155900 [(3,t155901),(6,t155902),(8,t155903)])
theorem t116002_ok : checkTreeNode 12 85 11 [4,9,1,0,8,7,0,6,0,3,2] [] [] t116002 = true := by
  dsimp only [t116002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155900_ok,t155901_ok,t155902_ok,t155903_ok]
  decide +kernel
def t116001 : CertTree := (.conflictDup 0 3 8 10)
theorem t116001_ok : checkTreeNode 12 85 11 [4,8,1,0,0,7,0,6,10,3,2] [] [] t116001 = true := by
  decide +kernel
def t116000 : CertTree := (.branch false t155896 [(3,t155897),(4,t155898),(8,t155899)])
theorem t116000_ok : checkTreeNode 12 85 11 [4,8,1,0,0,7,10,6,0,3,2] [] [] t116000 = true := by
  dsimp only [t116000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155896_ok,t155897_ok,t155898_ok,t155899_ok]
  decide +kernel
def t115999 : CertTree := (.branch false t155892 [(3,t155893),(6,t155894),(8,t155895)])
theorem t115999_ok : checkTreeNode 12 85 11 [4,8,1,0,10,7,0,6,0,3,2] [] [] t115999 = true := by
  dsimp only [t115999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155892_ok,t155893_ok,t155894_ok,t155895_ok]
  decide +kernel
def t115998 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t115998_ok : checkTreeNode 12 85 11 [4,8,1,10,0,7,0,6,0,3,2] [] [] t115998 = true := by
  decide +kernel
def t115997 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t115997_ok : checkTreeNode 12 85 11 [4,8,1,0,0,7,0,6,0,3,2] [10] [] t115997 = true := by
  decide +kernel
def t115996 : CertTree := (.branch false t155888 [(3,t155889),(6,t155890),(8,t155891)])
theorem t115996_ok : checkTreeNode 12 85 11 [4,9,1,0,7,8,0,6,0,3,2] [] [] t115996 = true := by
  dsimp only [t115996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155888_ok,t155889_ok,t155890_ok,t155891_ok]
  decide +kernel
def t115995 : CertTree := (.conflictDup 0 3 8 10)
theorem t115995_ok : checkTreeNode 12 85 11 [4,8,1,0,7,0,0,6,10,3,2] [] [] t115995 = true := by
  decide +kernel
def t115994 : CertTree := (.branch false t155884 [(3,t155885),(5,t155886),(8,t155887)])
theorem t115994_ok : checkTreeNode 12 85 11 [4,8,1,0,7,0,10,6,0,3,2] [] [] t115994 = true := by
  dsimp only [t115994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155884_ok,t155885_ok,t155886_ok,t155887_ok]
  decide +kernel
def t115993 : CertTree := (.branch false t155880 [(3,t155881),(6,t155882),(8,t155883)])
theorem t115993_ok : checkTreeNode 12 85 11 [4,8,1,0,7,10,0,6,0,3,2] [] [] t115993 = true := by
  dsimp only [t115993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155880_ok,t155881_ok,t155882_ok,t155883_ok]
  decide +kernel
def t115992 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t115992_ok : checkTreeNode 12 85 11 [4,8,1,10,7,0,0,6,0,3,2] [] [] t115992 = true := by
  decide +kernel
def t115991 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t115991_ok : checkTreeNode 12 85 11 [4,8,1,0,7,0,0,6,0,3,2] [10] [] t115991 = true := by
  decide +kernel
def t76909 : CertTree := (.conflictDup 6 8 8 11)
theorem t76909_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,8,9,6,7,4] [] [] t76909 = true := by
  decide +kernel
def t76908 : CertTree := (.conflictDup 5 7 8 11)
theorem t76908_ok : checkTreeNode 12 85 10 [2,3,0,1,0,9,8,0,6,7,4] [] [] t76908 = true := by
  decide +kernel
def t76907 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t76907_ok : checkTreeNode 12 85 10 [2,3,0,1,9,0,8,0,6,7,4] [] [] t76907 = true := by
  decide +kernel
def t76906 : CertTree := (.conflictDup 1 4 8 10)
theorem t76906_ok : checkTreeNode 12 85 10 [2,3,9,1,0,0,8,0,6,7,4] [] [] t76906 = true := by
  decide +kernel
def t76905 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76905_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,8,0,6,7,4] [9] [] t76905 = true := by
  decide +kernel
def t76904 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t76904_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,0,9,6,7,4] [] [] t76904 = true := by
  decide +kernel
def t76903 : CertTree := (.conflictDup 5 7 8 11)
theorem t76903_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,9,0,6,7,4] [] [] t76903 = true := by
  decide +kernel
def t76902 : CertTree := (.conflictDup 4 6 8 11)
theorem t76902_ok : checkTreeNode 12 85 10 [2,3,0,1,9,8,0,0,6,7,4] [] [] t76902 = true := by
  decide +kernel
def t76901 : CertTree := (.conflictDup 1 4 8 10)
theorem t76901_ok : checkTreeNode 12 85 10 [2,3,9,1,0,8,0,0,6,7,4] [] [] t76901 = true := by
  decide +kernel
def t76900 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76900_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,0,0,6,7,4] [9] [] t76900 = true := by
  decide +kernel
def t76899 : CertTree := (.conflictDup 6 8 8 10)
theorem t76899_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,6,9,8,7,4] [] [] t76899 = true := by
  decide +kernel
def t76898 : CertTree := (.conflictDup 5 7 8 10)
theorem t76898_ok : checkTreeNode 12 85 10 [2,3,0,1,0,9,6,0,8,7,4] [] [] t76898 = true := by
  decide +kernel
def t76897 : CertTree := (.dual 8 [(1,p 0x2e520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t76897_ok : checkTreeNode 12 85 10 [2,3,0,1,9,0,6,0,8,7,4] [] [] t76897 = true := by
  decide +kernel
def t76896 : CertTree := (.conflictDup 0 4 8 10)
theorem t76896_ok : checkTreeNode 12 85 10 [2,3,9,1,0,0,6,0,8,7,4] [] [] t76896 = true := by
  decide +kernel
def t76895 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76895_ok : checkTreeNode 12 85 10 [2,3,0,1,0,0,6,0,8,7,4] [9] [] t76895 = true := by
  decide +kernel
def t76894 : CertTree := (.branch false t116035 [(2,t116036),(4,t116037),(7,t116038)])
theorem t76894_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,6,0,9,7,4] [] [] t76894 = true := by
  dsimp only [t76894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116035_ok,t116036_ok,t116037_ok,t116038_ok]
  decide +kernel
def t76893 : CertTree := (.branch false t116031 [(2,t116032),(4,t116033),(8,t116034)])
theorem t76893_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,6,9,0,7,4] [] [] t76893 = true := by
  dsimp only [t76893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116031_ok,t116032_ok,t116033_ok,t116034_ok]
  decide +kernel
def t76892 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c24418820c2),(3333,p 0x264210)] [])
theorem t76892_ok : checkTreeNode 12 85 10 [2,3,0,1,9,8,6,0,0,7,4] [] [] t76892 = true := by
  decide +kernel
def t76891 : CertTree := (.conflictDup 0 3 5 7)
theorem t76891_ok : checkTreeNode 12 85 10 [2,3,9,1,0,8,6,0,0,7,4] [] [] t76891 = true := by
  decide +kernel
def t76890 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t76890_ok : checkTreeNode 12 85 10 [2,3,0,1,0,8,6,0,0,7,4] [9] [] t76890 = true := by
  decide +kernel
def t76889 : CertTree := (.branch false t116027 [(2,t116028),(4,t116029),(6,t116030)])
theorem t76889_ok : checkTreeNode 12 85 10 [2,3,0,1,0,6,0,9,8,7,4] [] [] t76889 = true := by
  dsimp only [t76889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116027_ok,t116028_ok,t116029_ok,t116030_ok]
  decide +kernel
def t76888 : CertTree := (.conflictDup 5 7 8 10)
theorem t76888_ok : checkTreeNode 12 85 10 [2,3,0,1,0,6,9,0,8,7,4] [] [] t76888 = true := by
  decide +kernel
def t76887 : CertTree := (.conflictDup 4 6 8 10)
theorem t76887_ok : checkTreeNode 12 85 10 [2,3,0,1,9,6,0,0,8,7,4] [] [] t76887 = true := by
  decide +kernel
def t76886 : CertTree := (.conflictDup 0 4 8 10)
theorem t76886_ok : checkTreeNode 12 85 10 [2,3,9,1,0,6,0,0,8,7,4] [] [] t76886 = true := by
  decide +kernel
def t76885 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76885_ok : checkTreeNode 12 85 10 [2,3,0,1,0,6,0,0,8,7,4] [9] [] t76885 = true := by
  decide +kernel
def t76884 : CertTree := (.branch false t116023 [(2,t116024),(4,t116025),(6,t116026)])
theorem t76884_ok : checkTreeNode 12 85 10 [2,3,0,1,0,6,0,8,9,7,4] [] [] t76884 = true := by
  dsimp only [t76884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116023_ok,t116024_ok,t116025_ok,t116026_ok]
  decide +kernel
def t76883 : CertTree := (.branch false t116019 [(2,t116020),(4,t116021),(8,t116022)])
theorem t76883_ok : checkTreeNode 12 85 10 [2,3,0,1,0,6,9,8,0,7,4] [] [] t76883 = true := by
  dsimp only [t76883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116019_ok,t116020_ok,t116021_ok,t116022_ok]
  decide +kernel
def t76882 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t76882_ok : checkTreeNode 12 85 10 [2,3,0,1,9,6,0,8,0,7,4] [] [] t76882 = true := by
  decide +kernel
def t76881 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t76881_ok : checkTreeNode 12 85 10 [2,3,9,1,0,6,0,8,0,7,4] [] [] t76881 = true := by
  decide +kernel
def t76880 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76880_ok : checkTreeNode 12 85 10 [2,3,0,1,0,6,0,8,0,7,4] [9] [] t76880 = true := by
  decide +kernel
def t76879 : CertTree := (.branch false t116015 [(2,t116016),(4,t116017),(7,t116018)])
theorem t76879_ok : checkTreeNode 12 85 10 [2,3,0,1,0,6,8,0,9,7,4] [] [] t76879 = true := by
  dsimp only [t76879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116015_ok,t116016_ok,t116017_ok,t116018_ok]
  decide +kernel
def t76878 : CertTree := (.branch false t116011 [(2,t116012),(4,t116013),(8,t116014)])
theorem t76878_ok : checkTreeNode 12 85 10 [2,3,0,1,0,6,8,9,0,7,4] [] [] t76878 = true := by
  dsimp only [t76878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116011_ok,t116012_ok,t116013_ok,t116014_ok]
  decide +kernel
def t76877 : CertTree := (.dual 10002 [(1667,p 0x174c841c420c24418820c2),(3333,p 0x264210)] [])
theorem t76877_ok : checkTreeNode 12 85 10 [2,3,0,1,9,6,8,0,0,7,4] [] [] t76877 = true := by
  decide +kernel
def t76876 : CertTree := (.conflictDup 0 3 5 7)
theorem t76876_ok : checkTreeNode 12 85 10 [2,3,9,1,0,6,8,0,0,7,4] [] [] t76876 = true := by
  decide +kernel
def t76875 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t76875_ok : checkTreeNode 12 85 10 [2,3,0,1,0,6,8,0,0,7,4] [9] [] t76875 = true := by
  decide +kernel
def t76874 : CertTree := (.conflictDup 5 7 7 9)
theorem t76874_ok : checkTreeNode 12 85 10 [4,0,1,0,0,8,7,6,9,3,2] [] [] t76874 = true := by
  decide +kernel
def t76873 : CertTree := (.branch false t116007 [(1,t116008),(3,t116009),(8,t116010)])
theorem t76873_ok : checkTreeNode 12 85 10 [4,0,1,0,9,8,7,6,0,3,2] [] [] t76873 = true := by
  dsimp only [t76873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116007_ok,t116008_ok,t116009_ok,t116010_ok]
  decide +kernel
def t76872 : CertTree := (.dual 40 [(3,p 0x5cb4a05a4e2d262239481ca3162882),(4,p 0x4a5214a50e1882)] [])
theorem t76872_ok : checkTreeNode 12 85 10 [4,0,1,9,0,8,7,6,0,3,2] [] [] t76872 = true := by
  decide +kernel
def t76871 : CertTree := (.conflictDup 0 2 6 8)
theorem t76871_ok : checkTreeNode 12 85 10 [4,9,1,0,0,8,7,6,0,3,2] [] [] t76871 = true := by
  decide +kernel
def t76870 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76870_ok : checkTreeNode 12 85 10 [4,0,1,0,0,8,7,6,0,3,2] [9] [] t76870 = true := by
  decide +kernel
def t76869 : CertTree := (.conflictDup 6 8 8 11)
theorem t76869_ok : checkTreeNode 12 85 10 [4,0,1,0,0,7,8,6,9,3,2] [] [] t76869 = true := by
  decide +kernel
def t76868 : CertTree := (.branch false t116003 [(1,t116004),(3,t116005),(8,t116006)])
theorem t76868_ok : checkTreeNode 12 85 10 [4,0,1,0,9,7,8,6,0,3,2] [] [] t76868 = true := by
  dsimp only [t76868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116003_ok,t116004_ok,t116005_ok,t116006_ok]
  decide +kernel
def t76867 : CertTree := (.dual 5001 [(682,p 0x2e5a5025271e314818a3122082),(227,p 0x4a5214a50e1882)] [])
theorem t76867_ok : checkTreeNode 12 85 10 [4,0,1,9,0,7,8,6,0,3,2] [] [] t76867 = true := by
  decide +kernel
def t76866 : CertTree := (.conflictDup 0 3 6 8)
theorem t76866_ok : checkTreeNode 12 85 10 [4,9,1,0,0,7,8,6,0,3,2] [] [] t76866 = true := by
  decide +kernel
def t76865 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76865_ok : checkTreeNode 12 85 10 [4,0,1,0,0,7,8,6,0,3,2] [9] [] t76865 = true := by
  decide +kernel
def t76864 : CertTree := (.conflictDup 4 6 7 9)
theorem t76864_ok : checkTreeNode 12 85 10 [4,0,1,0,8,7,0,6,9,3,2] [] [] t76864 = true := by
  decide +kernel
def t76863 : CertTree := (.conflictDup 4 6 6 8)
theorem t76863_ok : checkTreeNode 12 85 10 [4,0,1,0,8,7,9,6,0,3,2] [] [] t76863 = true := by
  decide +kernel
def t76862 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76862_ok : checkTreeNode 12 85 10 [4,0,1,9,8,7,0,6,0,3,2] [] [] t76862 = true := by
  decide +kernel
def t76861 : CertTree := (.advance 1 3 t116002)
theorem t76861_ok : checkTreeNode 12 85 10 [4,9,1,0,8,7,0,6,0,3,2] [] [] t76861 = true := by
  dsimp only [t76861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116002_ok]
  decide +kernel
def t76860 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76860_ok : checkTreeNode 12 85 10 [4,0,1,0,8,7,0,6,0,3,2] [9] [] t76860 = true := by
  decide +kernel
def t76859 : CertTree := (.branch false t115997 [(3,t115998),(4,t115999),(6,t116000),(8,t116001)])
theorem t76859_ok : checkTreeNode 12 85 10 [4,8,1,0,0,7,0,6,0,3,2] [] [] t76859 = true := by
  dsimp only [t76859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115997_ok,t115998_ok,t115999_ok,t116000_ok,t116001_ok]
  decide +kernel
def t76858 : CertTree := (.conflictDup 4 6 7 9)
theorem t76858_ok : checkTreeNode 12 85 10 [4,0,1,0,7,8,0,6,9,3,2] [] [] t76858 = true := by
  decide +kernel
def t76857 : CertTree := (.conflictDup 4 6 6 8)
theorem t76857_ok : checkTreeNode 12 85 10 [4,0,1,0,7,8,9,6,0,3,2] [] [] t76857 = true := by
  decide +kernel
def t76856 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76856_ok : checkTreeNode 12 85 10 [4,0,1,9,7,8,0,6,0,3,2] [] [] t76856 = true := by
  decide +kernel
def t76855 : CertTree := (.advance 1 3 t115996)
theorem t76855_ok : checkTreeNode 12 85 10 [4,9,1,0,7,8,0,6,0,3,2] [] [] t76855 = true := by
  dsimp only [t76855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115996_ok]
  decide +kernel
def t76854 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76854_ok : checkTreeNode 12 85 10 [4,0,1,0,7,8,0,6,0,3,2] [9] [] t76854 = true := by
  decide +kernel
def t76853 : CertTree := (.branch false t115991 [(3,t115992),(5,t115993),(6,t115994),(8,t115995)])
theorem t76853_ok : checkTreeNode 12 85 10 [4,8,1,0,7,0,0,6,0,3,2] [] [] t76853 = true := by
  dsimp only [t76853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115991_ok,t115992_ok,t115993_ok,t115994_ok,t115995_ok]
  decide +kernel
def t41598 : CertTree := (.dual 25 [(1,p 0x2e99e39482c418820c2),(3,p 0x2679a314824418820c2),(3,p 0x1e6962948)] [])
theorem t41598_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,0,8,6,7,4] [] [] t41598 = true := by
  decide +kernel
def t41597 : CertTree := (.branch false t76905 [(2,t76906),(4,t76907),(5,t76908),(7,t76909)])
theorem t41597_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,8,0,6,7,4] [] [] t41597 = true := by
  dsimp only [t41597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76905_ok,t76906_ok,t76907_ok,t76908_ok,t76909_ok]
  decide +kernel
def t41596 : CertTree := (.branch false t76900 [(2,t76901),(4,t76902),(6,t76903),(7,t76904)])
theorem t41596_ok : checkTreeNode 12 85 9 [2,3,0,1,0,8,0,0,6,7,4] [] [] t41596 = true := by
  dsimp only [t41596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76900_ok,t76901_ok,t76902_ok,t76903_ok,t76904_ok]
  decide +kernel
def t41595 : CertTree := (.dual 8 [(1,p 0x5d344731439882c518820c2),(1,p 0x89e318c)] [])
theorem t41595_ok : checkTreeNode 12 85 9 [2,3,0,1,8,0,0,0,6,7,4] [] [] t41595 = true := by
  decide +kernel
def t41594 : CertTree := (.conflictDup 1 3 9 11)
theorem t41594_ok : checkTreeNode 12 85 9 [2,3,8,1,0,0,0,0,6,7,4] [] [] t41594 = true := by
  decide +kernel
def t41593 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t41593_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,0,0,6,7,4] [8] [] t41593 = true := by
  decide +kernel
def t41592 : CertTree := (.branch false t76895 [(2,t76896),(4,t76897),(5,t76898),(7,t76899)])
theorem t41592_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,6,0,8,7,4] [] [] t41592 = true := by
  dsimp only [t41592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76895_ok,t76896_ok,t76897_ok,t76898_ok,t76899_ok]
  decide +kernel
def t41591 : CertTree := (.dual 16 [(1,p 0xb96940b49c9a2414834518828c2),(1,p 0xb94940949c89a314824418820c2)] [])
theorem t41591_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,6,8,0,7,4] [] [] t41591 = true := by
  decide +kernel
def t41590 : CertTree := (.branch false t76890 [(2,t76891),(4,t76892),(7,t76893),(8,t76894)])
theorem t41590_ok : checkTreeNode 12 85 9 [2,3,0,1,0,8,6,0,0,7,4] [] [] t41590 = true := by
  dsimp only [t41590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76890_ok,t76891_ok,t76892_ok,t76893_ok,t76894_ok]
  decide +kernel
def t41589 : CertTree := (.dual 8 [(1,p 0xbae4a0e44731439882c518820c2),(1,p 0x4c8420318c)] [])
theorem t41589_ok : checkTreeNode 12 85 9 [2,3,0,1,8,0,6,0,0,7,4] [] [] t41589 = true := by
  decide +kernel
def t41588 : CertTree := (.conflictDup 1 3 9 11)
theorem t41588_ok : checkTreeNode 12 85 9 [2,3,8,1,0,0,6,0,0,7,4] [] [] t41588 = true := by
  decide +kernel
def t41587 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t41587_ok : checkTreeNode 12 85 9 [2,3,0,1,0,0,6,0,0,7,4] [8] [] t41587 = true := by
  decide +kernel
def t41586 : CertTree := (.branch false t76885 [(2,t76886),(4,t76887),(6,t76888),(7,t76889)])
theorem t41586_ok : checkTreeNode 12 85 9 [2,3,0,1,0,6,0,0,8,7,4] [] [] t41586 = true := by
  dsimp only [t41586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76885_ok,t76886_ok,t76887_ok,t76888_ok,t76889_ok]
  decide +kernel
def t41585 : CertTree := (.branch false t76880 [(2,t76881),(4,t76882),(6,t76883),(8,t76884)])
theorem t41585_ok : checkTreeNode 12 85 9 [2,3,0,1,0,6,0,8,0,7,4] [] [] t41585 = true := by
  dsimp only [t41585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76880_ok,t76881_ok,t76882_ok,t76883_ok,t76884_ok]
  decide +kernel
def t41584 : CertTree := (.branch false t76875 [(2,t76876),(4,t76877),(7,t76878),(8,t76879)])
theorem t41584_ok : checkTreeNode 12 85 9 [2,3,0,1,0,6,8,0,0,7,4] [] [] t41584 = true := by
  dsimp only [t41584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76875_ok,t76876_ok,t76877_ok,t76878_ok,t76879_ok]
  decide +kernel
def t41583 : CertTree := (.dual 8 [(1,p 0xbae990730739439c82c518820c2),(1,p 0x9a239ce)] [])
theorem t41583_ok : checkTreeNode 12 85 9 [2,3,0,1,8,6,0,0,0,7,4] [] [] t41583 = true := by
  decide +kernel
def t41582 : CertTree := (.conflictDup 1 3 9 11)
theorem t41582_ok : checkTreeNode 12 85 9 [2,3,8,1,0,6,0,0,0,7,4] [] [] t41582 = true := by
  decide +kernel
def t41581 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t41581_ok : checkTreeNode 12 85 9 [2,3,0,1,0,6,0,0,0,7,4] [8] [] t41581 = true := by
  decide +kernel
def t41580 : CertTree := (.conflictDup 6 8 8 11)
theorem t41580_ok : checkTreeNode 12 85 9 [4,0,1,0,0,0,7,6,8,3,2] [] [] t41580 = true := by
  decide +kernel
def t41579 : CertTree := (.branch false t76870 [(1,t76871),(3,t76872),(4,t76873),(8,t76874)])
theorem t41579_ok : checkTreeNode 12 85 9 [4,0,1,0,0,8,7,6,0,3,2] [] [] t41579 = true := by
  dsimp only [t41579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76870_ok,t76871_ok,t76872_ok,t76873_ok,t76874_ok]
  decide +kernel
def t41578 : CertTree := (.dual 9 [(1,p 0xb96940b49c890628d1883162082),(1,p 0x63181884)] [])
theorem t41578_ok : checkTreeNode 12 85 9 [4,0,1,0,8,0,7,6,0,3,2] [] [] t41578 = true := by
  decide +kernel
def t41577 : CertTree := (.dual 50 [(2,p 0xb96940b49c9a239481ca3162882),(5,p 0xb94940949c89e294814a3122082),(1,p 0xf14a50e1882)] [])
theorem t41577_ok : checkTreeNode 12 85 9 [4,0,1,8,0,0,7,6,0,3,2] [] [] t41577 = true := by
  decide +kernel
def t41576 : CertTree := (.conflictDup 0 3 6 8)
theorem t41576_ok : checkTreeNode 12 85 9 [4,8,1,0,0,0,7,6,0,3,2] [] [] t41576 = true := by
  decide +kernel
def t41575 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t41575_ok : checkTreeNode 12 85 9 [4,0,1,0,0,0,7,6,0,3,2] [8] [] t41575 = true := by
  decide +kernel
def t41574 : CertTree := (.dual 10003 [(357,p 0x2e49cc44d1483122082),(1072,p 0x2641cc3cd1483122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t41574_ok : checkTreeNode 12 85 9 [4,0,1,0,0,7,0,6,8,3,2] [] [] t41574 = true := by
  decide +kernel
def t41573 : CertTree := (.branch false t76865 [(1,t76866),(3,t76867),(4,t76868),(8,t76869)])
theorem t41573_ok : checkTreeNode 12 85 9 [4,0,1,0,0,7,8,6,0,3,2] [] [] t41573 = true := by
  dsimp only [t41573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76865_ok,t76866_ok,t76867_ok,t76868_ok,t76869_ok]
  decide +kernel
def t41572 : CertTree := (.branch false t76860 [(1,t76861),(3,t76862),(6,t76863),(8,t76864)])
theorem t41572_ok : checkTreeNode 12 85 9 [4,0,1,0,8,7,0,6,0,3,2] [] [] t41572 = true := by
  dsimp only [t41572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76860_ok,t76861_ok,t76862_ok,t76863_ok,t76864_ok]
  decide +kernel
def t41571 : CertTree := (.dual 10003 [(70,p 0xb9694172ce622414820a31e3082),(210,p 0xb96941320e61e314818a3122082),(979,p 0xb96941320e61e314814a3122082),(210,p 0xb92941120e61e314814a3122082),(209,p 0x2239cc14a50e1882)] [])
theorem t41571_ok : checkTreeNode 12 85 9 [4,0,1,8,0,7,0,6,0,3,2] [] [] t41571 = true := by
  decide +kernel
def t41570 : CertTree := (.advance 1 3 t76859)
theorem t41570_ok : checkTreeNode 12 85 9 [4,8,1,0,0,7,0,6,0,3,2] [] [] t41570 = true := by
  dsimp only [t41570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76859_ok]
  decide +kernel
def t41569 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41569_ok : checkTreeNode 12 85 9 [4,0,1,0,0,7,0,6,0,3,2] [8] [] t41569 = true := by
  decide +kernel
def t41568 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t41568_ok : checkTreeNode 12 85 9 [4,0,1,0,7,0,0,6,8,3,2] [] [] t41568 = true := by
  decide +kernel
def t41567 : CertTree := (.dual 9 [(1,p 0xb96940b49c890628d1883162082),(1,p 0x63181884)] [])
theorem t41567_ok : checkTreeNode 12 85 9 [4,0,1,0,7,0,8,6,0,3,2] [] [] t41567 = true := by
  decide +kernel
def t41566 : CertTree := (.branch false t76854 [(1,t76855),(3,t76856),(6,t76857),(8,t76858)])
theorem t41566_ok : checkTreeNode 12 85 9 [4,0,1,0,7,8,0,6,0,3,2] [] [] t41566 = true := by
  dsimp only [t41566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76854_ok,t76855_ok,t76856_ok,t76857_ok,t76858_ok]
  decide +kernel
def t41565 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41565_ok : checkTreeNode 12 85 9 [4,0,1,8,7,0,0,6,0,3,2] [] [] t41565 = true := by
  decide +kernel
def t41564 : CertTree := (.advance 1 3 t76853)
theorem t41564_ok : checkTreeNode 12 85 9 [4,8,1,0,7,0,0,6,0,3,2] [] [] t41564 = true := by
  dsimp only [t41564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76853_ok]
  decide +kernel
def t41563 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41563_ok : checkTreeNode 12 85 9 [4,0,1,0,7,0,0,6,0,3,2] [8] [] t41563 = true := by
  decide +kernel
def t20561 : CertTree := (.branch false t41593 [(2,t41594),(4,t41595),(5,t41596),(6,t41597),(7,t41598)])
theorem t20561_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,0,0,6,7,4] [] [] t20561 = true := by
  dsimp only [t20561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41593_ok,t41594_ok,t41595_ok,t41596_ok,t41597_ok,t41598_ok]
  decide +kernel
def t20560 : CertTree := (.dual 10003 [(385,p 0x2e5a922d482e9a2414834618828c2),(961,p 0x2e5a922d482689a314824418820c2),(577,p 0x2d4a1e6962948)] [])
theorem t20560_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,0,7,6,0,4] [] [] t20560 = true := by
  decide +kernel
def t20559 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t20559_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,7,0,6,0,4] [] [] t20559 = true := by
  decide +kernel
def t20558 : CertTree := (.dual 7 [(1,p 0x2e5a925d320e61e39482c418820c2)] [])
theorem t20558_ok : checkTreeNode 12 85 8 [2,3,0,1,0,7,0,0,6,0,4] [] [] t20558 = true := by
  decide +kernel
def t20557 : CertTree := (.dual 10000 [(536,p 0x2e5a925d74c8314398834518828c2),(535,p 0x2e5a925d33c731439882c518820c2),(179,p 0x172d492679a318a18c40e18c4),(179,p 0x172d492279a318a),(357,p 0xb52889e318c),(178,p 0x2d4a1e318c)] [])
theorem t20557_ok : checkTreeNode 12 85 8 [2,3,0,1,7,0,0,0,6,0,4] [] [] t20557 = true := by
  decide +kernel
def t20556 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t20556_ok : checkTreeNode 12 85 8 [2,3,7,1,0,0,0,0,6,0,4] [] [] t20556 = true := by
  decide +kernel
def t20555 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t20555_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,0,0,6,0,4] [7] [] t20555 = true := by
  decide +kernel
def t20554 : CertTree := (.branch false t41587 [(2,t41588),(4,t41589),(5,t41590),(7,t41591),(8,t41592)])
theorem t20554_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,6,0,0,7,4] [] [] t20554 = true := by
  dsimp only [t20554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41587_ok,t41588_ok,t41589_ok,t41590_ok,t41591_ok,t41592_ok]
  decide +kernel
def t20553 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t20553_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,6,0,7,0,4] [] [] t20553 = true := by
  decide +kernel
def t20552 : CertTree := (.dual 8 [(1,p 0x2eb96940a49c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t20552_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,6,7,0,0,4] [] [] t20552 = true := by
  decide +kernel
def t20551 : CertTree := (.dual 9997 [(370,p 0x2ebae520e25061e39482c418820c2),(741,p 0x2ebaa4a0e21061e39482c418820c2),(370,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t20551_ok : checkTreeNode 12 85 8 [2,3,0,1,0,7,6,0,0,0,4] [] [] t20551 = true := by
  decide +kernel
def t20550 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5c94a4318c)] [])
theorem t20550_ok : checkTreeNode 12 85 8 [2,3,0,1,7,0,6,0,0,0,4] [] [] t20550 = true := by
  decide +kernel
def t20549 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t20549_ok : checkTreeNode 12 85 8 [2,3,7,1,0,0,6,0,0,0,4] [] [] t20549 = true := by
  decide +kernel
def t20548 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t20548_ok : checkTreeNode 12 85 8 [2,3,0,1,0,0,6,0,0,0,4] [7] [] t20548 = true := by
  decide +kernel
def t20547 : CertTree := (.branch false t41581 [(2,t41582),(4,t41583),(6,t41584),(7,t41585),(8,t41586)])
theorem t20547_ok : checkTreeNode 12 85 8 [2,3,0,1,0,6,0,0,0,7,4] [] [] t20547 = true := by
  dsimp only [t20547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41581_ok,t41582_ok,t41583_ok,t41584_ok,t41585_ok,t41586_ok]
  decide +kernel
def t20546 : CertTree := (.dual 7 [(1,p 0x2e5a925d320e61e39482c418820c2)] [])
theorem t20546_ok : checkTreeNode 12 85 8 [2,3,0,1,0,6,0,0,7,0,4] [] [] t20546 = true := by
  decide +kernel
def t20545 : CertTree := (.dual 7 [(1,p 0x2eb96941320e61e39482c418820c2)] [])
theorem t20545_ok : checkTreeNode 12 85 8 [2,3,0,1,0,6,0,7,0,0,4] [] [] t20545 = true := by
  decide +kernel
def t20544 : CertTree := (.dual 9997 [(370,p 0x2ebae520e25061e39482c418820c2),(741,p 0x2ebaa4a0e21061e39482c418820c2),(370,p 0x2ebaa4a0e21061e394824418820c2)] [])
theorem t20544_ok : checkTreeNode 12 85 8 [2,3,0,1,0,6,7,0,0,0,4] [] [] t20544 = true := by
  decide +kernel
def t20543 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t20543_ok : checkTreeNode 12 85 8 [2,3,0,1,7,6,0,0,0,0,4] [] [] t20543 = true := by
  decide +kernel
def t20542 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t20542_ok : checkTreeNode 12 85 8 [2,3,7,1,0,6,0,0,0,0,4] [] [] t20542 = true := by
  decide +kernel
def t20541 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t20541_ok : checkTreeNode 12 85 8 [2,3,0,1,0,6,0,0,0,0,4] [7] [] t20541 = true := by
  decide +kernel
def t20540 : CertTree := (.dual 48 [(2,p 0x5d344f1883162882),(1,p 0x4d13cd1483122082),(2,p 0x4513cd1083122082),(3,p 0x113cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t20540_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,0,6,7,3,2] [] [] t20540 = true := by
  decide +kernel
def t20539 : CertTree := (.branch false t41575 [(1,t41576),(3,t41577),(4,t41578),(5,t41579),(8,t41580)])
theorem t20539_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,7,6,0,3,2] [] [] t20539 = true := by
  dsimp only [t20539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41575_ok,t41576_ok,t41577_ok,t41578_ok,t41579_ok,t41580_ok]
  decide +kernel
def t20538 : CertTree := (.branch false t41569 [(1,t41570),(3,t41571),(4,t41572),(6,t41573),(8,t41574)])
theorem t20538_ok : checkTreeNode 12 85 8 [4,0,1,0,0,7,0,6,0,3,2] [] [] t20538 = true := by
  dsimp only [t20538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41569_ok,t41570_ok,t41571_ok,t41572_ok,t41573_ok,t41574_ok]
  decide +kernel
def t20537 : CertTree := (.branch false t41563 [(1,t41564),(3,t41565),(5,t41566),(6,t41567),(8,t41568)])
theorem t20537_ok : checkTreeNode 12 85 8 [4,0,1,0,7,0,0,6,0,3,2] [] [] t20537 = true := by
  dsimp only [t20537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41563_ok,t41564_ok,t41565_ok,t41566_ok,t41567_ok,t41568_ok]
  decide +kernel
def t20536 : CertTree := (.dual 10001 [(60,p 0x172d282689e39481ca3162882),(181,p 0x172d282689e39481ca3122082),(964,p 0x172d282689e314814a3122082),(60,p 0x1729282689e314814a3122082),(181,p 0x1725282289e314814a3122082),(120,p 0x1694913cd14a4122082),(121,p 0x4a5244f14a50e1882)] [])
theorem t20536_ok : checkTreeNode 12 85 8 [4,0,1,7,0,0,0,6,0,3,2] [] [] t20536 = true := by
  decide +kernel
def t20535 : CertTree := (.dual 10002 [(1429,p 0x172d282289a58a41842082102),(1428,p 0x2529226962108),(1429,p 0x79a294a),(1428,p 0x1a294a)] [])
theorem t20535_ok : checkTreeNode 12 85 8 [4,7,1,0,0,0,0,6,0,3,2] [] [] t20535 = true := by
  decide +kernel
def t20534 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t20534_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,0,6,0,3,2] [7] [] t20534 = true := by
  decide +kernel
def t9533 : CertTree := (.branch false t20555 [(2,t20556),(4,t20557),(5,t20558),(6,t20559),(7,t20560),(9,t20561)])
theorem t9533_ok : checkTreeNode 12 85 7 [2,3,0,1,0,0,0,0,6,0,4] [] [] t9533 = true := by
  dsimp only [t9533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20555_ok,t20556_ok,t20557_ok,t20558_ok,t20559_ok,t20560_ok,t20561_ok]
  decide +kernel
def t9532 : CertTree := (.dual 17 [(1,p 0x5d72d282e9a2414834618828c2),(1,p 0x5d72d282689a314824418820c2)] [])
theorem t9532_ok : checkTreeNode 12 85 7 [2,3,0,1,0,0,0,6,0,0,4] [] [] t9532 = true := by
  decide +kernel
def t9531 : CertTree := (.branch false t20548 [(2,t20549),(4,t20550),(5,t20551),(7,t20552),(8,t20553),(9,t20554)])
theorem t9531_ok : checkTreeNode 12 85 7 [2,3,0,1,0,0,6,0,0,0,4] [] [] t9531 = true := by
  dsimp only [t9531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20548_ok,t20549_ok,t20550_ok,t20551_ok,t20552_ok,t20553_ok,t20554_ok]
  decide +kernel
def t9530 : CertTree := (.branch false t20541 [(2,t20542),(4,t20543),(6,t20544),(7,t20545),(8,t20546),(9,t20547)])
theorem t9530_ok : checkTreeNode 12 85 7 [2,3,0,1,0,6,0,0,0,0,4] [] [] t9530 = true := by
  dsimp only [t9530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20541_ok,t20542_ok,t20543_ok,t20544_ok,t20545_ok,t20546_ok,t20547_ok]
  decide +kernel
def t9529 : CertTree := (.dual 10000 [(179,p 0x5d75d74c8314418834618828c2),(892,p 0x5d75d344731439882c518828c2),(1608,p 0xba689e318c)] [])
theorem t9529_ok : checkTreeNode 12 85 7 [2,3,0,1,6,0,0,0,0,0,4] [] [] t9529 = true := by
  decide +kernel
def t9528 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t9528_ok : checkTreeNode 12 85 7 [2,3,6,1,0,0,0,0,0,0,4] [] [] t9528 = true := by
  decide +kernel
def t9527 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t9527_ok : checkTreeNode 12 85 7 [2,3,0,1,0,0,0,0,0,0,4] [6] [] t9527 = true := by
  decide +kernel
def t9526 : CertTree := (.dual 10002 [(952,p 0x174d13cd1483122082),(477,p 0x174cf3cb1483121882),(476,p 0x113cf34910830e1882),(952,p 0x79a294a)] [])
theorem t9526_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,0,0,6,3,2] [] [] t9526 = true := by
  decide +kernel
def t9525 : CertTree := (.branch false t20534 [(1,t20535),(3,t20536),(4,t20537),(5,t20538),(6,t20539),(8,t20540)])
theorem t9525_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,0,6,0,3,2] [] [] t9525 = true := by
  dsimp only [t9525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20534_ok,t20535_ok,t20536_ok,t20537_ok,t20538_ok,t20539_ok,t20540_ok]
  decide +kernel
end Pure12L85
