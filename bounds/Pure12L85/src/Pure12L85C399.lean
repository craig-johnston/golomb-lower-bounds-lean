import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211250 : CertTree := (.conflictDup 2 5 7 11)
theorem t211250_ok : checkTreeNode 12 85 20 [2,4,19,1,11,5,9,13,8,7,3] [] [] t211250 = true := by
  decide +kernel
def t211249 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211249_ok : checkTreeNode 12 85 20 [2,4,0,1,11,5,9,13,8,7,3] [19] [] t211249 = true := by
  decide +kernel
def t211211 : CertTree := (.branch false t211249 [(2,t211250)])
theorem t211211_ok : checkTreeNode 12 85 19 [2,4,0,1,11,5,9,13,8,7,3] [] [] t211211 = true := by
  dsimp only [t211211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211249_ok,t211250_ok]
  decide +kernel
def t211116 : CertTree := (.advance 8 11 t211211)
theorem t211116_ok : checkTreeNode 12 85 18 [2,4,0,1,11,5,9,13,8,7,3] [] [] t211116 = true := by
  dsimp only [t211116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211211_ok]
  decide +kernel
def t210887 : CertTree := (.advance 3 6 t211116)
theorem t210887_ok : checkTreeNode 12 85 17 [2,4,0,1,11,5,9,13,8,7,3] [] [] t210887 = true := by
  dsimp only [t210887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211116_ok]
  decide +kernel
def t210149 : CertTree := (.advance 4 6 t210887)
theorem t210149_ok : checkTreeNode 12 85 16 [2,4,0,1,11,5,9,13,8,7,3] [] [] t210149 = true := by
  dsimp only [t210149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210887_ok]
  decide +kernel
def t207764 : CertTree := (.advance 8 10 t210149)
theorem t207764_ok : checkTreeNode 12 85 15 [2,4,0,1,11,5,9,13,8,7,3] [] [] t207764 = true := by
  dsimp only [t207764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210149_ok]
  decide +kernel
def t200954 : CertTree := (.advance 5 7 t207764)
theorem t200954_ok : checkTreeNode 12 85 14 [2,4,0,1,11,5,9,13,8,7,3] [] [] t200954 = true := by
  dsimp only [t200954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207764_ok]
  decide +kernel
def t200953 : CertTree := (.conflictDup 1 4 8 11)
theorem t200953_ok : checkTreeNode 12 85 14 [2,4,13,1,11,5,9,0,8,7,3] [] [] t200953 = true := by
  decide +kernel
def t200952 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200952_ok : checkTreeNode 12 85 14 [2,4,0,1,11,5,9,0,8,7,3] [13] [] t200952 = true := by
  decide +kernel
def t185051 : CertTree := (.conflictDup 3 6 8 11)
theorem t185051_ok : checkTreeNode 12 85 13 [2,4,0,1,12,5,11,9,8,7,3] [] [] t185051 = true := by
  decide +kernel
def t185050 : CertTree := (.conflictDup 0 3 8 11)
theorem t185050_ok : checkTreeNode 12 85 13 [2,4,12,1,0,5,11,9,8,7,3] [] [] t185050 = true := by
  decide +kernel
def t185049 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185049_ok : checkTreeNode 12 85 13 [2,4,0,1,0,5,11,9,8,7,3] [12] [] t185049 = true := by
  decide +kernel
def t185048 : CertTree := (.conflictDup 3 6 8 11)
theorem t185048_ok : checkTreeNode 12 85 13 [2,4,0,1,12,5,9,11,8,7,3] [] [] t185048 = true := by
  decide +kernel
def t185047 : CertTree := (.conflictDup 0 3 8 11)
theorem t185047_ok : checkTreeNode 12 85 13 [2,4,12,1,0,5,9,11,8,7,3] [] [] t185047 = true := by
  decide +kernel
def t185046 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185046_ok : checkTreeNode 12 85 13 [2,4,0,1,0,5,9,11,8,7,3] [12] [] t185046 = true := by
  decide +kernel
def t185045 : CertTree := (.branch false t200952 [(2,t200953),(7,t200954)])
theorem t185045_ok : checkTreeNode 12 85 13 [2,4,0,1,11,5,9,0,8,7,3] [] [] t185045 = true := by
  dsimp only [t185045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200952_ok,t200953_ok,t200954_ok]
  decide +kernel
def t185044 : CertTree := (.conflictDup 3 6 8 10)
theorem t185044_ok : checkTreeNode 12 85 13 [2,4,0,1,12,5,9,8,11,7,3] [] [] t185044 = true := by
  decide +kernel
def t185043 : CertTree := (.conflictDup 0 3 8 10)
theorem t185043_ok : checkTreeNode 12 85 13 [2,4,12,1,0,5,9,8,11,7,3] [] [] t185043 = true := by
  decide +kernel
def t185042 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185042_ok : checkTreeNode 12 85 13 [2,4,0,1,0,5,9,8,11,7,3] [12] [] t185042 = true := by
  decide +kernel
def t185041 : CertTree := (.conflictDup 3 6 8 10)
theorem t185041_ok : checkTreeNode 12 85 13 [2,4,0,1,12,5,8,9,11,7,3] [] [] t185041 = true := by
  decide +kernel
def t185040 : CertTree := (.conflictDup 0 3 8 10)
theorem t185040_ok : checkTreeNode 12 85 13 [2,4,12,1,0,5,8,9,11,7,3] [] [] t185040 = true := by
  decide +kernel
def t185039 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185039_ok : checkTreeNode 12 85 13 [2,4,0,1,0,5,8,9,11,7,3] [12] [] t185039 = true := by
  decide +kernel
def t156028 : CertTree := (.branch false t185049 [(2,t185050),(4,t185051)])
theorem t156028_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,11,9,8,7,3] [] [] t156028 = true := by
  dsimp only [t156028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185049_ok,t185050_ok,t185051_ok]
  decide +kernel
def t156027 : CertTree := (.conflictDup 3 6 7 9)
theorem t156027_ok : checkTreeNode 12 85 12 [2,4,0,1,11,5,0,9,8,7,3] [] [] t156027 = true := by
  decide +kernel
def t156026 : CertTree := (.conflictDup 0 4 8 11)
theorem t156026_ok : checkTreeNode 12 85 12 [2,4,11,1,0,5,0,9,8,7,3] [] [] t156026 = true := by
  decide +kernel
def t156025 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156025_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,0,9,8,7,3] [11] [] t156025 = true := by
  decide +kernel
def t156024 : CertTree := (.branch false t185046 [(2,t185047),(4,t185048)])
theorem t156024_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,9,11,8,7,3] [] [] t156024 = true := by
  dsimp only [t156024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185046_ok,t185047_ok,t185048_ok]
  decide +kernel
def t156023 : CertTree := (.advance 3 5 t185045)
theorem t156023_ok : checkTreeNode 12 85 12 [2,4,0,1,11,5,9,0,8,7,3] [] [] t156023 = true := by
  dsimp only [t156023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185045_ok]
  decide +kernel
def t156022 : CertTree := (.conflictDup 0 4 8 11)
theorem t156022_ok : checkTreeNode 12 85 12 [2,4,11,1,0,5,9,0,8,7,3] [] [] t156022 = true := by
  decide +kernel
def t156021 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156021_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,9,0,8,7,3] [11] [] t156021 = true := by
  decide +kernel
def t156020 : CertTree := (.conflictDup 6 8 8 11)
theorem t156020_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,11,8,9,7,3] [] [] t156020 = true := by
  decide +kernel
def t156019 : CertTree := (.conflictDup 4 6 8 10)
theorem t156019_ok : checkTreeNode 12 85 12 [2,4,0,1,11,5,0,8,9,7,3] [] [] t156019 = true := by
  decide +kernel
def t156018 : CertTree := (.conflictDup 1 4 8 10)
theorem t156018_ok : checkTreeNode 12 85 12 [2,4,11,1,0,5,0,8,9,7,3] [] [] t156018 = true := by
  decide +kernel
def t156017 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156017_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,0,8,9,7,3] [11] [] t156017 = true := by
  decide +kernel
def t156016 : CertTree := (.branch false t185042 [(2,t185043),(4,t185044)])
theorem t156016_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,9,8,11,7,3] [] [] t156016 = true := by
  dsimp only [t156016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185042_ok,t185043_ok,t185044_ok]
  decide +kernel
def t156015 : CertTree := (.conflictDup 3 6 6 8)
theorem t156015_ok : checkTreeNode 12 85 12 [2,4,0,1,11,5,9,8,0,7,3] [] [] t156015 = true := by
  decide +kernel
def t156014 : CertTree := (.conflictDup 0 3 6 8)
theorem t156014_ok : checkTreeNode 12 85 12 [2,4,11,1,0,5,9,8,0,7,3] [] [] t156014 = true := by
  decide +kernel
def t156013 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156013_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,9,8,0,7,3] [11] [] t156013 = true := by
  decide +kernel
def t156012 : CertTree := (.conflictDup 6 8 8 11)
theorem t156012_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,8,11,9,7,3] [] [] t156012 = true := by
  decide +kernel
def t156011 : CertTree := (.conflictDup 4 6 8 10)
theorem t156011_ok : checkTreeNode 12 85 12 [2,4,0,1,11,5,8,0,9,7,3] [] [] t156011 = true := by
  decide +kernel
def t156010 : CertTree := (.conflictDup 1 4 8 10)
theorem t156010_ok : checkTreeNode 12 85 12 [2,4,11,1,0,5,8,0,9,7,3] [] [] t156010 = true := by
  decide +kernel
def t156009 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156009_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,8,0,9,7,3] [11] [] t156009 = true := by
  decide +kernel
def t156008 : CertTree := (.branch false t185039 [(2,t185040),(4,t185041)])
theorem t156008_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,8,9,11,7,3] [] [] t156008 = true := by
  dsimp only [t156008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185039_ok,t185040_ok,t185041_ok]
  decide +kernel
def t156007 : CertTree := (.conflictDup 3 6 6 8)
theorem t156007_ok : checkTreeNode 12 85 12 [2,4,0,1,11,5,8,9,0,7,3] [] [] t156007 = true := by
  decide +kernel
def t156006 : CertTree := (.conflictDup 0 3 6 8)
theorem t156006_ok : checkTreeNode 12 85 12 [2,4,11,1,0,5,8,9,0,7,3] [] [] t156006 = true := by
  decide +kernel
def t156005 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156005_ok : checkTreeNode 12 85 12 [2,4,0,1,0,5,8,9,0,7,3] [11] [] t156005 = true := by
  decide +kernel
def t116136 : CertTree := (.branch false t156025 [(2,t156026),(4,t156027),(6,t156028)])
theorem t116136_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,0,9,8,7,3] [] [] t116136 = true := by
  dsimp only [t116136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156025_ok,t156026_ok,t156027_ok,t156028_ok]
  decide +kernel
def t116135 : CertTree := (.branch false t156021 [(2,t156022),(4,t156023),(7,t156024)])
theorem t116135_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,9,0,8,7,3] [] [] t116135 = true := by
  dsimp only [t116135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156021_ok,t156022_ok,t156023_ok,t156024_ok]
  decide +kernel
def t116134 : CertTree := (.branch false t156017 [(2,t156018),(4,t156019),(6,t156020)])
theorem t116134_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,0,8,9,7,3] [] [] t116134 = true := by
  dsimp only [t116134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156017_ok,t156018_ok,t156019_ok,t156020_ok]
  decide +kernel
def t116133 : CertTree := (.branch false t156013 [(2,t156014),(4,t156015),(8,t156016)])
theorem t116133_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,9,8,0,7,3] [] [] t116133 = true := by
  dsimp only [t116133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156013_ok,t156014_ok,t156015_ok,t156016_ok]
  decide +kernel
def t116132 : CertTree := (.branch false t156009 [(2,t156010),(4,t156011),(7,t156012)])
theorem t116132_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,8,0,9,7,3] [] [] t116132 = true := by
  dsimp only [t116132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156009_ok,t156010_ok,t156011_ok,t156012_ok]
  decide +kernel
def t116131 : CertTree := (.branch false t156005 [(2,t156006),(4,t156007),(8,t156008)])
theorem t116131_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,8,9,0,7,3] [] [] t116131 = true := by
  dsimp only [t116131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156005_ok,t156006_ok,t156007_ok,t156008_ok]
  decide +kernel
def t116130 : CertTree := (.conflictDup 5 7 8 10)
theorem t116130_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,10,9,7,8,3] [] [] t116130 = true := by
  decide +kernel
def t116129 : CertTree := (.conflictDup 3 5 9 11)
theorem t116129_ok : checkTreeNode 12 85 11 [2,4,0,1,10,5,0,9,7,8,3] [] [] t116129 = true := by
  decide +kernel
def t116128 : CertTree := (.conflictDup 2 4 9 11)
theorem t116128_ok : checkTreeNode 12 85 11 [2,4,10,1,0,5,0,9,7,8,3] [] [] t116128 = true := by
  decide +kernel
def t116127 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116127_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,0,9,7,8,3] [10] [] t116127 = true := by
  decide +kernel
def t116126 : CertTree := (.dual 9999 [(244,p 0x22414834618828c2),(732,p 0x1e394824418820c2),(487,p 0x1e314824418820c2)] [])
theorem t116126_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,9,10,7,8,3] [] [] t116126 = true := by
  decide +kernel
def t116125 : CertTree := (.conflictDup 3 5 9 11)
theorem t116125_ok : checkTreeNode 12 85 11 [2,4,0,1,10,5,9,0,7,8,3] [] [] t116125 = true := by
  decide +kernel
def t116124 : CertTree := (.conflictDup 2 4 9 11)
theorem t116124_ok : checkTreeNode 12 85 11 [2,4,10,1,0,5,9,0,7,8,3] [] [] t116124 = true := by
  decide +kernel
def t116123 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116123_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,9,0,7,8,3] [10] [] t116123 = true := by
  decide +kernel
def t116122 : CertTree := (.conflictDup 5 7 7 9)
theorem t116122_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,10,8,7,9,3] [] [] t116122 = true := by
  decide +kernel
def t116121 : CertTree := (.conflictDup 3 6 8 10)
theorem t116121_ok : checkTreeNode 12 85 11 [2,4,0,1,10,5,0,8,7,9,3] [] [] t116121 = true := by
  decide +kernel
def t116120 : CertTree := (.conflictDup 0 3 8 10)
theorem t116120_ok : checkTreeNode 12 85 11 [2,4,10,1,0,5,0,8,7,9,3] [] [] t116120 = true := by
  decide +kernel
def t116119 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116119_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,0,8,7,9,3] [10] [] t116119 = true := by
  decide +kernel
def t116118 : CertTree := (.dual 20 [(2,p 0x1e39482c418820c2),(1,p 0x1a314824418820c2),(1,p 0x162948)] [])
theorem t116118_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,8,10,7,9,3] [] [] t116118 = true := by
  decide +kernel
def t116117 : CertTree := (.conflictDup 3 6 8 10)
theorem t116117_ok : checkTreeNode 12 85 11 [2,4,0,1,10,5,8,0,7,9,3] [] [] t116117 = true := by
  decide +kernel
def t116116 : CertTree := (.conflictDup 0 3 8 10)
theorem t116116_ok : checkTreeNode 12 85 11 [2,4,10,1,0,5,8,0,7,9,3] [] [] t116116 = true := by
  decide +kernel
def t116115 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116115_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,8,0,7,9,3] [10] [] t116115 = true := by
  decide +kernel
def t116114 : CertTree := (.conflictDup 6 8 8 10)
theorem t116114_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,10,7,9,8,3] [] [] t116114 = true := by
  decide +kernel
def t116113 : CertTree := (.conflictDup 3 5 9 11)
theorem t116113_ok : checkTreeNode 12 85 11 [2,4,0,1,10,5,0,7,9,8,3] [] [] t116113 = true := by
  decide +kernel
def t116112 : CertTree := (.conflictDup 2 4 9 11)
theorem t116112_ok : checkTreeNode 12 85 11 [2,4,10,1,0,5,0,7,9,8,3] [] [] t116112 = true := by
  decide +kernel
def t116111 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116111_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,0,7,9,8,3] [10] [] t116111 = true := by
  decide +kernel
def t116110 : CertTree := (.conflictDup 5 8 8 11)
theorem t116110_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,9,7,10,8,3] [] [] t116110 = true := by
  decide +kernel
def t116109 : CertTree := (.conflictDup 3 5 9 11)
theorem t116109_ok : checkTreeNode 12 85 11 [2,4,0,1,10,5,9,7,0,8,3] [] [] t116109 = true := by
  decide +kernel
def t116108 : CertTree := (.conflictDup 2 4 9 11)
theorem t116108_ok : checkTreeNode 12 85 11 [2,4,10,1,0,5,9,7,0,8,3] [] [] t116108 = true := by
  decide +kernel
def t116107 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116107_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,9,7,0,8,3] [10] [] t116107 = true := by
  decide +kernel
def t116106 : CertTree := (.conflictDup 6 8 8 10)
theorem t116106_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,10,7,8,9,3] [] [] t116106 = true := by
  decide +kernel
def t116105 : CertTree := (.conflictDup 4 6 7 9)
theorem t116105_ok : checkTreeNode 12 85 11 [2,4,0,1,10,5,0,7,8,9,3] [] [] t116105 = true := by
  decide +kernel
def t116104 : CertTree := (.conflictDup 0 4 8 10)
theorem t116104_ok : checkTreeNode 12 85 11 [2,4,10,1,0,5,0,7,8,9,3] [] [] t116104 = true := by
  decide +kernel
def t116103 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116103_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,0,7,8,9,3] [10] [] t116103 = true := by
  decide +kernel
def t116102 : CertTree := (.conflictDup 6 8 8 10)
theorem t116102_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,7,10,9,8,3] [] [] t116102 = true := by
  decide +kernel
def t116101 : CertTree := (.conflictDup 3 5 9 11)
theorem t116101_ok : checkTreeNode 12 85 11 [2,4,0,1,10,5,7,0,9,8,3] [] [] t116101 = true := by
  decide +kernel
def t116100 : CertTree := (.conflictDup 2 4 9 11)
theorem t116100_ok : checkTreeNode 12 85 11 [2,4,10,1,0,5,7,0,9,8,3] [] [] t116100 = true := by
  decide +kernel
def t116099 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116099_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,7,0,9,8,3] [10] [] t116099 = true := by
  decide +kernel
def t116098 : CertTree := (.conflictDup 5 8 8 11)
theorem t116098_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,7,9,10,8,3] [] [] t116098 = true := by
  decide +kernel
def t116097 : CertTree := (.conflictDup 3 5 9 11)
theorem t116097_ok : checkTreeNode 12 85 11 [2,4,0,1,10,5,7,9,0,8,3] [] [] t116097 = true := by
  decide +kernel
def t116096 : CertTree := (.conflictDup 2 4 9 11)
theorem t116096_ok : checkTreeNode 12 85 11 [2,4,10,1,0,5,7,9,0,8,3] [] [] t116096 = true := by
  decide +kernel
def t116095 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t116095_ok : checkTreeNode 12 85 11 [2,4,0,1,0,5,7,9,0,8,3] [10] [] t116095 = true := by
  decide +kernel
def t77022 : CertTree := (.advance 9 11 t116136)
theorem t77022_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,9,8,7,3] [] [] t77022 = true := by
  dsimp only [t77022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116136_ok]
  decide +kernel
def t77021 : CertTree := (.advance 9 11 t116135)
theorem t77021_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,9,0,8,7,3] [] [] t77021 = true := by
  dsimp only [t77021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116135_ok]
  decide +kernel
def t77020 : CertTree := (.conflictDup 3 5 9 11)
theorem t77020_ok : checkTreeNode 12 85 10 [2,4,0,1,9,5,0,0,8,7,3] [] [] t77020 = true := by
  decide +kernel
def t77019 : CertTree := (.conflictDup 2 4 9 11)
theorem t77019_ok : checkTreeNode 12 85 10 [2,4,9,1,0,5,0,0,8,7,3] [] [] t77019 = true := by
  decide +kernel
def t77018 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77018_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,0,8,7,3] [9] [] t77018 = true := by
  decide +kernel
def t77017 : CertTree := (.advance 9 11 t116134)
theorem t77017_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,8,9,7,3] [] [] t77017 = true := by
  dsimp only [t77017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116134_ok]
  decide +kernel
def t77016 : CertTree := (.advance 9 11 t116133)
theorem t77016_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,9,8,0,7,3] [] [] t77016 = true := by
  dsimp only [t77016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116133_ok]
  decide +kernel
def t77015 : CertTree := (.conflictDup 3 5 9 11)
theorem t77015_ok : checkTreeNode 12 85 10 [2,4,0,1,9,5,0,8,0,7,3] [] [] t77015 = true := by
  decide +kernel
def t77014 : CertTree := (.conflictDup 2 4 9 11)
theorem t77014_ok : checkTreeNode 12 85 10 [2,4,9,1,0,5,0,8,0,7,3] [] [] t77014 = true := by
  decide +kernel
def t77013 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77013_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,8,0,7,3] [9] [] t77013 = true := by
  decide +kernel
def t77012 : CertTree := (.advance 9 11 t116132)
theorem t77012_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,8,0,9,7,3] [] [] t77012 = true := by
  dsimp only [t77012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116132_ok]
  decide +kernel
def t77011 : CertTree := (.advance 9 11 t116131)
theorem t77011_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,8,9,0,7,3] [] [] t77011 = true := by
  dsimp only [t77011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116131_ok]
  decide +kernel
def t77010 : CertTree := (.conflictDup 3 5 9 11)
theorem t77010_ok : checkTreeNode 12 85 10 [2,4,0,1,9,5,8,0,0,7,3] [] [] t77010 = true := by
  decide +kernel
def t77009 : CertTree := (.conflictDup 2 4 9 11)
theorem t77009_ok : checkTreeNode 12 85 10 [2,4,9,1,0,5,8,0,0,7,3] [] [] t77009 = true := by
  decide +kernel
def t77008 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t77008_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,8,0,0,7,3] [9] [] t77008 = true := by
  decide +kernel
def t77007 : CertTree := (.branch false t116127 [(2,t116128),(4,t116129),(6,t116130)])
theorem t77007_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,9,7,8,3] [] [] t77007 = true := by
  dsimp only [t77007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116127_ok,t116128_ok,t116129_ok,t116130_ok]
  decide +kernel
def t77006 : CertTree := (.branch false t116123 [(2,t116124),(4,t116125),(7,t116126)])
theorem t77006_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,9,0,7,8,3] [] [] t77006 = true := by
  dsimp only [t77006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116123_ok,t116124_ok,t116125_ok,t116126_ok]
  decide +kernel
def t77005 : CertTree := (.conflictDup 3 6 8 10)
theorem t77005_ok : checkTreeNode 12 85 10 [2,4,0,1,9,5,0,0,7,8,3] [] [] t77005 = true := by
  decide +kernel
def t77004 : CertTree := (.conflictDup 0 3 8 10)
theorem t77004_ok : checkTreeNode 12 85 10 [2,4,9,1,0,5,0,0,7,8,3] [] [] t77004 = true := by
  decide +kernel
def t77003 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77003_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,0,7,8,3] [9] [] t77003 = true := by
  decide +kernel
def t77002 : CertTree := (.branch false t116119 [(2,t116120),(4,t116121),(6,t116122)])
theorem t77002_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,8,7,9,3] [] [] t77002 = true := by
  dsimp only [t77002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116119_ok,t116120_ok,t116121_ok,t116122_ok]
  decide +kernel
def t77001 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t77001_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,9,8,7,0,3] [] [] t77001 = true := by
  decide +kernel
def t77000 : CertTree := (.conflictDup 3 6 7 9)
theorem t77000_ok : checkTreeNode 12 85 10 [2,4,0,1,9,5,0,8,7,0,3] [] [] t77000 = true := by
  decide +kernel
def t76999 : CertTree := (.conflictDup 0 3 7 9)
theorem t76999_ok : checkTreeNode 12 85 10 [2,4,9,1,0,5,0,8,7,0,3] [] [] t76999 = true := by
  decide +kernel
def t76998 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t76998_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,8,7,0,3] [9] [] t76998 = true := by
  decide +kernel
def t76997 : CertTree := (.branch false t116115 [(2,t116116),(4,t116117),(7,t116118)])
theorem t76997_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,8,0,7,9,3] [] [] t76997 = true := by
  dsimp only [t76997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116115_ok,t116116_ok,t116117_ok,t116118_ok]
  decide +kernel
def t76996 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t76996_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,8,9,7,0,3] [] [] t76996 = true := by
  decide +kernel
def t76995 : CertTree := (.dual 9999 [(526,p 0xb96a4972d0716830941442083c718830c2),(527,p 0x172d49264a0e24418818c2)] [])
theorem t76995_ok : checkTreeNode 12 85 10 [2,4,0,1,9,5,8,0,7,0,3] [] [] t76995 = true := by
  decide +kernel
def t76994 : CertTree := (.conflictDup 1 3 5 7)
theorem t76994_ok : checkTreeNode 12 85 10 [2,4,9,1,0,5,8,0,7,0,3] [] [] t76994 = true := by
  decide +kernel
def t76993 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76993_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,8,0,7,0,3] [9] [] t76993 = true := by
  decide +kernel
def t76992 : CertTree := (.branch false t116111 [(2,t116112),(4,t116113),(6,t116114)])
theorem t76992_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,7,9,8,3] [] [] t76992 = true := by
  dsimp only [t76992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116111_ok,t116112_ok,t116113_ok,t116114_ok]
  decide +kernel
def t76991 : CertTree := (.branch false t116107 [(2,t116108),(4,t116109),(8,t116110)])
theorem t76991_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,9,7,0,8,3] [] [] t76991 = true := by
  dsimp only [t76991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116107_ok,t116108_ok,t116109_ok,t116110_ok]
  decide +kernel
def t76990 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t76990_ok : checkTreeNode 12 85 10 [2,4,0,1,9,5,0,7,0,8,3] [] [] t76990 = true := by
  decide +kernel
def t76989 : CertTree := (.dual 11 [(1,p 0xb92941120e61a2948),(1,p 0x2e4a50448398314a),(3,p 0x12948739c314a)] [])
theorem t76989_ok : checkTreeNode 12 85 10 [2,4,9,1,0,5,0,7,0,8,3] [] [] t76989 = true := by
  decide +kernel
def t76988 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t76988_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,7,0,8,3] [9] [] t76988 = true := by
  decide +kernel
def t76987 : CertTree := (.branch false t116103 [(2,t116104),(4,t116105),(6,t116106)])
theorem t76987_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,7,8,9,3] [] [] t76987 = true := by
  dsimp only [t76987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116103_ok,t116104_ok,t116105_ok,t116106_ok]
  decide +kernel
def t76986 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t76986_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,9,7,8,0,3] [] [] t76986 = true := by
  decide +kernel
def t76985 : CertTree := (.conflictDup 3 6 7 9)
theorem t76985_ok : checkTreeNode 12 85 10 [2,4,0,1,9,5,0,7,8,0,3] [] [] t76985 = true := by
  decide +kernel
def t76984 : CertTree := (.conflictDup 0 3 7 9)
theorem t76984_ok : checkTreeNode 12 85 10 [2,4,9,1,0,5,0,7,8,0,3] [] [] t76984 = true := by
  decide +kernel
def t76983 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t76983_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,0,7,8,0,3] [9] [] t76983 = true := by
  decide +kernel
def t76982 : CertTree := (.branch false t116099 [(2,t116100),(4,t116101),(7,t116102)])
theorem t76982_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,7,0,9,8,3] [] [] t76982 = true := by
  dsimp only [t76982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116099_ok,t116100_ok,t116101_ok,t116102_ok]
  decide +kernel
def t76981 : CertTree := (.branch false t116095 [(2,t116096),(4,t116097),(8,t116098)])
theorem t76981_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,7,9,0,8,3] [] [] t76981 = true := by
  dsimp only [t76981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116095_ok,t116096_ok,t116097_ok,t116098_ok]
  decide +kernel
def t76980 : CertTree := (.dual 9998 [(476,p 0x5d72d07148308414420834618830c2),(476,p 0x175c841c420c34518820c2),(953,p 0x2a4210)] [])
theorem t76980_ok : checkTreeNode 12 85 10 [2,4,0,1,9,5,7,0,0,8,3] [] [] t76980 = true := by
  decide +kernel
def t76979 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t76979_ok : checkTreeNode 12 85 10 [2,4,9,1,0,5,7,0,0,8,3] [] [] t76979 = true := by
  decide +kernel
def t76978 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t76978_ok : checkTreeNode 12 85 10 [2,4,0,1,0,5,7,0,0,8,3] [9] [] t76978 = true := by
  decide +kernel
def t41649 : CertTree := (.branch false t77018 [(2,t77019),(4,t77020),(6,t77021),(7,t77022)])
theorem t41649_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,0,0,8,7,3] [] [] t41649 = true := by
  dsimp only [t41649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77018_ok,t77019_ok,t77020_ok,t77021_ok,t77022_ok]
  decide +kernel
def t41648 : CertTree := (.branch false t77013 [(2,t77014),(4,t77015),(6,t77016),(8,t77017)])
theorem t41648_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,0,8,0,7,3] [] [] t41648 = true := by
  dsimp only [t41648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77013_ok,t77014_ok,t77015_ok,t77016_ok,t77017_ok]
  decide +kernel
def t41647 : CertTree := (.branch false t77008 [(2,t77009),(4,t77010),(7,t77011),(8,t77012)])
theorem t41647_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,8,0,0,7,3] [] [] t41647 = true := by
  dsimp only [t41647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77008_ok,t77009_ok,t77010_ok,t77011_ok,t77012_ok]
  decide +kernel
def t41646 : CertTree := (.dual 8 [(1,p 0xbae990730739439c82c518820c2),(1,p 0x9a239ce)] [])
theorem t41646_ok : checkTreeNode 12 85 9 [2,4,0,1,8,5,0,0,0,7,3] [] [] t41646 = true := by
  decide +kernel
def t41645 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t41645_ok : checkTreeNode 12 85 9 [2,4,8,1,0,5,0,0,0,7,3] [] [] t41645 = true := by
  decide +kernel
def t41644 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t41644_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,0,0,0,7,3] [8] [] t41644 = true := by
  decide +kernel
def t41643 : CertTree := (.branch false t77003 [(2,t77004),(4,t77005),(6,t77006),(7,t77007)])
theorem t41643_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,0,0,7,8,3] [] [] t41643 = true := by
  dsimp only [t41643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77003_ok,t77004_ok,t77005_ok,t77006_ok,t77007_ok]
  decide +kernel
def t41642 : CertTree := (.branch false t76998 [(2,t76999),(4,t77000),(6,t77001),(9,t77002)])
theorem t41642_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,0,8,7,0,3] [] [] t41642 = true := by
  dsimp only [t41642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76998_ok,t76999_ok,t77000_ok,t77001_ok,t77002_ok]
  decide +kernel
def t41641 : CertTree := (.branch false t76993 [(2,t76994),(4,t76995),(7,t76996),(9,t76997)])
theorem t41641_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,8,0,7,0,3] [] [] t41641 = true := by
  dsimp only [t41641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76993_ok,t76994_ok,t76995_ok,t76996_ok,t76997_ok]
  decide +kernel
def t41640 : CertTree := (.dual 10001 [(455,p 0x172d492eb92730839439c834618830c2),(454,p 0x172d492e990730739439c834518828c2),(1818,p 0x2d4a2239ce)] [])
theorem t41640_ok : checkTreeNode 12 85 9 [2,4,0,1,8,5,0,0,7,0,3] [] [] t41640 = true := by
  decide +kernel
def t41639 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t41639_ok : checkTreeNode 12 85 9 [2,4,8,1,0,5,0,0,7,0,3] [] [] t41639 = true := by
  decide +kernel
def t41638 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41638_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,0,0,7,0,3] [8] [] t41638 = true := by
  decide +kernel
def t41637 : CertTree := (.branch false t76988 [(2,t76989),(4,t76990),(6,t76991),(8,t76992)])
theorem t41637_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,0,7,0,8,3] [] [] t41637 = true := by
  dsimp only [t41637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76988_ok,t76989_ok,t76990_ok,t76991_ok,t76992_ok]
  decide +kernel
def t41636 : CertTree := (.branch false t76983 [(2,t76984),(4,t76985),(6,t76986),(9,t76987)])
theorem t41636_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,0,7,8,0,3] [] [] t41636 = true := by
  dsimp only [t41636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76983_ok,t76984_ok,t76985_ok,t76986_ok,t76987_ok]
  decide +kernel
def t41635 : CertTree := (.dual 5000 [(128,p 0x175cb4a05a4e292622414834618830c2),(385,p 0x175cb4a04a4e25261e39482c418820c2),(128,p 0x5d725281a314824418820c2)] [])
theorem t41635_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,8,7,0,0,3] [] [] t41635 = true := by
  decide +kernel
def t41634 : CertTree := (.dual 10002 [(526,p 0x175cb4a0b92730839441c834618828c2),(527,p 0xbae5a504c839841ca2c518820c2),(1052,p 0x2a4a52)] [])
theorem t41634_ok : checkTreeNode 12 85 9 [2,4,0,1,8,5,0,7,0,0,3] [] [] t41634 = true := by
  decide +kernel
def t41633 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t41633_ok : checkTreeNode 12 85 9 [2,4,8,1,0,5,0,7,0,0,3] [] [] t41633 = true := by
  decide +kernel
def t41632 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t41632_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,0,7,0,0,3] [8] [] t41632 = true := by
  decide +kernel
def t41631 : CertTree := (.branch false t76978 [(2,t76979),(4,t76980),(7,t76981),(8,t76982)])
theorem t41631_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,7,0,0,8,3] [] [] t41631 = true := by
  dsimp only [t41631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76978_ok,t76979_ok,t76980_ok,t76981_ok,t76982_ok]
  decide +kernel
def t41630 : CertTree := (.dual 13 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t41630_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,7,0,8,0,3] [] [] t41630 = true := by
  decide +kernel
def t41629 : CertTree := (.dual 6 [(1,p 0xbae525025271e394824418820c2)] [])
theorem t41629_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,7,8,0,0,3] [] [] t41629 = true := by
  decide +kernel
def t41628 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t41628_ok : checkTreeNode 12 85 9 [2,4,0,1,8,5,7,0,0,0,3] [] [] t41628 = true := by
  decide +kernel
def t41627 : CertTree := (.conflictDup 1 3 5 7)
theorem t41627_ok : checkTreeNode 12 85 9 [2,4,8,1,0,5,7,0,0,0,3] [] [] t41627 = true := by
  decide +kernel
def t41626 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t41626_ok : checkTreeNode 12 85 9 [2,4,0,1,0,5,7,0,0,0,3] [8] [] t41626 = true := by
  decide +kernel
def t20584 : CertTree := (.branch false t41644 [(2,t41645),(4,t41646),(6,t41647),(7,t41648),(8,t41649)])
theorem t20584_ok : checkTreeNode 12 85 8 [2,4,0,1,0,5,0,0,0,7,3] [] [] t20584 = true := by
  dsimp only [t20584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41644_ok,t41645_ok,t41646_ok,t41647_ok,t41648_ok,t41649_ok]
  decide +kernel
def t20583 : CertTree := (.branch false t41638 [(2,t41639),(4,t41640),(6,t41641),(7,t41642),(9,t41643)])
theorem t20583_ok : checkTreeNode 12 85 8 [2,4,0,1,0,5,0,0,7,0,3] [] [] t20583 = true := by
  dsimp only [t20583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41638_ok,t41639_ok,t41640_ok,t41641_ok,t41642_ok,t41643_ok]
  decide +kernel
def t20582 : CertTree := (.branch false t41632 [(2,t41633),(4,t41634),(6,t41635),(8,t41636),(9,t41637)])
theorem t20582_ok : checkTreeNode 12 85 8 [2,4,0,1,0,5,0,7,0,0,3] [] [] t20582 = true := by
  dsimp only [t20582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41632_ok,t41633_ok,t41634_ok,t41635_ok,t41636_ok,t41637_ok]
  decide +kernel
def t20581 : CertTree := (.branch false t41626 [(2,t41627),(4,t41628),(7,t41629),(8,t41630),(9,t41631)])
theorem t20581_ok : checkTreeNode 12 85 8 [2,4,0,1,0,5,7,0,0,0,3] [] [] t20581 = true := by
  dsimp only [t20581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41626_ok,t41627_ok,t41628_ok,t41629_ok,t41630_ok,t41631_ok]
  decide +kernel
def t20580 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t20580_ok : checkTreeNode 12 85 8 [2,4,0,1,7,5,0,0,0,0,3] [] [] t20580 = true := by
  decide +kernel
def t20579 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t20579_ok : checkTreeNode 12 85 8 [2,4,7,1,0,5,0,0,0,0,3] [] [] t20579 = true := by
  decide +kernel
def t20578 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t20578_ok : checkTreeNode 12 85 8 [2,4,0,1,0,5,0,0,0,0,3] [7] [] t20578 = true := by
  decide +kernel
def t9550 : CertTree := (.branch false t20578 [(2,t20579),(4,t20580),(6,t20581),(7,t20582),(8,t20583),(9,t20584)])
theorem t9550_ok : checkTreeNode 12 85 7 [2,4,0,1,0,5,0,0,0,0,3] [] [] t9550 = true := by
  dsimp only [t9550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20578_ok,t20579_ok,t20580_ok,t20581_ok,t20582_ok,t20583_ok,t20584_ok]
  decide +kernel
def t3804 : CertTree := (.advance 0 2 t9550)
theorem t3804_ok : checkTreeNode 12 85 6 [2,4,0,1,0,5,0,0,0,0,3] [] [] t3804 = true := by
  dsimp only [t3804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9550_ok]
  decide +kernel
end Pure12L85
