import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210175 : CertTree := (.conflictDup 3 5 8 10)
theorem t210175_ok : checkTreeNode 12 85 16 [4,7,6,15,1,8,12,10,14,2,3] [] [] t210175 = true := by
  decide +kernel
def t210174 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210174_ok : checkTreeNode 12 85 16 [4,7,6,0,1,8,12,10,14,2,3] [15] [] t210174 = true := by
  decide +kernel
def t207918 : CertTree := (.conflictDup 4 7 7 9)
theorem t207918_ok : checkTreeNode 12 85 15 [4,7,6,0,1,9,12,8,14,2,3] [] [] t207918 = true := by
  decide +kernel
def t207917 : CertTree := (.conflictDup 2 4 6 8)
theorem t207917_ok : checkTreeNode 12 85 15 [4,7,6,14,1,9,12,8,0,2,3] [] [] t207917 = true := by
  decide +kernel
def t207916 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207916_ok : checkTreeNode 12 85 15 [4,7,6,0,1,9,12,8,0,2,3] [14] [] t207916 = true := by
  decide +kernel
def t207915 : CertTree := (.branch false t210174 [(3,t210175)])
theorem t207915_ok : checkTreeNode 12 85 15 [4,7,6,0,1,8,12,10,14,2,3] [] [] t207915 = true := by
  dsimp only [t207915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210174_ok,t210175_ok]
  decide +kernel
def t207914 : CertTree := (.conflictDup 2 4 5 7)
theorem t207914_ok : checkTreeNode 12 85 15 [4,7,6,14,1,8,12,10,0,2,3] [] [] t207914 = true := by
  decide +kernel
def t207913 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207913_ok : checkTreeNode 12 85 15 [4,7,6,0,1,8,12,10,0,2,3] [14] [] t207913 = true := by
  decide +kernel
def t201269 : CertTree := (.branch false t207916 [(3,t207917),(8,t207918)])
theorem t201269_ok : checkTreeNode 12 85 14 [4,7,6,0,1,9,12,8,0,2,3] [] [] t201269 = true := by
  dsimp only [t201269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207916_ok,t207917_ok,t207918_ok]
  decide +kernel
def t201268 : CertTree := (.branch false t207913 [(3,t207914),(8,t207915)])
theorem t201268_ok : checkTreeNode 12 85 14 [4,7,6,0,1,8,12,10,0,2,3] [] [] t201268 = true := by
  dsimp only [t201268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207913_ok,t207914_ok,t207915_ok]
  decide +kernel
def t201267 : CertTree := (.conflictDup 0 3 8 11)
theorem t201267_ok : checkTreeNode 12 85 14 [4,6,8,0,1,11,9,7,13,2,3] [] [] t201267 = true := by
  decide +kernel
def t201266 : CertTree := (.conflictDup 1 4 5 8)
theorem t201266_ok : checkTreeNode 12 85 14 [4,6,8,13,1,11,9,7,0,2,3] [] [] t201266 = true := by
  decide +kernel
def t201265 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201265_ok : checkTreeNode 12 85 14 [4,6,8,0,1,11,9,7,0,2,3] [13] [] t201265 = true := by
  decide +kernel
def t185839 : CertTree := (.conflictDup 0 3 8 11)
theorem t185839_ok : checkTreeNode 12 85 13 [4,7,6,0,1,9,0,8,12,2,3] [] [] t185839 = true := by
  decide +kernel
def t185838 : CertTree := (.advance 1 3 t201269)
theorem t185838_ok : checkTreeNode 12 85 13 [4,7,6,0,1,9,12,8,0,2,3] [] [] t185838 = true := by
  dsimp only [t185838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201269_ok]
  decide +kernel
def t185837 : CertTree := (.conflictDup 1 3 3 5)
theorem t185837_ok : checkTreeNode 12 85 13 [4,7,6,12,1,9,0,8,0,2,3] [] [] t185837 = true := by
  decide +kernel
def t185836 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185836_ok : checkTreeNode 12 85 13 [4,7,6,0,1,9,0,8,0,2,3] [12] [] t185836 = true := by
  decide +kernel
def t185835 : CertTree := (.conflictDup 0 3 8 11)
theorem t185835_ok : checkTreeNode 12 85 13 [4,7,6,0,1,8,0,10,12,2,3] [] [] t185835 = true := by
  decide +kernel
def t185834 : CertTree := (.advance 1 3 t201268)
theorem t185834_ok : checkTreeNode 12 85 13 [4,7,6,0,1,8,12,10,0,2,3] [] [] t185834 = true := by
  dsimp only [t185834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201268_ok]
  decide +kernel
def t185833 : CertTree := (.conflictDup 1 3 3 5)
theorem t185833_ok : checkTreeNode 12 85 13 [4,7,6,12,1,8,0,10,0,2,3] [] [] t185833 = true := by
  decide +kernel
def t185832 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185832_ok : checkTreeNode 12 85 13 [4,7,6,0,1,8,0,10,0,2,3] [12] [] t185832 = true := by
  decide +kernel
def t185831 : CertTree := (.conflictDup 1 3 8 11)
theorem t185831_ok : checkTreeNode 12 85 13 [4,6,11,0,1,8,0,7,12,2,3] [] [] t185831 = true := by
  decide +kernel
def t185830 : CertTree := (.conflictDup 0 3 4 7)
theorem t185830_ok : checkTreeNode 12 85 13 [4,6,11,0,1,8,12,7,0,2,3] [] [] t185830 = true := by
  decide +kernel
def t185829 : CertTree := (.conflictDup 0 3 3 6)
theorem t185829_ok : checkTreeNode 12 85 13 [4,6,11,12,1,8,0,7,0,2,3] [] [] t185829 = true := by
  decide +kernel
def t185828 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185828_ok : checkTreeNode 12 85 13 [4,6,11,0,1,8,0,7,0,2,3] [12] [] t185828 = true := by
  decide +kernel
def t185827 : CertTree := (.branch false t201265 [(3,t201266),(8,t201267)])
theorem t185827_ok : checkTreeNode 12 85 13 [4,6,8,0,1,11,9,7,0,2,3] [] [] t185827 = true := by
  dsimp only [t185827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201265_ok,t201266_ok,t201267_ok]
  decide +kernel
def t185826 : CertTree := (.conflictDup 1 3 8 11)
theorem t185826_ok : checkTreeNode 12 85 13 [4,6,11,0,1,7,0,9,12,2,3] [] [] t185826 = true := by
  decide +kernel
def t185825 : CertTree := (.conflictDup 0 3 6 8)
theorem t185825_ok : checkTreeNode 12 85 13 [4,6,11,0,1,7,12,9,0,2,3] [] [] t185825 = true := by
  decide +kernel
def t185824 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185824_ok : checkTreeNode 12 85 13 [4,6,11,12,1,7,0,9,0,2,3] [] [] t185824 = true := by
  decide +kernel
def t185823 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185823_ok : checkTreeNode 12 85 13 [4,6,11,0,1,7,0,9,0,2,3] [12] [] t185823 = true := by
  decide +kernel
def t185822 : CertTree := (.dual 2 [(1,p 0x739c2908)] [])
theorem t185822_ok : checkTreeNode 12 85 13 [4,6,9,0,1,7,0,11,12,2,3] [] [] t185822 = true := by
  decide +kernel
def t185821 : CertTree := (.conflictDup 0 3 5 7)
theorem t185821_ok : checkTreeNode 12 85 13 [4,6,9,0,1,7,12,11,0,2,3] [] [] t185821 = true := by
  decide +kernel
def t185820 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185820_ok : checkTreeNode 12 85 13 [4,6,9,12,1,7,0,11,0,2,3] [] [] t185820 = true := by
  decide +kernel
def t185819 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185819_ok : checkTreeNode 12 85 13 [4,6,9,0,1,7,0,11,0,2,3] [12] [] t185819 = true := by
  decide +kernel
def t156991 : CertTree := (.branch false t185836 [(3,t185837),(6,t185838),(8,t185839)])
theorem t156991_ok : checkTreeNode 12 85 12 [4,7,6,0,1,9,0,8,0,2,3] [] [] t156991 = true := by
  dsimp only [t156991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185836_ok,t185837_ok,t185838_ok,t185839_ok]
  decide +kernel
def t156990 : CertTree := (.branch false t185832 [(3,t185833),(6,t185834),(8,t185835)])
theorem t156990_ok : checkTreeNode 12 85 12 [4,7,6,0,1,8,0,10,0,2,3] [] [] t156990 = true := by
  dsimp only [t156990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185832_ok,t185833_ok,t185834_ok,t185835_ok]
  decide +kernel
def t156989 : CertTree := (.dual 5 [(1,p 0x111ce60e728d2c318818c2)] [])
theorem t156989_ok : checkTreeNode 12 85 12 [4,6,0,0,1,8,0,7,11,2,3] [] [] t156989 = true := by
  decide +kernel
def t156988 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t156988_ok : checkTreeNode 12 85 12 [4,6,0,0,1,8,11,7,0,2,3] [] [] t156988 = true := by
  decide +kernel
def t156987 : CertTree := (.dual 9998 [(833,p 0x5cb4a0a90730839439c834518828c2),(1667,p 0x14948739c18c6),(833,p 0x39ce)] [])
theorem t156987_ok : checkTreeNode 12 85 12 [4,6,0,11,1,8,0,7,0,2,3] [] [] t156987 = true := by
  decide +kernel
def t156986 : CertTree := (.branch false t185828 [(3,t185829),(6,t185830),(8,t185831)])
theorem t156986_ok : checkTreeNode 12 85 12 [4,6,11,0,1,8,0,7,0,2,3] [] [] t156986 = true := by
  dsimp only [t156986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185828_ok,t185829_ok,t185830_ok,t185831_ok]
  decide +kernel
def t156985 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156985_ok : checkTreeNode 12 85 12 [4,6,0,0,1,8,0,7,0,2,3] [11] [] t156985 = true := by
  decide +kernel
def t156984 : CertTree := (.conflictDup 6 8 8 11)
theorem t156984_ok : checkTreeNode 12 85 12 [4,6,8,0,1,0,9,7,11,2,3] [] [] t156984 = true := by
  decide +kernel
def t156983 : CertTree := (.advance 4 6 t185827)
theorem t156983_ok : checkTreeNode 12 85 12 [4,6,8,0,1,11,9,7,0,2,3] [] [] t156983 = true := by
  dsimp only [t156983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185827_ok]
  decide +kernel
def t156982 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t156982_ok : checkTreeNode 12 85 12 [4,6,8,11,1,0,9,7,0,2,3] [] [] t156982 = true := by
  decide +kernel
def t156981 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156981_ok : checkTreeNode 12 85 12 [4,6,8,0,1,0,9,7,0,2,3] [11] [] t156981 = true := by
  decide +kernel
def t156980 : CertTree := (.conflictDup 6 8 8 11)
theorem t156980_ok : checkTreeNode 12 85 12 [4,6,8,0,1,0,7,9,11,2,3] [] [] t156980 = true := by
  decide +kernel
def t156979 : CertTree := (.conflictDup 0 3 5 7)
theorem t156979_ok : checkTreeNode 12 85 12 [4,6,8,0,1,11,7,9,0,2,3] [] [] t156979 = true := by
  decide +kernel
def t156978 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t156978_ok : checkTreeNode 12 85 12 [4,6,8,11,1,0,7,9,0,2,3] [] [] t156978 = true := by
  decide +kernel
def t156977 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156977_ok : checkTreeNode 12 85 12 [4,6,8,0,1,0,7,9,0,2,3] [11] [] t156977 = true := by
  decide +kernel
def t156976 : CertTree := (.dual 5 [(1,p 0x111ce60e728d2c318818c2)] [])
theorem t156976_ok : checkTreeNode 12 85 12 [4,6,0,0,1,7,0,9,11,2,3] [] [] t156976 = true := by
  decide +kernel
def t156975 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t156975_ok : checkTreeNode 12 85 12 [4,6,0,0,1,7,11,9,0,2,3] [] [] t156975 = true := by
  decide +kernel
def t156974 : CertTree := (.dual 9998 [(833,p 0x5cb4a0a90730839439c834518828c2),(1667,p 0x14948739c18c6),(833,p 0x39ce)] [])
theorem t156974_ok : checkTreeNode 12 85 12 [4,6,0,11,1,7,0,9,0,2,3] [] [] t156974 = true := by
  decide +kernel
def t156973 : CertTree := (.branch false t185823 [(3,t185824),(6,t185825),(8,t185826)])
theorem t156973_ok : checkTreeNode 12 85 12 [4,6,11,0,1,7,0,9,0,2,3] [] [] t156973 = true := by
  dsimp only [t156973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185823_ok,t185824_ok,t185825_ok,t185826_ok]
  decide +kernel
def t156972 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156972_ok : checkTreeNode 12 85 12 [4,6,0,0,1,7,0,9,0,2,3] [11] [] t156972 = true := by
  decide +kernel
def t156971 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t156971_ok : checkTreeNode 12 85 12 [4,6,9,0,1,7,0,0,11,2,3] [] [] t156971 = true := by
  decide +kernel
def t156970 : CertTree := (.branch false t185819 [(3,t185820),(6,t185821),(8,t185822)])
theorem t156970_ok : checkTreeNode 12 85 12 [4,6,9,0,1,7,0,11,0,2,3] [] [] t156970 = true := by
  dsimp only [t156970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185819_ok,t185820_ok,t185821_ok,t185822_ok]
  decide +kernel
def t156969 : CertTree := (.conflictDup 0 3 4 7)
theorem t156969_ok : checkTreeNode 12 85 12 [4,6,9,0,1,7,11,0,0,2,3] [] [] t156969 = true := by
  decide +kernel
def t156968 : CertTree := (.conflictDup 0 3 3 6)
theorem t156968_ok : checkTreeNode 12 85 12 [4,6,9,11,1,7,0,0,0,2,3] [] [] t156968 = true := by
  decide +kernel
def t156967 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t156967_ok : checkTreeNode 12 85 12 [4,6,9,0,1,7,0,0,0,2,3] [11] [] t156967 = true := by
  decide +kernel
def t117027 : CertTree := (.conflictDup 0 2 8 10)
theorem t117027_ok : checkTreeNode 12 85 11 [4,8,6,0,1,0,7,9,10,2,3] [] [] t117027 = true := by
  decide +kernel
def t117026 : CertTree := (.conflictDup 0 3 4 7)
theorem t117026_ok : checkTreeNode 12 85 11 [4,8,6,0,1,10,7,9,0,2,3] [] [] t117026 = true := by
  decide +kernel
def t117025 : CertTree := (.conflictDup 2 4 6 8)
theorem t117025_ok : checkTreeNode 12 85 11 [4,8,6,10,1,0,7,9,0,2,3] [] [] t117025 = true := by
  decide +kernel
def t117024 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t117024_ok : checkTreeNode 12 85 11 [4,8,6,0,1,0,7,9,0,2,3] [10] [] t117024 = true := by
  decide +kernel
def t117023 : CertTree := (.advance 0 2 t156991)
theorem t117023_ok : checkTreeNode 12 85 11 [4,7,6,0,1,9,0,8,0,2,3] [] [] t117023 = true := by
  dsimp only [t117023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156991_ok]
  decide +kernel
def t117022 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t117022_ok : checkTreeNode 12 85 11 [4,7,6,0,1,8,0,0,10,2,3] [] [] t117022 = true := by
  decide +kernel
def t117021 : CertTree := (.advance 0 2 t156990)
theorem t117021_ok : checkTreeNode 12 85 11 [4,7,6,0,1,8,0,10,0,2,3] [] [] t117021 = true := by
  dsimp only [t117021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156990_ok]
  decide +kernel
def t117020 : CertTree := (.dual 4 [(1,p 0x5d12107162906),(1,p 0x264210)] [])
theorem t117020_ok : checkTreeNode 12 85 11 [4,7,6,0,1,8,10,0,0,2,3] [] [] t117020 = true := by
  decide +kernel
def t117019 : CertTree := (.conflictDup 0 2 3 5)
theorem t117019_ok : checkTreeNode 12 85 11 [4,7,6,10,1,8,0,0,0,2,3] [] [] t117019 = true := by
  decide +kernel
def t117018 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t117018_ok : checkTreeNode 12 85 11 [4,7,6,0,1,8,0,0,0,2,3] [10] [] t117018 = true := by
  decide +kernel
def t117017 : CertTree := (.branch false t156985 [(2,t156986),(3,t156987),(6,t156988),(8,t156989)])
theorem t117017_ok : checkTreeNode 12 85 11 [4,6,0,0,1,8,0,7,0,2,3] [] [] t117017 = true := by
  dsimp only [t117017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156985_ok,t156986_ok,t156987_ok,t156988_ok,t156989_ok]
  decide +kernel
def t117016 : CertTree := (.branch false t156981 [(3,t156982),(5,t156983),(8,t156984)])
theorem t117016_ok : checkTreeNode 12 85 11 [4,6,8,0,1,0,9,7,0,2,3] [] [] t117016 = true := by
  dsimp only [t117016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156981_ok,t156982_ok,t156983_ok,t156984_ok]
  decide +kernel
def t117015 : CertTree := (.branch false t156977 [(3,t156978),(5,t156979),(8,t156980)])
theorem t117015_ok : checkTreeNode 12 85 11 [4,6,8,0,1,0,7,9,0,2,3] [] [] t117015 = true := by
  dsimp only [t117015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156977_ok,t156978_ok,t156979_ok,t156980_ok]
  decide +kernel
def t117014 : CertTree := (.branch false t156972 [(2,t156973),(3,t156974),(6,t156975),(8,t156976)])
theorem t117014_ok : checkTreeNode 12 85 11 [4,6,0,0,1,7,0,9,0,2,3] [] [] t117014 = true := by
  dsimp only [t117014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156972_ok,t156973_ok,t156974_ok,t156975_ok,t156976_ok]
  decide +kernel
def t117013 : CertTree := (.branch false t156967 [(3,t156968),(6,t156969),(7,t156970),(8,t156971)])
theorem t117013_ok : checkTreeNode 12 85 11 [4,6,9,0,1,7,0,0,0,2,3] [] [] t117013 = true := by
  dsimp only [t117013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156967_ok,t156968_ok,t156969_ok,t156970_ok,t156971_ok]
  decide +kernel
def t78052 : CertTree := (.conflictDup 0 2 8 10)
theorem t78052_ok : checkTreeNode 12 85 10 [4,7,8,0,1,0,6,0,9,2,3] [] [] t78052 = true := by
  decide +kernel
def t78051 : CertTree := (.conflictDup 1 3 6 8)
theorem t78051_ok : checkTreeNode 12 85 10 [4,7,8,0,1,0,6,9,0,2,3] [] [] t78051 = true := by
  decide +kernel
def t78050 : CertTree := (.conflictDup 1 3 5 7)
theorem t78050_ok : checkTreeNode 12 85 10 [4,7,8,0,1,9,6,0,0,2,3] [] [] t78050 = true := by
  decide +kernel
def t78049 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78049_ok : checkTreeNode 12 85 10 [4,7,8,9,1,0,6,0,0,2,3] [] [] t78049 = true := by
  decide +kernel
def t78048 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78048_ok : checkTreeNode 12 85 10 [4,7,8,0,1,0,6,0,0,2,3] [9] [] t78048 = true := by
  decide +kernel
def t78047 : CertTree := (.conflictDup 1 3 8 11)
theorem t78047_ok : checkTreeNode 12 85 10 [4,8,6,0,1,0,7,0,9,2,3] [] [] t78047 = true := by
  decide +kernel
def t78046 : CertTree := (.branch false t117024 [(3,t117025),(5,t117026),(8,t117027)])
theorem t78046_ok : checkTreeNode 12 85 10 [4,8,6,0,1,0,7,9,0,2,3] [] [] t78046 = true := by
  dsimp only [t78046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117024_ok,t117025_ok,t117026_ok,t117027_ok]
  decide +kernel
def t78045 : CertTree := (.dual 9993 [(169,p 0x5d72d0716830b41488e41872083102),(170,p 0x5d72d0714830a41488e41872083102),(169,p 0x5d72d0714830a41488e41862083102),(1017,p 0x1744841c2908)] [])
theorem t78045_ok : checkTreeNode 12 85 10 [4,8,6,0,1,9,7,0,0,2,3] [] [] t78045 = true := by
  decide +kernel
def t78044 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78044_ok : checkTreeNode 12 85 10 [4,8,6,9,1,0,7,0,0,2,3] [] [] t78044 = true := by
  decide +kernel
def t78043 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78043_ok : checkTreeNode 12 85 10 [4,8,6,0,1,0,7,0,0,2,3] [9] [] t78043 = true := by
  decide +kernel
def t78042 : CertTree := (.conflictDup 0 2 8 10)
theorem t78042_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,0,8,9,2,3] [] [] t78042 = true := by
  decide +kernel
def t78041 : CertTree := (.conflictDup 0 3 6 8)
theorem t78041_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,9,8,0,2,3] [] [] t78041 = true := by
  decide +kernel
def t78040 : CertTree := (.advance 4 6 t117023)
theorem t78040_ok : checkTreeNode 12 85 10 [4,7,6,0,1,9,0,8,0,2,3] [] [] t78040 = true := by
  dsimp only [t78040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117023_ok]
  decide +kernel
def t78039 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t78039_ok : checkTreeNode 12 85 10 [4,7,6,9,1,0,0,8,0,2,3] [] [] t78039 = true := by
  decide +kernel
def t78038 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78038_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,0,8,0,2,3] [9] [] t78038 = true := by
  decide +kernel
def t78037 : CertTree := (.conflictDup 0 2 8 10)
theorem t78037_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,8,0,9,2,3] [] [] t78037 = true := by
  decide +kernel
def t78036 : CertTree := (.conflictDup 0 3 6 8)
theorem t78036_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,8,9,0,2,3] [] [] t78036 = true := by
  decide +kernel
def t78035 : CertTree := (.conflictDup 0 3 5 7)
theorem t78035_ok : checkTreeNode 12 85 10 [4,7,6,0,1,9,8,0,0,2,3] [] [] t78035 = true := by
  decide +kernel
def t78034 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t78034_ok : checkTreeNode 12 85 10 [4,7,6,9,1,0,8,0,0,2,3] [] [] t78034 = true := by
  decide +kernel
def t78033 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78033_ok : checkTreeNode 12 85 10 [4,7,6,0,1,0,8,0,0,2,3] [9] [] t78033 = true := by
  decide +kernel
def t78032 : CertTree := (.branch false t117018 [(3,t117019),(6,t117020),(7,t117021),(8,t117022)])
theorem t78032_ok : checkTreeNode 12 85 10 [4,7,6,0,1,8,0,0,0,2,3] [] [] t78032 = true := by
  dsimp only [t78032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117018_ok,t117019_ok,t117020_ok,t117021_ok,t117022_ok]
  decide +kernel
def t78031 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78031_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,8,7,9,2,3] [] [] t78031 = true := by
  decide +kernel
def t78030 : CertTree := (.conflictDup 0 2 4 6)
theorem t78030_ok : checkTreeNode 12 85 10 [4,6,0,0,1,9,8,7,0,2,3] [] [] t78030 = true := by
  decide +kernel
def t78029 : CertTree := (.conflictDup 0 2 3 5)
theorem t78029_ok : checkTreeNode 12 85 10 [4,6,0,9,1,0,8,7,0,2,3] [] [] t78029 = true := by
  decide +kernel
def t78028 : CertTree := (.conflictDup 1 3 6 8)
theorem t78028_ok : checkTreeNode 12 85 10 [4,6,9,0,1,0,8,7,0,2,3] [] [] t78028 = true := by
  decide +kernel
def t78027 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78027_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,8,7,0,2,3] [9] [] t78027 = true := by
  decide +kernel
def t78026 : CertTree := (.advance 0 2 t117017)
theorem t78026_ok : checkTreeNode 12 85 10 [4,6,0,0,1,8,0,7,0,2,3] [] [] t78026 = true := by
  dsimp only [t78026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117017_ok]
  decide +kernel
def t78025 : CertTree := (.conflictDup 1 3 8 11)
theorem t78025_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,0,7,9,2,3] [] [] t78025 = true := by
  decide +kernel
def t78024 : CertTree := (.advance 0 2 t117016)
theorem t78024_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,9,7,0,2,3] [] [] t78024 = true := by
  dsimp only [t78024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117016_ok]
  decide +kernel
def t78023 : CertTree := (.conflictDup 0 2 4 6)
theorem t78023_ok : checkTreeNode 12 85 10 [4,6,8,0,1,9,0,7,0,2,3] [] [] t78023 = true := by
  decide +kernel
def t78022 : CertTree := (.conflictDup 0 2 3 5)
theorem t78022_ok : checkTreeNode 12 85 10 [4,6,8,9,1,0,0,7,0,2,3] [] [] t78022 = true := by
  decide +kernel
def t78021 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78021_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,0,7,0,2,3] [9] [] t78021 = true := by
  decide +kernel
def t78020 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78020_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,7,8,9,2,3] [] [] t78020 = true := by
  decide +kernel
def t78019 : CertTree := (.conflictDup 0 2 4 6)
theorem t78019_ok : checkTreeNode 12 85 10 [4,6,0,0,1,9,7,8,0,2,3] [] [] t78019 = true := by
  decide +kernel
def t78018 : CertTree := (.conflictDup 0 2 3 5)
theorem t78018_ok : checkTreeNode 12 85 10 [4,6,0,9,1,0,7,8,0,2,3] [] [] t78018 = true := by
  decide +kernel
def t78017 : CertTree := (.conflictDup 1 3 6 8)
theorem t78017_ok : checkTreeNode 12 85 10 [4,6,9,0,1,0,7,8,0,2,3] [] [] t78017 = true := by
  decide +kernel
def t78016 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78016_ok : checkTreeNode 12 85 10 [4,6,0,0,1,0,7,8,0,2,3] [9] [] t78016 = true := by
  decide +kernel
def t78015 : CertTree := (.conflictDup 1 3 8 11)
theorem t78015_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,7,0,9,2,3] [] [] t78015 = true := by
  decide +kernel
def t78014 : CertTree := (.advance 0 2 t117015)
theorem t78014_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,7,9,0,2,3] [] [] t78014 = true := by
  dsimp only [t78014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117015_ok]
  decide +kernel
def t78013 : CertTree := (.conflictDup 0 2 4 6)
theorem t78013_ok : checkTreeNode 12 85 10 [4,6,8,0,1,9,7,0,0,2,3] [] [] t78013 = true := by
  decide +kernel
def t78012 : CertTree := (.conflictDup 0 2 3 5)
theorem t78012_ok : checkTreeNode 12 85 10 [4,6,8,9,1,0,7,0,0,2,3] [] [] t78012 = true := by
  decide +kernel
def t78011 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t78011_ok : checkTreeNode 12 85 10 [4,6,8,0,1,0,7,0,0,2,3] [9] [] t78011 = true := by
  decide +kernel
def t78010 : CertTree := (.dual 5 [(1,p 0x4d11ce60e728d1c318818c2),(1,p 0x44739c58e18c4)] [])
theorem t78010_ok : checkTreeNode 12 85 10 [4,6,0,0,1,7,0,0,9,2,3] [] [] t78010 = true := by
  decide +kernel
def t78009 : CertTree := (.advance 0 2 t117014)
theorem t78009_ok : checkTreeNode 12 85 10 [4,6,0,0,1,7,0,9,0,2,3] [] [] t78009 = true := by
  dsimp only [t78009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117014_ok]
  decide +kernel
def t78008 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t78008_ok : checkTreeNode 12 85 10 [4,6,0,0,1,7,9,0,0,2,3] [] [] t78008 = true := by
  decide +kernel
def t78007 : CertTree := (.conflictDup 0 2 3 5)
theorem t78007_ok : checkTreeNode 12 85 10 [4,6,0,9,1,7,0,0,0,2,3] [] [] t78007 = true := by
  decide +kernel
def t78006 : CertTree := (.advance 0 2 t117013)
theorem t78006_ok : checkTreeNode 12 85 10 [4,6,9,0,1,7,0,0,0,2,3] [] [] t78006 = true := by
  dsimp only [t78006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117013_ok]
  decide +kernel
def t78005 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t78005_ok : checkTreeNode 12 85 10 [4,6,0,0,1,7,0,0,0,2,3] [9] [] t78005 = true := by
  decide +kernel
def t78004 : CertTree := (.conflictDup 0 3 7 9)
theorem t78004_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,0,8,9,2,3] [] [] t78004 = true := by
  decide +kernel
def t78003 : CertTree := (.conflictDup 0 3 6 8)
theorem t78003_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,9,8,0,2,3] [] [] t78003 = true := by
  decide +kernel
def t78002 : CertTree := (.conflictDup 0 2 4 6)
theorem t78002_ok : checkTreeNode 12 85 10 [4,6,7,0,1,9,0,8,0,2,3] [] [] t78002 = true := by
  decide +kernel
def t78001 : CertTree := (.conflictDup 0 2 3 5)
theorem t78001_ok : checkTreeNode 12 85 10 [4,6,7,9,1,0,0,8,0,2,3] [] [] t78001 = true := by
  decide +kernel
def t78000 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t78000_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,0,8,0,2,3] [9] [] t78000 = true := by
  decide +kernel
def t77999 : CertTree := (.dual 8 [(1,p 0xa92838f1cc5162906),(1,p 0x990838f1cc5162906)] [])
theorem t77999_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,8,0,9,2,3] [] [] t77999 = true := by
  decide +kernel
def t77998 : CertTree := (.conflictDup 0 3 6 8)
theorem t77998_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,8,9,0,2,3] [] [] t77998 = true := by
  decide +kernel
def t77997 : CertTree := (.conflictDup 0 3 5 7)
theorem t77997_ok : checkTreeNode 12 85 10 [4,6,7,0,1,9,8,0,0,2,3] [] [] t77997 = true := by
  decide +kernel
def t77996 : CertTree := (.conflictDup 0 2 3 5)
theorem t77996_ok : checkTreeNode 12 85 10 [4,6,7,9,1,0,8,0,0,2,3] [] [] t77996 = true := by
  decide +kernel
def t77995 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77995_ok : checkTreeNode 12 85 10 [4,6,7,0,1,0,8,0,0,2,3] [9] [] t77995 = true := by
  decide +kernel
def t42351 : CertTree := (.dual 16 [(1,p 0x5cb41c890628f2c518828c2),(1,p 0x54841c78e628b1c318818c2),(2,p 0x421034631458e18c4)] [])
theorem t42351_ok : checkTreeNode 12 85 9 [4,7,0,0,1,0,6,0,8,2,3] [] [] t42351 = true := by
  decide +kernel
def t42350 : CertTree := (.dual 9998 [(72,p 0xb96940b49cb9662913c618828c2),(719,p 0xb96940b49c990628f34518828c2),(216,p 0xb96940a49c890628d2c318818c2)] [])
theorem t42350_ok : checkTreeNode 12 85 9 [4,7,0,0,1,0,6,8,0,2,3] [] [] t42350 = true := by
  decide +kernel
def t42349 : CertTree := (.dual 10008 [(455,p 0xbae5a0e2d061682933c718838c2),(909,p 0x2e890838b1c318818c2)] [])
theorem t42349_ok : checkTreeNode 12 85 9 [4,7,0,0,1,8,6,0,0,2,3] [] [] t42349 = true := by
  decide +kernel
def t42348 : CertTree := (.dual 10004 [(156,p 0xbae5a0e4c931441883c718830c2),(469,p 0xbae5a0e4c8314398834518828c2),(313,p 0xbae520e448314398834518828c2),(1093,p 0x4a52)] [])
theorem t42348_ok : checkTreeNode 12 85 9 [4,7,0,8,1,0,6,0,0,2,3] [] [] t42348 = true := by
  decide +kernel
def t42347 : CertTree := (.branch false t78048 [(3,t78049),(5,t78050),(7,t78051),(8,t78052)])
theorem t42347_ok : checkTreeNode 12 85 9 [4,7,8,0,1,0,6,0,0,2,3] [] [] t42347 = true := by
  dsimp only [t42347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78048_ok,t78049_ok,t78050_ok,t78051_ok,t78052_ok]
  decide +kernel
def t42346 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42346_ok : checkTreeNode 12 85 9 [4,7,0,0,1,0,6,0,0,2,3] [8] [] t42346 = true := by
  decide +kernel
def t42345 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42345_ok : checkTreeNode 12 85 9 [4,0,6,0,1,0,7,0,8,2,3] [] [] t42345 = true := by
  decide +kernel
def t42344 : CertTree := (.dual 10001 [(667,p 0xb96940b49c890628f1883162882),(333,p 0xb96940949c890628b14830e1882),(333,p 0x5ca4a0890628b14830e1882)] [])
theorem t42344_ok : checkTreeNode 12 85 9 [4,0,6,0,1,0,7,8,0,2,3] [] [] t42344 = true := by
  decide +kernel
def t42343 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t42343_ok : checkTreeNode 12 85 9 [4,0,6,0,1,8,7,0,0,2,3] [] [] t42343 = true := by
  decide +kernel
def t42342 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t42342_ok : checkTreeNode 12 85 9 [4,0,6,8,1,0,7,0,0,2,3] [] [] t42342 = true := by
  decide +kernel
def t42341 : CertTree := (.branch false t78043 [(3,t78044),(5,t78045),(7,t78046),(8,t78047)])
theorem t42341_ok : checkTreeNode 12 85 9 [4,8,6,0,1,0,7,0,0,2,3] [] [] t42341 = true := by
  dsimp only [t42341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78043_ok,t78044_ok,t78045_ok,t78046_ok,t78047_ok]
  decide +kernel
def t42340 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42340_ok : checkTreeNode 12 85 9 [4,0,6,0,1,0,7,0,0,2,3] [8] [] t42340 = true := by
  decide +kernel
def t42339 : CertTree := (.conflictDup 1 3 8 11)
theorem t42339_ok : checkTreeNode 12 85 9 [4,7,6,0,1,0,0,0,8,2,3] [] [] t42339 = true := by
  decide +kernel
def t42338 : CertTree := (.branch false t78038 [(3,t78039),(5,t78040),(6,t78041),(8,t78042)])
theorem t42338_ok : checkTreeNode 12 85 9 [4,7,6,0,1,0,0,8,0,2,3] [] [] t42338 = true := by
  dsimp only [t42338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78038_ok,t78039_ok,t78040_ok,t78041_ok,t78042_ok]
  decide +kernel
def t42337 : CertTree := (.branch false t78033 [(3,t78034),(5,t78035),(7,t78036),(8,t78037)])
theorem t42337_ok : checkTreeNode 12 85 9 [4,7,6,0,1,0,8,0,0,2,3] [] [] t42337 = true := by
  dsimp only [t42337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78033_ok,t78034_ok,t78035_ok,t78036_ok,t78037_ok]
  decide +kernel
def t42336 : CertTree := (.advance 4 6 t78032)
theorem t42336_ok : checkTreeNode 12 85 9 [4,7,6,0,1,8,0,0,0,2,3] [] [] t42336 = true := by
  dsimp only [t42336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78032_ok]
  decide +kernel
def t42335 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t42335_ok : checkTreeNode 12 85 9 [4,7,6,8,1,0,0,0,0,2,3] [] [] t42335 = true := by
  decide +kernel
def t42334 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t42334_ok : checkTreeNode 12 85 9 [4,7,6,0,1,0,0,0,0,2,3] [8] [] t42334 = true := by
  decide +kernel
def t42333 : CertTree := (.conflictDup 0 2 8 10)
theorem t42333_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,0,7,8,2,3] [] [] t42333 = true := by
  decide +kernel
def t42332 : CertTree := (.branch false t78027 [(2,t78028),(3,t78029),(5,t78030),(8,t78031)])
theorem t42332_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,8,7,0,2,3] [] [] t42332 = true := by
  dsimp only [t42332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78027_ok,t78028_ok,t78029_ok,t78030_ok,t78031_ok]
  decide +kernel
def t42331 : CertTree := (.advance 4 6 t78026)
theorem t42331_ok : checkTreeNode 12 85 9 [4,6,0,0,1,8,0,7,0,2,3] [] [] t42331 = true := by
  dsimp only [t42331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78026_ok]
  decide +kernel
def t42330 : CertTree := (.dual 10000 [(1111,p 0xb96941544831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t42330_ok : checkTreeNode 12 85 9 [4,6,0,8,1,0,0,7,0,2,3] [] [] t42330 = true := by
  decide +kernel
def t42329 : CertTree := (.branch false t78021 [(3,t78022),(5,t78023),(6,t78024),(8,t78025)])
theorem t42329_ok : checkTreeNode 12 85 9 [4,6,8,0,1,0,0,7,0,2,3] [] [] t42329 = true := by
  dsimp only [t42329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78021_ok,t78022_ok,t78023_ok,t78024_ok,t78025_ok]
  decide +kernel
def t42328 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42328_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,0,7,0,2,3] [8] [] t42328 = true := by
  decide +kernel
def t42327 : CertTree := (.conflictDup 0 2 8 10)
theorem t42327_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,7,0,8,2,3] [] [] t42327 = true := by
  decide +kernel
def t42326 : CertTree := (.branch false t78016 [(2,t78017),(3,t78018),(5,t78019),(8,t78020)])
theorem t42326_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,7,8,0,2,3] [] [] t42326 = true := by
  dsimp only [t42326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78016_ok,t78017_ok,t78018_ok,t78019_ok,t78020_ok]
  decide +kernel
def t42325 : CertTree := (.dual 10008 [(455,p 0xbae5a0e2d061682933c718838c2),(909,p 0x2e890838b1c318818c2)] [])
theorem t42325_ok : checkTreeNode 12 85 9 [4,6,0,0,1,8,7,0,0,2,3] [] [] t42325 = true := by
  decide +kernel
def t42324 : CertTree := (.dual 20 [(2,p 0xbae520e44831439882c518828c2),(1,p 0x2e890838f1cc50e18c4),(1,p 0x4a52)] [])
theorem t42324_ok : checkTreeNode 12 85 9 [4,6,0,8,1,0,7,0,0,2,3] [] [] t42324 = true := by
  decide +kernel
def t42323 : CertTree := (.branch false t78011 [(3,t78012),(5,t78013),(7,t78014),(8,t78015)])
theorem t42323_ok : checkTreeNode 12 85 9 [4,6,8,0,1,0,7,0,0,2,3] [] [] t42323 = true := by
  dsimp only [t42323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78011_ok,t78012_ok,t78013_ok,t78014_ok,t78015_ok]
  decide +kernel
def t42322 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42322_ok : checkTreeNode 12 85 9 [4,6,0,0,1,0,7,0,0,2,3] [8] [] t42322 = true := by
  decide +kernel
def t42321 : CertTree := (.branch false t78005 [(2,t78006),(3,t78007),(6,t78008),(7,t78009),(8,t78010)])
theorem t42321_ok : checkTreeNode 12 85 9 [4,6,0,0,1,7,0,0,0,2,3] [] [] t42321 = true := by
  dsimp only [t42321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78005_ok,t78006_ok,t78007_ok,t78008_ok,t78009_ok,t78010_ok]
  decide +kernel
def t42320 : CertTree := (.conflictDup 1 3 8 11)
theorem t42320_ok : checkTreeNode 12 85 9 [4,6,7,0,1,0,0,0,8,2,3] [] [] t42320 = true := by
  decide +kernel
def t42319 : CertTree := (.branch false t78000 [(3,t78001),(5,t78002),(6,t78003),(8,t78004)])
theorem t42319_ok : checkTreeNode 12 85 9 [4,6,7,0,1,0,0,8,0,2,3] [] [] t42319 = true := by
  dsimp only [t42319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78000_ok,t78001_ok,t78002_ok,t78003_ok,t78004_ok]
  decide +kernel
def t42318 : CertTree := (.branch false t77995 [(3,t77996),(5,t77997),(7,t77998),(8,t77999)])
theorem t42318_ok : checkTreeNode 12 85 9 [4,6,7,0,1,0,8,0,0,2,3] [] [] t42318 = true := by
  dsimp only [t42318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77995_ok,t77996_ok,t77997_ok,t77998_ok,t77999_ok]
  decide +kernel
def t42317 : CertTree := (.dual 10004 [(556,p 0xbae890730839468c41852082902),(277,p 0xba288e73073942908),(1945,p 0x1744739c2908),(3611,p 0x2239ce)] [])
theorem t42317_ok : checkTreeNode 12 85 9 [4,6,7,0,1,8,0,0,0,2,3] [] [] t42317 = true := by
  decide +kernel
def t42316 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t42316_ok : checkTreeNode 12 85 9 [4,6,7,8,1,0,0,0,0,2,3] [] [] t42316 = true := by
  decide +kernel
def t42315 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t42315_ok : checkTreeNode 12 85 9 [4,6,7,0,1,0,0,0,0,2,3] [8] [] t42315 = true := by
  decide +kernel
def t21144 : CertTree := (.dual 11 [(1,p 0xb92838f1cc51a58e1882),(1,p 0xa90838f1cc51658e1882),(1,p 0x10840d18c51638a1082)] [])
theorem t21144_ok : checkTreeNode 12 85 8 [4,0,0,0,1,0,6,0,7,2,3] [] [] t21144 = true := by
  decide +kernel
def t21143 : CertTree := (.dual 10000 [(345,p 0x172d2816939120c51a6962882),(345,p 0x172d2814939120c51a5962882),(689,p 0xb96941120c51a58e1882),(1724,p 0x1084)] [])
theorem t21143_ok : checkTreeNode 12 85 8 [4,0,0,0,1,0,6,7,0,2,3] [] [] t21143 = true := by
  decide +kernel
def t21142 : CertTree := (.dual 10000 [(106,p 0x175cb41c5a0c2d052289e3882),(639,p 0x175cb41c420c21051e5962882),(851,p 0x5d121071638e1882),(106,p 0x25290a1082)] [])
theorem t21142_ok : checkTreeNode 12 85 8 [4,0,0,0,1,7,6,0,0,2,3] [] [] t21142 = true := by
  decide +kernel
def t21141 : CertTree := (.dual 5000 [(284,p 0x175cb41c99062873106962882),(199,p 0x175cb41c88e62873106962882),(85,p 0x5c842078e628731048a1082),(57,p 0x525218c60a1082)] [])
theorem t21141_ok : checkTreeNode 12 85 8 [4,0,0,7,1,0,6,0,0,2,3] [] [] t21141 = true := by
  decide +kernel
def t21140 : CertTree := (.dual 10003 [(541,p 0x175cb41c890628f1883162882),(270,p 0x175cb41c890628d1483161882),(270,p 0x174c841c78e628b14830e1882),(541,p 0x5d121071e398a14840e1882)] [])
theorem t21140_ok : checkTreeNode 12 85 8 [4,0,7,0,1,0,6,0,0,2,3] [] [] t21140 = true := by
  decide +kernel
def t21139 : CertTree := (.branch false t42346 [(2,t42347),(3,t42348),(5,t42349),(7,t42350),(8,t42351)])
theorem t21139_ok : checkTreeNode 12 85 8 [4,7,0,0,1,0,6,0,0,2,3] [] [] t21139 = true := by
  dsimp only [t21139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42346_ok,t42347_ok,t42348_ok,t42349_ok,t42350_ok,t42351_ok]
  decide +kernel
def t21138 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t21138_ok : checkTreeNode 12 85 8 [4,0,0,0,1,0,6,0,0,2,3] [7] [] t21138 = true := by
  decide +kernel
def t21137 : CertTree := (.dual 16 [(3,p 0xba278e628b14830e1882),(1,p 0x89e78e628b14830e1882)] [])
theorem t21137_ok : checkTreeNode 12 85 8 [4,0,6,0,1,0,0,0,7,2,3] [] [] t21137 = true := by
  decide +kernel
def t21136 : CertTree := (.dual 10000 [(667,p 0x172d282e890628d1883162882),(666,p 0x172d2822890628d14830e1882)] [])
theorem t21136_ok : checkTreeNode 12 85 8 [4,0,6,0,1,0,0,7,0,2,3] [] [] t21136 = true := by
  decide +kernel
def t21135 : CertTree := (.branch false t42340 [(1,t42341),(3,t42342),(5,t42343),(7,t42344),(8,t42345)])
theorem t21135_ok : checkTreeNode 12 85 8 [4,0,6,0,1,0,7,0,0,2,3] [] [] t21135 = true := by
  dsimp only [t21135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42340_ok,t42341_ok,t42342_ok,t42343_ok,t42344_ok,t42345_ok]
  decide +kernel
def t21134 : CertTree := (.dual 10003 [(208,p 0x175d72ce616728f1c831a3082),(209,p 0x175d728e614728f1c831a3082),(833,p 0x175511ce60e728d14830e1882),(417,p 0x84201084),(2083,p 0x1084)] [])
theorem t21134_ok : checkTreeNode 12 85 8 [4,0,6,0,1,7,0,0,0,2,3] [] [] t21134 = true := by
  decide +kernel
def t21133 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t21133_ok : checkTreeNode 12 85 8 [4,0,6,7,1,0,0,0,0,2,3] [] [] t21133 = true := by
  decide +kernel
def t21132 : CertTree := (.branch false t42334 [(3,t42335),(5,t42336),(6,t42337),(7,t42338),(8,t42339)])
theorem t21132_ok : checkTreeNode 12 85 8 [4,7,6,0,1,0,0,0,0,2,3] [] [] t21132 = true := by
  dsimp only [t21132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42334_ok,t42335_ok,t42336_ok,t42337_ok,t42338_ok,t42339_ok]
  decide +kernel
def t21131 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t21131_ok : checkTreeNode 12 85 8 [4,0,6,0,1,0,0,0,0,2,3] [7] [] t21131 = true := by
  decide +kernel
def t21130 : CertTree := (.dual 4 [(1,p 0x4d134631458e18c4),(1,p 0x44f34631458e18c4),(1,p 0x39ce)] [])
theorem t21130_ok : checkTreeNode 12 85 8 [4,6,0,0,1,0,0,0,7,2,3] [] [] t21130 = true := by
  decide +kernel
def t21129 : CertTree := (.branch false t42328 [(2,t42329),(3,t42330),(5,t42331),(6,t42332),(8,t42333)])
theorem t21129_ok : checkTreeNode 12 85 8 [4,6,0,0,1,0,0,7,0,2,3] [] [] t21129 = true := by
  dsimp only [t21129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42328_ok,t42329_ok,t42330_ok,t42331_ok,t42332_ok,t42333_ok]
  decide +kernel
def t21128 : CertTree := (.branch false t42322 [(2,t42323),(3,t42324),(5,t42325),(7,t42326),(8,t42327)])
theorem t21128_ok : checkTreeNode 12 85 8 [4,6,0,0,1,0,7,0,0,2,3] [] [] t21128 = true := by
  dsimp only [t21128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42322_ok,t42323_ok,t42324_ok,t42325_ok,t42326_ok,t42327_ok]
  decide +kernel
def t21127 : CertTree := (.advance 4 6 t42321)
theorem t21127_ok : checkTreeNode 12 85 8 [4,6,0,0,1,7,0,0,0,2,3] [] [] t21127 = true := by
  dsimp only [t21127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42321_ok]
  decide +kernel
def t21126 : CertTree := (.dual 20 [(2,p 0x175d5448314398834518828c2),(1,p 0xaa279a318a),(1,p 0x9a239ce)] [])
theorem t21126_ok : checkTreeNode 12 85 8 [4,6,0,7,1,0,0,0,0,2,3] [] [] t21126 = true := by
  decide +kernel
def t21125 : CertTree := (.branch false t42315 [(3,t42316),(5,t42317),(6,t42318),(7,t42319),(8,t42320)])
theorem t21125_ok : checkTreeNode 12 85 8 [4,6,7,0,1,0,0,0,0,2,3] [] [] t21125 = true := by
  dsimp only [t21125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42315_ok,t42316_ok,t42317_ok,t42318_ok,t42319_ok,t42320_ok]
  decide +kernel
def t21124 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21124_ok : checkTreeNode 12 85 8 [4,6,0,0,1,0,0,0,0,2,3] [7] [] t21124 = true := by
  decide +kernel
def t10038 : CertTree := (.dual 10001 [(1429,p 0x1744f1cc51a58e1882),(1428,p 0x133cd18c51638e1082)] [])
theorem t10038_ok : checkTreeNode 12 85 7 [4,0,0,0,1,0,0,0,6,2,3] [] [] t10038 = true := by
  decide +kernel
def t10037 : CertTree := (.dual 10000 [(667,p 0x2e5a505d120c51a6962882),(666,p 0x2e5a5045120c51a58e1882)] [])
theorem t10037_ok : checkTreeNode 12 85 7 [4,0,0,0,1,0,0,6,0,2,3] [] [] t10037 = true := by
  decide +kernel
def t10036 : CertTree := (.branch false t21138 [(1,t21139),(2,t21140),(3,t21141),(5,t21142),(7,t21143),(8,t21144)])
theorem t10036_ok : checkTreeNode 12 85 7 [4,0,0,0,1,0,6,0,0,2,3] [] [] t10036 = true := by
  dsimp only [t10036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21138_ok,t21139_ok,t21140_ok,t21141_ok,t21142_ok,t21143_ok,t21144_ok]
  decide +kernel
def t10035 : CertTree := (.dual 10004 [(278,p 0x2ebae59cc2ce52279a3082),(92,p 0x2eba241cc20e51a6961882),(186,p 0x2eba241cc20e51a58e1882),(833,p 0x2eaa239cc1ce51a58e1882),(555,p 0xe1084)] [])
theorem t10035_ok : checkTreeNode 12 85 7 [4,0,0,0,1,6,0,0,0,2,3] [] [] t10035 = true := by
  decide +kernel
def t10034 : CertTree := (.dual 10002 [(531,p 0x2ebae99062873106962882),(439,p 0x2eba688e62873106962882),(151,p 0x2ea9e68c628631048a1082),(19,p 0xba679a318a18c40a1082),(15,p 0xaa679a318a18c40a1082),(19,p 0xaa279a318a18c40a1082),(351,p 0x1544f18c60a1082),(195,p 0x44f18c60a1082),(20,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t10034_ok : checkTreeNode 12 85 7 [4,0,0,6,1,0,0,0,0,2,3] [] [] t10034 = true := by
  decide +kernel
def t10033 : CertTree := (.branch false t21131 [(1,t21132),(3,t21133),(5,t21134),(6,t21135),(7,t21136),(8,t21137)])
theorem t10033_ok : checkTreeNode 12 85 7 [4,0,6,0,1,0,0,0,0,2,3] [] [] t10033 = true := by
  dsimp only [t10033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21131_ok,t21132_ok,t21133_ok,t21134_ok,t21135_ok,t21136_ok,t21137_ok]
  decide +kernel
def t10032 : CertTree := (.branch false t21124 [(2,t21125),(3,t21126),(5,t21127),(6,t21128),(7,t21129),(8,t21130)])
theorem t10032_ok : checkTreeNode 12 85 7 [4,6,0,0,1,0,0,0,0,2,3] [] [] t10032 = true := by
  dsimp only [t10032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21124_ok,t21125_ok,t21126_ok,t21127_ok,t21128_ok,t21129_ok,t21130_ok]
  decide +kernel
def t10031 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t10031_ok : checkTreeNode 12 85 7 [4,0,0,0,1,0,0,0,0,2,3] [6] [] t10031 = true := by
  decide +kernel
def t4053 : CertTree := (.branch false t10031 [(1,t10032),(2,t10033),(3,t10034),(5,t10035),(6,t10036),(7,t10037),(8,t10038)])
theorem t4053_ok : checkTreeNode 12 85 6 [4,0,0,0,1,0,0,0,0,2,3] [] [] t4053 = true := by
  dsimp only [t4053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10031_ok,t10032_ok,t10033_ok,t10034_ok,t10035_ok,t10036_ok,t10037_ok,t10038_ok]
  decide +kernel
def t1375 : CertTree := (.dual 10003 [(93,p 0x2eba6498a3cd2cb),(561,p 0x2eba6418a3cd2cb),(94,p 0x2eba6418a3cb2cb),(327,p 0x2679e398a2c71c7),(514,p 0x2679a318a2c71c7),(93,p 0x79a318a2c7145),(94,p 0x39ce145),(280,p 0x143),(2991,p 0x3)] [])
theorem t1375_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,0,0,4,2,3] [] [] t1375 = true := by
  decide +kernel
def t1374 : CertTree := (.dual 10003 [(1429,p 0x5cb4a09a2418a34b2c7),(1428,p 0x143)] [])
theorem t1374_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,0,4,0,2,3] [] [] t1374 = true := by
  decide +kernel
def t1373 : CertTree := (.dual 10000 [(833,p 0x5d72d0722418a3cb2cb),(834,p 0x5d121071e398a2c71c7)] [])
theorem t1373_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,4,0,0,2,3] [] [] t1373 = true := by
  decide +kernel
def t1372 : CertTree := (.conflictDup 4 6 9 11)
theorem t1372_ok : checkTreeNode 12 85 5 [0,0,0,0,1,4,0,0,0,2,3] [] [] t1372 = true := by
  decide +kernel
def t1371 : CertTree := (.conflictDup 3 5 9 11)
theorem t1371_ok : checkTreeNode 12 85 5 [0,0,0,4,1,0,0,0,0,2,3] [] [] t1371 = true := by
  decide +kernel
def t1370 : CertTree := (.dual 10001 [(539,p 0x5d75d120c51a31062c9),(49,p 0x5d74d120c51a3106247),(294,p 0x5d744f1cc5162906247),(393,p 0x5d344f1cc5162906247),(294,p 0x5d344f1cc51629061c7),(98,p 0x5d144f1cc51221061c7),(490,p 0x2279a318a1c3),(3970,p 0x3)] [])
theorem t1370_ok : checkTreeNode 12 85 5 [0,0,4,0,1,0,0,0,0,2,3] [] [] t1370 = true := by
  decide +kernel
def t1369 : CertTree := (.dual 10001 [(714,p 0x5d75d120c51e68c310b),(715,p 0x5d544f1cc5163863107),(4285,p 0x3)] [])
theorem t1369_ok : checkTreeNode 12 85 5 [0,4,0,0,1,0,0,0,0,2,3] [] [] t1369 = true := by
  decide +kernel
def t1368 : CertTree := (.advance 9 11 t4053)
theorem t1368_ok : checkTreeNode 12 85 5 [4,0,0,0,1,0,0,0,0,2,3] [] [] t1368 = true := by
  dsimp only [t1368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4053_ok]
  decide +kernel
def t1367 : CertTree := (.dual 48 [(2,p 0xbaeba6418a3cd2cb),(1,p 0xbae9a2398a34b249),(2,p 0xbae8a2398a349249),(3,p 0xba289e318a2c71c7),(1,p 0x113c63182108145),(15,p 0x3)] [])
theorem t1367_ok : checkTreeNode 12 85 5 [0,0,0,0,1,0,0,0,0,2,3] [4] [] t1367 = true := by
  decide +kernel
def t341 : CertTree := (.dual 48 [(2,p 0x2ebaeba6418a3cd2cb),(1,p 0x2ebae9a2398a34b249),(2,p 0x2ebae8a2398a349249),(3,p 0x2eba289e318a2c71c7),(1,p 0x16a5113c63182108145),(15,p 0x3)] [])
theorem t341_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,0,0,0,0,2] [3] [] t341 = true := by
  decide +kernel
def t340 : CertTree := (.branch false t1367 [(0,t1368),(1,t1369),(2,t1370),(3,t1371),(5,t1372),(6,t1373),(7,t1374),(8,t1375)])
theorem t340_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,0,0,0,2,3] [] [] t340 = true := by
  dsimp only [t340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1367_ok,t1368_ok,t1369_ok,t1370_ok,t1371_ok,t1372_ok,t1373_ok,t1374_ok,t1375_ok]
  decide +kernel
end Pure12L85
