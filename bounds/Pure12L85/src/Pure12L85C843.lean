import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210683 : CertTree := (.conflictDup 3 5 8 11)
theorem t210683_ok : checkTreeNode 12 85 17 [1,4,8,10,15,6,11,3,16,7,2] [] [] t210683 = true := by
  decide +kernel
def t210682 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210682_ok : checkTreeNode 12 85 17 [1,4,8,10,15,6,11,3,0,7,2] [16] [] t210682 = true := by
  decide +kernel
def t209611 : CertTree := (.conflictDup 6 8 8 10)
theorem t209611_ok : checkTreeNode 12 85 16 [1,4,8,0,10,6,15,3,11,7,2] [] [] t209611 = true := by
  decide +kernel
def t209610 : CertTree := (.conflictDup 2 4 7 11)
theorem t209610_ok : checkTreeNode 12 85 16 [1,4,8,15,10,6,0,3,11,7,2] [] [] t209610 = true := by
  decide +kernel
def t209609 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209609_ok : checkTreeNode 12 85 16 [1,4,8,0,10,6,0,3,11,7,2] [15] [] t209609 = true := by
  decide +kernel
def t209608 : CertTree := (.conflictDup 1 4 8 10)
theorem t209608_ok : checkTreeNode 12 85 16 [1,4,8,10,0,6,11,3,15,7,2] [] [] t209608 = true := by
  decide +kernel
def t209607 : CertTree := (.branch false t210682 [(8,t210683)])
theorem t209607_ok : checkTreeNode 12 85 16 [1,4,8,10,15,6,11,3,0,7,2] [] [] t209607 = true := by
  dsimp only [t209607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210682_ok,t210683_ok]
  decide +kernel
def t209606 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209606_ok : checkTreeNode 12 85 16 [1,4,8,10,0,6,11,3,0,7,2] [15] [] t209606 = true := by
  decide +kernel
def t205985 : CertTree := (.conflictDup 5 7 8 11)
theorem t205985_ok : checkTreeNode 12 85 15 [1,4,7,0,10,9,13,3,14,6,2] [] [] t205985 = true := by
  decide +kernel
def t205984 : CertTree := (.conflictDup 1 4 5 8)
theorem t205984_ok : checkTreeNode 12 85 15 [1,4,7,14,10,9,13,3,0,6,2] [] [] t205984 = true := by
  decide +kernel
def t205983 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205983_ok : checkTreeNode 12 85 15 [1,4,7,0,10,9,13,3,0,6,2] [14] [] t205983 = true := by
  decide +kernel
def t205982 : CertTree := (.conflictDup 2 4 8 10)
theorem t205982_ok : checkTreeNode 12 85 15 [1,4,7,13,10,9,0,3,14,6,2] [] [] t205982 = true := by
  decide +kernel
def t205981 : CertTree := (.conflictDup 3 5 5 7)
theorem t205981_ok : checkTreeNode 12 85 15 [1,4,7,13,10,9,14,3,0,6,2] [] [] t205981 = true := by
  decide +kernel
def t205980 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205980_ok : checkTreeNode 12 85 15 [1,4,7,13,10,9,0,3,0,6,2] [14] [] t205980 = true := by
  decide +kernel
def t205979 : CertTree := (.conflictDup 5 7 7 10)
theorem t205979_ok : checkTreeNode 12 85 15 [1,4,7,0,9,10,13,3,14,6,2] [] [] t205979 = true := by
  decide +kernel
def t205978 : CertTree := (.conflictDup 0 4 5 8)
theorem t205978_ok : checkTreeNode 12 85 15 [1,4,7,14,9,10,13,3,0,6,2] [] [] t205978 = true := by
  decide +kernel
def t205977 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205977_ok : checkTreeNode 12 85 15 [1,4,7,0,9,10,13,3,0,6,2] [14] [] t205977 = true := by
  decide +kernel
def t205976 : CertTree := (.conflictDup 3 5 8 11)
theorem t205976_ok : checkTreeNode 12 85 15 [1,4,7,13,9,10,0,3,14,6,2] [] [] t205976 = true := by
  decide +kernel
def t205975 : CertTree := (.conflictDup 1 4 5 7)
theorem t205975_ok : checkTreeNode 12 85 15 [1,4,7,13,9,10,14,3,0,6,2] [] [] t205975 = true := by
  decide +kernel
def t205974 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205974_ok : checkTreeNode 12 85 15 [1,4,7,13,9,10,0,3,0,6,2] [14] [] t205974 = true := by
  decide +kernel
def t205965 : CertTree := (.branch false t209609 [(3,t209610),(6,t209611)])
theorem t205965_ok : checkTreeNode 12 85 15 [1,4,8,0,10,6,0,3,11,7,2] [] [] t205965 = true := by
  dsimp only [t205965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209609_ok,t209610_ok,t209611_ok]
  decide +kernel
def t205964 : CertTree := (.conflictDup 1 4 8 11)
theorem t205964_ok : checkTreeNode 12 85 15 [1,4,8,11,10,6,0,3,14,7,2] [] [] t205964 = true := by
  decide +kernel
def t205963 : CertTree := (.conflictDup 1 4 5 8)
theorem t205963_ok : checkTreeNode 12 85 15 [1,4,8,11,10,6,14,3,0,7,2] [] [] t205963 = true := by
  decide +kernel
def t205962 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205962_ok : checkTreeNode 12 85 15 [1,4,8,11,10,6,0,3,0,7,2] [14] [] t205962 = true := by
  decide +kernel
def t205961 : CertTree := (.branch false t209606 [(4,t209607),(8,t209608)])
theorem t205961_ok : checkTreeNode 12 85 15 [1,4,8,10,0,6,11,3,0,7,2] [] [] t205961 = true := by
  dsimp only [t205961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209606_ok,t209607_ok,t209608_ok]
  decide +kernel
def t205960 : CertTree := (.conflictDup 0 4 8 11)
theorem t205960_ok : checkTreeNode 12 85 15 [1,4,8,10,11,6,0,3,14,7,2] [] [] t205960 = true := by
  decide +kernel
def t205959 : CertTree := (.conflictDup 4 6 6 8)
theorem t205959_ok : checkTreeNode 12 85 15 [1,4,8,10,11,6,14,3,0,7,2] [] [] t205959 = true := by
  decide +kernel
def t205958 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205958_ok : checkTreeNode 12 85 15 [1,4,8,10,11,6,0,3,0,7,2] [14] [] t205958 = true := by
  decide +kernel
def t196205 : CertTree := (.conflictDup 4 6 8 11)
theorem t196205_ok : checkTreeNode 12 85 14 [1,4,0,7,11,10,9,3,13,6,2] [] [] t196205 = true := by
  decide +kernel
def t196204 : CertTree := (.conflictDup 0 3 3 5)
theorem t196204_ok : checkTreeNode 12 85 14 [1,4,13,7,11,10,9,3,0,6,2] [] [] t196204 = true := by
  decide +kernel
def t196203 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196203_ok : checkTreeNode 12 85 14 [1,4,0,7,11,10,9,3,0,6,2] [13] [] t196203 = true := by
  decide +kernel
def t196202 : CertTree := (.conflictDup 4 6 8 11)
theorem t196202_ok : checkTreeNode 12 85 14 [1,4,0,7,10,11,9,3,13,6,2] [] [] t196202 = true := by
  decide +kernel
def t196201 : CertTree := (.conflictDup 2 4 5 7)
theorem t196201_ok : checkTreeNode 12 85 14 [1,4,13,7,10,11,9,3,0,6,2] [] [] t196201 = true := by
  decide +kernel
def t196200 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196200_ok : checkTreeNode 12 85 14 [1,4,0,7,10,11,9,3,0,6,2] [13] [] t196200 = true := by
  decide +kernel
def t196199 : CertTree := (.conflictDup 1 4 7 10)
theorem t196199_ok : checkTreeNode 12 85 14 [1,4,11,7,10,0,9,3,13,6,2] [] [] t196199 = true := by
  decide +kernel
def t196198 : CertTree := (.conflictDup 1 4 5 7)
theorem t196198_ok : checkTreeNode 12 85 14 [1,4,11,7,10,13,9,3,0,6,2] [] [] t196198 = true := by
  decide +kernel
def t196197 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196197_ok : checkTreeNode 12 85 14 [1,4,11,7,10,0,9,3,0,6,2] [13] [] t196197 = true := by
  decide +kernel
def t196196 : CertTree := (.conflictDup 1 4 8 11)
theorem t196196_ok : checkTreeNode 12 85 14 [1,4,10,7,0,11,9,3,13,6,2] [] [] t196196 = true := by
  decide +kernel
def t196195 : CertTree := (.conflictDup 3 5 5 7)
theorem t196195_ok : checkTreeNode 12 85 14 [1,4,10,7,13,11,9,3,0,6,2] [] [] t196195 = true := by
  decide +kernel
def t196194 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196194_ok : checkTreeNode 12 85 14 [1,4,10,7,0,11,9,3,0,6,2] [13] [] t196194 = true := by
  decide +kernel
def t196193 : CertTree := (.conflictDup 1 4 8 11)
theorem t196193_ok : checkTreeNode 12 85 14 [1,4,10,7,11,0,9,3,13,6,2] [] [] t196193 = true := by
  decide +kernel
def t196192 : CertTree := (.conflictDup 0 4 5 7)
theorem t196192_ok : checkTreeNode 12 85 14 [1,4,10,7,11,13,9,3,0,6,2] [] [] t196192 = true := by
  decide +kernel
def t196191 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196191_ok : checkTreeNode 12 85 14 [1,4,10,7,11,0,9,3,0,6,2] [13] [] t196191 = true := by
  decide +kernel
def t196190 : CertTree := (.conflictDup 4 6 8 10)
theorem t196190_ok : checkTreeNode 12 85 14 [1,4,7,0,10,9,0,3,13,6,2] [] [] t196190 = true := by
  decide +kernel
def t196189 : CertTree := (.branch false t205983 [(3,t205984),(8,t205985)])
theorem t196189_ok : checkTreeNode 12 85 14 [1,4,7,0,10,9,13,3,0,6,2] [] [] t196189 = true := by
  dsimp only [t196189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205983_ok,t205984_ok,t205985_ok]
  decide +kernel
def t196188 : CertTree := (.branch false t205980 [(6,t205981),(8,t205982)])
theorem t196188_ok : checkTreeNode 12 85 14 [1,4,7,13,10,9,0,3,0,6,2] [] [] t196188 = true := by
  dsimp only [t196188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205980_ok,t205981_ok,t205982_ok]
  decide +kernel
def t196187 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t196187_ok : checkTreeNode 12 85 14 [1,4,7,0,10,9,0,3,0,6,2] [13] [] t196187 = true := by
  decide +kernel
def t196186 : CertTree := (.conflictDup 4 6 8 10)
theorem t196186_ok : checkTreeNode 12 85 14 [1,4,7,0,9,10,0,3,13,6,2] [] [] t196186 = true := by
  decide +kernel
def t196185 : CertTree := (.branch false t205977 [(3,t205978),(8,t205979)])
theorem t196185_ok : checkTreeNode 12 85 14 [1,4,7,0,9,10,13,3,0,6,2] [] [] t196185 = true := by
  dsimp only [t196185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205977_ok,t205978_ok,t205979_ok]
  decide +kernel
def t196184 : CertTree := (.branch false t205974 [(6,t205975),(8,t205976)])
theorem t196184_ok : checkTreeNode 12 85 14 [1,4,7,13,9,10,0,3,0,6,2] [] [] t196184 = true := by
  dsimp only [t196184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205974_ok,t205975_ok,t205976_ok]
  decide +kernel
def t196183 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t196183_ok : checkTreeNode 12 85 14 [1,4,7,0,9,10,0,3,0,6,2] [13] [] t196183 = true := by
  decide +kernel
def t196150 : CertTree := (.conflictDup 3 5 8 11)
theorem t196150_ok : checkTreeNode 12 85 14 [1,4,0,12,10,6,8,3,13,7,2] [] [] t196150 = true := by
  decide +kernel
def t196149 : CertTree := (.conflictDup 1 3 5 8)
theorem t196149_ok : checkTreeNode 12 85 14 [1,4,13,12,10,6,8,3,0,7,2] [] [] t196149 = true := by
  decide +kernel
def t196148 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196148_ok : checkTreeNode 12 85 14 [1,4,0,12,10,6,8,3,0,7,2] [13] [] t196148 = true := by
  decide +kernel
def t196147 : CertTree := (.conflictDup 3 5 8 11)
theorem t196147_ok : checkTreeNode 12 85 14 [1,4,0,10,12,6,8,3,13,7,2] [] [] t196147 = true := by
  decide +kernel
def t196146 : CertTree := (.conflictDup 1 3 5 8)
theorem t196146_ok : checkTreeNode 12 85 14 [1,4,13,10,12,6,8,3,0,7,2] [] [] t196146 = true := by
  decide +kernel
def t196145 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196145_ok : checkTreeNode 12 85 14 [1,4,0,10,12,6,8,3,0,7,2] [13] [] t196145 = true := by
  decide +kernel
def t196144 : CertTree := (.advance 7 9 t205965)
theorem t196144_ok : checkTreeNode 12 85 14 [1,4,8,0,10,6,0,3,11,7,2] [] [] t196144 = true := by
  dsimp only [t196144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205965_ok]
  decide +kernel
def t196143 : CertTree := (.branch false t205962 [(6,t205963),(8,t205964)])
theorem t196143_ok : checkTreeNode 12 85 14 [1,4,8,11,10,6,0,3,0,7,2] [] [] t196143 = true := by
  dsimp only [t196143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205962_ok,t205963_ok,t205964_ok]
  decide +kernel
def t196142 : CertTree := (.advance 6 8 t205961)
theorem t196142_ok : checkTreeNode 12 85 14 [1,4,8,10,0,6,11,3,0,7,2] [] [] t196142 = true := by
  dsimp only [t196142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205961_ok]
  decide +kernel
def t196141 : CertTree := (.branch false t205958 [(6,t205959),(8,t205960)])
theorem t196141_ok : checkTreeNode 12 85 14 [1,4,8,10,11,6,0,3,0,7,2] [] [] t196141 = true := by
  dsimp only [t196141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205958_ok,t205959_ok,t205960_ok]
  decide +kernel
def t175950 : CertTree := (.branch false t196203 [(2,t196204),(8,t196205)])
theorem t175950_ok : checkTreeNode 12 85 13 [1,4,0,7,11,10,9,3,0,6,2] [] [] t175950 = true := by
  dsimp only [t175950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196203_ok,t196204_ok,t196205_ok]
  decide +kernel
def t175949 : CertTree := (.branch false t196200 [(2,t196201),(8,t196202)])
theorem t175949_ok : checkTreeNode 12 85 13 [1,4,0,7,10,11,9,3,0,6,2] [] [] t175949 = true := by
  dsimp only [t175949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196200_ok,t196201_ok,t196202_ok]
  decide +kernel
def t175948 : CertTree := (.branch false t196197 [(5,t196198),(8,t196199)])
theorem t175948_ok : checkTreeNode 12 85 13 [1,4,11,7,10,0,9,3,0,6,2] [] [] t175948 = true := by
  dsimp only [t175948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196197_ok,t196198_ok,t196199_ok]
  decide +kernel
def t175947 : CertTree := (.branch false t196194 [(4,t196195),(8,t196196)])
theorem t175947_ok : checkTreeNode 12 85 13 [1,4,10,7,0,11,9,3,0,6,2] [] [] t175947 = true := by
  dsimp only [t175947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196194_ok,t196195_ok,t196196_ok]
  decide +kernel
def t175946 : CertTree := (.branch false t196191 [(5,t196192),(8,t196193)])
theorem t175946_ok : checkTreeNode 12 85 13 [1,4,10,7,11,0,9,3,0,6,2] [] [] t175946 = true := by
  dsimp only [t175946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196191_ok,t196192_ok,t196193_ok]
  decide +kernel
def t175945 : CertTree := (.conflictDup 4 6 8 11)
theorem t175945_ok : checkTreeNode 12 85 13 [1,4,0,7,11,9,10,3,12,6,2] [] [] t175945 = true := by
  decide +kernel
def t175944 : CertTree := (.conflictDup 2 4 5 7)
theorem t175944_ok : checkTreeNode 12 85 13 [1,4,12,7,11,9,10,3,0,6,2] [] [] t175944 = true := by
  decide +kernel
def t175943 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175943_ok : checkTreeNode 12 85 13 [1,4,0,7,11,9,10,3,0,6,2] [12] [] t175943 = true := by
  decide +kernel
def t175942 : CertTree := (.conflictDup 5 7 8 11)
theorem t175942_ok : checkTreeNode 12 85 13 [1,4,0,7,10,9,11,3,12,6,2] [] [] t175942 = true := by
  decide +kernel
def t175941 : CertTree := (.conflictDup 1 4 5 8)
theorem t175941_ok : checkTreeNode 12 85 13 [1,4,12,7,10,9,11,3,0,6,2] [] [] t175941 = true := by
  decide +kernel
def t175940 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175940_ok : checkTreeNode 12 85 13 [1,4,0,7,10,9,11,3,0,6,2] [12] [] t175940 = true := by
  decide +kernel
def t175939 : CertTree := (.conflictDup 2 4 8 10)
theorem t175939_ok : checkTreeNode 12 85 13 [1,4,11,7,10,9,0,3,12,6,2] [] [] t175939 = true := by
  decide +kernel
def t175938 : CertTree := (.conflictDup 1 3 6 8)
theorem t175938_ok : checkTreeNode 12 85 13 [1,4,11,7,10,9,12,3,0,6,2] [] [] t175938 = true := by
  decide +kernel
def t175937 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175937_ok : checkTreeNode 12 85 13 [1,4,11,7,10,9,0,3,0,6,2] [12] [] t175937 = true := by
  decide +kernel
def t175936 : CertTree := (.conflictDup 4 6 8 11)
theorem t175936_ok : checkTreeNode 12 85 13 [1,4,10,7,11,9,0,3,12,6,2] [] [] t175936 = true := by
  decide +kernel
def t175935 : CertTree := (.conflictDup 0 3 6 8)
theorem t175935_ok : checkTreeNode 12 85 13 [1,4,10,7,11,9,12,3,0,6,2] [] [] t175935 = true := by
  decide +kernel
def t175934 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175934_ok : checkTreeNode 12 85 13 [1,4,10,7,11,9,0,3,0,6,2] [12] [] t175934 = true := by
  decide +kernel
def t175933 : CertTree := (.conflictDup 5 7 7 11)
theorem t175933_ok : checkTreeNode 12 85 13 [1,4,0,7,9,12,10,3,11,6,2] [] [] t175933 = true := by
  decide +kernel
def t175932 : CertTree := (.conflictDup 2 4 8 11)
theorem t175932_ok : checkTreeNode 12 85 13 [1,4,12,7,9,0,10,3,11,6,2] [] [] t175932 = true := by
  decide +kernel
def t175931 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175931_ok : checkTreeNode 12 85 13 [1,4,0,7,9,0,10,3,11,6,2] [12] [] t175931 = true := by
  decide +kernel
def t175930 : CertTree := (.conflictDup 4 6 8 11)
theorem t175930_ok : checkTreeNode 12 85 13 [1,4,0,7,9,11,10,3,12,6,2] [] [] t175930 = true := by
  decide +kernel
def t175929 : CertTree := (.conflictDup 0 4 5 8)
theorem t175929_ok : checkTreeNode 12 85 13 [1,4,12,7,9,11,10,3,0,6,2] [] [] t175929 = true := by
  decide +kernel
def t175928 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175928_ok : checkTreeNode 12 85 13 [1,4,0,7,9,11,10,3,0,6,2] [12] [] t175928 = true := by
  decide +kernel
def t175927 : CertTree := (.conflictDup 5 7 7 10)
theorem t175927_ok : checkTreeNode 12 85 13 [1,4,0,7,9,10,11,3,12,6,2] [] [] t175927 = true := by
  decide +kernel
def t175926 : CertTree := (.conflictDup 0 4 5 8)
theorem t175926_ok : checkTreeNode 12 85 13 [1,4,12,7,9,10,11,3,0,6,2] [] [] t175926 = true := by
  decide +kernel
def t175925 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175925_ok : checkTreeNode 12 85 13 [1,4,0,7,9,10,11,3,0,6,2] [12] [] t175925 = true := by
  decide +kernel
def t175924 : CertTree := (.conflictDup 4 6 8 11)
theorem t175924_ok : checkTreeNode 12 85 13 [1,4,10,7,9,11,0,3,12,6,2] [] [] t175924 = true := by
  decide +kernel
def t175923 : CertTree := (.conflictDup 0 3 6 8)
theorem t175923_ok : checkTreeNode 12 85 13 [1,4,10,7,9,11,12,3,0,6,2] [] [] t175923 = true := by
  decide +kernel
def t175922 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175922_ok : checkTreeNode 12 85 13 [1,4,10,7,9,11,0,3,0,6,2] [12] [] t175922 = true := by
  decide +kernel
def t175921 : CertTree := (.branch false t196187 [(3,t196188),(6,t196189),(8,t196190)])
theorem t175921_ok : checkTreeNode 12 85 13 [1,4,7,0,10,9,0,3,0,6,2] [] [] t175921 = true := by
  dsimp only [t175921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196187_ok,t196188_ok,t196189_ok,t196190_ok]
  decide +kernel
def t175920 : CertTree := (.branch false t196183 [(3,t196184),(6,t196185),(8,t196186)])
theorem t175920_ok : checkTreeNode 12 85 13 [1,4,7,0,9,10,0,3,0,6,2] [] [] t175920 = true := by
  dsimp only [t175920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196183_ok,t196184_ok,t196185_ok,t196186_ok]
  decide +kernel
def t175880 : CertTree := (.conflictDup 4 7 7 11)
theorem t175880_ok : checkTreeNode 12 85 13 [1,4,0,0,10,6,8,3,12,7,2] [] [] t175880 = true := by
  decide +kernel
def t175879 : CertTree := (.branch false t196148 [(2,t196149),(8,t196150)])
theorem t175879_ok : checkTreeNode 12 85 13 [1,4,0,12,10,6,8,3,0,7,2] [] [] t175879 = true := by
  dsimp only [t175879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196148_ok,t196149_ok,t196150_ok]
  decide +kernel
def t175878 : CertTree := (.conflictDup 0 3 5 8)
theorem t175878_ok : checkTreeNode 12 85 13 [1,4,12,0,10,6,8,3,0,7,2] [] [] t175878 = true := by
  decide +kernel
def t175877 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t175877_ok : checkTreeNode 12 85 13 [1,4,0,0,10,6,8,3,0,7,2] [12] [] t175877 = true := by
  decide +kernel
def t175876 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t175876_ok : checkTreeNode 12 85 13 [1,4,0,10,0,6,8,3,12,7,2] [] [] t175876 = true := by
  decide +kernel
def t175875 : CertTree := (.branch false t196145 [(2,t196146),(8,t196147)])
theorem t175875_ok : checkTreeNode 12 85 13 [1,4,0,10,12,6,8,3,0,7,2] [] [] t175875 = true := by
  dsimp only [t175875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196145_ok,t196146_ok,t196147_ok]
  decide +kernel
def t175874 : CertTree := (.conflictDup 0 3 5 8)
theorem t175874_ok : checkTreeNode 12 85 13 [1,4,12,10,0,6,8,3,0,7,2] [] [] t175874 = true := by
  decide +kernel
def t175873 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175873_ok : checkTreeNode 12 85 13 [1,4,0,10,0,6,8,3,0,7,2] [12] [] t175873 = true := by
  decide +kernel
def t175872 : CertTree := (.conflictDup 1 3 6 8)
theorem t175872_ok : checkTreeNode 12 85 13 [1,4,11,0,8,6,12,3,10,7,2] [] [] t175872 = true := by
  decide +kernel
def t175871 : CertTree := (.conflictDup 3 5 7 10)
theorem t175871_ok : checkTreeNode 12 85 13 [1,4,11,12,8,6,0,3,10,7,2] [] [] t175871 = true := by
  decide +kernel
def t175870 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t175870_ok : checkTreeNode 12 85 13 [1,4,11,0,8,6,0,3,10,7,2] [12] [] t175870 = true := by
  decide +kernel
def t175869 : CertTree := (.conflictDup 2 4 8 11)
theorem t175869_ok : checkTreeNode 12 85 13 [1,4,11,10,8,6,0,3,12,7,2] [] [] t175869 = true := by
  decide +kernel
def t175868 : CertTree := (.conflictDup 1 3 6 8)
theorem t175868_ok : checkTreeNode 12 85 13 [1,4,11,10,8,6,12,3,0,7,2] [] [] t175868 = true := by
  decide +kernel
def t175867 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175867_ok : checkTreeNode 12 85 13 [1,4,11,10,8,6,0,3,0,7,2] [12] [] t175867 = true := by
  decide +kernel
def t175866 : CertTree := (.conflictDup 3 6 7 11)
theorem t175866_ok : checkTreeNode 12 85 13 [1,4,0,8,10,6,11,3,12,7,2] [] [] t175866 = true := by
  decide +kernel
def t175865 : CertTree := (.conflictDup 2 4 5 8)
theorem t175865_ok : checkTreeNode 12 85 13 [1,4,12,8,10,6,11,3,0,7,2] [] [] t175865 = true := by
  decide +kernel
def t175864 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175864_ok : checkTreeNode 12 85 13 [1,4,0,8,10,6,11,3,0,7,2] [12] [] t175864 = true := by
  decide +kernel
def t175863 : CertTree := (.conflictDup 3 5 8 10)
theorem t175863_ok : checkTreeNode 12 85 13 [1,4,10,8,11,6,0,3,12,7,2] [] [] t175863 = true := by
  decide +kernel
def t175862 : CertTree := (.conflictDup 0 3 6 8)
theorem t175862_ok : checkTreeNode 12 85 13 [1,4,10,8,11,6,12,3,0,7,2] [] [] t175862 = true := by
  decide +kernel
def t175861 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175861_ok : checkTreeNode 12 85 13 [1,4,10,8,11,6,0,3,0,7,2] [12] [] t175861 = true := by
  decide +kernel
def t175860 : CertTree := (.advance 0 3 t196144)
theorem t175860_ok : checkTreeNode 12 85 13 [1,4,8,0,10,6,0,3,11,7,2] [] [] t175860 = true := by
  dsimp only [t175860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196144_ok]
  decide +kernel
def t175859 : CertTree := (.advance 0 3 t196143)
theorem t175859_ok : checkTreeNode 12 85 13 [1,4,8,11,10,6,0,3,0,7,2] [] [] t175859 = true := by
  dsimp only [t175859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196143_ok]
  decide +kernel
def t175858 : CertTree := (.advance 0 3 t196142)
theorem t175858_ok : checkTreeNode 12 85 13 [1,4,8,10,0,6,11,3,0,7,2] [] [] t175858 = true := by
  dsimp only [t175858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196142_ok]
  decide +kernel
def t175857 : CertTree := (.advance 0 3 t196141)
theorem t175857_ok : checkTreeNode 12 85 13 [1,4,8,10,11,6,0,3,0,7,2] [] [] t175857 = true := by
  dsimp only [t175857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196141_ok]
  decide +kernel
def t142387 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t142387_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,11,3,9,6,2] [] [] t142387 = true := by
  decide +kernel
def t142386 : CertTree := (.conflictDup 3 5 7 10)
theorem t142386_ok : checkTreeNode 12 85 12 [1,4,0,7,11,10,0,3,9,6,2] [] [] t142386 = true := by
  decide +kernel
def t142385 : CertTree := (.conflictDup 1 3 8 10)
theorem t142385_ok : checkTreeNode 12 85 12 [1,4,11,7,0,10,0,3,9,6,2] [] [] t142385 = true := by
  decide +kernel
def t142384 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142384_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,0,3,9,6,2] [11] [] t142384 = true := by
  decide +kernel
def t142383 : CertTree := (.conflictDup 5 7 8 11)
theorem t142383_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,9,3,11,6,2] [] [] t142383 = true := by
  decide +kernel
def t142382 : CertTree := (.advance 6 8 t175950)
theorem t142382_ok : checkTreeNode 12 85 12 [1,4,0,7,11,10,9,3,0,6,2] [] [] t142382 = true := by
  dsimp only [t142382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175950_ok]
  decide +kernel
def t142381 : CertTree := (.conflictDup 1 4 5 8)
theorem t142381_ok : checkTreeNode 12 85 12 [1,4,11,7,0,10,9,3,0,6,2] [] [] t142381 = true := by
  decide +kernel
def t142380 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142380_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,9,3,0,6,2] [11] [] t142380 = true := by
  decide +kernel
def t142379 : CertTree := (.conflictDup 3 5 8 10)
theorem t142379_ok : checkTreeNode 12 85 12 [1,4,0,7,10,0,9,3,11,6,2] [] [] t142379 = true := by
  decide +kernel
def t142378 : CertTree := (.advance 6 8 t175949)
theorem t142378_ok : checkTreeNode 12 85 12 [1,4,0,7,10,11,9,3,0,6,2] [] [] t142378 = true := by
  dsimp only [t142378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175949_ok]
  decide +kernel
def t142377 : CertTree := (.advance 6 8 t175948)
theorem t142377_ok : checkTreeNode 12 85 12 [1,4,11,7,10,0,9,3,0,6,2] [] [] t142377 = true := by
  dsimp only [t142377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175948_ok]
  decide +kernel
def t142376 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142376_ok : checkTreeNode 12 85 12 [1,4,0,7,10,0,9,3,0,6,2] [11] [] t142376 = true := by
  decide +kernel
def t142375 : CertTree := (.conflictDup 2 4 8 10)
theorem t142375_ok : checkTreeNode 12 85 12 [1,4,10,7,0,0,9,3,11,6,2] [] [] t142375 = true := by
  decide +kernel
def t142374 : CertTree := (.advance 6 8 t175947)
theorem t142374_ok : checkTreeNode 12 85 12 [1,4,10,7,0,11,9,3,0,6,2] [] [] t142374 = true := by
  dsimp only [t142374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175947_ok]
  decide +kernel
def t142373 : CertTree := (.advance 6 8 t175946)
theorem t142373_ok : checkTreeNode 12 85 12 [1,4,10,7,11,0,9,3,0,6,2] [] [] t142373 = true := by
  dsimp only [t142373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175946_ok]
  decide +kernel
def t142372 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t142372_ok : checkTreeNode 12 85 12 [1,4,10,7,0,0,9,3,0,6,2] [11] [] t142372 = true := by
  decide +kernel
def t142371 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t142371_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,11,3,10,6,2] [] [] t142371 = true := by
  decide +kernel
def t142370 : CertTree := (.conflictDup 3 5 8 11)
theorem t142370_ok : checkTreeNode 12 85 12 [1,4,0,7,11,9,0,3,10,6,2] [] [] t142370 = true := by
  decide +kernel
def t142369 : CertTree := (.conflictDup 2 4 8 11)
theorem t142369_ok : checkTreeNode 12 85 12 [1,4,11,7,0,9,0,3,10,6,2] [] [] t142369 = true := by
  decide +kernel
def t142368 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142368_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,0,3,10,6,2] [11] [] t142368 = true := by
  decide +kernel
def t142367 : CertTree := (.conflictDup 5 7 8 11)
theorem t142367_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,10,3,11,6,2] [] [] t142367 = true := by
  decide +kernel
def t142366 : CertTree := (.branch false t175943 [(2,t175944),(8,t175945)])
theorem t142366_ok : checkTreeNode 12 85 12 [1,4,0,7,11,9,10,3,0,6,2] [] [] t142366 = true := by
  dsimp only [t142366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175943_ok,t175944_ok,t175945_ok]
  decide +kernel
def t142365 : CertTree := (.conflictDup 1 4 5 8)
theorem t142365_ok : checkTreeNode 12 85 12 [1,4,11,7,0,9,10,3,0,6,2] [] [] t142365 = true := by
  decide +kernel
def t142364 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142364_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,10,3,0,6,2] [11] [] t142364 = true := by
  decide +kernel
def t142363 : CertTree := (.conflictDup 4 6 8 11)
theorem t142363_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,0,3,11,6,2] [] [] t142363 = true := by
  decide +kernel
def t142362 : CertTree := (.branch false t175940 [(2,t175941),(8,t175942)])
theorem t142362_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,11,3,0,6,2] [] [] t142362 = true := by
  dsimp only [t142362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175940_ok,t175941_ok,t175942_ok]
  decide +kernel
def t142361 : CertTree := (.branch false t175937 [(6,t175938),(8,t175939)])
theorem t142361_ok : checkTreeNode 12 85 12 [1,4,11,7,10,9,0,3,0,6,2] [] [] t142361 = true := by
  dsimp only [t142361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175937_ok,t175938_ok,t175939_ok]
  decide +kernel
def t142360 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142360_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,0,3,0,6,2] [11] [] t142360 = true := by
  decide +kernel
def t142359 : CertTree := (.conflictDup 2 4 8 10)
theorem t142359_ok : checkTreeNode 12 85 12 [1,4,10,7,0,9,0,3,11,6,2] [] [] t142359 = true := by
  decide +kernel
def t142358 : CertTree := (.conflictDup 1 3 6 8)
theorem t142358_ok : checkTreeNode 12 85 12 [1,4,10,7,0,9,11,3,0,6,2] [] [] t142358 = true := by
  decide +kernel
def t142357 : CertTree := (.branch false t175934 [(6,t175935),(8,t175936)])
theorem t142357_ok : checkTreeNode 12 85 12 [1,4,10,7,11,9,0,3,0,6,2] [] [] t142357 = true := by
  dsimp only [t142357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175934_ok,t175935_ok,t175936_ok]
  decide +kernel
def t142356 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142356_ok : checkTreeNode 12 85 12 [1,4,10,7,0,9,0,3,0,6,2] [11] [] t142356 = true := by
  decide +kernel
def t142355 : CertTree := (.branch false t175931 [(2,t175932),(5,t175933)])
theorem t142355_ok : checkTreeNode 12 85 12 [1,4,0,7,9,0,10,3,11,6,2] [] [] t142355 = true := by
  dsimp only [t142355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175931_ok,t175932_ok,t175933_ok]
  decide +kernel
def t142354 : CertTree := (.branch false t175928 [(2,t175929),(8,t175930)])
theorem t142354_ok : checkTreeNode 12 85 12 [1,4,0,7,9,11,10,3,0,6,2] [] [] t142354 = true := by
  dsimp only [t142354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175928_ok,t175929_ok,t175930_ok]
  decide +kernel
def t142353 : CertTree := (.conflictDup 0 3 3 5)
theorem t142353_ok : checkTreeNode 12 85 12 [1,4,11,7,9,0,10,3,0,6,2] [] [] t142353 = true := by
  decide +kernel
def t142352 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142352_ok : checkTreeNode 12 85 12 [1,4,0,7,9,0,10,3,0,6,2] [11] [] t142352 = true := by
  decide +kernel
def t142351 : CertTree := (.conflictDup 4 6 8 11)
theorem t142351_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,0,3,11,6,2] [] [] t142351 = true := by
  decide +kernel
def t142350 : CertTree := (.branch false t175925 [(2,t175926),(8,t175927)])
theorem t142350_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,11,3,0,6,2] [] [] t142350 = true := by
  dsimp only [t142350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175925_ok,t175926_ok,t175927_ok]
  decide +kernel
def t142349 : CertTree := (.conflictDup 0 3 3 5)
theorem t142349_ok : checkTreeNode 12 85 12 [1,4,11,7,9,10,0,3,0,6,2] [] [] t142349 = true := by
  decide +kernel
def t142348 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142348_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,0,3,0,6,2] [11] [] t142348 = true := by
  decide +kernel
def t142347 : CertTree := (.conflictDup 2 4 8 10)
theorem t142347_ok : checkTreeNode 12 85 12 [1,4,10,7,9,0,0,3,11,6,2] [] [] t142347 = true := by
  decide +kernel
def t142346 : CertTree := (.conflictDup 1 3 6 8)
theorem t142346_ok : checkTreeNode 12 85 12 [1,4,10,7,9,0,11,3,0,6,2] [] [] t142346 = true := by
  decide +kernel
def t142345 : CertTree := (.branch false t175922 [(6,t175923),(8,t175924)])
theorem t142345_ok : checkTreeNode 12 85 12 [1,4,10,7,9,11,0,3,0,6,2] [] [] t142345 = true := by
  dsimp only [t142345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175922_ok,t175923_ok,t175924_ok]
  decide +kernel
def t142344 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t142344_ok : checkTreeNode 12 85 12 [1,4,10,7,9,0,0,3,0,6,2] [11] [] t142344 = true := by
  decide +kernel
def t142343 : CertTree := (.conflictDup 1 4 7 10)
theorem t142343_ok : checkTreeNode 12 85 12 [1,4,9,7,0,10,0,3,11,6,2] [] [] t142343 = true := by
  decide +kernel
def t142342 : CertTree := (.conflictDup 0 3 6 8)
theorem t142342_ok : checkTreeNode 12 85 12 [1,4,9,7,0,10,11,3,0,6,2] [] [] t142342 = true := by
  decide +kernel
def t142341 : CertTree := (.conflictDup 0 4 4 6)
theorem t142341_ok : checkTreeNode 12 85 12 [1,4,9,7,11,10,0,3,0,6,2] [] [] t142341 = true := by
  decide +kernel
def t142340 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142340_ok : checkTreeNode 12 85 12 [1,4,9,7,0,10,0,3,0,6,2] [11] [] t142340 = true := by
  decide +kernel
def t142339 : CertTree := (.conflictDup 3 5 8 10)
theorem t142339_ok : checkTreeNode 12 85 12 [1,4,9,7,10,0,0,3,11,6,2] [] [] t142339 = true := by
  decide +kernel
def t142338 : CertTree := (.conflictDup 0 3 6 8)
theorem t142338_ok : checkTreeNode 12 85 12 [1,4,9,7,10,0,11,3,0,6,2] [] [] t142338 = true := by
  decide +kernel
def t142337 : CertTree := (.conflictDup 0 4 4 6)
theorem t142337_ok : checkTreeNode 12 85 12 [1,4,9,7,10,11,0,3,0,6,2] [] [] t142337 = true := by
  decide +kernel
def t142336 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t142336_ok : checkTreeNode 12 85 12 [1,4,9,7,10,0,0,3,0,6,2] [11] [] t142336 = true := by
  decide +kernel
def t142335 : CertTree := (.advance 0 3 t175921)
theorem t142335_ok : checkTreeNode 12 85 12 [1,4,7,0,10,9,0,3,0,6,2] [] [] t142335 = true := by
  dsimp only [t142335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175921_ok]
  decide +kernel
def t142334 : CertTree := (.advance 0 3 t175920)
theorem t142334_ok : checkTreeNode 12 85 12 [1,4,7,0,9,10,0,3,0,6,2] [] [] t142334 = true := by
  dsimp only [t142334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175920_ok]
  decide +kernel
def t142262 : CertTree := (.branch false t175877 [(2,t175878),(3,t175879),(8,t175880)])
theorem t142262_ok : checkTreeNode 12 85 12 [1,4,0,0,10,6,8,3,0,7,2] [] [] t142262 = true := by
  dsimp only [t142262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175877_ok,t175878_ok,t175879_ok,t175880_ok]
  decide +kernel
def t142261 : CertTree := (.branch false t175873 [(2,t175874),(4,t175875),(8,t175876)])
theorem t142261_ok : checkTreeNode 12 85 12 [1,4,0,10,0,6,8,3,0,7,2] [] [] t142261 = true := by
  dsimp only [t142261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175873_ok,t175874_ok,t175875_ok,t175876_ok]
  decide +kernel
def t142260 : CertTree := (.conflictDup 5 7 8 10)
theorem t142260_ok : checkTreeNode 12 85 12 [1,4,0,0,8,6,11,3,10,7,2] [] [] t142260 = true := by
  decide +kernel
def t142259 : CertTree := (.conflictDup 3 5 8 11)
theorem t142259_ok : checkTreeNode 12 85 12 [1,4,0,11,8,6,0,3,10,7,2] [] [] t142259 = true := by
  decide +kernel
def t142258 : CertTree := (.branch false t175870 [(3,t175871),(6,t175872)])
theorem t142258_ok : checkTreeNode 12 85 12 [1,4,11,0,8,6,0,3,10,7,2] [] [] t142258 = true := by
  dsimp only [t142258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175870_ok,t175871_ok,t175872_ok]
  decide +kernel
def t142257 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142257_ok : checkTreeNode 12 85 12 [1,4,0,0,8,6,0,3,10,7,2] [11] [] t142257 = true := by
  decide +kernel
def t142256 : CertTree := (.conflictDup 4 6 7 9)
theorem t142256_ok : checkTreeNode 12 85 12 [1,4,0,0,8,6,10,3,11,7,2] [] [] t142256 = true := by
  decide +kernel
def t142255 : CertTree := (.conflictDup 3 5 5 8)
theorem t142255_ok : checkTreeNode 12 85 12 [1,4,0,11,8,6,10,3,0,7,2] [] [] t142255 = true := by
  decide +kernel
def t142254 : CertTree := (.conflictDup 0 3 5 7)
theorem t142254_ok : checkTreeNode 12 85 12 [1,4,11,0,8,6,10,3,0,7,2] [] [] t142254 = true := by
  decide +kernel
def t142253 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142253_ok : checkTreeNode 12 85 12 [1,4,0,0,8,6,10,3,0,7,2] [11] [] t142253 = true := by
  decide +kernel
def t142252 : CertTree := (.conflictDup 3 5 8 10)
theorem t142252_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,0,3,11,7,2] [] [] t142252 = true := by
  decide +kernel
def t142251 : CertTree := (.conflictDup 4 6 6 8)
theorem t142251_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,11,3,0,7,2] [] [] t142251 = true := by
  decide +kernel
def t142250 : CertTree := (.branch false t175867 [(6,t175868),(8,t175869)])
theorem t142250_ok : checkTreeNode 12 85 12 [1,4,11,10,8,6,0,3,0,7,2] [] [] t142250 = true := by
  dsimp only [t142250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175867_ok,t175868_ok,t175869_ok]
  decide +kernel
def t142249 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142249_ok : checkTreeNode 12 85 12 [1,4,0,10,8,6,0,3,0,7,2] [11] [] t142249 = true := by
  decide +kernel
def t142248 : CertTree := (.conflictDup 5 7 8 10)
theorem t142248_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,11,3,10,7,2] [] [] t142248 = true := by
  decide +kernel
def t142247 : CertTree := (.conflictDup 3 5 8 11)
theorem t142247_ok : checkTreeNode 12 85 12 [1,4,0,8,11,6,0,3,10,7,2] [] [] t142247 = true := by
  decide +kernel
def t142246 : CertTree := (.conflictDup 2 4 8 11)
theorem t142246_ok : checkTreeNode 12 85 12 [1,4,11,8,0,6,0,3,10,7,2] [] [] t142246 = true := by
  decide +kernel
def t142245 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142245_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,0,3,10,7,2] [11] [] t142245 = true := by
  decide +kernel
def t142244 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t142244_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,10,3,11,7,2] [] [] t142244 = true := by
  decide +kernel
def t142243 : CertTree := (.conflictDup 3 5 5 8)
theorem t142243_ok : checkTreeNode 12 85 12 [1,4,0,8,11,6,10,3,0,7,2] [] [] t142243 = true := by
  decide +kernel
def t142242 : CertTree := (.conflictDup 2 4 5 8)
theorem t142242_ok : checkTreeNode 12 85 12 [1,4,11,8,0,6,10,3,0,7,2] [] [] t142242 = true := by
  decide +kernel
def t142241 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142241_ok : checkTreeNode 12 85 12 [1,4,0,8,0,6,10,3,0,7,2] [11] [] t142241 = true := by
  decide +kernel
def t142240 : CertTree := (.conflictDup 3 5 8 10)
theorem t142240_ok : checkTreeNode 12 85 12 [1,4,0,8,10,6,0,3,11,7,2] [] [] t142240 = true := by
  decide +kernel
def t142239 : CertTree := (.branch false t175864 [(2,t175865),(8,t175866)])
theorem t142239_ok : checkTreeNode 12 85 12 [1,4,0,8,10,6,11,3,0,7,2] [] [] t142239 = true := by
  dsimp only [t142239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175864_ok,t175865_ok,t175866_ok]
  decide +kernel
def t142238 : CertTree := (.conflictDup 0 3 4 6)
theorem t142238_ok : checkTreeNode 12 85 12 [1,4,11,8,10,6,0,3,0,7,2] [] [] t142238 = true := by
  decide +kernel
def t142237 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142237_ok : checkTreeNode 12 85 12 [1,4,0,8,10,6,0,3,0,7,2] [11] [] t142237 = true := by
  decide +kernel
def t142236 : CertTree := (.conflictDup 2 4 8 10)
theorem t142236_ok : checkTreeNode 12 85 12 [1,4,10,8,0,6,0,3,11,7,2] [] [] t142236 = true := by
  decide +kernel
def t142235 : CertTree := (.conflictDup 1 3 6 8)
theorem t142235_ok : checkTreeNode 12 85 12 [1,4,10,8,0,6,11,3,0,7,2] [] [] t142235 = true := by
  decide +kernel
def t142234 : CertTree := (.branch false t175861 [(6,t175862),(8,t175863)])
theorem t142234_ok : checkTreeNode 12 85 12 [1,4,10,8,11,6,0,3,0,7,2] [] [] t142234 = true := by
  dsimp only [t142234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175861_ok,t175862_ok,t175863_ok]
  decide +kernel
def t142233 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142233_ok : checkTreeNode 12 85 12 [1,4,10,8,0,6,0,3,0,7,2] [11] [] t142233 = true := by
  decide +kernel
def t142232 : CertTree := (.advance 1 3 t175860)
theorem t142232_ok : checkTreeNode 12 85 12 [1,4,8,0,10,6,0,3,11,7,2] [] [] t142232 = true := by
  dsimp only [t142232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175860_ok]
  decide +kernel
def t142231 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t142231_ok : checkTreeNode 12 85 12 [1,4,8,0,10,6,11,3,0,7,2] [] [] t142231 = true := by
  decide +kernel
def t142230 : CertTree := (.advance 1 3 t175859)
theorem t142230_ok : checkTreeNode 12 85 12 [1,4,8,11,10,6,0,3,0,7,2] [] [] t142230 = true := by
  dsimp only [t142230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175859_ok]
  decide +kernel
def t142229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142229_ok : checkTreeNode 12 85 12 [1,4,8,0,10,6,0,3,0,7,2] [11] [] t142229 = true := by
  decide +kernel
def t142228 : CertTree := (.conflictDup 2 4 8 10)
theorem t142228_ok : checkTreeNode 12 85 12 [1,4,8,10,0,6,0,3,11,7,2] [] [] t142228 = true := by
  decide +kernel
def t142227 : CertTree := (.advance 1 3 t175858)
theorem t142227_ok : checkTreeNode 12 85 12 [1,4,8,10,0,6,11,3,0,7,2] [] [] t142227 = true := by
  dsimp only [t142227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175858_ok]
  decide +kernel
def t142226 : CertTree := (.advance 1 3 t175857)
theorem t142226_ok : checkTreeNode 12 85 12 [1,4,8,10,11,6,0,3,0,7,2] [] [] t142226 = true := by
  dsimp only [t142226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175857_ok]
  decide +kernel
def t142225 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142225_ok : checkTreeNode 12 85 12 [1,4,8,10,0,6,0,3,0,7,2] [11] [] t142225 = true := by
  decide +kernel
def t103362 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t103362_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,10,3,9,6,2] [] [] t103362 = true := by
  decide +kernel
def t103361 : CertTree := (.branch false t142384 [(2,t142385),(4,t142386),(6,t142387)])
theorem t103361_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,0,3,9,6,2] [] [] t103361 = true := by
  dsimp only [t103361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142384_ok,t142385_ok,t142386_ok,t142387_ok]
  decide +kernel
def t103360 : CertTree := (.conflictDup 3 5 8 11)
theorem t103360_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,0,3,9,6,2] [] [] t103360 = true := by
  decide +kernel
def t103359 : CertTree := (.conflictDup 2 4 8 11)
theorem t103359_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,0,3,9,6,2] [] [] t103359 = true := by
  decide +kernel
def t103358 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t103358_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,0,3,9,6,2] [10] [] t103358 = true := by
  decide +kernel
def t103357 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t103357_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,9,3,10,6,2] [] [] t103357 = true := by
  decide +kernel
def t103356 : CertTree := (.branch false t142380 [(2,t142381),(4,t142382),(8,t142383)])
theorem t103356_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,9,3,0,6,2] [] [] t103356 = true := by
  dsimp only [t103356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142380_ok,t142381_ok,t142382_ok,t142383_ok]
  decide +kernel
def t103355 : CertTree := (.branch false t142376 [(2,t142377),(5,t142378),(8,t142379)])
theorem t103355_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,9,3,0,6,2] [] [] t103355 = true := by
  dsimp only [t103355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142376_ok,t142377_ok,t142378_ok,t142379_ok]
  decide +kernel
def t103354 : CertTree := (.branch false t142372 [(4,t142373),(5,t142374),(8,t142375)])
theorem t103354_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,9,3,0,6,2] [] [] t103354 = true := by
  dsimp only [t103354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142372_ok,t142373_ok,t142374_ok,t142375_ok]
  decide +kernel
def t103353 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t103353_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,9,3,0,6,2] [10] [] t103353 = true := by
  decide +kernel
def t103352 : CertTree := (.branch false t142368 [(2,t142369),(4,t142370),(6,t142371)])
theorem t103352_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,0,3,10,6,2] [] [] t103352 = true := by
  dsimp only [t103352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142368_ok,t142369_ok,t142370_ok,t142371_ok]
  decide +kernel
def t103351 : CertTree := (.branch false t142364 [(2,t142365),(4,t142366),(8,t142367)])
theorem t103351_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,10,3,0,6,2] [] [] t103351 = true := by
  dsimp only [t103351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142364_ok,t142365_ok,t142366_ok,t142367_ok]
  decide +kernel
def t103350 : CertTree := (.branch false t142360 [(2,t142361),(6,t142362),(8,t142363)])
theorem t103350_ok : checkTreeNode 12 85 11 [1,4,0,7,10,9,0,3,0,6,2] [] [] t103350 = true := by
  dsimp only [t103350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142360_ok,t142361_ok,t142362_ok,t142363_ok]
  decide +kernel
def t103349 : CertTree := (.branch false t142356 [(4,t142357),(6,t142358),(8,t142359)])
theorem t103349_ok : checkTreeNode 12 85 11 [1,4,10,7,0,9,0,3,0,6,2] [] [] t103349 = true := by
  dsimp only [t103349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142356_ok,t142357_ok,t142358_ok,t142359_ok]
  decide +kernel
def t103348 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103348_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,0,3,0,6,2] [10] [] t103348 = true := by
  decide +kernel
def t103347 : CertTree := (.conflictDup 3 5 8 10)
theorem t103347_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,0,3,10,6,2] [] [] t103347 = true := by
  decide +kernel
def t103346 : CertTree := (.branch false t142352 [(2,t142353),(5,t142354),(8,t142355)])
theorem t103346_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,10,3,0,6,2] [] [] t103346 = true := by
  dsimp only [t103346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142352_ok,t142353_ok,t142354_ok,t142355_ok]
  decide +kernel
def t103345 : CertTree := (.branch false t142348 [(2,t142349),(6,t142350),(8,t142351)])
theorem t103345_ok : checkTreeNode 12 85 11 [1,4,0,7,9,10,0,3,0,6,2] [] [] t103345 = true := by
  dsimp only [t103345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142348_ok,t142349_ok,t142350_ok,t142351_ok]
  decide +kernel
def t103344 : CertTree := (.branch false t142344 [(5,t142345),(6,t142346),(8,t142347)])
theorem t103344_ok : checkTreeNode 12 85 11 [1,4,10,7,9,0,0,3,0,6,2] [] [] t103344 = true := by
  dsimp only [t103344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142344_ok,t142345_ok,t142346_ok,t142347_ok]
  decide +kernel
def t103343 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103343_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,0,3,0,6,2] [10] [] t103343 = true := by
  decide +kernel
def t103342 : CertTree := (.conflictDup 2 4 8 10)
theorem t103342_ok : checkTreeNode 12 85 11 [1,4,9,7,0,0,0,3,10,6,2] [] [] t103342 = true := by
  decide +kernel
def t103341 : CertTree := (.conflictDup 1 3 6 8)
theorem t103341_ok : checkTreeNode 12 85 11 [1,4,9,7,0,0,10,3,0,6,2] [] [] t103341 = true := by
  decide +kernel
def t103340 : CertTree := (.branch false t142340 [(4,t142341),(6,t142342),(8,t142343)])
theorem t103340_ok : checkTreeNode 12 85 11 [1,4,9,7,0,10,0,3,0,6,2] [] [] t103340 = true := by
  dsimp only [t103340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142340_ok,t142341_ok,t142342_ok,t142343_ok]
  decide +kernel
def t103339 : CertTree := (.branch false t142336 [(5,t142337),(6,t142338),(8,t142339)])
theorem t103339_ok : checkTreeNode 12 85 11 [1,4,9,7,10,0,0,3,0,6,2] [] [] t103339 = true := by
  dsimp only [t103339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142336_ok,t142337_ok,t142338_ok,t142339_ok]
  decide +kernel
def t103338 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t103338_ok : checkTreeNode 12 85 11 [1,4,9,7,0,0,0,3,0,6,2] [10] [] t103338 = true := by
  decide +kernel
def t103337 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t103337_ok : checkTreeNode 12 85 11 [1,4,7,0,0,9,0,3,10,6,2] [] [] t103337 = true := by
  decide +kernel
def t103336 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t103336_ok : checkTreeNode 12 85 11 [1,4,7,0,0,9,10,3,0,6,2] [] [] t103336 = true := by
  decide +kernel
def t103335 : CertTree := (.advance 1 3 t142335)
theorem t103335_ok : checkTreeNode 12 85 11 [1,4,7,0,10,9,0,3,0,6,2] [] [] t103335 = true := by
  dsimp only [t103335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142335_ok]
  decide +kernel
def t103334 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3452902946),(3333,p 0x739c294a)] [])
theorem t103334_ok : checkTreeNode 12 85 11 [1,4,7,10,0,9,0,3,0,6,2] [] [] t103334 = true := by
  decide +kernel
def t103333 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103333_ok : checkTreeNode 12 85 11 [1,4,7,0,0,9,0,3,0,6,2] [10] [] t103333 = true := by
  decide +kernel
def t103332 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t103332_ok : checkTreeNode 12 85 11 [1,4,7,0,9,0,0,3,10,6,2] [] [] t103332 = true := by
  decide +kernel
def t103331 : CertTree := (.dual 10000 [(3333,p 0xa9294063182108),(6667,p 0x63182108)] [])
theorem t103331_ok : checkTreeNode 12 85 11 [1,4,7,0,9,0,10,3,0,6,2] [] [] t103331 = true := by
  decide +kernel
def t103330 : CertTree := (.advance 1 3 t142334)
theorem t103330_ok : checkTreeNode 12 85 11 [1,4,7,0,9,10,0,3,0,6,2] [] [] t103330 = true := by
  dsimp only [t103330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142334_ok]
  decide +kernel
def t103329 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t103329_ok : checkTreeNode 12 85 11 [1,4,7,10,9,0,0,3,0,6,2] [] [] t103329 = true := by
  decide +kernel
def t103328 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103328_ok : checkTreeNode 12 85 11 [1,4,7,0,9,0,0,3,0,6,2] [10] [] t103328 = true := by
  decide +kernel
def t103264 : CertTree := (.conflictDup 5 8 8 10)
theorem t103264_ok : checkTreeNode 12 85 11 [1,4,0,0,0,6,8,3,10,7,2] [] [] t103264 = true := by
  decide +kernel
def t103263 : CertTree := (.advance 6 8 t142262)
theorem t103263_ok : checkTreeNode 12 85 11 [1,4,0,0,10,6,8,3,0,7,2] [] [] t103263 = true := by
  dsimp only [t103263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142262_ok]
  decide +kernel
def t103262 : CertTree := (.advance 6 8 t142261)
theorem t103262_ok : checkTreeNode 12 85 11 [1,4,0,10,0,6,8,3,0,7,2] [] [] t103262 = true := by
  dsimp only [t103262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142261_ok]
  decide +kernel
def t103261 : CertTree := (.conflictDup 1 3 5 7)
theorem t103261_ok : checkTreeNode 12 85 11 [1,4,10,0,0,6,8,3,0,7,2] [] [] t103261 = true := by
  decide +kernel
def t103260 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t103260_ok : checkTreeNode 12 85 11 [1,4,0,0,0,6,8,3,0,7,2] [10] [] t103260 = true := by
  decide +kernel
def t103259 : CertTree := (.branch false t142257 [(2,t142258),(3,t142259),(6,t142260)])
theorem t103259_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,0,3,10,7,2] [] [] t103259 = true := by
  dsimp only [t103259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142257_ok,t142258_ok,t142259_ok,t142260_ok]
  decide +kernel
def t103258 : CertTree := (.branch false t142253 [(2,t142254),(3,t142255),(8,t142256)])
theorem t103258_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,10,3,0,7,2] [] [] t103258 = true := by
  dsimp only [t103258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142253_ok,t142254_ok,t142255_ok,t142256_ok]
  decide +kernel
def t103257 : CertTree := (.branch false t142249 [(2,t142250),(6,t142251),(8,t142252)])
theorem t103257_ok : checkTreeNode 12 85 11 [1,4,0,10,8,6,0,3,0,7,2] [] [] t103257 = true := by
  dsimp only [t103257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142249_ok,t142250_ok,t142251_ok,t142252_ok]
  decide +kernel
def t103256 : CertTree := (.conflictDup 1 3 4 6)
theorem t103256_ok : checkTreeNode 12 85 11 [1,4,10,0,8,6,0,3,0,7,2] [] [] t103256 = true := by
  decide +kernel
def t103255 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t103255_ok : checkTreeNode 12 85 11 [1,4,0,0,8,6,0,3,0,7,2] [10] [] t103255 = true := by
  decide +kernel
def t103254 : CertTree := (.branch false t142245 [(2,t142246),(4,t142247),(6,t142248)])
theorem t103254_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,0,3,10,7,2] [] [] t103254 = true := by
  dsimp only [t103254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142245_ok,t142246_ok,t142247_ok,t142248_ok]
  decide +kernel
def t103253 : CertTree := (.branch false t142241 [(2,t142242),(4,t142243),(8,t142244)])
theorem t103253_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,10,3,0,7,2] [] [] t103253 = true := by
  dsimp only [t103253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142241_ok,t142242_ok,t142243_ok,t142244_ok]
  decide +kernel
def t103252 : CertTree := (.branch false t142237 [(2,t142238),(6,t142239),(8,t142240)])
theorem t103252_ok : checkTreeNode 12 85 11 [1,4,0,8,10,6,0,3,0,7,2] [] [] t103252 = true := by
  dsimp only [t103252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142237_ok,t142238_ok,t142239_ok,t142240_ok]
  decide +kernel
def t103251 : CertTree := (.branch false t142233 [(4,t142234),(6,t142235),(8,t142236)])
theorem t103251_ok : checkTreeNode 12 85 11 [1,4,10,8,0,6,0,3,0,7,2] [] [] t103251 = true := by
  dsimp only [t103251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142233_ok,t142234_ok,t142235_ok,t142236_ok]
  decide +kernel
def t103250 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103250_ok : checkTreeNode 12 85 11 [1,4,0,8,0,6,0,3,0,7,2] [10] [] t103250 = true := by
  decide +kernel
def t103249 : CertTree := (.conflictDup 0 3 7 9)
theorem t103249_ok : checkTreeNode 12 85 11 [1,4,8,0,0,6,0,3,10,7,2] [] [] t103249 = true := by
  decide +kernel
def t103248 : CertTree := (.conflictDup 0 3 6 8)
theorem t103248_ok : checkTreeNode 12 85 11 [1,4,8,0,0,6,10,3,0,7,2] [] [] t103248 = true := by
  decide +kernel
def t103247 : CertTree := (.branch false t142229 [(3,t142230),(6,t142231),(8,t142232)])
theorem t103247_ok : checkTreeNode 12 85 11 [1,4,8,0,10,6,0,3,0,7,2] [] [] t103247 = true := by
  dsimp only [t103247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142229_ok,t142230_ok,t142231_ok,t142232_ok]
  decide +kernel
def t103246 : CertTree := (.branch false t142225 [(4,t142226),(6,t142227),(8,t142228)])
theorem t103246_ok : checkTreeNode 12 85 11 [1,4,8,10,0,6,0,3,0,7,2] [] [] t103246 = true := by
  dsimp only [t103246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142225_ok,t142226_ok,t142227_ok,t142228_ok]
  decide +kernel
def t103245 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103245_ok : checkTreeNode 12 85 11 [1,4,8,0,0,6,0,3,0,7,2] [10] [] t103245 = true := by
  decide +kernel
def t65375 : CertTree := (.branch false t103358 [(2,t103359),(4,t103360),(5,t103361),(6,t103362)])
theorem t65375_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,0,3,9,6,2] [] [] t65375 = true := by
  dsimp only [t65375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103358_ok,t103359_ok,t103360_ok,t103361_ok,t103362_ok]
  decide +kernel
def t65374 : CertTree := (.branch false t103353 [(2,t103354),(4,t103355),(5,t103356),(8,t103357)])
theorem t65374_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,9,3,0,6,2] [] [] t65374 = true := by
  dsimp only [t65374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103353_ok,t103354_ok,t103355_ok,t103356_ok,t103357_ok]
  decide +kernel
def t65373 : CertTree := (.branch false t103348 [(2,t103349),(4,t103350),(6,t103351),(8,t103352)])
theorem t65373_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,0,3,0,6,2] [] [] t65373 = true := by
  dsimp only [t65373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103348_ok,t103349_ok,t103350_ok,t103351_ok,t103352_ok]
  decide +kernel
def t65372 : CertTree := (.branch false t103343 [(2,t103344),(5,t103345),(6,t103346),(8,t103347)])
theorem t65372_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,0,3,0,6,2] [] [] t65372 = true := by
  dsimp only [t65372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103343_ok,t103344_ok,t103345_ok,t103346_ok,t103347_ok]
  decide +kernel
def t65371 : CertTree := (.branch false t103338 [(4,t103339),(5,t103340),(6,t103341),(8,t103342)])
theorem t65371_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,0,3,0,6,2] [] [] t65371 = true := by
  dsimp only [t65371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103338_ok,t103339_ok,t103340_ok,t103341_ok,t103342_ok]
  decide +kernel
def t65370 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t65370_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,0,3,0,6,2] [9] [] t65370 = true := by
  decide +kernel
def t65369 : CertTree := (.conflictDup 0 3 7 9)
theorem t65369_ok : checkTreeNode 12 85 10 [1,4,7,0,0,0,0,3,9,6,2] [] [] t65369 = true := by
  decide +kernel
def t65368 : CertTree := (.conflictDup 0 3 6 8)
theorem t65368_ok : checkTreeNode 12 85 10 [1,4,7,0,0,0,9,3,0,6,2] [] [] t65368 = true := by
  decide +kernel
def t65367 : CertTree := (.branch false t103333 [(3,t103334),(4,t103335),(6,t103336),(8,t103337)])
theorem t65367_ok : checkTreeNode 12 85 10 [1,4,7,0,0,9,0,3,0,6,2] [] [] t65367 = true := by
  dsimp only [t65367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103333_ok,t103334_ok,t103335_ok,t103336_ok,t103337_ok]
  decide +kernel
def t65366 : CertTree := (.branch false t103328 [(3,t103329),(5,t103330),(6,t103331),(8,t103332)])
theorem t65366_ok : checkTreeNode 12 85 10 [1,4,7,0,9,0,0,3,0,6,2] [] [] t65366 = true := by
  dsimp only [t65366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103328_ok,t103329_ok,t103330_ok,t103331_ok,t103332_ok]
  decide +kernel
def t65365 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513452902946),(3333,p 0x79a294a)] [])
theorem t65365_ok : checkTreeNode 12 85 10 [1,4,7,9,0,0,0,3,0,6,2] [] [] t65365 = true := by
  decide +kernel
def t65364 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t65364_ok : checkTreeNode 12 85 10 [1,4,7,0,0,0,0,3,0,6,2] [9] [] t65364 = true := by
  decide +kernel
def t65348 : CertTree := (.branch false t103260 [(2,t103261),(3,t103262),(4,t103263),(8,t103264)])
theorem t65348_ok : checkTreeNode 12 85 10 [1,4,0,0,0,6,8,3,0,7,2] [] [] t65348 = true := by
  dsimp only [t65348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103260_ok,t103261_ok,t103262_ok,t103263_ok,t103264_ok]
  decide +kernel
def t65347 : CertTree := (.branch false t103255 [(2,t103256),(3,t103257),(6,t103258),(8,t103259)])
theorem t65347_ok : checkTreeNode 12 85 10 [1,4,0,0,8,6,0,3,0,7,2] [] [] t65347 = true := by
  dsimp only [t65347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103255_ok,t103256_ok,t103257_ok,t103258_ok,t103259_ok]
  decide +kernel
def t65346 : CertTree := (.branch false t103250 [(2,t103251),(4,t103252),(6,t103253),(8,t103254)])
theorem t65346_ok : checkTreeNode 12 85 10 [1,4,0,8,0,6,0,3,0,7,2] [] [] t65346 = true := by
  dsimp only [t65346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103250_ok,t103251_ok,t103252_ok,t103253_ok,t103254_ok]
  decide +kernel
def t65345 : CertTree := (.branch false t103245 [(3,t103246),(4,t103247),(6,t103248),(8,t103249)])
theorem t65345_ok : checkTreeNode 12 85 10 [1,4,8,0,0,6,0,3,0,7,2] [] [] t65345 = true := by
  dsimp only [t65345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103245_ok,t103246_ok,t103247_ok,t103248_ok,t103249_ok]
  decide +kernel
def t35047 : CertTree := (.branch false t65370 [(2,t65371),(4,t65372),(5,t65373),(6,t65374),(8,t65375)])
theorem t35047_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,3,0,6,2] [] [] t35047 = true := by
  dsimp only [t35047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65370_ok,t65371_ok,t65372_ok,t65373_ok,t65374_ok,t65375_ok]
  decide +kernel
def t35046 : CertTree := (.branch false t65364 [(3,t65365),(4,t65366),(5,t65367),(6,t65368),(8,t65369)])
theorem t35046_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,0,3,0,6,2] [] [] t35046 = true := by
  dsimp only [t35046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65364_ok,t65365_ok,t65366_ok,t65367_ok,t65368_ok,t65369_ok]
  decide +kernel
def t35003 : CertTree := (.dual 8 [(1,p 0x2641cc34d24318818c2),(1,p 0x2239cc34d24318818c2)] [])
theorem t35003_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,3,8,7,2] [] [] t35003 = true := by
  decide +kernel
def t35002 : CertTree := (.advance 9 11 t65348)
theorem t35002_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,8,3,0,7,2] [] [] t35002 = true := by
  dsimp only [t35002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65348_ok]
  decide +kernel
def t35001 : CertTree := (.advance 9 11 t65347)
theorem t35001_ok : checkTreeNode 12 85 9 [1,4,0,0,8,6,0,3,0,7,2] [] [] t35001 = true := by
  dsimp only [t35001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65347_ok]
  decide +kernel
def t35000 : CertTree := (.advance 9 11 t65346)
theorem t35000_ok : checkTreeNode 12 85 9 [1,4,0,8,0,6,0,3,0,7,2] [] [] t35000 = true := by
  dsimp only [t35000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65346_ok]
  decide +kernel
def t34999 : CertTree := (.advance 9 11 t65345)
theorem t34999_ok : checkTreeNode 12 85 9 [1,4,8,0,0,6,0,3,0,7,2] [] [] t34999 = true := by
  dsimp only [t34999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65345_ok]
  decide +kernel
def t34998 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t34998_ok : checkTreeNode 12 85 9 [1,4,0,0,0,6,0,3,0,7,2] [8] [] t34998 = true := by
  decide +kernel
def t17700 : CertTree := (.advance 9 11 t35047)
theorem t17700_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,0,3,0,6,2] [] [] t17700 = true := by
  dsimp only [t17700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35047_ok]
  decide +kernel
def t17699 : CertTree := (.advance 9 11 t35046)
theorem t17699_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,0,3,0,6,2] [] [] t17699 = true := by
  dsimp only [t17699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35046_ok]
  decide +kernel
def t17698 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t17698_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,3,0,6,2] [7] [] t17698 = true := by
  decide +kernel
def t17683 : CertTree := (.branch false t34998 [(2,t34999),(3,t35000),(4,t35001),(6,t35002),(8,t35003)])
theorem t17683_ok : checkTreeNode 12 85 8 [1,4,0,0,0,6,0,3,0,7,2] [] [] t17683 = true := by
  dsimp only [t17683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34998_ok,t34999_ok,t35000_ok,t35001_ok,t35002_ok,t35003_ok]
  decide +kernel
end Pure12L85
