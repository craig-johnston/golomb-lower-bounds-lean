import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208554 : CertTree := (.conflictDup 2 5 7 10)
theorem t208554_ok : checkTreeNode 12 85 16 [1,5,8,11,9,0,2,10,15,3,4] [] [] t208554 = true := by
  decide +kernel
def t208553 : CertTree := (.conflictDup 1 4 4 6)
theorem t208553_ok : checkTreeNode 12 85 16 [1,5,8,11,9,15,2,10,0,3,4] [] [] t208553 = true := by
  decide +kernel
def t208552 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t208552_ok : checkTreeNode 12 85 16 [1,5,8,11,9,0,2,10,0,3,4] [15] [] t208552 = true := by
  decide +kernel
def t202593 : CertTree := (.branch false t208552 [(5,t208553),(8,t208554)])
theorem t202593_ok : checkTreeNode 12 85 15 [1,5,8,11,9,0,2,10,0,3,4] [] [] t202593 = true := by
  dsimp only [t202593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208552_ok,t208553_ok,t208554_ok]
  decide +kernel
def t202504 : CertTree := (.conflictDup 3 6 7 11)
theorem t202504_ok : checkTreeNode 12 85 15 [1,5,0,9,14,2,11,10,8,4,3] [] [] t202504 = true := by
  decide +kernel
def t202503 : CertTree := (.conflictDup 0 4 6 9)
theorem t202503_ok : checkTreeNode 12 85 15 [1,5,14,9,0,2,11,10,8,4,3] [] [] t202503 = true := by
  decide +kernel
def t202502 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202502_ok : checkTreeNode 12 85 15 [1,5,0,9,0,2,11,10,8,4,3] [14] [] t202502 = true := by
  decide +kernel
def t202501 : CertTree := (.conflictDup 4 7 8 11)
theorem t202501_ok : checkTreeNode 12 85 15 [1,5,0,13,10,2,9,8,14,4,3] [] [] t202501 = true := by
  decide +kernel
def t202500 : CertTree := (.conflictDup 1 3 5 8)
theorem t202500_ok : checkTreeNode 12 85 15 [1,5,14,13,10,2,9,8,0,4,3] [] [] t202500 = true := by
  decide +kernel
def t202499 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202499_ok : checkTreeNode 12 85 15 [1,5,0,13,10,2,9,8,0,4,3] [14] [] t202499 = true := by
  decide +kernel
def t202498 : CertTree := (.conflictDup 4 7 8 11)
theorem t202498_ok : checkTreeNode 12 85 15 [1,5,0,13,9,2,10,8,14,4,3] [] [] t202498 = true := by
  decide +kernel
def t202497 : CertTree := (.conflictDup 0 3 5 8)
theorem t202497_ok : checkTreeNode 12 85 15 [1,5,14,13,9,2,10,8,0,4,3] [] [] t202497 = true := by
  decide +kernel
def t202496 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202496_ok : checkTreeNode 12 85 15 [1,5,0,13,9,2,10,8,0,4,3] [14] [] t202496 = true := by
  decide +kernel
def t189053 : CertTree := (.advance 0 3 t202593)
theorem t189053_ok : checkTreeNode 12 85 14 [1,5,8,11,9,0,2,10,0,3,4] [] [] t189053 = true := by
  dsimp only [t189053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202593_ok]
  decide +kernel
def t188934 : CertTree := (.branch false t202502 [(2,t202503),(4,t202504)])
theorem t188934_ok : checkTreeNode 12 85 14 [1,5,0,9,0,2,11,10,8,4,3] [] [] t188934 = true := by
  dsimp only [t188934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202502_ok,t202503_ok,t202504_ok]
  decide +kernel
def t188933 : CertTree := (.conflictDup 6 8 8 10)
theorem t188933_ok : checkTreeNode 12 85 14 [1,5,0,0,10,2,9,8,13,4,3] [] [] t188933 = true := by
  decide +kernel
def t188932 : CertTree := (.branch false t202499 [(2,t202500),(8,t202501)])
theorem t188932_ok : checkTreeNode 12 85 14 [1,5,0,13,10,2,9,8,0,4,3] [] [] t188932 = true := by
  dsimp only [t188932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202499_ok,t202500_ok,t202501_ok]
  decide +kernel
def t188931 : CertTree := (.conflictDup 0 3 5 8)
theorem t188931_ok : checkTreeNode 12 85 14 [1,5,13,0,10,2,9,8,0,4,3] [] [] t188931 = true := by
  decide +kernel
def t188930 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t188930_ok : checkTreeNode 12 85 14 [1,5,0,0,10,2,9,8,0,4,3] [13] [] t188930 = true := by
  decide +kernel
def t188929 : CertTree := (.conflictDup 6 8 8 10)
theorem t188929_ok : checkTreeNode 12 85 14 [1,5,0,10,12,2,9,8,13,4,3] [] [] t188929 = true := by
  decide +kernel
def t188928 : CertTree := (.conflictDup 0 3 5 8)
theorem t188928_ok : checkTreeNode 12 85 14 [1,5,13,10,12,2,9,8,0,4,3] [] [] t188928 = true := by
  decide +kernel
def t188927 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188927_ok : checkTreeNode 12 85 14 [1,5,0,10,12,2,9,8,0,4,3] [13] [] t188927 = true := by
  decide +kernel
def t188926 : CertTree := (.conflictDup 6 8 8 10)
theorem t188926_ok : checkTreeNode 12 85 14 [1,5,10,12,0,2,9,8,13,4,3] [] [] t188926 = true := by
  decide +kernel
def t188925 : CertTree := (.conflictDup 1 3 4 6)
theorem t188925_ok : checkTreeNode 12 85 14 [1,5,10,12,13,2,9,8,0,4,3] [] [] t188925 = true := by
  decide +kernel
def t188924 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t188924_ok : checkTreeNode 12 85 14 [1,5,10,12,0,2,9,8,0,4,3] [13] [] t188924 = true := by
  decide +kernel
def t188923 : CertTree := (.conflictDup 3 5 6 8)
theorem t188923_ok : checkTreeNode 12 85 14 [1,5,0,12,9,2,13,8,10,4,3] [] [] t188923 = true := by
  decide +kernel
def t188922 : CertTree := (.conflictDup 2 4 7 11)
theorem t188922_ok : checkTreeNode 12 85 14 [1,5,13,12,9,2,0,8,10,4,3] [] [] t188922 = true := by
  decide +kernel
def t188921 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188921_ok : checkTreeNode 12 85 14 [1,5,0,12,9,2,0,8,10,4,3] [13] [] t188921 = true := by
  decide +kernel
def t188920 : CertTree := (.conflictDup 5 8 8 11)
theorem t188920_ok : checkTreeNode 12 85 14 [1,5,0,0,9,2,10,8,13,4,3] [] [] t188920 = true := by
  decide +kernel
def t188919 : CertTree := (.branch false t202496 [(2,t202497),(8,t202498)])
theorem t188919_ok : checkTreeNode 12 85 14 [1,5,0,13,9,2,10,8,0,4,3] [] [] t188919 = true := by
  dsimp only [t188919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202496_ok,t202497_ok,t202498_ok]
  decide +kernel
def t188918 : CertTree := (.conflictDup 1 3 6 8)
theorem t188918_ok : checkTreeNode 12 85 14 [1,5,13,0,9,2,10,8,0,4,3] [] [] t188918 = true := by
  decide +kernel
def t188917 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t188917_ok : checkTreeNode 12 85 14 [1,5,0,0,9,2,10,8,0,4,3] [13] [] t188917 = true := by
  decide +kernel
def t188916 : CertTree := (.conflictDup 6 8 8 11)
theorem t188916_ok : checkTreeNode 12 85 14 [1,5,0,10,9,2,12,8,13,4,3] [] [] t188916 = true := by
  decide +kernel
def t188915 : CertTree := (.conflictDup 2 4 4 7)
theorem t188915_ok : checkTreeNode 12 85 14 [1,5,13,10,9,2,12,8,0,4,3] [] [] t188915 = true := by
  decide +kernel
def t188914 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188914_ok : checkTreeNode 12 85 14 [1,5,0,10,9,2,12,8,0,4,3] [13] [] t188914 = true := by
  decide +kernel
def t188913 : CertTree := (.conflictDup 1 3 8 10)
theorem t188913_ok : checkTreeNode 12 85 14 [1,5,12,10,9,2,0,8,13,4,3] [] [] t188913 = true := by
  decide +kernel
def t188912 : CertTree := (.conflictDup 3 6 6 8)
theorem t188912_ok : checkTreeNode 12 85 14 [1,5,12,10,9,2,13,8,0,4,3] [] [] t188912 = true := by
  decide +kernel
def t188911 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188911_ok : checkTreeNode 12 85 14 [1,5,12,10,9,2,0,8,0,4,3] [13] [] t188911 = true := by
  decide +kernel
def t188910 : CertTree := (.conflictDup 6 8 8 11)
theorem t188910_ok : checkTreeNode 12 85 14 [1,5,10,0,9,2,12,8,13,4,3] [] [] t188910 = true := by
  decide +kernel
def t188909 : CertTree := (.conflictDup 3 5 5 8)
theorem t188909_ok : checkTreeNode 12 85 14 [1,5,10,13,9,2,12,8,0,4,3] [] [] t188909 = true := by
  decide +kernel
def t188908 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188908_ok : checkTreeNode 12 85 14 [1,5,10,0,9,2,12,8,0,4,3] [13] [] t188908 = true := by
  decide +kernel
def t188907 : CertTree := (.conflictDup 0 4 7 11)
theorem t188907_ok : checkTreeNode 12 85 14 [1,5,10,12,9,2,0,8,13,4,3] [] [] t188907 = true := by
  decide +kernel
def t188906 : CertTree := (.conflictDup 3 5 6 8)
theorem t188906_ok : checkTreeNode 12 85 14 [1,5,10,12,9,2,13,8,0,4,3] [] [] t188906 = true := by
  decide +kernel
def t188905 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188905_ok : checkTreeNode 12 85 14 [1,5,10,12,9,2,0,8,0,4,3] [13] [] t188905 = true := by
  decide +kernel
def t188904 : CertTree := (.conflictDup 2 4 8 11)
theorem t188904_ok : checkTreeNode 12 85 14 [1,5,11,9,10,2,0,8,13,4,3] [] [] t188904 = true := by
  decide +kernel
def t188903 : CertTree := (.conflictDup 3 6 6 8)
theorem t188903_ok : checkTreeNode 12 85 14 [1,5,11,9,10,2,13,8,0,4,3] [] [] t188903 = true := by
  decide +kernel
def t188902 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188902_ok : checkTreeNode 12 85 14 [1,5,11,9,10,2,0,8,0,4,3] [13] [] t188902 = true := by
  decide +kernel
def t188901 : CertTree := (.conflictDup 2 4 8 11)
theorem t188901_ok : checkTreeNode 12 85 14 [1,5,9,11,10,2,0,8,13,4,3] [] [] t188901 = true := by
  decide +kernel
def t188900 : CertTree := (.conflictDup 3 5 6 8)
theorem t188900_ok : checkTreeNode 12 85 14 [1,5,9,11,10,2,13,8,0,4,3] [] [] t188900 = true := by
  decide +kernel
def t188899 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188899_ok : checkTreeNode 12 85 14 [1,5,9,11,10,2,0,8,0,4,3] [13] [] t188899 = true := by
  decide +kernel
def t162489 : CertTree := (.advance 1 3 t189053)
theorem t162489_ok : checkTreeNode 12 85 13 [1,5,8,11,9,0,2,10,0,3,4] [] [] t162489 = true := by
  dsimp only [t162489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189053_ok]
  decide +kernel
def t162235 : CertTree := (.advance 5 7 t188934)
theorem t162235_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,11,10,8,4,3] [] [] t162235 = true := by
  dsimp only [t162235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188934_ok]
  decide +kernel
def t162234 : CertTree := (.branch false t188930 [(2,t188931),(3,t188932),(8,t188933)])
theorem t162234_ok : checkTreeNode 12 85 13 [1,5,0,0,10,2,9,8,0,4,3] [] [] t162234 = true := by
  dsimp only [t162234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188930_ok,t188931_ok,t188932_ok,t188933_ok]
  decide +kernel
def t162233 : CertTree := (.conflictDup 5 8 8 11)
theorem t162233_ok : checkTreeNode 12 85 13 [1,5,0,10,0,2,9,8,12,4,3] [] [] t162233 = true := by
  decide +kernel
def t162232 : CertTree := (.branch false t188927 [(2,t188928),(8,t188929)])
theorem t162232_ok : checkTreeNode 12 85 13 [1,5,0,10,12,2,9,8,0,4,3] [] [] t162232 = true := by
  dsimp only [t162232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188927_ok,t188928_ok,t188929_ok]
  decide +kernel
def t162231 : CertTree := (.conflictDup 1 3 6 8)
theorem t162231_ok : checkTreeNode 12 85 13 [1,5,12,10,0,2,9,8,0,4,3] [] [] t162231 = true := by
  decide +kernel
def t162230 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t162230_ok : checkTreeNode 12 85 13 [1,5,0,10,0,2,9,8,0,4,3] [12] [] t162230 = true := by
  decide +kernel
def t162229 : CertTree := (.conflictDup 5 8 8 11)
theorem t162229_ok : checkTreeNode 12 85 13 [1,5,10,0,0,2,9,8,12,4,3] [] [] t162229 = true := by
  decide +kernel
def t162228 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t162228_ok : checkTreeNode 12 85 13 [1,5,10,0,12,2,9,8,0,4,3] [] [] t162228 = true := by
  decide +kernel
def t162227 : CertTree := (.branch false t188924 [(4,t188925),(8,t188926)])
theorem t162227_ok : checkTreeNode 12 85 13 [1,5,10,12,0,2,9,8,0,4,3] [] [] t162227 = true := by
  dsimp only [t162227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188924_ok,t188925_ok,t188926_ok]
  decide +kernel
def t162226 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t162226_ok : checkTreeNode 12 85 13 [1,5,10,0,0,2,9,8,0,4,3] [12] [] t162226 = true := by
  decide +kernel
def t162225 : CertTree := (.conflictDup 5 7 8 10)
theorem t162225_ok : checkTreeNode 12 85 13 [1,5,0,0,9,2,12,8,10,4,3] [] [] t162225 = true := by
  decide +kernel
def t162224 : CertTree := (.branch false t188921 [(2,t188922),(6,t188923)])
theorem t162224_ok : checkTreeNode 12 85 13 [1,5,0,12,9,2,0,8,10,4,3] [] [] t162224 = true := by
  dsimp only [t162224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188921_ok,t188922_ok,t188923_ok]
  decide +kernel
def t162223 : CertTree := (.conflictDup 1 3 8 11)
theorem t162223_ok : checkTreeNode 12 85 13 [1,5,12,0,9,2,0,8,10,4,3] [] [] t162223 = true := by
  decide +kernel
def t162222 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t162222_ok : checkTreeNode 12 85 13 [1,5,0,0,9,2,0,8,10,4,3] [12] [] t162222 = true := by
  decide +kernel
def t162221 : CertTree := (.branch false t188917 [(2,t188918),(3,t188919),(8,t188920)])
theorem t162221_ok : checkTreeNode 12 85 13 [1,5,0,0,9,2,10,8,0,4,3] [] [] t162221 = true := by
  dsimp only [t162221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188917_ok,t188918_ok,t188919_ok,t188920_ok]
  decide +kernel
def t162220 : CertTree := (.conflictDup 3 5 8 11)
theorem t162220_ok : checkTreeNode 12 85 13 [1,5,0,10,9,2,0,8,12,4,3] [] [] t162220 = true := by
  decide +kernel
def t162219 : CertTree := (.branch false t188914 [(2,t188915),(8,t188916)])
theorem t162219_ok : checkTreeNode 12 85 13 [1,5,0,10,9,2,12,8,0,4,3] [] [] t162219 = true := by
  dsimp only [t162219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188914_ok,t188915_ok,t188916_ok]
  decide +kernel
def t162218 : CertTree := (.branch false t188911 [(6,t188912),(8,t188913)])
theorem t162218_ok : checkTreeNode 12 85 13 [1,5,12,10,9,2,0,8,0,4,3] [] [] t162218 = true := by
  dsimp only [t162218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188911_ok,t188912_ok,t188913_ok]
  decide +kernel
def t162217 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t162217_ok : checkTreeNode 12 85 13 [1,5,0,10,9,2,0,8,0,4,3] [12] [] t162217 = true := by
  decide +kernel
def t162216 : CertTree := (.conflictDup 0 3 8 10)
theorem t162216_ok : checkTreeNode 12 85 13 [1,5,10,0,9,2,0,8,12,4,3] [] [] t162216 = true := by
  decide +kernel
def t162215 : CertTree := (.branch false t188908 [(3,t188909),(8,t188910)])
theorem t162215_ok : checkTreeNode 12 85 13 [1,5,10,0,9,2,12,8,0,4,3] [] [] t162215 = true := by
  dsimp only [t162215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188908_ok,t188909_ok,t188910_ok]
  decide +kernel
def t162214 : CertTree := (.branch false t188905 [(6,t188906),(8,t188907)])
theorem t162214_ok : checkTreeNode 12 85 13 [1,5,10,12,9,2,0,8,0,4,3] [] [] t162214 = true := by
  dsimp only [t162214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188905_ok,t188906_ok,t188907_ok]
  decide +kernel
def t162213 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t162213_ok : checkTreeNode 12 85 13 [1,5,10,0,9,2,0,8,0,4,3] [12] [] t162213 = true := by
  decide +kernel
def t162212 : CertTree := (.conflictDup 4 6 8 10)
theorem t162212_ok : checkTreeNode 12 85 13 [1,5,0,9,12,2,11,8,10,4,3] [] [] t162212 = true := by
  decide +kernel
def t162211 : CertTree := (.conflictDup 1 3 8 11)
theorem t162211_ok : checkTreeNode 12 85 13 [1,5,12,9,0,2,11,8,10,4,3] [] [] t162211 = true := by
  decide +kernel
def t162210 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162210_ok : checkTreeNode 12 85 13 [1,5,0,9,0,2,11,8,10,4,3] [12] [] t162210 = true := by
  decide +kernel
def t162209 : CertTree := (.branch false t188902 [(6,t188903),(8,t188904)])
theorem t162209_ok : checkTreeNode 12 85 13 [1,5,11,9,10,2,0,8,0,4,3] [] [] t162209 = true := by
  dsimp only [t162209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188902_ok,t188903_ok,t188904_ok]
  decide +kernel
def t162208 : CertTree := (.conflictDup 2 4 8 11)
theorem t162208_ok : checkTreeNode 12 85 13 [1,5,10,9,11,2,0,8,12,4,3] [] [] t162208 = true := by
  decide +kernel
def t162207 : CertTree := (.conflictDup 3 5 6 8)
theorem t162207_ok : checkTreeNode 12 85 13 [1,5,10,9,11,2,12,8,0,4,3] [] [] t162207 = true := by
  decide +kernel
def t162206 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t162206_ok : checkTreeNode 12 85 13 [1,5,10,9,11,2,0,8,0,4,3] [12] [] t162206 = true := by
  decide +kernel
def t162205 : CertTree := (.branch false t188899 [(6,t188900),(8,t188901)])
theorem t162205_ok : checkTreeNode 12 85 13 [1,5,9,11,10,2,0,8,0,4,3] [] [] t162205 = true := by
  dsimp only [t162205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188899_ok,t188900_ok,t188901_ok]
  decide +kernel
def t162204 : CertTree := (.conflictDup 2 4 8 11)
theorem t162204_ok : checkTreeNode 12 85 13 [1,5,9,10,11,2,0,8,12,4,3] [] [] t162204 = true := by
  decide +kernel
def t162203 : CertTree := (.conflictDup 1 3 5 7)
theorem t162203_ok : checkTreeNode 12 85 13 [1,5,9,10,11,2,12,8,0,4,3] [] [] t162203 = true := by
  decide +kernel
def t162202 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t162202_ok : checkTreeNode 12 85 13 [1,5,9,10,11,2,0,8,0,4,3] [12] [] t162202 = true := by
  decide +kernel
def t124545 : CertTree := (.conflictDup 0 3 8 10)
theorem t124545_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,2,10,11,3,4] [] [] t124545 = true := by
  decide +kernel
def t124544 : CertTree := (.conflictDup 1 3 5 7)
theorem t124544_ok : checkTreeNode 12 85 12 [1,5,8,0,9,11,2,10,0,3,4] [] [] t124544 = true := by
  decide +kernel
def t124543 : CertTree := (.advance 6 8 t162489)
theorem t124543_ok : checkTreeNode 12 85 12 [1,5,8,11,9,0,2,10,0,3,4] [] [] t124543 = true := by
  dsimp only [t124543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162489_ok]
  decide +kernel
def t124542 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t124542_ok : checkTreeNode 12 85 12 [1,5,8,0,9,0,2,10,0,3,4] [11] [] t124542 = true := by
  decide +kernel
def t124541 : CertTree := (.conflictDup 2 4 8 11)
theorem t124541_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,2,0,11,3,4] [] [] t124541 = true := by
  decide +kernel
def t124540 : CertTree := (.conflictDup 1 3 6 8)
theorem t124540_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,2,11,0,3,4] [] [] t124540 = true := by
  decide +kernel
def t124539 : CertTree := (.conflictDup 1 3 5 7)
theorem t124539_ok : checkTreeNode 12 85 12 [1,5,8,10,9,11,2,0,0,3,4] [] [] t124539 = true := by
  decide +kernel
def t124538 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t124538_ok : checkTreeNode 12 85 12 [1,5,8,10,9,0,2,0,0,3,4] [11] [] t124538 = true := by
  decide +kernel
def t124253 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x629418c6)] [])
theorem t124253_ok : checkTreeNode 12 85 12 [1,5,0,10,0,2,11,9,8,4,3] [] [] t124253 = true := by
  decide +kernel
def t124252 : CertTree := (.conflictDup 3 5 7 10)
theorem t124252_ok : checkTreeNode 12 85 12 [1,5,0,10,11,2,0,9,8,4,3] [] [] t124252 = true := by
  decide +kernel
def t124251 : CertTree := (.conflictDup 2 4 7 10)
theorem t124251_ok : checkTreeNode 12 85 12 [1,5,11,10,0,2,0,9,8,4,3] [] [] t124251 = true := by
  decide +kernel
def t124250 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124250_ok : checkTreeNode 12 85 12 [1,5,0,10,0,2,0,9,8,4,3] [11] [] t124250 = true := by
  decide +kernel
def t124249 : CertTree := (.advance 8 10 t162235)
theorem t124249_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,11,10,8,4,3] [] [] t124249 = true := by
  dsimp only [t124249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162235_ok]
  decide +kernel
def t124248 : CertTree := (.conflictDup 3 6 7 10)
theorem t124248_ok : checkTreeNode 12 85 12 [1,5,0,9,11,2,0,10,8,4,3] [] [] t124248 = true := by
  decide +kernel
def t124247 : CertTree := (.conflictDup 1 4 7 11)
theorem t124247_ok : checkTreeNode 12 85 12 [1,5,11,9,0,2,0,10,8,4,3] [] [] t124247 = true := by
  decide +kernel
def t124246 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124246_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,0,10,8,4,3] [11] [] t124246 = true := by
  decide +kernel
def t124245 : CertTree := (.conflictDup 5 7 8 10)
theorem t124245_ok : checkTreeNode 12 85 12 [1,5,0,0,10,2,11,8,9,4,3] [] [] t124245 = true := by
  decide +kernel
def t124244 : CertTree := (.conflictDup 3 5 7 10)
theorem t124244_ok : checkTreeNode 12 85 12 [1,5,0,11,10,2,0,8,9,4,3] [] [] t124244 = true := by
  decide +kernel
def t124243 : CertTree := (.conflictDup 1 3 8 11)
theorem t124243_ok : checkTreeNode 12 85 12 [1,5,11,0,10,2,0,8,9,4,3] [] [] t124243 = true := by
  decide +kernel
def t124242 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t124242_ok : checkTreeNode 12 85 12 [1,5,0,0,10,2,0,8,9,4,3] [11] [] t124242 = true := by
  decide +kernel
def t124241 : CertTree := (.conflictDup 5 7 8 10)
theorem t124241_ok : checkTreeNode 12 85 12 [1,5,0,10,0,2,11,8,9,4,3] [] [] t124241 = true := by
  decide +kernel
def t124240 : CertTree := (.conflictDup 4 6 8 10)
theorem t124240_ok : checkTreeNode 12 85 12 [1,5,0,10,11,2,0,8,9,4,3] [] [] t124240 = true := by
  decide +kernel
def t124239 : CertTree := (.conflictDup 1 3 8 11)
theorem t124239_ok : checkTreeNode 12 85 12 [1,5,11,10,0,2,0,8,9,4,3] [] [] t124239 = true := by
  decide +kernel
def t124238 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124238_ok : checkTreeNode 12 85 12 [1,5,0,10,0,2,0,8,9,4,3] [11] [] t124238 = true := by
  decide +kernel
def t124237 : CertTree := (.advance 4 6 t162234)
theorem t124237_ok : checkTreeNode 12 85 12 [1,5,0,0,10,2,9,8,0,4,3] [] [] t124237 = true := by
  dsimp only [t124237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162234_ok]
  decide +kernel
def t124236 : CertTree := (.branch false t162230 [(2,t162231),(4,t162232),(8,t162233)])
theorem t124236_ok : checkTreeNode 12 85 12 [1,5,0,10,0,2,9,8,0,4,3] [] [] t124236 = true := by
  dsimp only [t124236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162230_ok,t162231_ok,t162232_ok,t162233_ok]
  decide +kernel
def t124235 : CertTree := (.branch false t162226 [(3,t162227),(4,t162228),(8,t162229)])
theorem t124235_ok : checkTreeNode 12 85 12 [1,5,10,0,0,2,9,8,0,4,3] [] [] t124235 = true := by
  dsimp only [t124235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162226_ok,t162227_ok,t162228_ok,t162229_ok]
  decide +kernel
def t124234 : CertTree := (.branch false t162222 [(2,t162223),(3,t162224),(6,t162225)])
theorem t124234_ok : checkTreeNode 12 85 12 [1,5,0,0,9,2,0,8,10,4,3] [] [] t124234 = true := by
  dsimp only [t124234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162222_ok,t162223_ok,t162224_ok,t162225_ok]
  decide +kernel
def t124233 : CertTree := (.advance 5 7 t162221)
theorem t124233_ok : checkTreeNode 12 85 12 [1,5,0,0,9,2,10,8,0,4,3] [] [] t124233 = true := by
  dsimp only [t124233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162221_ok]
  decide +kernel
def t124232 : CertTree := (.branch false t162217 [(2,t162218),(6,t162219),(8,t162220)])
theorem t124232_ok : checkTreeNode 12 85 12 [1,5,0,10,9,2,0,8,0,4,3] [] [] t124232 = true := by
  dsimp only [t124232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162217_ok,t162218_ok,t162219_ok,t162220_ok]
  decide +kernel
def t124231 : CertTree := (.branch false t162213 [(3,t162214),(6,t162215),(8,t162216)])
theorem t124231_ok : checkTreeNode 12 85 12 [1,5,10,0,9,2,0,8,0,4,3] [] [] t124231 = true := by
  dsimp only [t124231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162213_ok,t162214_ok,t162215_ok,t162216_ok]
  decide +kernel
def t124230 : CertTree := (.branch false t162210 [(2,t162211),(4,t162212)])
theorem t124230_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,11,8,10,4,3] [] [] t124230 = true := by
  dsimp only [t124230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162210_ok,t162211_ok,t162212_ok]
  decide +kernel
def t124229 : CertTree := (.conflictDup 3 6 7 10)
theorem t124229_ok : checkTreeNode 12 85 12 [1,5,0,9,11,2,0,8,10,4,3] [] [] t124229 = true := by
  decide +kernel
def t124228 : CertTree := (.conflictDup 0 3 8 11)
theorem t124228_ok : checkTreeNode 12 85 12 [1,5,11,9,0,2,0,8,10,4,3] [] [] t124228 = true := by
  decide +kernel
def t124227 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124227_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,0,8,10,4,3] [11] [] t124227 = true := by
  decide +kernel
def t124226 : CertTree := (.conflictDup 6 8 8 11)
theorem t124226_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,10,8,11,4,3] [] [] t124226 = true := by
  decide +kernel
def t124225 : CertTree := (.conflictDup 3 5 5 8)
theorem t124225_ok : checkTreeNode 12 85 12 [1,5,0,9,11,2,10,8,0,4,3] [] [] t124225 = true := by
  decide +kernel
def t124224 : CertTree := (.conflictDup 2 4 5 8)
theorem t124224_ok : checkTreeNode 12 85 12 [1,5,11,9,0,2,10,8,0,4,3] [] [] t124224 = true := by
  decide +kernel
def t124223 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t124223_ok : checkTreeNode 12 85 12 [1,5,0,9,0,2,10,8,0,4,3] [11] [] t124223 = true := by
  decide +kernel
def t124222 : CertTree := (.conflictDup 3 5 7 9)
theorem t124222_ok : checkTreeNode 12 85 12 [1,5,0,9,10,2,0,8,11,4,3] [] [] t124222 = true := by
  decide +kernel
def t124221 : CertTree := (.conflictDup 3 5 6 8)
theorem t124221_ok : checkTreeNode 12 85 12 [1,5,0,9,10,2,11,8,0,4,3] [] [] t124221 = true := by
  decide +kernel
def t124220 : CertTree := (.advance 4 6 t162209)
theorem t124220_ok : checkTreeNode 12 85 12 [1,5,11,9,10,2,0,8,0,4,3] [] [] t124220 = true := by
  dsimp only [t124220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162209_ok]
  decide +kernel
def t124219 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t124219_ok : checkTreeNode 12 85 12 [1,5,0,9,10,2,0,8,0,4,3] [11] [] t124219 = true := by
  decide +kernel
def t124218 : CertTree := (.conflictDup 1 3 8 10)
theorem t124218_ok : checkTreeNode 12 85 12 [1,5,10,9,0,2,0,8,11,4,3] [] [] t124218 = true := by
  decide +kernel
def t124217 : CertTree := (.conflictDup 2 4 6 8)
theorem t124217_ok : checkTreeNode 12 85 12 [1,5,10,9,0,2,11,8,0,4,3] [] [] t124217 = true := by
  decide +kernel
def t124216 : CertTree := (.branch false t162206 [(6,t162207),(8,t162208)])
theorem t124216_ok : checkTreeNode 12 85 12 [1,5,10,9,11,2,0,8,0,4,3] [] [] t124216 = true := by
  dsimp only [t124216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162206_ok,t162207_ok,t162208_ok]
  decide +kernel
def t124215 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124215_ok : checkTreeNode 12 85 12 [1,5,10,9,0,2,0,8,0,4,3] [11] [] t124215 = true := by
  decide +kernel
def t124214 : CertTree := (.conflictDup 6 8 8 11)
theorem t124214_ok : checkTreeNode 12 85 12 [1,5,9,0,0,2,10,8,11,4,3] [] [] t124214 = true := by
  decide +kernel
def t124213 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t124213_ok : checkTreeNode 12 85 12 [1,5,9,0,11,2,10,8,0,4,3] [] [] t124213 = true := by
  decide +kernel
def t124212 : CertTree := (.conflictDup 2 4 5 8)
theorem t124212_ok : checkTreeNode 12 85 12 [1,5,9,11,0,2,10,8,0,4,3] [] [] t124212 = true := by
  decide +kernel
def t124211 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t124211_ok : checkTreeNode 12 85 12 [1,5,9,0,0,2,10,8,0,4,3] [11] [] t124211 = true := by
  decide +kernel
def t124210 : CertTree := (.conflictDup 0 3 8 10)
theorem t124210_ok : checkTreeNode 12 85 12 [1,5,9,0,10,2,0,8,11,4,3] [] [] t124210 = true := by
  decide +kernel
def t124209 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t124209_ok : checkTreeNode 12 85 12 [1,5,9,0,10,2,11,8,0,4,3] [] [] t124209 = true := by
  decide +kernel
def t124208 : CertTree := (.advance 4 6 t162205)
theorem t124208_ok : checkTreeNode 12 85 12 [1,5,9,11,10,2,0,8,0,4,3] [] [] t124208 = true := by
  dsimp only [t124208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162205_ok]
  decide +kernel
def t124207 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t124207_ok : checkTreeNode 12 85 12 [1,5,9,0,10,2,0,8,0,4,3] [11] [] t124207 = true := by
  decide +kernel
def t124206 : CertTree := (.conflictDup 0 3 8 10)
theorem t124206_ok : checkTreeNode 12 85 12 [1,5,9,10,0,2,0,8,11,4,3] [] [] t124206 = true := by
  decide +kernel
def t124205 : CertTree := (.conflictDup 2 4 6 8)
theorem t124205_ok : checkTreeNode 12 85 12 [1,5,9,10,0,2,11,8,0,4,3] [] [] t124205 = true := by
  decide +kernel
def t124204 : CertTree := (.branch false t162202 [(6,t162203),(8,t162204)])
theorem t124204_ok : checkTreeNode 12 85 12 [1,5,9,10,11,2,0,8,0,4,3] [] [] t124204 = true := by
  dsimp only [t124204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162202_ok,t162203_ok,t162204_ok]
  decide +kernel
def t124203 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t124203_ok : checkTreeNode 12 85 12 [1,5,9,10,0,2,0,8,0,4,3] [11] [] t124203 = true := by
  decide +kernel
def t87596 : CertTree := (.conflictDup 1 3 8 10)
theorem t87596_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,2,0,10,3,4] [] [] t87596 = true := by
  decide +kernel
def t87595 : CertTree := (.branch false t124542 [(3,t124543),(5,t124544),(8,t124545)])
theorem t87595_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,2,10,0,3,4] [] [] t87595 = true := by
  dsimp only [t87595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124542_ok,t124543_ok,t124544_ok,t124545_ok]
  decide +kernel
def t87594 : CertTree := (.dual 4 [(1,p 0x5d12107162106),(1,p 0x1344841c2108)] [])
theorem t87594_ok : checkTreeNode 12 85 11 [1,5,8,0,9,10,2,0,0,3,4] [] [] t87594 = true := by
  decide +kernel
def t87593 : CertTree := (.branch false t124538 [(5,t124539),(7,t124540),(8,t124541)])
theorem t87593_ok : checkTreeNode 12 85 11 [1,5,8,10,9,0,2,0,0,3,4] [] [] t87593 = true := by
  dsimp only [t87593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124538_ok,t124539_ok,t124540_ok,t124541_ok]
  decide +kernel
def t87592 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87592_ok : checkTreeNode 12 85 11 [1,5,8,0,9,0,2,0,0,3,4] [10] [] t87592 = true := by
  decide +kernel
def t87153 : CertTree := (.conflictDup 5 7 8 10)
theorem t87153_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,10,9,8,4,3] [] [] t87153 = true := by
  decide +kernel
def t87152 : CertTree := (.conflictDup 4 6 8 10)
theorem t87152_ok : checkTreeNode 12 85 11 [1,5,0,0,10,2,0,9,8,4,3] [] [] t87152 = true := by
  decide +kernel
def t87151 : CertTree := (.branch false t124250 [(2,t124251),(4,t124252),(6,t124253)])
theorem t87151_ok : checkTreeNode 12 85 11 [1,5,0,10,0,2,0,9,8,4,3] [] [] t87151 = true := by
  dsimp only [t87151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124250_ok,t124251_ok,t124252_ok,t124253_ok]
  decide +kernel
def t87150 : CertTree := (.conflictDup 1 3 8 11)
theorem t87150_ok : checkTreeNode 12 85 11 [1,5,10,0,0,2,0,9,8,4,3] [] [] t87150 = true := by
  decide +kernel
def t87149 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t87149_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,0,9,8,4,3] [10] [] t87149 = true := by
  decide +kernel
def t87148 : CertTree := (.branch false t124246 [(2,t124247),(4,t124248),(6,t124249)])
theorem t87148_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,0,10,8,4,3] [] [] t87148 = true := by
  dsimp only [t87148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124246_ok,t124247_ok,t124248_ok,t124249_ok]
  decide +kernel
def t87147 : CertTree := (.conflictDup 5 7 8 10)
theorem t87147_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,10,0,8,4,3] [] [] t87147 = true := by
  decide +kernel
def t87146 : CertTree := (.conflictDup 4 6 8 10)
theorem t87146_ok : checkTreeNode 12 85 11 [1,5,0,9,10,2,0,0,8,4,3] [] [] t87146 = true := by
  decide +kernel
def t87145 : CertTree := (.conflictDup 1 3 8 11)
theorem t87145_ok : checkTreeNode 12 85 11 [1,5,10,9,0,2,0,0,8,4,3] [] [] t87145 = true := by
  decide +kernel
def t87144 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t87144_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,0,0,8,4,3] [10] [] t87144 = true := by
  decide +kernel
def t87143 : CertTree := (.dual 9 [(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t87143_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,10,8,9,4,3] [] [] t87143 = true := by
  decide +kernel
def t87142 : CertTree := (.branch false t124242 [(2,t124243),(3,t124244),(6,t124245)])
theorem t87142_ok : checkTreeNode 12 85 11 [1,5,0,0,10,2,0,8,9,4,3] [] [] t87142 = true := by
  dsimp only [t87142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124242_ok,t124243_ok,t124244_ok,t124245_ok]
  decide +kernel
def t87141 : CertTree := (.branch false t124238 [(2,t124239),(4,t124240),(6,t124241)])
theorem t87141_ok : checkTreeNode 12 85 11 [1,5,0,10,0,2,0,8,9,4,3] [] [] t87141 = true := by
  dsimp only [t87141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124238_ok,t124239_ok,t124240_ok,t124241_ok]
  decide +kernel
def t87140 : CertTree := (.conflictDup 0 3 8 11)
theorem t87140_ok : checkTreeNode 12 85 11 [1,5,10,0,0,2,0,8,9,4,3] [] [] t87140 = true := by
  decide +kernel
def t87139 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t87139_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,0,8,9,4,3] [10] [] t87139 = true := by
  decide +kernel
def t87138 : CertTree := (.conflictDup 6 8 8 11)
theorem t87138_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,9,8,10,4,3] [] [] t87138 = true := by
  decide +kernel
def t87137 : CertTree := (.advance 5 7 t124237)
theorem t87137_ok : checkTreeNode 12 85 11 [1,5,0,0,10,2,9,8,0,4,3] [] [] t87137 = true := by
  dsimp only [t87137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124237_ok]
  decide +kernel
def t87136 : CertTree := (.advance 5 7 t124236)
theorem t87136_ok : checkTreeNode 12 85 11 [1,5,0,10,0,2,9,8,0,4,3] [] [] t87136 = true := by
  dsimp only [t87136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124236_ok]
  decide +kernel
def t87135 : CertTree := (.advance 5 7 t124235)
theorem t87135_ok : checkTreeNode 12 85 11 [1,5,10,0,0,2,9,8,0,4,3] [] [] t87135 = true := by
  dsimp only [t87135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124235_ok]
  decide +kernel
def t87134 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t87134_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,9,8,0,4,3] [10] [] t87134 = true := by
  decide +kernel
def t87133 : CertTree := (.advance 4 6 t124234)
theorem t87133_ok : checkTreeNode 12 85 11 [1,5,0,0,9,2,0,8,10,4,3] [] [] t87133 = true := by
  dsimp only [t87133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124234_ok]
  decide +kernel
def t87132 : CertTree := (.advance 4 6 t124233)
theorem t87132_ok : checkTreeNode 12 85 11 [1,5,0,0,9,2,10,8,0,4,3] [] [] t87132 = true := by
  dsimp only [t87132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124233_ok]
  decide +kernel
def t87131 : CertTree := (.advance 4 6 t124232)
theorem t87131_ok : checkTreeNode 12 85 11 [1,5,0,10,9,2,0,8,0,4,3] [] [] t87131 = true := by
  dsimp only [t87131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124232_ok]
  decide +kernel
def t87130 : CertTree := (.advance 4 6 t124231)
theorem t87130_ok : checkTreeNode 12 85 11 [1,5,10,0,9,2,0,8,0,4,3] [] [] t87130 = true := by
  dsimp only [t87130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124231_ok]
  decide +kernel
def t87129 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t87129_ok : checkTreeNode 12 85 11 [1,5,0,0,9,2,0,8,0,4,3] [10] [] t87129 = true := by
  decide +kernel
def t87128 : CertTree := (.branch false t124227 [(2,t124228),(4,t124229),(6,t124230)])
theorem t87128_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,0,8,10,4,3] [] [] t87128 = true := by
  dsimp only [t87128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124227_ok,t124228_ok,t124229_ok,t124230_ok]
  decide +kernel
def t87127 : CertTree := (.branch false t124223 [(2,t124224),(4,t124225),(8,t124226)])
theorem t87127_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,10,8,0,4,3] [] [] t87127 = true := by
  dsimp only [t87127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124223_ok,t124224_ok,t124225_ok,t124226_ok]
  decide +kernel
def t87126 : CertTree := (.branch false t124219 [(2,t124220),(6,t124221),(8,t124222)])
theorem t87126_ok : checkTreeNode 12 85 11 [1,5,0,9,10,2,0,8,0,4,3] [] [] t87126 = true := by
  dsimp only [t87126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124219_ok,t124220_ok,t124221_ok,t124222_ok]
  decide +kernel
def t87125 : CertTree := (.branch false t124215 [(4,t124216),(6,t124217),(8,t124218)])
theorem t87125_ok : checkTreeNode 12 85 11 [1,5,10,9,0,2,0,8,0,4,3] [] [] t87125 = true := by
  dsimp only [t87125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124215_ok,t124216_ok,t124217_ok,t124218_ok]
  decide +kernel
def t87124 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t87124_ok : checkTreeNode 12 85 11 [1,5,0,9,0,2,0,8,0,4,3] [10] [] t87124 = true := by
  decide +kernel
def t87123 : CertTree := (.conflictDup 1 3 8 10)
theorem t87123_ok : checkTreeNode 12 85 11 [1,5,9,0,0,2,0,8,10,4,3] [] [] t87123 = true := by
  decide +kernel
def t87122 : CertTree := (.branch false t124211 [(3,t124212),(4,t124213),(8,t124214)])
theorem t87122_ok : checkTreeNode 12 85 11 [1,5,9,0,0,2,10,8,0,4,3] [] [] t87122 = true := by
  dsimp only [t87122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124211_ok,t124212_ok,t124213_ok,t124214_ok]
  decide +kernel
def t87121 : CertTree := (.branch false t124207 [(3,t124208),(6,t124209),(8,t124210)])
theorem t87121_ok : checkTreeNode 12 85 11 [1,5,9,0,10,2,0,8,0,4,3] [] [] t87121 = true := by
  dsimp only [t87121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124207_ok,t124208_ok,t124209_ok,t124210_ok]
  decide +kernel
def t87120 : CertTree := (.branch false t124203 [(4,t124204),(6,t124205),(8,t124206)])
theorem t87120_ok : checkTreeNode 12 85 11 [1,5,9,10,0,2,0,8,0,4,3] [] [] t87120 = true := by
  dsimp only [t87120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124203_ok,t124204_ok,t124205_ok,t124206_ok]
  decide +kernel
def t87119 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t87119_ok : checkTreeNode 12 85 11 [1,5,9,0,0,2,0,8,0,4,3] [10] [] t87119 = true := by
  decide +kernel
def t51662 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t51662_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,2,0,9,3,4] [] [] t51662 = true := by
  decide +kernel
def t51661 : CertTree := (.dual 10000 [(3333,p 0xa4a47962108),(3334,p 0x94a46962108),(3333,p 0x162108)] [])
theorem t51661_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,2,9,0,3,4] [] [] t51661 = true := by
  decide +kernel
def t51660 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t51660_ok : checkTreeNode 12 85 10 [1,5,8,0,0,9,2,0,0,3,4] [] [] t51660 = true := by
  decide +kernel
def t51659 : CertTree := (.branch false t87592 [(3,t87593),(5,t87594),(7,t87595),(8,t87596)])
theorem t51659_ok : checkTreeNode 12 85 10 [1,5,8,0,9,0,2,0,0,3,4] [] [] t51659 = true := by
  dsimp only [t51659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87592_ok,t87593_ok,t87594_ok,t87595_ok,t87596_ok]
  decide +kernel
def t51658 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t51658_ok : checkTreeNode 12 85 10 [1,5,8,9,0,0,2,0,0,3,4] [] [] t51658 = true := by
  decide +kernel
def t51657 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t51657_ok : checkTreeNode 12 85 10 [1,5,8,0,0,0,2,0,0,3,4] [9] [] t51657 = true := by
  decide +kernel
def t51202 : CertTree := (.branch false t87149 [(2,t87150),(3,t87151),(4,t87152),(6,t87153)])
theorem t51202_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,0,9,8,4,3] [] [] t51202 = true := by
  dsimp only [t51202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87149_ok,t87150_ok,t87151_ok,t87152_ok,t87153_ok]
  decide +kernel
def t51201 : CertTree := (.dual 2 [(1,p 0x842069218c6),(1,p 0x21081218c6)] [])
theorem t51201_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,9,0,8,4,3] [] [] t51201 = true := by
  decide +kernel
def t51200 : CertTree := (.dual 2 [(1,p 0x44f1ce61218c6),(1,p 0x21081218c6)] [])
theorem t51200_ok : checkTreeNode 12 85 10 [1,5,0,0,9,2,0,0,8,4,3] [] [] t51200 = true := by
  decide +kernel
def t51199 : CertTree := (.branch false t87144 [(2,t87145),(4,t87146),(6,t87147),(7,t87148)])
theorem t51199_ok : checkTreeNode 12 85 10 [1,5,0,9,0,2,0,0,8,4,3] [] [] t51199 = true := by
  dsimp only [t51199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87144_ok,t87145_ok,t87146_ok,t87147_ok,t87148_ok]
  decide +kernel
def t51198 : CertTree := (.conflictDup 0 3 8 11)
theorem t51198_ok : checkTreeNode 12 85 10 [1,5,9,0,0,2,0,0,8,4,3] [] [] t51198 = true := by
  decide +kernel
def t51197 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t51197_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,0,0,8,4,3] [9] [] t51197 = true := by
  decide +kernel
def t51196 : CertTree := (.branch false t87139 [(2,t87140),(3,t87141),(4,t87142),(6,t87143)])
theorem t51196_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,0,8,9,4,3] [] [] t51196 = true := by
  dsimp only [t51196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87139_ok,t87140_ok,t87141_ok,t87142_ok,t87143_ok]
  decide +kernel
def t51195 : CertTree := (.branch false t87134 [(2,t87135),(3,t87136),(4,t87137),(8,t87138)])
theorem t51195_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,9,8,0,4,3] [] [] t51195 = true := by
  dsimp only [t51195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87134_ok,t87135_ok,t87136_ok,t87137_ok,t87138_ok]
  decide +kernel
def t51194 : CertTree := (.branch false t87129 [(2,t87130),(3,t87131),(6,t87132),(8,t87133)])
theorem t51194_ok : checkTreeNode 12 85 10 [1,5,0,0,9,2,0,8,0,4,3] [] [] t51194 = true := by
  dsimp only [t51194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87129_ok,t87130_ok,t87131_ok,t87132_ok,t87133_ok]
  decide +kernel
def t51193 : CertTree := (.branch false t87124 [(2,t87125),(4,t87126),(6,t87127),(8,t87128)])
theorem t51193_ok : checkTreeNode 12 85 10 [1,5,0,9,0,2,0,8,0,4,3] [] [] t51193 = true := by
  dsimp only [t51193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87124_ok,t87125_ok,t87126_ok,t87127_ok,t87128_ok]
  decide +kernel
def t51192 : CertTree := (.branch false t87119 [(3,t87120),(4,t87121),(6,t87122),(8,t87123)])
theorem t51192_ok : checkTreeNode 12 85 10 [1,5,9,0,0,2,0,8,0,4,3] [] [] t51192 = true := by
  dsimp only [t51192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87119_ok,t87120_ok,t87121_ok,t87122_ok,t87123_ok]
  decide +kernel
def t51191 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t51191_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,0,8,0,4,3] [9] [] t51191 = true := by
  decide +kernel
def t27138 : CertTree := (.branch false t51657 [(3,t51658),(4,t51659),(5,t51660),(7,t51661),(8,t51662)])
theorem t27138_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,2,0,0,3,4] [] [] t27138 = true := by
  dsimp only [t27138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51657_ok,t51658_ok,t51659_ok,t51660_ok,t51661_ok,t51662_ok]
  decide +kernel
def t27137 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t27137_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,2,0,0,3,4] [8] [] t27137 = true := by
  decide +kernel
def t26811 : CertTree := (.branch false t51197 [(2,t51198),(3,t51199),(4,t51200),(6,t51201),(7,t51202)])
theorem t26811_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,0,8,4,3] [] [] t26811 = true := by
  dsimp only [t26811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51197_ok,t51198_ok,t51199_ok,t51200_ok,t51201_ok,t51202_ok]
  decide +kernel
def t26810 : CertTree := (.branch false t51191 [(2,t51192),(3,t51193),(4,t51194),(6,t51195),(8,t51196)])
theorem t26810_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,8,0,4,3] [] [] t26810 = true := by
  dsimp only [t26810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51191_ok,t51192_ok,t51193_ok,t51194_ok,t51195_ok,t51196_ok]
  decide +kernel
end Pure12L85
