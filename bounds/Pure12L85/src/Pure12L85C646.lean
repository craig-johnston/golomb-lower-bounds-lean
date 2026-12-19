import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211097 : CertTree := (.conflictDup 0 3 8 11)
theorem t211097_ok : checkTreeNode 12 85 18 [2,1,17,10,5,8,6,12,9,7,4] [] [] t211097 = true := by
  decide +kernel
def t211096 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211096_ok : checkTreeNode 12 85 18 [2,1,0,10,5,8,6,12,9,7,4] [17] [] t211096 = true := by
  decide +kernel
def t210820 : CertTree := (.branch false t211096 [(2,t211097)])
theorem t210820_ok : checkTreeNode 12 85 17 [2,1,0,10,5,8,6,12,9,7,4] [] [] t210820 = true := by
  dsimp only [t210820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211096_ok,t211097_ok]
  decide +kernel
def t209948 : CertTree := (.advance 8 10 t210820)
theorem t209948_ok : checkTreeNode 12 85 16 [2,1,0,10,5,8,6,12,9,7,4] [] [] t209948 = true := by
  dsimp only [t209948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210820_ok]
  decide +kernel
def t207075 : CertTree := (.advance 3 5 t209948)
theorem t207075_ok : checkTreeNode 12 85 15 [2,1,0,10,5,8,6,12,9,7,4] [] [] t207075 = true := by
  dsimp only [t207075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209948_ok]
  decide +kernel
def t198753 : CertTree := (.advance 5 7 t207075)
theorem t198753_ok : checkTreeNode 12 85 14 [2,1,0,10,5,8,6,12,9,7,4] [] [] t198753 = true := by
  dsimp only [t198753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207075_ok]
  decide +kernel
def t198752 : CertTree := (.conflictDup 5 7 7 9)
theorem t198752_ok : checkTreeNode 12 85 14 [2,1,8,0,5,13,6,12,7,10,4] [] [] t198752 = true := by
  decide +kernel
def t198751 : CertTree := (.conflictDup 2 4 8 11)
theorem t198751_ok : checkTreeNode 12 85 14 [2,1,8,13,5,0,6,12,7,10,4] [] [] t198751 = true := by
  decide +kernel
def t198750 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198750_ok : checkTreeNode 12 85 14 [2,1,8,0,5,0,6,12,7,10,4] [13] [] t198750 = true := by
  decide +kernel
def t180242 : CertTree := (.advance 4 6 t198753)
theorem t180242_ok : checkTreeNode 12 85 13 [2,1,0,10,5,8,6,12,9,7,4] [] [] t180242 = true := by
  dsimp only [t180242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198753_ok]
  decide +kernel
def t180241 : CertTree := (.conflictDup 1 3 4 6)
theorem t180241_ok : checkTreeNode 12 85 13 [2,1,12,10,5,8,6,0,9,7,4] [] [] t180241 = true := by
  decide +kernel
def t180240 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180240_ok : checkTreeNode 12 85 13 [2,1,0,10,5,8,6,0,9,7,4] [12] [] t180240 = true := by
  decide +kernel
def t180239 : CertTree := (.conflictDup 3 6 7 9)
theorem t180239_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,6,12,10,7,4] [] [] t180239 = true := by
  decide +kernel
def t180238 : CertTree := (.conflictDup 1 4 8 11)
theorem t180238_ok : checkTreeNode 12 85 13 [2,1,12,8,5,9,6,0,10,7,4] [] [] t180238 = true := by
  decide +kernel
def t180237 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180237_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,6,0,10,7,4] [12] [] t180237 = true := by
  decide +kernel
def t180236 : CertTree := (.conflictDup 3 6 7 9)
theorem t180236_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,6,10,12,7,4] [] [] t180236 = true := by
  decide +kernel
def t180235 : CertTree := (.conflictDup 2 5 5 8)
theorem t180235_ok : checkTreeNode 12 85 13 [2,1,12,8,5,9,6,10,0,7,4] [] [] t180235 = true := by
  decide +kernel
def t180234 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180234_ok : checkTreeNode 12 85 13 [2,1,0,8,5,9,6,10,0,7,4] [12] [] t180234 = true := by
  decide +kernel
def t180233 : CertTree := (.branch false t198750 [(3,t198751),(5,t198752)])
theorem t180233_ok : checkTreeNode 12 85 13 [2,1,8,0,5,0,6,12,7,10,4] [] [] t180233 = true := by
  dsimp only [t180233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198750_ok,t198751_ok,t198752_ok]
  decide +kernel
def t180232 : CertTree := (.conflictDup 4 6 8 10)
theorem t180232_ok : checkTreeNode 12 85 13 [2,1,8,0,5,12,6,0,7,10,4] [] [] t180232 = true := by
  decide +kernel
def t180231 : CertTree := (.conflictDup 1 4 8 11)
theorem t180231_ok : checkTreeNode 12 85 13 [2,1,8,12,5,0,6,0,7,10,4] [] [] t180231 = true := by
  decide +kernel
def t180230 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t180230_ok : checkTreeNode 12 85 13 [2,1,8,0,5,0,6,0,7,10,4] [12] [] t180230 = true := by
  decide +kernel
def t180229 : CertTree := (.conflictDup 5 7 9 11)
theorem t180229_ok : checkTreeNode 12 85 13 [2,1,8,0,5,10,6,0,7,12,4] [] [] t180229 = true := by
  decide +kernel
def t180228 : CertTree := (.dual 9999 [(769,p 0x172d4916a40a51c78c41862083102),(4616,p 0x5294)] [])
theorem t180228_ok : checkTreeNode 12 85 13 [2,1,8,0,5,10,6,12,7,0,4] [] [] t180228 = true := by
  decide +kernel
def t180227 : CertTree := (.conflictDup 1 4 4 7)
theorem t180227_ok : checkTreeNode 12 85 13 [2,1,8,12,5,10,6,0,7,0,4] [] [] t180227 = true := by
  decide +kernel
def t180226 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t180226_ok : checkTreeNode 12 85 13 [2,1,8,0,5,10,6,0,7,0,4] [12] [] t180226 = true := by
  decide +kernel
def t148536 : CertTree := (.branch false t180240 [(2,t180241),(7,t180242)])
theorem t148536_ok : checkTreeNode 12 85 12 [2,1,0,10,5,8,6,0,9,7,4] [] [] t148536 = true := by
  dsimp only [t148536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180240_ok,t180241_ok,t180242_ok]
  decide +kernel
def t148535 : CertTree := (.branch false t180237 [(2,t180238),(7,t180239)])
theorem t148535_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,6,0,10,7,4] [] [] t148535 = true := by
  dsimp only [t148535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180237_ok,t180238_ok,t180239_ok]
  decide +kernel
def t148534 : CertTree := (.branch false t180234 [(2,t180235),(8,t180236)])
theorem t148534_ok : checkTreeNode 12 85 12 [2,1,0,8,5,9,6,10,0,7,4] [] [] t148534 = true := by
  dsimp only [t148534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180234_ok,t180235_ok,t180236_ok]
  decide +kernel
def t148533 : CertTree := (.branch false t180230 [(3,t180231),(5,t180232),(7,t180233)])
theorem t148533_ok : checkTreeNode 12 85 12 [2,1,8,0,5,0,6,0,7,10,4] [] [] t148533 = true := by
  dsimp only [t148533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180230_ok,t180231_ok,t180232_ok,t180233_ok]
  decide +kernel
def t148532 : CertTree := (.branch false t180226 [(3,t180227),(7,t180228),(9,t180229)])
theorem t148532_ok : checkTreeNode 12 85 12 [2,1,8,0,5,10,6,0,7,0,4] [] [] t148532 = true := by
  dsimp only [t148532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180226_ok,t180227_ok,t180228_ok,t180229_ok]
  decide +kernel
def t108982 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t108982_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,6,10,8,7,4] [] [] t108982 = true := by
  decide +kernel
def t108981 : CertTree := (.conflictDup 4 6 8 10)
theorem t108981_ok : checkTreeNode 12 85 11 [2,1,0,9,5,10,6,0,8,7,4] [] [] t108981 = true := by
  decide +kernel
def t108980 : CertTree := (.conflictDup 1 3 9 11)
theorem t108980_ok : checkTreeNode 12 85 11 [2,1,10,9,5,0,6,0,8,7,4] [] [] t108980 = true := by
  decide +kernel
def t108979 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108979_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,6,0,8,7,4] [10] [] t108979 = true := by
  decide +kernel
def t108978 : CertTree := (.conflictDup 5 7 8 10)
theorem t108978_ok : checkTreeNode 12 85 11 [2,1,0,0,5,10,6,8,9,7,4] [] [] t108978 = true := by
  decide +kernel
def t108977 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t108977_ok : checkTreeNode 12 85 11 [2,1,0,10,5,0,6,8,9,7,4] [] [] t108977 = true := by
  decide +kernel
def t108976 : CertTree := (.conflictDup 1 3 9 11)
theorem t108976_ok : checkTreeNode 12 85 11 [2,1,10,0,5,0,6,8,9,7,4] [] [] t108976 = true := by
  decide +kernel
def t108975 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108975_ok : checkTreeNode 12 85 11 [2,1,0,0,5,0,6,8,9,7,4] [10] [] t108975 = true := by
  decide +kernel
def t108974 : CertTree := (.conflictDup 6 8 8 10)
theorem t108974_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,6,10,9,7,4] [] [] t108974 = true := by
  decide +kernel
def t108973 : CertTree := (.advance 9 11 t148536)
theorem t108973_ok : checkTreeNode 12 85 11 [2,1,0,10,5,8,6,0,9,7,4] [] [] t108973 = true := by
  dsimp only [t108973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148536_ok]
  decide +kernel
def t108972 : CertTree := (.conflictDup 1 3 9 11)
theorem t108972_ok : checkTreeNode 12 85 11 [2,1,10,0,5,8,6,0,9,7,4] [] [] t108972 = true := by
  decide +kernel
def t108971 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108971_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,6,0,9,7,4] [10] [] t108971 = true := by
  decide +kernel
def t108970 : CertTree := (.conflictDup 4 7 7 9)
theorem t108970_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,6,9,10,7,4] [] [] t108970 = true := by
  decide +kernel
def t108969 : CertTree := (.conflictDup 3 5 6 8)
theorem t108969_ok : checkTreeNode 12 85 11 [2,1,0,10,5,8,6,9,0,7,4] [] [] t108969 = true := by
  decide +kernel
def t108968 : CertTree := (.conflictDup 1 3 9 11)
theorem t108968_ok : checkTreeNode 12 85 11 [2,1,10,0,5,8,6,9,0,7,4] [] [] t108968 = true := by
  decide +kernel
def t108967 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t108967_ok : checkTreeNode 12 85 11 [2,1,0,0,5,8,6,9,0,7,4] [10] [] t108967 = true := by
  decide +kernel
def t108966 : CertTree := (.conflictDup 6 8 8 10)
theorem t108966_ok : checkTreeNode 12 85 11 [2,1,0,8,5,0,6,10,9,7,4] [] [] t108966 = true := by
  decide +kernel
def t108965 : CertTree := (.conflictDup 5 7 8 10)
theorem t108965_ok : checkTreeNode 12 85 11 [2,1,0,8,5,10,6,0,9,7,4] [] [] t108965 = true := by
  decide +kernel
def t108964 : CertTree := (.conflictDup 1 3 9 11)
theorem t108964_ok : checkTreeNode 12 85 11 [2,1,10,8,5,0,6,0,9,7,4] [] [] t108964 = true := by
  decide +kernel
def t108963 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108963_ok : checkTreeNode 12 85 11 [2,1,0,8,5,0,6,0,9,7,4] [10] [] t108963 = true := by
  decide +kernel
def t108962 : CertTree := (.advance 9 11 t148535)
theorem t108962_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,6,0,10,7,4] [] [] t108962 = true := by
  dsimp only [t108962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148535_ok]
  decide +kernel
def t108961 : CertTree := (.advance 9 11 t148534)
theorem t108961_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,6,10,0,7,4] [] [] t108961 = true := by
  dsimp only [t108961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148534_ok]
  decide +kernel
def t108960 : CertTree := (.conflictDup 1 3 9 11)
theorem t108960_ok : checkTreeNode 12 85 11 [2,1,10,8,5,9,6,0,0,7,4] [] [] t108960 = true := by
  decide +kernel
def t108959 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t108959_ok : checkTreeNode 12 85 11 [2,1,0,8,5,9,6,0,0,7,4] [10] [] t108959 = true := by
  decide +kernel
def t108958 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t108958_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,6,10,7,8,4] [] [] t108958 = true := by
  decide +kernel
def t108957 : CertTree := (.conflictDup 4 6 8 10)
theorem t108957_ok : checkTreeNode 12 85 11 [2,1,0,9,5,10,6,0,7,8,4] [] [] t108957 = true := by
  decide +kernel
def t108956 : CertTree := (.conflictDup 2 4 8 11)
theorem t108956_ok : checkTreeNode 12 85 11 [2,1,10,9,5,0,6,0,7,8,4] [] [] t108956 = true := by
  decide +kernel
def t108955 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108955_ok : checkTreeNode 12 85 11 [2,1,0,9,5,0,6,0,7,8,4] [10] [] t108955 = true := by
  decide +kernel
def t108954 : CertTree := (.advance 0 3 t148533)
theorem t108954_ok : checkTreeNode 12 85 11 [2,1,8,0,5,0,6,0,7,10,4] [] [] t108954 = true := by
  dsimp only [t108954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148533_ok]
  decide +kernel
def t108953 : CertTree := (.dual 9 [(1,p 0xb96a48b520528e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t108953_ok : checkTreeNode 12 85 11 [2,1,8,0,5,0,6,10,7,0,4] [] [] t108953 = true := by
  decide +kernel
def t108952 : CertTree := (.advance 0 3 t148532)
theorem t108952_ok : checkTreeNode 12 85 11 [2,1,8,0,5,10,6,0,7,0,4] [] [] t108952 = true := by
  dsimp only [t108952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148532_ok]
  decide +kernel
def t108951 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t108951_ok : checkTreeNode 12 85 11 [2,1,8,10,5,0,6,0,7,0,4] [] [] t108951 = true := by
  decide +kernel
def t108950 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t108950_ok : checkTreeNode 12 85 11 [2,1,8,0,5,0,6,0,7,0,4] [10] [] t108950 = true := by
  decide +kernel
def t108949 : CertTree := (.conflictDup 5 8 8 11)
theorem t108949_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,6,7,10,8,4] [] [] t108949 = true := by
  decide +kernel
def t108948 : CertTree := (.conflictDup 3 5 5 7)
theorem t108948_ok : checkTreeNode 12 85 11 [2,1,0,10,5,9,6,7,0,8,4] [] [] t108948 = true := by
  decide +kernel
def t108947 : CertTree := (.conflictDup 0 3 6 8)
theorem t108947_ok : checkTreeNode 12 85 11 [2,1,10,0,5,9,6,7,0,8,4] [] [] t108947 = true := by
  decide +kernel
def t108946 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t108946_ok : checkTreeNode 12 85 11 [2,1,0,0,5,9,6,7,0,8,4] [10] [] t108946 = true := by
  decide +kernel
def t108945 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t108945_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,6,10,8,9,4] [] [] t108945 = true := by
  decide +kernel
def t108944 : CertTree := (.conflictDup 4 7 8 11)
theorem t108944_ok : checkTreeNode 12 85 11 [2,1,0,7,5,10,6,0,8,9,4] [] [] t108944 = true := by
  decide +kernel
def t108943 : CertTree := (.conflictDup 0 3 9 11)
theorem t108943_ok : checkTreeNode 12 85 11 [2,1,10,7,5,0,6,0,8,9,4] [] [] t108943 = true := by
  decide +kernel
def t108942 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108942_ok : checkTreeNode 12 85 11 [2,1,0,7,5,0,6,0,8,9,4] [10] [] t108942 = true := by
  decide +kernel
def t71007 : CertTree := (.conflictDup 6 8 8 10)
theorem t71007_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,6,9,8,7,4] [] [] t71007 = true := by
  decide +kernel
def t71006 : CertTree := (.conflictDup 5 7 8 10)
theorem t71006_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,6,0,8,7,4] [] [] t71006 = true := by
  decide +kernel
def t71005 : CertTree := (.branch false t108979 [(2,t108980),(5,t108981),(7,t108982)])
theorem t71005_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,6,0,8,7,4] [] [] t71005 = true := by
  dsimp only [t71005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108979_ok,t108980_ok,t108981_ok,t108982_ok]
  decide +kernel
def t71004 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t71004_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,6,0,8,7,4] [] [] t71004 = true := by
  decide +kernel
def t71003 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t71003_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,6,0,8,7,4] [9] [] t71003 = true := by
  decide +kernel
def t71002 : CertTree := (.branch false t108975 [(2,t108976),(3,t108977),(5,t108978)])
theorem t71002_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,6,8,9,7,4] [] [] t71002 = true := by
  dsimp only [t71002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108975_ok,t108976_ok,t108977_ok,t108978_ok]
  decide +kernel
def t71001 : CertTree := (.conflictDup 4 6 6 8)
theorem t71001_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,6,8,0,7,4] [] [] t71001 = true := by
  decide +kernel
def t71000 : CertTree := (.conflictDup 3 5 6 8)
theorem t71000_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,6,8,0,7,4] [] [] t71000 = true := by
  decide +kernel
def t70999 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x4a523463142108),(1,p 0x94a4318c)] [])
theorem t70999_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,6,8,0,7,4] [] [] t70999 = true := by
  decide +kernel
def t70998 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70998_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,6,8,0,7,4] [9] [] t70998 = true := by
  decide +kernel
def t70997 : CertTree := (.branch false t108971 [(2,t108972),(3,t108973),(7,t108974)])
theorem t70997_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,6,0,9,7,4] [] [] t70997 = true := by
  dsimp only [t70997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108971_ok,t108972_ok,t108973_ok,t108974_ok]
  decide +kernel
def t70996 : CertTree := (.branch false t108967 [(2,t108968),(3,t108969),(8,t108970)])
theorem t70996_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,6,9,0,7,4] [] [] t70996 = true := by
  dsimp only [t70996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108967_ok,t108968_ok,t108969_ok,t108970_ok]
  decide +kernel
def t70995 : CertTree := (.conflictDup 3 5 5 7)
theorem t70995_ok : checkTreeNode 12 85 10 [2,1,0,9,5,8,6,0,0,7,4] [] [] t70995 = true := by
  decide +kernel
def t70994 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t70994_ok : checkTreeNode 12 85 10 [2,1,9,0,5,8,6,0,0,7,4] [] [] t70994 = true := by
  decide +kernel
def t70993 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t70993_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,6,0,0,7,4] [9] [] t70993 = true := by
  decide +kernel
def t70992 : CertTree := (.branch false t108963 [(2,t108964),(5,t108965),(7,t108966)])
theorem t70992_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,6,0,9,7,4] [] [] t70992 = true := by
  dsimp only [t70992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108963_ok,t108964_ok,t108965_ok,t108966_ok]
  decide +kernel
def t70991 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t70991_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,6,9,0,7,4] [] [] t70991 = true := by
  decide +kernel
def t70990 : CertTree := (.branch false t108959 [(2,t108960),(7,t108961),(8,t108962)])
theorem t70990_ok : checkTreeNode 12 85 10 [2,1,0,8,5,9,6,0,0,7,4] [] [] t70990 = true := by
  dsimp only [t70990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108959_ok,t108960_ok,t108961_ok,t108962_ok]
  decide +kernel
def t70989 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t70989_ok : checkTreeNode 12 85 10 [2,1,9,8,5,0,6,0,0,7,4] [] [] t70989 = true := by
  decide +kernel
def t70988 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t70988_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,6,0,0,7,4] [9] [] t70988 = true := by
  decide +kernel
def t70987 : CertTree := (.conflictDup 6 8 8 10)
theorem t70987_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,6,9,7,8,4] [] [] t70987 = true := by
  decide +kernel
def t70986 : CertTree := (.conflictDup 5 7 8 10)
theorem t70986_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,6,0,7,8,4] [] [] t70986 = true := by
  decide +kernel
def t70985 : CertTree := (.branch false t108955 [(2,t108956),(5,t108957),(7,t108958)])
theorem t70985_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,6,0,7,8,4] [] [] t70985 = true := by
  dsimp only [t70985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108955_ok,t108956_ok,t108957_ok,t108958_ok]
  decide +kernel
def t70984 : CertTree := (.conflictDup 0 3 9 11)
theorem t70984_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,6,0,7,8,4] [] [] t70984 = true := by
  decide +kernel
def t70983 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t70983_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,6,0,7,8,4] [9] [] t70983 = true := by
  decide +kernel
def t70982 : CertTree := (.conflictDup 4 6 9 11)
theorem t70982_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,6,0,7,9,4] [] [] t70982 = true := by
  decide +kernel
def t70981 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t70981_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,6,9,7,0,4] [] [] t70981 = true := by
  decide +kernel
def t70980 : CertTree := (.conflictDup 3 5 5 7)
theorem t70980_ok : checkTreeNode 12 85 10 [2,1,0,9,5,8,6,0,7,0,4] [] [] t70980 = true := by
  decide +kernel
def t70979 : CertTree := (.dual 9999 [(526,p 0xb96a4972d0712830941478c41862083102),(527,p 0x2e52924c841c2908),(2105,p 0x16a5084202108)] [])
theorem t70979_ok : checkTreeNode 12 85 10 [2,1,9,0,5,8,6,0,7,0,4] [] [] t70979 = true := by
  decide +kernel
def t70978 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t70978_ok : checkTreeNode 12 85 10 [2,1,0,0,5,8,6,0,7,0,4] [9] [] t70978 = true := by
  decide +kernel
def t70977 : CertTree := (.conflictDup 3 5 9 11)
theorem t70977_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,6,0,7,9,4] [] [] t70977 = true := by
  decide +kernel
def t70976 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t70976_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,6,9,7,0,4] [] [] t70976 = true := by
  decide +kernel
def t70975 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t70975_ok : checkTreeNode 12 85 10 [2,1,0,8,5,9,6,0,7,0,4] [] [] t70975 = true := by
  decide +kernel
def t70974 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t70974_ok : checkTreeNode 12 85 10 [2,1,9,8,5,0,6,0,7,0,4] [] [] t70974 = true := by
  decide +kernel
def t70973 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t70973_ok : checkTreeNode 12 85 10 [2,1,0,8,5,0,6,0,7,0,4] [9] [] t70973 = true := by
  decide +kernel
def t70972 : CertTree := (.branch false t108950 [(3,t108951),(5,t108952),(7,t108953),(9,t108954)])
theorem t70972_ok : checkTreeNode 12 85 10 [2,1,8,0,5,0,6,0,7,0,4] [] [] t70972 = true := by
  dsimp only [t70972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108950_ok,t108951_ok,t108952_ok,t108953_ok,t108954_ok]
  decide +kernel
def t70971 : CertTree := (.dual 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] [])
theorem t70971_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,6,7,9,8,4] [] [] t70971 = true := by
  decide +kernel
def t70970 : CertTree := (.branch false t108946 [(2,t108947),(3,t108948),(8,t108949)])
theorem t70970_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,6,7,0,8,4] [] [] t70970 = true := by
  dsimp only [t70970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108946_ok,t108947_ok,t108948_ok,t108949_ok]
  decide +kernel
def t70969 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70969_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,6,7,0,8,4] [] [] t70969 = true := by
  decide +kernel
def t70968 : CertTree := (.conflictDup 0 3 9 11)
theorem t70968_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,6,7,0,8,4] [] [] t70968 = true := by
  decide +kernel
def t70967 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70967_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,6,7,0,8,4] [9] [] t70967 = true := by
  decide +kernel
def t70966 : CertTree := (.conflictDup 5 7 9 11)
theorem t70966_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,6,0,8,9,4] [] [] t70966 = true := by
  decide +kernel
def t70965 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t70965_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,6,9,8,0,4] [] [] t70965 = true := by
  decide +kernel
def t70964 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t70964_ok : checkTreeNode 12 85 10 [2,1,0,9,5,7,6,0,8,0,4] [] [] t70964 = true := by
  decide +kernel
def t70963 : CertTree := (.conflictDup 0 3 4 6)
theorem t70963_ok : checkTreeNode 12 85 10 [2,1,9,0,5,7,6,0,8,0,4] [] [] t70963 = true := by
  decide +kernel
def t70962 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t70962_ok : checkTreeNode 12 85 10 [2,1,0,0,5,7,6,0,8,0,4] [9] [] t70962 = true := by
  decide +kernel
def t70961 : CertTree := (.branch false t108942 [(2,t108943),(5,t108944),(7,t108945)])
theorem t70961_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,6,0,8,9,4] [] [] t70961 = true := by
  dsimp only [t70961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108942_ok,t108943_ok,t108944_ok,t108945_ok]
  decide +kernel
def t70960 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t70960_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,6,9,8,0,4] [] [] t70960 = true := by
  decide +kernel
def t70959 : CertTree := (.dual 10000 [(741,p 0x5cb524b948389418420a2c518828c2),(370,p 0x2e5a925c941c420c2c518828c2)] [])
theorem t70959_ok : checkTreeNode 12 85 10 [2,1,0,7,5,9,6,0,8,0,4] [] [] t70959 = true := by
  decide +kernel
def t70958 : CertTree := (.conflictDup 0 3 3 5)
theorem t70958_ok : checkTreeNode 12 85 10 [2,1,9,7,5,0,6,0,8,0,4] [] [] t70958 = true := by
  decide +kernel
def t70957 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t70957_ok : checkTreeNode 12 85 10 [2,1,0,7,5,0,6,0,8,0,4] [9] [] t70957 = true := by
  decide +kernel
def t38151 : CertTree := (.branch false t71003 [(2,t71004),(3,t71005),(5,t71006),(7,t71007)])
theorem t38151_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,6,0,8,7,4] [] [] t38151 = true := by
  dsimp only [t38151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71003_ok,t71004_ok,t71005_ok,t71006_ok,t71007_ok]
  decide +kernel
def t38150 : CertTree := (.branch false t70998 [(2,t70999),(3,t71000),(5,t71001),(8,t71002)])
theorem t38150_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,6,8,0,7,4] [] [] t38150 = true := by
  dsimp only [t38150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70998_ok,t70999_ok,t71000_ok,t71001_ok,t71002_ok]
  decide +kernel
def t38149 : CertTree := (.branch false t70993 [(2,t70994),(3,t70995),(7,t70996),(8,t70997)])
theorem t38149_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,6,0,0,7,4] [] [] t38149 = true := by
  dsimp only [t38149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70993_ok,t70994_ok,t70995_ok,t70996_ok,t70997_ok]
  decide +kernel
def t38148 : CertTree := (.branch false t70988 [(2,t70989),(5,t70990),(7,t70991),(8,t70992)])
theorem t38148_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,6,0,0,7,4] [] [] t38148 = true := by
  dsimp only [t38148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70988_ok,t70989_ok,t70990_ok,t70991_ok,t70992_ok]
  decide +kernel
def t38147 : CertTree := (.conflictDup 0 3 9 11)
theorem t38147_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,6,0,0,7,4] [] [] t38147 = true := by
  decide +kernel
def t38146 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t38146_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,6,0,0,7,4] [8] [] t38146 = true := by
  decide +kernel
def t38145 : CertTree := (.branch false t70983 [(2,t70984),(3,t70985),(5,t70986),(7,t70987)])
theorem t38145_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,6,0,7,8,4] [] [] t38145 = true := by
  dsimp only [t38145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70983_ok,t70984_ok,t70985_ok,t70986_ok,t70987_ok]
  decide +kernel
def t38144 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38144_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,6,8,7,0,4] [] [] t38144 = true := by
  decide +kernel
def t38143 : CertTree := (.branch false t70978 [(2,t70979),(3,t70980),(7,t70981),(9,t70982)])
theorem t38143_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,6,0,7,0,4] [] [] t38143 = true := by
  dsimp only [t38143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70978_ok,t70979_ok,t70980_ok,t70981_ok,t70982_ok]
  decide +kernel
def t38142 : CertTree := (.branch false t70973 [(2,t70974),(5,t70975),(7,t70976),(9,t70977)])
theorem t38142_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,6,0,7,0,4] [] [] t38142 = true := by
  dsimp only [t38142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70973_ok,t70974_ok,t70975_ok,t70976_ok,t70977_ok]
  decide +kernel
def t38141 : CertTree := (.advance 1 3 t70972)
theorem t38141_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,6,0,7,0,4] [] [] t38141 = true := by
  dsimp only [t38141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70972_ok]
  decide +kernel
def t38140 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t38140_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,6,0,7,0,4] [8] [] t38140 = true := by
  decide +kernel
def t38139 : CertTree := (.branch false t70967 [(2,t70968),(3,t70969),(5,t70970),(8,t70971)])
theorem t38139_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,6,7,0,8,4] [] [] t38139 = true := by
  dsimp only [t38139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70967_ok,t70968_ok,t70969_ok,t70970_ok,t70971_ok]
  decide +kernel
def t38138 : CertTree := (.dual 5001 [(104,p 0x172d4916a40b51ca92628f2c518828c2),(417,p 0x172d4916a40b51c990628d2c518828c2),(104,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38138_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,6,7,8,0,4] [] [] t38138 = true := by
  decide +kernel
def t38137 : CertTree := (.conflictDup 4 6 6 8)
theorem t38137_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,6,7,0,0,4] [] [] t38137 = true := by
  decide +kernel
def t38136 : CertTree := (.conflictDup 3 5 6 8)
theorem t38136_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,6,7,0,0,4] [] [] t38136 = true := by
  decide +kernel
def t38135 : CertTree := (.dual 10003 [(263,p 0x175cb4a0524e4c831468a41852082902),(790,p 0x175cb4a0524e44831468a41852082902),(526,p 0x2e4a523c63142108),(789,p 0x5c94a4318c)] [])
theorem t38135_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,6,7,0,0,4] [] [] t38135 = true := by
  decide +kernel
def t38134 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t38134_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,6,7,0,0,4] [8] [] t38134 = true := by
  decide +kernel
def t38133 : CertTree := (.conflictDup 4 6 9 11)
theorem t38133_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,6,0,0,8,4] [] [] t38133 = true := by
  decide +kernel
def t38132 : CertTree := (.branch false t70962 [(2,t70963),(3,t70964),(7,t70965),(9,t70966)])
theorem t38132_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,6,0,8,0,4] [] [] t38132 = true := by
  dsimp only [t38132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70962_ok,t70963_ok,t70964_ok,t70965_ok,t70966_ok]
  decide +kernel
def t38131 : CertTree := (.dual 10006 [(185,p 0x175cb4a05a4e2d2614929134618830c2),(371,p 0x175cb4a05a4e252612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t38131_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,6,8,0,0,4] [] [] t38131 = true := by
  decide +kernel
def t38130 : CertTree := (.conflictDup 3 5 5 7)
theorem t38130_ok : checkTreeNode 12 85 9 [2,1,0,8,5,7,6,0,0,0,4] [] [] t38130 = true := by
  decide +kernel
def t38129 : CertTree := (.dual 10005 [(417,p 0x175d72d0716830941488e41872083902),(833,p 0xbae89083884182908),(1250,p 0x174c84202108)] [])
theorem t38129_ok : checkTreeNode 12 85 9 [2,1,8,0,5,7,6,0,0,0,4] [] [] t38129 = true := by
  decide +kernel
def t38128 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t38128_ok : checkTreeNode 12 85 9 [2,1,0,0,5,7,6,0,0,0,4] [8] [] t38128 = true := by
  decide +kernel
def t38127 : CertTree := (.conflictDup 3 5 9 11)
theorem t38127_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,6,0,0,8,4] [] [] t38127 = true := by
  decide +kernel
def t38126 : CertTree := (.branch false t70957 [(2,t70958),(5,t70959),(7,t70960),(9,t70961)])
theorem t38126_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,6,0,8,0,4] [] [] t38126 = true := by
  dsimp only [t38126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70957_ok,t70958_ok,t70959_ok,t70960_ok,t70961_ok]
  decide +kernel
def t38125 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38125_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,6,8,0,0,4] [] [] t38125 = true := by
  decide +kernel
def t38124 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t38124_ok : checkTreeNode 12 85 9 [2,1,0,7,5,8,6,0,0,0,4] [] [] t38124 = true := by
  decide +kernel
def t38123 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t38123_ok : checkTreeNode 12 85 9 [2,1,8,7,5,0,6,0,0,0,4] [] [] t38123 = true := by
  decide +kernel
def t38122 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t38122_ok : checkTreeNode 12 85 9 [2,1,0,7,5,0,6,0,0,0,4] [8] [] t38122 = true := by
  decide +kernel
def t19105 : CertTree := (.branch false t38146 [(2,t38147),(3,t38148),(5,t38149),(7,t38150),(8,t38151)])
theorem t19105_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,6,0,0,7,4] [] [] t19105 = true := by
  dsimp only [t19105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38146_ok,t38147_ok,t38148_ok,t38149_ok,t38150_ok,t38151_ok]
  decide +kernel
def t19104 : CertTree := (.branch false t38140 [(2,t38141),(3,t38142),(5,t38143),(7,t38144),(9,t38145)])
theorem t19104_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,6,0,7,0,4] [] [] t19104 = true := by
  dsimp only [t19104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38140_ok,t38141_ok,t38142_ok,t38143_ok,t38144_ok,t38145_ok]
  decide +kernel
def t19103 : CertTree := (.branch false t38134 [(2,t38135),(3,t38136),(5,t38137),(8,t38138),(9,t38139)])
theorem t19103_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,6,7,0,0,4] [] [] t19103 = true := by
  dsimp only [t19103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38134_ok,t38135_ok,t38136_ok,t38137_ok,t38138_ok,t38139_ok]
  decide +kernel
def t19102 : CertTree := (.branch false t38128 [(2,t38129),(3,t38130),(7,t38131),(8,t38132),(9,t38133)])
theorem t19102_ok : checkTreeNode 12 85 8 [2,1,0,0,5,7,6,0,0,0,4] [] [] t19102 = true := by
  dsimp only [t19102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38128_ok,t38129_ok,t38130_ok,t38131_ok,t38132_ok,t38133_ok]
  decide +kernel
def t19101 : CertTree := (.branch false t38122 [(2,t38123),(5,t38124),(7,t38125),(8,t38126),(9,t38127)])
theorem t19101_ok : checkTreeNode 12 85 8 [2,1,0,7,5,0,6,0,0,0,4] [] [] t19101 = true := by
  dsimp only [t19101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38122_ok,t38123_ok,t38124_ok,t38125_ok,t38126_ok,t38127_ok]
  decide +kernel
def t19100 : CertTree := (.dual 9999 [(345,p 0x2ebaa4a0e44831468a41852082902),(345,p 0x2ebaa4a0e44731468a41852082902),(344,p 0x2eba64a0e3c731458a41852082902),(1035,p 0x2e99084063182108),(3103,p 0x154c8420318c)] [])
theorem t19100_ok : checkTreeNode 12 85 8 [2,1,7,0,5,0,6,0,0,0,4] [] [] t19100 = true := by
  decide +kernel
def t19099 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t19099_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,6,0,0,0,4] [7] [] t19099 = true := by
  decide +kernel
def t8856 : CertTree := (.branch false t19099 [(2,t19100),(3,t19101),(5,t19102),(7,t19103),(8,t19104),(9,t19105)])
theorem t8856_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,6,0,0,0,4] [] [] t8856 = true := by
  dsimp only [t8856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19099_ok,t19100_ok,t19101_ok,t19102_ok,t19103_ok,t19104_ok,t19105_ok]
  decide +kernel
end Pure12L85
