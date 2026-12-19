import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207755 : CertTree := (.conflictDup 5 7 8 10)
theorem t207755_ok : checkTreeNode 12 85 15 [4,8,1,0,7,11,6,10,14,3,2] [] [] t207755 = true := by
  decide +kernel
def t207754 : CertTree := (.conflictDup 0 4 5 8)
theorem t207754_ok : checkTreeNode 12 85 15 [4,8,1,14,7,11,6,10,0,3,2] [] [] t207754 = true := by
  decide +kernel
def t207753 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207753_ok : checkTreeNode 12 85 15 [4,8,1,0,7,11,6,10,0,3,2] [14] [] t207753 = true := by
  decide +kernel
def t207752 : CertTree := (.conflictDup 5 7 8 10)
theorem t207752_ok : checkTreeNode 12 85 15 [4,8,1,0,10,6,11,7,14,3,2] [] [] t207752 = true := by
  decide +kernel
def t207751 : CertTree := (.conflictDup 3 5 5 8)
theorem t207751_ok : checkTreeNode 12 85 15 [4,8,1,14,10,6,11,7,0,3,2] [] [] t207751 = true := by
  decide +kernel
def t207750 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207750_ok : checkTreeNode 12 85 15 [4,8,1,0,10,6,11,7,0,3,2] [14] [] t207750 = true := by
  decide +kernel
def t200942 : CertTree := (.branch false t207753 [(3,t207754),(8,t207755)])
theorem t200942_ok : checkTreeNode 12 85 14 [4,8,1,0,7,11,6,10,0,3,2] [] [] t200942 = true := by
  dsimp only [t200942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207753_ok,t207754_ok,t207755_ok]
  decide +kernel
def t200941 : CertTree := (.branch false t207750 [(3,t207751),(8,t207752)])
theorem t200941_ok : checkTreeNode 12 85 14 [4,8,1,0,10,6,11,7,0,3,2] [] [] t200941 = true := by
  dsimp only [t200941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207750_ok,t207751_ok,t207752_ok]
  decide +kernel
def t185008 : CertTree := (.advance 0 3 t200942)
theorem t185008_ok : checkTreeNode 12 85 13 [4,8,1,0,7,11,6,10,0,3,2] [] [] t185008 = true := by
  dsimp only [t185008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200942_ok]
  decide +kernel
def t185007 : CertTree := (.advance 0 3 t200941)
theorem t185007_ok : checkTreeNode 12 85 13 [4,8,1,0,10,6,11,7,0,3,2] [] [] t185007 = true := by
  dsimp only [t185007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200941_ok]
  decide +kernel
def t155879 : CertTree := (.conflictDup 6 8 8 11)
theorem t155879_ok : checkTreeNode 12 85 12 [4,8,1,0,7,0,6,10,11,3,2] [] [] t155879 = true := by
  decide +kernel
def t155878 : CertTree := (.advance 0 2 t185008)
theorem t155878_ok : checkTreeNode 12 85 12 [4,8,1,0,7,11,6,10,0,3,2] [] [] t155878 = true := by
  dsimp only [t155878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185008_ok]
  decide +kernel
def t155877 : CertTree := (.conflictDup 0 2 2 4)
theorem t155877_ok : checkTreeNode 12 85 12 [4,8,1,11,7,0,6,10,0,3,2] [] [] t155877 = true := by
  decide +kernel
def t155876 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155876_ok : checkTreeNode 12 85 12 [4,8,1,0,7,0,6,10,0,3,2] [11] [] t155876 = true := by
  decide +kernel
def t155875 : CertTree := (.conflictDup 4 6 8 11)
theorem t155875_ok : checkTreeNode 12 85 12 [4,8,1,0,10,6,0,7,11,3,2] [] [] t155875 = true := by
  decide +kernel
def t155874 : CertTree := (.advance 0 2 t185007)
theorem t155874_ok : checkTreeNode 12 85 12 [4,8,1,0,10,6,11,7,0,3,2] [] [] t155874 = true := by
  dsimp only [t155874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185007_ok]
  decide +kernel
def t155873 : CertTree := (.conflictDup 0 2 2 4)
theorem t155873_ok : checkTreeNode 12 85 12 [4,8,1,11,10,6,0,7,0,3,2] [] [] t155873 = true := by
  decide +kernel
def t155872 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155872_ok : checkTreeNode 12 85 12 [4,8,1,0,10,6,0,7,0,3,2] [11] [] t155872 = true := by
  decide +kernel
def t115990 : CertTree := (.conflictDup 6 8 8 10)
theorem t115990_ok : checkTreeNode 12 85 11 [4,0,1,0,9,8,6,7,10,3,2] [] [] t115990 = true := by
  decide +kernel
def t115989 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115989_ok : checkTreeNode 12 85 11 [4,0,1,10,9,8,6,7,0,3,2] [] [] t115989 = true := by
  decide +kernel
def t115988 : CertTree := (.conflictDup 0 2 5 7)
theorem t115988_ok : checkTreeNode 12 85 11 [4,10,1,0,9,8,6,7,0,3,2] [] [] t115988 = true := by
  decide +kernel
def t115987 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115987_ok : checkTreeNode 12 85 11 [4,0,1,0,9,8,6,7,0,3,2] [10] [] t115987 = true := by
  decide +kernel
def t115986 : CertTree := (.conflictDup 5 7 8 11)
theorem t115986_ok : checkTreeNode 12 85 11 [4,0,1,0,8,9,6,7,10,3,2] [] [] t115986 = true := by
  decide +kernel
def t115985 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115985_ok : checkTreeNode 12 85 11 [4,0,1,10,8,9,6,7,0,3,2] [] [] t115985 = true := by
  decide +kernel
def t115984 : CertTree := (.conflictDup 0 3 5 7)
theorem t115984_ok : checkTreeNode 12 85 11 [4,10,1,0,8,9,6,7,0,3,2] [] [] t115984 = true := by
  decide +kernel
def t115983 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115983_ok : checkTreeNode 12 85 11 [4,0,1,0,8,9,6,7,0,3,2] [10] [] t115983 = true := by
  decide +kernel
def t115982 : CertTree := (.conflictDup 5 7 8 10)
theorem t115982_ok : checkTreeNode 12 85 11 [4,0,1,0,9,7,6,8,10,3,2] [] [] t115982 = true := by
  decide +kernel
def t115981 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115981_ok : checkTreeNode 12 85 11 [4,0,1,10,9,7,6,8,0,3,2] [] [] t115981 = true := by
  decide +kernel
def t115980 : CertTree := (.conflictDup 0 2 6 8)
theorem t115980_ok : checkTreeNode 12 85 11 [4,10,1,0,9,7,6,8,0,3,2] [] [] t115980 = true := by
  decide +kernel
def t115979 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115979_ok : checkTreeNode 12 85 11 [4,0,1,0,9,7,6,8,0,3,2] [10] [] t115979 = true := by
  decide +kernel
def t115978 : CertTree := (.conflictDup 5 7 8 11)
theorem t115978_ok : checkTreeNode 12 85 11 [4,0,1,0,7,9,6,8,10,3,2] [] [] t115978 = true := by
  decide +kernel
def t115977 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115977_ok : checkTreeNode 12 85 11 [4,0,1,10,7,9,6,8,0,3,2] [] [] t115977 = true := by
  decide +kernel
def t115976 : CertTree := (.conflictDup 0 2 6 8)
theorem t115976_ok : checkTreeNode 12 85 11 [4,10,1,0,7,9,6,8,0,3,2] [] [] t115976 = true := by
  decide +kernel
def t115975 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115975_ok : checkTreeNode 12 85 11 [4,0,1,0,7,9,6,8,0,3,2] [10] [] t115975 = true := by
  decide +kernel
def t115974 : CertTree := (.conflictDup 0 3 8 10)
theorem t115974_ok : checkTreeNode 12 85 11 [4,8,1,0,7,0,6,0,10,3,2] [] [] t115974 = true := by
  decide +kernel
def t115973 : CertTree := (.branch false t155876 [(3,t155877),(5,t155878),(8,t155879)])
theorem t115973_ok : checkTreeNode 12 85 11 [4,8,1,0,7,0,6,10,0,3,2] [] [] t115973 = true := by
  dsimp only [t115973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155876_ok,t155877_ok,t155878_ok,t155879_ok]
  decide +kernel
def t115972 : CertTree := (.dual 9 [(1,p 0xba2420e2c520c2104),(2,p 0x5d12107122106)] [])
theorem t115972_ok : checkTreeNode 12 85 11 [4,8,1,0,7,10,6,0,0,3,2] [] [] t115972 = true := by
  decide +kernel
def t115971 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t115971_ok : checkTreeNode 12 85 11 [4,8,1,10,7,0,6,0,0,3,2] [] [] t115971 = true := by
  decide +kernel
def t115970 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t115970_ok : checkTreeNode 12 85 11 [4,8,1,0,7,0,6,0,0,3,2] [10] [] t115970 = true := by
  decide +kernel
def t115969 : CertTree := (.conflictDup 5 7 8 11)
theorem t115969_ok : checkTreeNode 12 85 11 [4,0,1,0,8,6,9,7,10,3,2] [] [] t115969 = true := by
  decide +kernel
def t115968 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115968_ok : checkTreeNode 12 85 11 [4,0,1,10,8,6,9,7,0,3,2] [] [] t115968 = true := by
  decide +kernel
def t115967 : CertTree := (.conflictDup 0 3 5 7)
theorem t115967_ok : checkTreeNode 12 85 11 [4,10,1,0,8,6,9,7,0,3,2] [] [] t115967 = true := by
  decide +kernel
def t115966 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115966_ok : checkTreeNode 12 85 11 [4,0,1,0,8,6,9,7,0,3,2] [10] [] t115966 = true := by
  decide +kernel
def t115965 : CertTree := (.conflictDup 0 3 8 10)
theorem t115965_ok : checkTreeNode 12 85 11 [4,8,1,0,0,6,0,7,10,3,2] [] [] t115965 = true := by
  decide +kernel
def t115964 : CertTree := (.dual 4 [(1,p 0xb4a46922106),(1,p 0x94a46922106)] [])
theorem t115964_ok : checkTreeNode 12 85 11 [4,8,1,0,0,6,10,7,0,3,2] [] [] t115964 = true := by
  decide +kernel
def t115963 : CertTree := (.branch false t155872 [(3,t155873),(6,t155874),(8,t155875)])
theorem t115963_ok : checkTreeNode 12 85 11 [4,8,1,0,10,6,0,7,0,3,2] [] [] t115963 = true := by
  dsimp only [t115963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155872_ok,t155873_ok,t155874_ok,t155875_ok]
  decide +kernel
def t115962 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t115962_ok : checkTreeNode 12 85 11 [4,8,1,10,0,6,0,7,0,3,2] [] [] t115962 = true := by
  decide +kernel
def t115961 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t115961_ok : checkTreeNode 12 85 11 [4,8,1,0,0,6,0,7,0,3,2] [10] [] t115961 = true := by
  decide +kernel
def t115960 : CertTree := (.conflictDup 5 7 8 10)
theorem t115960_ok : checkTreeNode 12 85 11 [4,0,1,0,8,6,7,9,10,3,2] [] [] t115960 = true := by
  decide +kernel
def t115959 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t115959_ok : checkTreeNode 12 85 11 [4,0,1,10,8,6,7,9,0,3,2] [] [] t115959 = true := by
  decide +kernel
def t115958 : CertTree := (.conflictDup 0 2 4 6)
theorem t115958_ok : checkTreeNode 12 85 11 [4,10,1,0,8,6,7,9,0,3,2] [] [] t115958 = true := by
  decide +kernel
def t115957 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115957_ok : checkTreeNode 12 85 11 [4,0,1,0,8,6,7,9,0,3,2] [10] [] t115957 = true := by
  decide +kernel
def t115956 : CertTree := (.conflictDup 5 7 8 11)
theorem t115956_ok : checkTreeNode 12 85 11 [4,0,1,0,7,6,9,8,10,3,2] [] [] t115956 = true := by
  decide +kernel
def t115955 : CertTree := (.conflictDup 3 5 6 8)
theorem t115955_ok : checkTreeNode 12 85 11 [4,0,1,10,7,6,9,8,0,3,2] [] [] t115955 = true := by
  decide +kernel
def t115954 : CertTree := (.conflictDup 0 3 5 7)
theorem t115954_ok : checkTreeNode 12 85 11 [4,10,1,0,7,6,9,8,0,3,2] [] [] t115954 = true := by
  decide +kernel
def t115953 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115953_ok : checkTreeNode 12 85 11 [4,0,1,0,7,6,9,8,0,3,2] [10] [] t115953 = true := by
  decide +kernel
def t115952 : CertTree := (.conflictDup 4 6 8 10)
theorem t115952_ok : checkTreeNode 12 85 11 [4,0,1,0,7,6,8,9,10,3,2] [] [] t115952 = true := by
  decide +kernel
def t115951 : CertTree := (.conflictDup 3 5 6 8)
theorem t115951_ok : checkTreeNode 12 85 11 [4,0,1,10,7,6,8,9,0,3,2] [] [] t115951 = true := by
  decide +kernel
def t115950 : CertTree := (.conflictDup 0 2 5 7)
theorem t115950_ok : checkTreeNode 12 85 11 [4,10,1,0,7,6,8,9,0,3,2] [] [] t115950 = true := by
  decide +kernel
def t115949 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115949_ok : checkTreeNode 12 85 11 [4,0,1,0,7,6,8,9,0,3,2] [10] [] t115949 = true := by
  decide +kernel
def t76852 : CertTree := (.conflictDup 5 7 8 11)
theorem t76852_ok : checkTreeNode 12 85 10 [4,0,1,0,0,8,6,7,9,3,2] [] [] t76852 = true := by
  decide +kernel
def t76851 : CertTree := (.branch false t115987 [(1,t115988),(3,t115989),(8,t115990)])
theorem t76851_ok : checkTreeNode 12 85 10 [4,0,1,0,9,8,6,7,0,3,2] [] [] t76851 = true := by
  dsimp only [t76851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115987_ok,t115988_ok,t115989_ok,t115990_ok]
  decide +kernel
def t76850 : CertTree := (.dual 40 [(3,p 0x5cb4a05a4e2d262239481ca3162882),(4,p 0x4a5214a50e1882)] [])
theorem t76850_ok : checkTreeNode 12 85 10 [4,0,1,9,0,8,6,7,0,3,2] [] [] t76850 = true := by
  decide +kernel
def t76849 : CertTree := (.conflictDup 0 2 6 8)
theorem t76849_ok : checkTreeNode 12 85 10 [4,9,1,0,0,8,6,7,0,3,2] [] [] t76849 = true := by
  decide +kernel
def t76848 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76848_ok : checkTreeNode 12 85 10 [4,0,1,0,0,8,6,7,0,3,2] [9] [] t76848 = true := by
  decide +kernel
def t76847 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76847_ok : checkTreeNode 12 85 10 [4,0,1,0,8,0,6,7,9,3,2] [] [] t76847 = true := by
  decide +kernel
def t76846 : CertTree := (.branch false t115983 [(1,t115984),(3,t115985),(8,t115986)])
theorem t76846_ok : checkTreeNode 12 85 10 [4,0,1,0,8,9,6,7,0,3,2] [] [] t76846 = true := by
  dsimp only [t76846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115983_ok,t115984_ok,t115985_ok,t115986_ok]
  decide +kernel
def t76845 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76845_ok : checkTreeNode 12 85 10 [4,0,1,9,8,0,6,7,0,3,2] [] [] t76845 = true := by
  decide +kernel
def t76844 : CertTree := (.conflictDup 0 2 6 8)
theorem t76844_ok : checkTreeNode 12 85 10 [4,9,1,0,8,0,6,7,0,3,2] [] [] t76844 = true := by
  decide +kernel
def t76843 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76843_ok : checkTreeNode 12 85 10 [4,0,1,0,8,0,6,7,0,3,2] [9] [] t76843 = true := by
  decide +kernel
def t76842 : CertTree := (.conflictDup 6 8 8 11)
theorem t76842_ok : checkTreeNode 12 85 10 [4,0,1,0,0,7,6,8,9,3,2] [] [] t76842 = true := by
  decide +kernel
def t76841 : CertTree := (.branch false t115979 [(1,t115980),(3,t115981),(8,t115982)])
theorem t76841_ok : checkTreeNode 12 85 10 [4,0,1,0,9,7,6,8,0,3,2] [] [] t76841 = true := by
  dsimp only [t76841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115979_ok,t115980_ok,t115981_ok,t115982_ok]
  decide +kernel
def t76840 : CertTree := (.dual 40 [(3,p 0x5cb4a05a4e2d262239481ca3162882),(4,p 0x4a5214a50e1882)] [])
theorem t76840_ok : checkTreeNode 12 85 10 [4,0,1,9,0,7,6,8,0,3,2] [] [] t76840 = true := by
  decide +kernel
def t76839 : CertTree := (.conflictDup 0 3 6 8)
theorem t76839_ok : checkTreeNode 12 85 10 [4,9,1,0,0,7,6,8,0,3,2] [] [] t76839 = true := by
  decide +kernel
def t76838 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76838_ok : checkTreeNode 12 85 10 [4,0,1,0,0,7,6,8,0,3,2] [9] [] t76838 = true := by
  decide +kernel
def t76837 : CertTree := (.dual 10000 [(312,p 0x2e5a0e2d0612828f1c83162882),(1251,p 0x990838b14830e1882),(625,p 0x990838910830e1882)] [])
theorem t76837_ok : checkTreeNode 12 85 10 [4,0,1,0,8,7,6,0,9,3,2] [] [] t76837 = true := by
  decide +kernel
def t76836 : CertTree := (.conflictDup 4 6 6 8)
theorem t76836_ok : checkTreeNode 12 85 10 [4,0,1,0,8,7,6,9,0,3,2] [] [] t76836 = true := by
  decide +kernel
def t76835 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76835_ok : checkTreeNode 12 85 10 [4,0,1,9,8,7,6,0,0,3,2] [] [] t76835 = true := by
  decide +kernel
def t76834 : CertTree := (.conflictDup 0 2 5 7)
theorem t76834_ok : checkTreeNode 12 85 10 [4,9,1,0,8,7,6,0,0,3,2] [] [] t76834 = true := by
  decide +kernel
def t76833 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76833_ok : checkTreeNode 12 85 10 [4,0,1,0,8,7,6,0,0,3,2] [9] [] t76833 = true := by
  decide +kernel
def t76832 : CertTree := (.conflictDup 6 8 8 11)
theorem t76832_ok : checkTreeNode 12 85 10 [4,0,1,0,7,0,6,8,9,3,2] [] [] t76832 = true := by
  decide +kernel
def t76831 : CertTree := (.branch false t115975 [(1,t115976),(3,t115977),(8,t115978)])
theorem t76831_ok : checkTreeNode 12 85 10 [4,0,1,0,7,9,6,8,0,3,2] [] [] t76831 = true := by
  dsimp only [t76831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115975_ok,t115976_ok,t115977_ok,t115978_ok]
  decide +kernel
def t76830 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76830_ok : checkTreeNode 12 85 10 [4,0,1,9,7,0,6,8,0,3,2] [] [] t76830 = true := by
  decide +kernel
def t76829 : CertTree := (.conflictDup 0 3 6 8)
theorem t76829_ok : checkTreeNode 12 85 10 [4,9,1,0,7,0,6,8,0,3,2] [] [] t76829 = true := by
  decide +kernel
def t76828 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76828_ok : checkTreeNode 12 85 10 [4,0,1,0,7,0,6,8,0,3,2] [9] [] t76828 = true := by
  decide +kernel
def t76827 : CertTree := (.conflictDup 5 7 8 11)
theorem t76827_ok : checkTreeNode 12 85 10 [4,0,1,0,7,8,6,0,9,3,2] [] [] t76827 = true := by
  decide +kernel
def t76826 : CertTree := (.conflictDup 4 6 6 8)
theorem t76826_ok : checkTreeNode 12 85 10 [4,0,1,0,7,8,6,9,0,3,2] [] [] t76826 = true := by
  decide +kernel
def t76825 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76825_ok : checkTreeNode 12 85 10 [4,0,1,9,7,8,6,0,0,3,2] [] [] t76825 = true := by
  decide +kernel
def t76824 : CertTree := (.conflictDup 0 3 5 7)
theorem t76824_ok : checkTreeNode 12 85 10 [4,9,1,0,7,8,6,0,0,3,2] [] [] t76824 = true := by
  decide +kernel
def t76823 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76823_ok : checkTreeNode 12 85 10 [4,0,1,0,7,8,6,0,0,3,2] [9] [] t76823 = true := by
  decide +kernel
def t76822 : CertTree := (.branch false t115970 [(3,t115971),(5,t115972),(7,t115973),(8,t115974)])
theorem t76822_ok : checkTreeNode 12 85 10 [4,8,1,0,7,0,6,0,0,3,2] [] [] t76822 = true := by
  dsimp only [t76822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115970_ok,t115971_ok,t115972_ok,t115973_ok,t115974_ok]
  decide +kernel
def t76821 : CertTree := (.conflictDup 5 7 8 11)
theorem t76821_ok : checkTreeNode 12 85 10 [4,0,1,0,0,6,8,7,9,3,2] [] [] t76821 = true := by
  decide +kernel
def t76820 : CertTree := (.conflictDup 4 6 6 8)
theorem t76820_ok : checkTreeNode 12 85 10 [4,0,1,0,9,6,8,7,0,3,2] [] [] t76820 = true := by
  decide +kernel
def t76819 : CertTree := (.dual 5001 [(682,p 0x2e5a5025271e314818a3122082),(227,p 0x4a5214a50e1882)] [])
theorem t76819_ok : checkTreeNode 12 85 10 [4,0,1,9,0,6,8,7,0,3,2] [] [] t76819 = true := by
  decide +kernel
def t76818 : CertTree := (.conflictDup 0 3 5 7)
theorem t76818_ok : checkTreeNode 12 85 10 [4,9,1,0,0,6,8,7,0,3,2] [] [] t76818 = true := by
  decide +kernel
def t76817 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76817_ok : checkTreeNode 12 85 10 [4,0,1,0,0,6,8,7,0,3,2] [9] [] t76817 = true := by
  decide +kernel
def t76816 : CertTree := (.conflictDup 4 6 8 11)
theorem t76816_ok : checkTreeNode 12 85 10 [4,0,1,0,8,6,0,7,9,3,2] [] [] t76816 = true := by
  decide +kernel
def t76815 : CertTree := (.branch false t115966 [(1,t115967),(3,t115968),(8,t115969)])
theorem t76815_ok : checkTreeNode 12 85 10 [4,0,1,0,8,6,9,7,0,3,2] [] [] t76815 = true := by
  dsimp only [t76815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115966_ok,t115967_ok,t115968_ok,t115969_ok]
  decide +kernel
def t76814 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76814_ok : checkTreeNode 12 85 10 [4,0,1,9,8,6,0,7,0,3,2] [] [] t76814 = true := by
  decide +kernel
def t76813 : CertTree := (.conflictDup 0 3 4 6)
theorem t76813_ok : checkTreeNode 12 85 10 [4,9,1,0,8,6,0,7,0,3,2] [] [] t76813 = true := by
  decide +kernel
def t76812 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76812_ok : checkTreeNode 12 85 10 [4,0,1,0,8,6,0,7,0,3,2] [9] [] t76812 = true := by
  decide +kernel
def t76811 : CertTree := (.branch false t115961 [(3,t115962),(4,t115963),(6,t115964),(8,t115965)])
theorem t76811_ok : checkTreeNode 12 85 10 [4,8,1,0,0,6,0,7,0,3,2] [] [] t76811 = true := by
  dsimp only [t76811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115961_ok,t115962_ok,t115963_ok,t115964_ok,t115965_ok]
  decide +kernel
def t76810 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t76810_ok : checkTreeNode 12 85 10 [4,0,1,0,0,6,7,8,9,3,2] [] [] t76810 = true := by
  decide +kernel
def t76809 : CertTree := (.conflictDup 4 6 6 8)
theorem t76809_ok : checkTreeNode 12 85 10 [4,0,1,0,9,6,7,8,0,3,2] [] [] t76809 = true := by
  decide +kernel
def t76808 : CertTree := (.dual 40 [(3,p 0x5cb4a05a4e2d262239481ca3162882),(4,p 0x4a5214a50e1882)] [])
theorem t76808_ok : checkTreeNode 12 85 10 [4,0,1,9,0,6,7,8,0,3,2] [] [] t76808 = true := by
  decide +kernel
def t76807 : CertTree := (.conflictDup 0 2 5 7)
theorem t76807_ok : checkTreeNode 12 85 10 [4,9,1,0,0,6,7,8,0,3,2] [] [] t76807 = true := by
  decide +kernel
def t76806 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t76806_ok : checkTreeNode 12 85 10 [4,0,1,0,0,6,7,8,0,3,2] [9] [] t76806 = true := by
  decide +kernel
def t76805 : CertTree := (.conflictDup 4 6 8 11)
theorem t76805_ok : checkTreeNode 12 85 10 [4,0,1,0,8,6,7,0,9,3,2] [] [] t76805 = true := by
  decide +kernel
def t76804 : CertTree := (.branch false t115957 [(1,t115958),(3,t115959),(8,t115960)])
theorem t76804_ok : checkTreeNode 12 85 10 [4,0,1,0,8,6,7,9,0,3,2] [] [] t76804 = true := by
  dsimp only [t76804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115957_ok,t115958_ok,t115959_ok,t115960_ok]
  decide +kernel
def t76803 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76803_ok : checkTreeNode 12 85 10 [4,0,1,9,8,6,7,0,0,3,2] [] [] t76803 = true := by
  decide +kernel
def t76802 : CertTree := (.conflictDup 0 2 5 7)
theorem t76802_ok : checkTreeNode 12 85 10 [4,9,1,0,8,6,7,0,0,3,2] [] [] t76802 = true := by
  decide +kernel
def t76801 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76801_ok : checkTreeNode 12 85 10 [4,0,1,0,8,6,7,0,0,3,2] [9] [] t76801 = true := by
  decide +kernel
def t76800 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76800_ok : checkTreeNode 12 85 10 [4,0,1,0,7,6,0,8,9,3,2] [] [] t76800 = true := by
  decide +kernel
def t76799 : CertTree := (.branch false t115953 [(1,t115954),(3,t115955),(8,t115956)])
theorem t76799_ok : checkTreeNode 12 85 10 [4,0,1,0,7,6,9,8,0,3,2] [] [] t76799 = true := by
  dsimp only [t76799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115953_ok,t115954_ok,t115955_ok,t115956_ok]
  decide +kernel
def t76798 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76798_ok : checkTreeNode 12 85 10 [4,0,1,9,7,6,0,8,0,3,2] [] [] t76798 = true := by
  decide +kernel
def t76797 : CertTree := (.conflictDup 0 2 4 6)
theorem t76797_ok : checkTreeNode 12 85 10 [4,9,1,0,7,6,0,8,0,3,2] [] [] t76797 = true := by
  decide +kernel
def t76796 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76796_ok : checkTreeNode 12 85 10 [4,0,1,0,7,6,0,8,0,3,2] [9] [] t76796 = true := by
  decide +kernel
def t76795 : CertTree := (.conflictDup 5 7 8 11)
theorem t76795_ok : checkTreeNode 12 85 10 [4,0,1,0,7,6,8,0,9,3,2] [] [] t76795 = true := by
  decide +kernel
def t76794 : CertTree := (.branch false t115949 [(1,t115950),(3,t115951),(8,t115952)])
theorem t76794_ok : checkTreeNode 12 85 10 [4,0,1,0,7,6,8,9,0,3,2] [] [] t76794 = true := by
  dsimp only [t76794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115949_ok,t115950_ok,t115951_ok,t115952_ok]
  decide +kernel
def t76793 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t76793_ok : checkTreeNode 12 85 10 [4,0,1,9,7,6,8,0,0,3,2] [] [] t76793 = true := by
  decide +kernel
def t76792 : CertTree := (.conflictDup 0 3 5 7)
theorem t76792_ok : checkTreeNode 12 85 10 [4,9,1,0,7,6,8,0,0,3,2] [] [] t76792 = true := by
  decide +kernel
def t76791 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76791_ok : checkTreeNode 12 85 10 [4,0,1,0,7,6,8,0,0,3,2] [9] [] t76791 = true := by
  decide +kernel
def t41562 : CertTree := (.conflictDup 6 8 8 11)
theorem t41562_ok : checkTreeNode 12 85 9 [4,0,1,0,0,0,6,7,8,3,2] [] [] t41562 = true := by
  decide +kernel
def t41561 : CertTree := (.branch false t76848 [(1,t76849),(3,t76850),(4,t76851),(8,t76852)])
theorem t41561_ok : checkTreeNode 12 85 9 [4,0,1,0,0,8,6,7,0,3,2] [] [] t41561 = true := by
  dsimp only [t41561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76848_ok,t76849_ok,t76850_ok,t76851_ok,t76852_ok]
  decide +kernel
def t41560 : CertTree := (.branch false t76843 [(1,t76844),(3,t76845),(5,t76846),(8,t76847)])
theorem t41560_ok : checkTreeNode 12 85 9 [4,0,1,0,8,0,6,7,0,3,2] [] [] t41560 = true := by
  dsimp only [t41560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76843_ok,t76844_ok,t76845_ok,t76846_ok,t76847_ok]
  decide +kernel
def t41559 : CertTree := (.dual 50 [(2,p 0xb96940b49c9a239481ca3162882),(5,p 0xb94940949c89e294814a3122082),(1,p 0xf14a50e1882)] [])
theorem t41559_ok : checkTreeNode 12 85 9 [4,0,1,8,0,0,6,7,0,3,2] [] [] t41559 = true := by
  decide +kernel
def t41558 : CertTree := (.conflictDup 0 3 6 8)
theorem t41558_ok : checkTreeNode 12 85 9 [4,8,1,0,0,0,6,7,0,3,2] [] [] t41558 = true := by
  decide +kernel
def t41557 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t41557_ok : checkTreeNode 12 85 9 [4,0,1,0,0,0,6,7,0,3,2] [8] [] t41557 = true := by
  decide +kernel
def t41556 : CertTree := (.conflictDup 5 7 8 11)
theorem t41556_ok : checkTreeNode 12 85 9 [4,0,1,0,0,7,6,0,8,3,2] [] [] t41556 = true := by
  decide +kernel
def t41555 : CertTree := (.branch false t76838 [(1,t76839),(3,t76840),(4,t76841),(8,t76842)])
theorem t41555_ok : checkTreeNode 12 85 9 [4,0,1,0,0,7,6,8,0,3,2] [] [] t41555 = true := by
  dsimp only [t41555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76838_ok,t76839_ok,t76840_ok,t76841_ok,t76842_ok]
  decide +kernel
def t41554 : CertTree := (.branch false t76833 [(1,t76834),(3,t76835),(7,t76836),(8,t76837)])
theorem t41554_ok : checkTreeNode 12 85 9 [4,0,1,0,8,7,6,0,0,3,2] [] [] t41554 = true := by
  dsimp only [t41554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76833_ok,t76834_ok,t76835_ok,t76836_ok,t76837_ok]
  decide +kernel
def t41553 : CertTree := (.dual 10002 [(1111,p 0xbae4a0e21061e314818a3122082),(556,p 0xba6420e21061a294814a3122082)] [])
theorem t41553_ok : checkTreeNode 12 85 9 [4,0,1,8,0,7,6,0,0,3,2] [] [] t41553 = true := by
  decide +kernel
def t41552 : CertTree := (.conflictDup 0 3 5 7)
theorem t41552_ok : checkTreeNode 12 85 9 [4,8,1,0,0,7,6,0,0,3,2] [] [] t41552 = true := by
  decide +kernel
def t41551 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t41551_ok : checkTreeNode 12 85 9 [4,0,1,0,0,7,6,0,0,3,2] [8] [] t41551 = true := by
  decide +kernel
def t41550 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41550_ok : checkTreeNode 12 85 9 [4,0,1,0,7,0,6,0,8,3,2] [] [] t41550 = true := by
  decide +kernel
def t41549 : CertTree := (.branch false t76828 [(1,t76829),(3,t76830),(5,t76831),(8,t76832)])
theorem t41549_ok : checkTreeNode 12 85 9 [4,0,1,0,7,0,6,8,0,3,2] [] [] t41549 = true := by
  dsimp only [t41549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76828_ok,t76829_ok,t76830_ok,t76831_ok,t76832_ok]
  decide +kernel
def t41548 : CertTree := (.branch false t76823 [(1,t76824),(3,t76825),(7,t76826),(8,t76827)])
theorem t41548_ok : checkTreeNode 12 85 9 [4,0,1,0,7,8,6,0,0,3,2] [] [] t41548 = true := by
  dsimp only [t41548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76823_ok,t76824_ok,t76825_ok,t76826_ok,t76827_ok]
  decide +kernel
def t41547 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41547_ok : checkTreeNode 12 85 9 [4,0,1,8,7,0,6,0,0,3,2] [] [] t41547 = true := by
  decide +kernel
def t41546 : CertTree := (.advance 1 3 t76822)
theorem t41546_ok : checkTreeNode 12 85 9 [4,8,1,0,7,0,6,0,0,3,2] [] [] t41546 = true := by
  dsimp only [t41546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76822_ok]
  decide +kernel
def t41545 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41545_ok : checkTreeNode 12 85 9 [4,0,1,0,7,0,6,0,0,3,2] [8] [] t41545 = true := by
  decide +kernel
def t41544 : CertTree := (.dual 10002 [(311,p 0x2e49cc44f1883162882),(75,p 0x2a41cc3cd1483122082),(634,p 0x2641cc3cd1483122082),(112,p 0x2639cc3cb1483122082),(74,p 0x2639cc3cb14830e1882),(249,p 0x1e39cc3c910830e1882),(75,p 0x1e39cc34910830e1882),(174,p 0x1e39cc18a50e1882),(75,p 0x39ce18a50e1882)] [])
theorem t41544_ok : checkTreeNode 12 85 9 [4,0,1,0,0,6,0,7,8,3,2] [] [] t41544 = true := by
  decide +kernel
def t41543 : CertTree := (.branch false t76817 [(1,t76818),(3,t76819),(4,t76820),(8,t76821)])
theorem t41543_ok : checkTreeNode 12 85 9 [4,0,1,0,0,6,8,7,0,3,2] [] [] t41543 = true := by
  dsimp only [t41543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76817_ok,t76818_ok,t76819_ok,t76820_ok,t76821_ok]
  decide +kernel
def t41542 : CertTree := (.branch false t76812 [(1,t76813),(3,t76814),(6,t76815),(8,t76816)])
theorem t41542_ok : checkTreeNode 12 85 9 [4,0,1,0,8,6,0,7,0,3,2] [] [] t41542 = true := by
  dsimp only [t41542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76812_ok,t76813_ok,t76814_ok,t76815_ok,t76816_ok]
  decide +kernel
def t41541 : CertTree := (.dual 10003 [(70,p 0xb9694172ce622414820a31e3082),(210,p 0xb96941320e61e314818a3122082),(979,p 0xb96941320e61e314814a3122082),(210,p 0xb92941120e61e314814a3122082),(209,p 0x2239cc14a50e1882)] [])
theorem t41541_ok : checkTreeNode 12 85 9 [4,0,1,8,0,6,0,7,0,3,2] [] [] t41541 = true := by
  decide +kernel
def t41540 : CertTree := (.advance 1 3 t76811)
theorem t41540_ok : checkTreeNode 12 85 9 [4,8,1,0,0,6,0,7,0,3,2] [] [] t41540 = true := by
  dsimp only [t41540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76811_ok]
  decide +kernel
def t41539 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t41539_ok : checkTreeNode 12 85 9 [4,0,1,0,0,6,0,7,0,3,2] [8] [] t41539 = true := by
  decide +kernel
def t41538 : CertTree := (.conflictDup 5 7 8 11)
theorem t41538_ok : checkTreeNode 12 85 9 [4,0,1,0,0,6,7,0,8,3,2] [] [] t41538 = true := by
  decide +kernel
def t41537 : CertTree := (.branch false t76806 [(1,t76807),(3,t76808),(4,t76809),(8,t76810)])
theorem t41537_ok : checkTreeNode 12 85 9 [4,0,1,0,0,6,7,8,0,3,2] [] [] t41537 = true := by
  dsimp only [t41537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76806_ok,t76807_ok,t76808_ok,t76809_ok,t76810_ok]
  decide +kernel
def t41536 : CertTree := (.branch false t76801 [(1,t76802),(3,t76803),(7,t76804),(8,t76805)])
theorem t41536_ok : checkTreeNode 12 85 9 [4,0,1,0,8,6,7,0,0,3,2] [] [] t41536 = true := by
  dsimp only [t41536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76801_ok,t76802_ok,t76803_ok,t76804_ok,t76805_ok]
  decide +kernel
def t41535 : CertTree := (.dual 10002 [(1111,p 0xbae4a0e21061e314818a3122082),(556,p 0xba6420e21061a294814a3122082)] [])
theorem t41535_ok : checkTreeNode 12 85 9 [4,0,1,8,0,6,7,0,0,3,2] [] [] t41535 = true := by
  decide +kernel
def t41534 : CertTree := (.conflictDup 0 3 5 7)
theorem t41534_ok : checkTreeNode 12 85 9 [4,8,1,0,0,6,7,0,0,3,2] [] [] t41534 = true := by
  decide +kernel
def t41533 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t41533_ok : checkTreeNode 12 85 9 [4,0,1,0,0,6,7,0,0,3,2] [8] [] t41533 = true := by
  decide +kernel
def t41532 : CertTree := (.conflictDup 4 6 8 11)
theorem t41532_ok : checkTreeNode 12 85 9 [4,0,1,0,7,6,0,0,8,3,2] [] [] t41532 = true := by
  decide +kernel
def t41531 : CertTree := (.branch false t76796 [(1,t76797),(3,t76798),(6,t76799),(8,t76800)])
theorem t41531_ok : checkTreeNode 12 85 9 [4,0,1,0,7,6,0,8,0,3,2] [] [] t41531 = true := by
  dsimp only [t41531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76796_ok,t76797_ok,t76798_ok,t76799_ok,t76800_ok]
  decide +kernel
def t41530 : CertTree := (.branch false t76791 [(1,t76792),(3,t76793),(7,t76794),(8,t76795)])
theorem t41530_ok : checkTreeNode 12 85 9 [4,0,1,0,7,6,8,0,0,3,2] [] [] t41530 = true := by
  dsimp only [t41530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76791_ok,t76792_ok,t76793_ok,t76794_ok,t76795_ok]
  decide +kernel
def t41529 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41529_ok : checkTreeNode 12 85 9 [4,0,1,8,7,6,0,0,0,3,2] [] [] t41529 = true := by
  decide +kernel
def t41528 : CertTree := (.conflictDup 0 3 4 6)
theorem t41528_ok : checkTreeNode 12 85 9 [4,8,1,0,7,6,0,0,0,3,2] [] [] t41528 = true := by
  decide +kernel
def t41527 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41527_ok : checkTreeNode 12 85 9 [4,0,1,0,7,6,0,0,0,3,2] [8] [] t41527 = true := by
  decide +kernel
def t20533 : CertTree := (.dual 10001 [(714,p 0xb9683913cd1883122082),(715,p 0xa90838f3cb14830e1882),(714,p 0x10840f34910830e1882)] [])
theorem t20533_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,6,0,7,3,2] [] [] t20533 = true := by
  decide +kernel
def t20532 : CertTree := (.branch false t41557 [(1,t41558),(3,t41559),(4,t41560),(5,t41561),(8,t41562)])
theorem t20532_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,6,7,0,3,2] [] [] t20532 = true := by
  dsimp only [t20532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41557_ok,t41558_ok,t41559_ok,t41560_ok,t41561_ok,t41562_ok]
  decide +kernel
def t20531 : CertTree := (.branch false t41551 [(1,t41552),(3,t41553),(4,t41554),(7,t41555),(8,t41556)])
theorem t20531_ok : checkTreeNode 12 85 8 [4,0,1,0,0,7,6,0,0,3,2] [] [] t20531 = true := by
  dsimp only [t20531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41551_ok,t41552_ok,t41553_ok,t41554_ok,t41555_ok,t41556_ok]
  decide +kernel
def t20530 : CertTree := (.branch false t41545 [(1,t41546),(3,t41547),(5,t41548),(7,t41549),(8,t41550)])
theorem t20530_ok : checkTreeNode 12 85 8 [4,0,1,0,7,0,6,0,0,3,2] [] [] t20530 = true := by
  dsimp only [t20530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41545_ok,t41546_ok,t41547_ok,t41548_ok,t41549_ok,t41550_ok]
  decide +kernel
def t20529 : CertTree := (.dual 10002 [(833,p 0x175c941c89e314818a3122082),(417,p 0x175c941c89e314814a3122082),(417,p 0x1744841c89a294814a3122082)] [])
theorem t20529_ok : checkTreeNode 12 85 8 [4,0,1,7,0,0,6,0,0,3,2] [] [] t20529 = true := by
  decide +kernel
def t20528 : CertTree := (.dual 20 [(1,p 0x174c841c79e58a41842082102),(4,p 0x5d121071e6922106),(2,p 0x55121071a5922106),(2,p 0x84206962108),(3,p 0x8420294a)] [])
theorem t20528_ok : checkTreeNode 12 85 8 [4,7,1,0,0,0,6,0,0,3,2] [] [] t20528 = true := by
  decide +kernel
def t20527 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t20527_ok : checkTreeNode 12 85 8 [4,0,1,0,0,0,6,0,0,3,2] [7] [] t20527 = true := by
  decide +kernel
def t20526 : CertTree := (.dual 10000 [(294,p 0xbae59cc44f1c83162882),(588,p 0xba641cc3cd1883121882),(883,p 0x99e39cc34910830e1882),(294,p 0x89e39cc34910830e1882)] [])
theorem t20526_ok : checkTreeNode 12 85 8 [4,0,1,0,0,6,0,0,7,3,2] [] [] t20526 = true := by
  decide +kernel
def t20525 : CertTree := (.branch false t41539 [(1,t41540),(3,t41541),(4,t41542),(6,t41543),(8,t41544)])
theorem t20525_ok : checkTreeNode 12 85 8 [4,0,1,0,0,6,0,7,0,3,2] [] [] t20525 = true := by
  dsimp only [t20525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41539_ok,t41540_ok,t41541_ok,t41542_ok,t41543_ok,t41544_ok]
  decide +kernel
def t20524 : CertTree := (.branch false t41533 [(1,t41534),(3,t41535),(4,t41536),(7,t41537),(8,t41538)])
theorem t20524_ok : checkTreeNode 12 85 8 [4,0,1,0,0,6,7,0,0,3,2] [] [] t20524 = true := by
  dsimp only [t20524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41533_ok,t41534_ok,t41535_ok,t41536_ok,t41537_ok,t41538_ok]
  decide +kernel
def t20523 : CertTree := (.branch false t41527 [(1,t41528),(3,t41529),(6,t41530),(7,t41531),(8,t41532)])
theorem t20523_ok : checkTreeNode 12 85 8 [4,0,1,0,7,6,0,0,0,3,2] [] [] t20523 = true := by
  dsimp only [t20523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41527_ok,t41528_ok,t41529_ok,t41530_ok,t41531_ok,t41532_ok]
  decide +kernel
def t20522 : CertTree := (.dual 10001 [(60,p 0x175d320e61e39481ca3162882),(181,p 0x175d320e61e39481ca3122082),(964,p 0x175d320e61e314814a3122082),(60,p 0x1755320e61e314814a3122082),(181,p 0x174d120e61e314814a3122082),(120,p 0xba288e730d14a4122082),(121,p 0x268a239cc14a50e1882)] [])
theorem t20522_ok : checkTreeNode 12 85 8 [4,0,1,7,0,6,0,0,0,3,2] [] [] t20522 = true := by
  decide +kernel
def t20521 : CertTree := (.dual 10000 [(3333,p 0x5d13c73986922106),(3334,p 0x111ce7162108)] [])
theorem t20521_ok : checkTreeNode 12 85 8 [4,7,1,0,0,6,0,0,0,3,2] [] [] t20521 = true := by
  decide +kernel
def t20520 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t20520_ok : checkTreeNode 12 85 8 [4,0,1,0,0,6,0,0,0,3,2] [7] [] t20520 = true := by
  decide +kernel
def t9524 : CertTree := (.branch false t20527 [(1,t20528),(3,t20529),(4,t20530),(5,t20531),(7,t20532),(8,t20533)])
theorem t9524_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,6,0,0,3,2] [] [] t9524 = true := by
  dsimp only [t9524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20527_ok,t20528_ok,t20529_ok,t20530_ok,t20531_ok,t20532_ok,t20533_ok]
  decide +kernel
def t9523 : CertTree := (.branch false t20520 [(1,t20521),(3,t20522),(4,t20523),(6,t20524),(7,t20525),(8,t20526)])
theorem t9523_ok : checkTreeNode 12 85 7 [4,0,1,0,0,6,0,0,0,3,2] [] [] t9523 = true := by
  dsimp only [t9523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20520_ok,t20521_ok,t20522_ok,t20523_ok,t20524_ok,t20525_ok,t20526_ok]
  decide +kernel
end Pure12L85
