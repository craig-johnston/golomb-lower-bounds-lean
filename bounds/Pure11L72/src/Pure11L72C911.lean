import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225340 : CertTree := (.conflictDup 2 5 7 10)
theorem t225340_ok : checkTreeNode 11 72 15 [2,3,14,10,1,6,9,13,8,4] [] [] t225340 = true := by
  decide +kernel
def t225339 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225339_ok : checkTreeNode 11 72 15 [2,3,0,10,1,6,9,13,8,4] [14] [] t225339 = true := by
  decide +kernel
def t225338 : CertTree := (.conflictDup 2 5 6 8)
theorem t225338_ok : checkTreeNode 11 72 15 [2,3,14,9,1,6,11,13,8,4] [] [] t225338 = true := by
  decide +kernel
def t225337 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225337_ok : checkTreeNode 11 72 15 [2,3,0,9,1,6,11,13,8,4] [14] [] t225337 = true := by
  decide +kernel
def t219251 : CertTree := (.branch false t225339 [(2,t225340)])
theorem t219251_ok : checkTreeNode 11 72 14 [2,3,0,10,1,6,9,13,8,4] [] [] t219251 = true := by
  dsimp only [t219251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225339_ok,t225340_ok]
  decide +kernel
def t219250 : CertTree := (.conflictDup 1 3 4 7)
theorem t219250_ok : checkTreeNode 11 72 14 [2,3,13,10,1,6,9,0,8,4] [] [] t219250 = true := by
  decide +kernel
def t219249 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219249_ok : checkTreeNode 11 72 14 [2,3,0,10,1,6,9,0,8,4] [13] [] t219249 = true := by
  decide +kernel
def t219248 : CertTree := (.conflictDup 5 7 7 9)
theorem t219248_ok : checkTreeNode 11 72 14 [2,3,0,9,1,6,13,11,8,4] [] [] t219248 = true := by
  decide +kernel
def t219247 : CertTree := (.conflictDup 2 5 7 10)
theorem t219247_ok : checkTreeNode 11 72 14 [2,3,13,9,1,6,0,11,8,4] [] [] t219247 = true := by
  decide +kernel
def t219246 : CertTree := (.dual 1 [] [])
theorem t219246_ok : checkTreeNode 11 72 14 [2,3,0,9,1,6,0,11,8,4] [13] [] t219246 = true := by
  decide +kernel
def t219245 : CertTree := (.branch false t225337 [(2,t225338)])
theorem t219245_ok : checkTreeNode 11 72 14 [2,3,0,9,1,6,11,13,8,4] [] [] t219245 = true := by
  dsimp only [t219245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225337_ok,t225338_ok]
  decide +kernel
def t219244 : CertTree := (.conflictDup 0 3 4 7)
theorem t219244_ok : checkTreeNode 11 72 14 [2,3,13,9,1,6,11,0,8,4] [] [] t219244 = true := by
  decide +kernel
def t219243 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t219243_ok : checkTreeNode 11 72 14 [2,3,0,9,1,6,11,0,8,4] [13] [] t219243 = true := by
  decide +kernel
def t219242 : CertTree := (.conflictDup 2 5 7 10)
theorem t219242_ok : checkTreeNode 11 72 14 [2,3,9,13,1,6,10,8,11,4] [] [] t219242 = true := by
  decide +kernel
def t219241 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t219241_ok : checkTreeNode 11 72 14 [2,3,9,0,1,6,10,8,11,4] [13] [] t219241 = true := by
  decide +kernel
def t205830 : CertTree := (.conflictDup 4 7 7 10)
theorem t205830_ok : checkTreeNode 11 72 13 [2,3,0,9,1,12,6,8,7,4] [] [] t205830 = true := by
  decide +kernel
def t205829 : CertTree := (.conflictDup 1 3 7 9)
theorem t205829_ok : checkTreeNode 11 72 13 [2,3,12,9,1,0,6,8,7,4] [] [] t205829 = true := by
  decide +kernel
def t205828 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t205828_ok : checkTreeNode 11 72 13 [2,3,0,9,1,0,6,8,7,4] [12] [] t205828 = true := by
  decide +kernel
def t205827 : CertTree := (.conflictDup 3 6 7 10)
theorem t205827_ok : checkTreeNode 11 72 13 [2,3,0,12,1,8,6,10,7,4] [] [] t205827 = true := by
  decide +kernel
def t205826 : CertTree := (.conflictDup 0 3 7 9)
theorem t205826_ok : checkTreeNode 11 72 13 [2,3,12,0,1,8,6,10,7,4] [] [] t205826 = true := by
  decide +kernel
def t205825 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t205825_ok : checkTreeNode 11 72 13 [2,3,0,0,1,8,6,10,7,4] [12] [] t205825 = true := by
  decide +kernel
def t205824 : CertTree := (.conflictDup 3 6 7 10)
theorem t205824_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,6,10,7,4] [] [] t205824 = true := by
  decide +kernel
def t205823 : CertTree := (.conflictDup 2 5 7 10)
theorem t205823_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,6,10,7,4] [] [] t205823 = true := by
  decide +kernel
def t205822 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205822_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,6,10,7,4] [12] [] t205822 = true := by
  decide +kernel
def t205821 : CertTree := (.conflictDup 5 7 8 10)
theorem t205821_ok : checkTreeNode 11 72 13 [2,3,0,8,1,10,6,7,12,4] [] [] t205821 = true := by
  decide +kernel
def t205820 : CertTree := (.conflictDup 1 4 5 8)
theorem t205820_ok : checkTreeNode 11 72 13 [2,3,12,8,1,10,6,7,0,4] [] [] t205820 = true := by
  decide +kernel
def t205819 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t205819_ok : checkTreeNode 11 72 13 [2,3,0,8,1,10,6,7,0,4] [12] [] t205819 = true := by
  decide +kernel
def t205818 : CertTree := (.conflictDup 3 6 6 8)
theorem t205818_ok : checkTreeNode 11 72 13 [2,3,0,7,1,10,6,12,9,4] [] [] t205818 = true := by
  decide +kernel
def t205817 : CertTree := (.conflictDup 0 3 4 7)
theorem t205817_ok : checkTreeNode 11 72 13 [2,3,12,7,1,10,6,0,9,4] [] [] t205817 = true := by
  decide +kernel
def t205816 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205816_ok : checkTreeNode 11 72 13 [2,3,0,7,1,10,6,0,9,4] [12] [] t205816 = true := by
  decide +kernel
def t205815 : CertTree := (.branch false t219249 [(2,t219250),(7,t219251)])
theorem t205815_ok : checkTreeNode 11 72 13 [2,3,0,10,1,6,9,0,8,4] [] [] t205815 = true := by
  dsimp only [t205815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219249_ok,t219250_ok,t219251_ok]
  decide +kernel
def t205814 : CertTree := (.branch false t219246 [(2,t219247),(6,t219248)])
theorem t205814_ok : checkTreeNode 11 72 13 [2,3,0,9,1,6,0,11,8,4] [] [] t205814 = true := by
  dsimp only [t205814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219246_ok,t219247_ok,t219248_ok]
  decide +kernel
def t205813 : CertTree := (.branch false t219243 [(2,t219244),(7,t219245)])
theorem t205813_ok : checkTreeNode 11 72 13 [2,3,0,9,1,6,11,0,8,4] [] [] t205813 = true := by
  dsimp only [t205813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219243_ok,t219244_ok,t219245_ok]
  decide +kernel
def t205812 : CertTree := (.conflictDup 4 7 7 9)
theorem t205812_ok : checkTreeNode 11 72 13 [2,3,0,9,1,6,12,8,11,4] [] [] t205812 = true := by
  decide +kernel
def t205811 : CertTree := (.conflictDup 1 3 8 10)
theorem t205811_ok : checkTreeNode 11 72 13 [2,3,12,9,1,6,0,8,11,4] [] [] t205811 = true := by
  decide +kernel
def t205810 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t205810_ok : checkTreeNode 11 72 13 [2,3,0,9,1,6,0,8,11,4] [12] [] t205810 = true := by
  decide +kernel
def t205809 : CertTree := (.branch false t219241 [(3,t219242)])
theorem t205809_ok : checkTreeNode 11 72 13 [2,3,9,0,1,6,10,8,11,4] [] [] t205809 = true := by
  dsimp only [t205809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219241_ok,t219242_ok]
  decide +kernel
def t205808 : CertTree := (.conflictDup 3 7 7 10)
theorem t205808_ok : checkTreeNode 11 72 13 [2,3,0,10,1,6,8,12,9,4] [] [] t205808 = true := by
  decide +kernel
def t205807 : CertTree := (.conflictDup 1 3 4 7)
theorem t205807_ok : checkTreeNode 11 72 13 [2,3,12,10,1,6,8,0,9,4] [] [] t205807 = true := by
  decide +kernel
def t205806 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205806_ok : checkTreeNode 11 72 13 [2,3,0,10,1,6,8,0,9,4] [12] [] t205806 = true := by
  decide +kernel
def t205805 : CertTree := (.conflictDup 4 7 7 9)
theorem t205805_ok : checkTreeNode 11 72 13 [2,3,8,0,1,6,12,9,10,4] [] [] t205805 = true := by
  decide +kernel
def t205804 : CertTree := (.conflictDup 1 4 7 10)
theorem t205804_ok : checkTreeNode 11 72 13 [2,3,8,12,1,6,0,9,10,4] [] [] t205804 = true := by
  decide +kernel
def t205803 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t205803_ok : checkTreeNode 11 72 13 [2,3,8,0,1,6,0,9,10,4] [12] [] t205803 = true := by
  decide +kernel
def t205802 : CertTree := (.conflictDup 5 7 8 10)
theorem t205802_ok : checkTreeNode 11 72 13 [2,3,8,0,1,6,10,9,12,4] [] [] t205802 = true := by
  decide +kernel
def t205801 : CertTree := (.conflictDup 3 6 6 8)
theorem t205801_ok : checkTreeNode 11 72 13 [2,3,8,12,1,6,10,9,0,4] [] [] t205801 = true := by
  decide +kernel
def t205800 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t205800_ok : checkTreeNode 11 72 13 [2,3,8,0,1,6,10,9,0,4] [12] [] t205800 = true := by
  decide +kernel
def t205799 : CertTree := (.conflictDup 4 7 8 10)
theorem t205799_ok : checkTreeNode 11 72 13 [2,3,8,0,1,6,9,10,12,4] [] [] t205799 = true := by
  decide +kernel
def t205798 : CertTree := (.conflictDup 3 6 6 8)
theorem t205798_ok : checkTreeNode 11 72 13 [2,3,8,12,1,6,9,10,0,4] [] [] t205798 = true := by
  decide +kernel
def t205797 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t205797_ok : checkTreeNode 11 72 13 [2,3,8,0,1,6,9,10,0,4] [12] [] t205797 = true := by
  decide +kernel
def t180994 : CertTree := (.branch false t205828 [(2,t205829),(5,t205830)])
theorem t180994_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,6,8,7,4] [] [] t180994 = true := by
  dsimp only [t180994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205828_ok,t205829_ok,t205830_ok]
  decide +kernel
def t180993 : CertTree := (.branch false t205825 [(2,t205826),(3,t205827)])
theorem t180993_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,6,10,7,4] [] [] t180993 = true := by
  dsimp only [t180993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205825_ok,t205826_ok,t205827_ok]
  decide +kernel
def t180992 : CertTree := (.branch false t205822 [(2,t205823),(5,t205824)])
theorem t180992_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,6,10,7,4] [] [] t180992 = true := by
  dsimp only [t180992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205822_ok,t205823_ok,t205824_ok]
  decide +kernel
def t180991 : CertTree := (.conflictDup 4 6 8 10)
theorem t180991_ok : checkTreeNode 11 72 12 [2,3,0,9,1,11,6,7,8,4] [] [] t180991 = true := by
  decide +kernel
def t180990 : CertTree := (.conflictDup 0 4 6 10)
theorem t180990_ok : checkTreeNode 11 72 12 [2,3,11,9,1,0,6,7,8,4] [] [] t180990 = true := by
  decide +kernel
def t180989 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180989_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,6,7,8,4] [11] [] t180989 = true := by
  decide +kernel
def t180988 : CertTree := (.conflictDup 5 7 7 9)
theorem t180988_ok : checkTreeNode 11 72 12 [2,3,0,8,1,11,6,7,10,4] [] [] t180988 = true := by
  decide +kernel
def t180987 : CertTree := (.conflictDup 1 3 8 10)
theorem t180987_ok : checkTreeNode 11 72 12 [2,3,11,8,1,0,6,7,10,4] [] [] t180987 = true := by
  decide +kernel
def t180986 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180986_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,6,7,10,4] [11] [] t180986 = true := by
  decide +kernel
def t180985 : CertTree := (.branch false t205819 [(2,t205820),(8,t205821)])
theorem t180985_ok : checkTreeNode 11 72 12 [2,3,0,8,1,10,6,7,0,4] [] [] t180985 = true := by
  dsimp only [t180985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205819_ok,t205820_ok,t205821_ok]
  decide +kernel
def t180984 : CertTree := (.conflictDup 3 6 7 9)
theorem t180984_ok : checkTreeNode 11 72 12 [2,3,0,7,1,11,6,10,9,4] [] [] t180984 = true := by
  decide +kernel
def t180983 : CertTree := (.conflictDup 0 4 7 10)
theorem t180983_ok : checkTreeNode 11 72 12 [2,3,11,7,1,0,6,10,9,4] [] [] t180983 = true := by
  decide +kernel
def t180982 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180982_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,6,10,9,4] [11] [] t180982 = true := by
  decide +kernel
def t180981 : CertTree := (.branch false t205816 [(2,t205817),(7,t205818)])
theorem t180981_ok : checkTreeNode 11 72 12 [2,3,0,7,1,10,6,0,9,4] [] [] t180981 = true := by
  dsimp only [t180981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205816_ok,t205817_ok,t205818_ok]
  decide +kernel
def t180980 : CertTree := (.conflictDup 3 6 7 9)
theorem t180980_ok : checkTreeNode 11 72 12 [2,3,0,7,1,11,6,9,10,4] [] [] t180980 = true := by
  decide +kernel
def t180979 : CertTree := (.conflictDup 1 3 8 10)
theorem t180979_ok : checkTreeNode 11 72 12 [2,3,11,7,1,0,6,9,10,4] [] [] t180979 = true := by
  decide +kernel
def t180978 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180978_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,6,9,10,4] [11] [] t180978 = true := by
  decide +kernel
def t180977 : CertTree := (.conflictDup 5 7 8 10)
theorem t180977_ok : checkTreeNode 11 72 12 [2,3,0,7,1,9,6,0,11,4] [] [] t180977 = true := by
  decide +kernel
def t180976 : CertTree := (.conflictDup 3 6 6 8)
theorem t180976_ok : checkTreeNode 11 72 12 [2,3,0,7,1,9,6,11,0,4] [] [] t180976 = true := by
  decide +kernel
def t180975 : CertTree := (.conflictDup 0 3 4 7)
theorem t180975_ok : checkTreeNode 11 72 12 [2,3,11,7,1,9,6,0,0,4] [] [] t180975 = true := by
  decide +kernel
def t180974 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t180974_ok : checkTreeNode 11 72 12 [2,3,0,7,1,9,6,0,0,4] [11] [] t180974 = true := by
  decide +kernel
def t180973 : CertTree := (.conflictDup 5 7 7 9)
theorem t180973_ok : checkTreeNode 11 72 12 [2,3,7,0,1,11,6,8,9,4] [] [] t180973 = true := by
  decide +kernel
def t180972 : CertTree := (.conflictDup 1 4 7 10)
theorem t180972_ok : checkTreeNode 11 72 12 [2,3,7,11,1,0,6,8,9,4] [] [] t180972 = true := by
  decide +kernel
def t180971 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t180971_ok : checkTreeNode 11 72 12 [2,3,7,0,1,0,6,8,9,4] [11] [] t180971 = true := by
  decide +kernel
def t180970 : CertTree := (.conflictDup 5 7 7 9)
theorem t180970_ok : checkTreeNode 11 72 12 [2,3,10,0,1,6,11,9,8,4] [] [] t180970 = true := by
  decide +kernel
def t180969 : CertTree := (.conflictDup 3 5 8 10)
theorem t180969_ok : checkTreeNode 11 72 12 [2,3,10,11,1,6,0,9,8,4] [] [] t180969 = true := by
  decide +kernel
def t180968 : CertTree := (.dual 9996 [(714,p 0xa94730a39478e41862083102)] [])
theorem t180968_ok : checkTreeNode 11 72 12 [2,3,10,0,1,6,0,9,8,4] [11] [] t180968 = true := by
  decide +kernel
def t180967 : CertTree := (.conflictDup 3 5 8 10)
theorem t180967_ok : checkTreeNode 11 72 12 [2,3,0,11,1,6,9,10,8,4] [] [] t180967 = true := by
  decide +kernel
def t180966 : CertTree := (.conflictDup 0 3 4 7)
theorem t180966_ok : checkTreeNode 11 72 12 [2,3,11,0,1,6,9,10,8,4] [] [] t180966 = true := by
  decide +kernel
def t180965 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t180965_ok : checkTreeNode 11 72 12 [2,3,0,0,1,6,9,10,8,4] [11] [] t180965 = true := by
  decide +kernel
def t180964 : CertTree := (.advance 8 10 t205815)
theorem t180964_ok : checkTreeNode 11 72 12 [2,3,0,10,1,6,9,0,8,4] [] [] t180964 = true := by
  dsimp only [t180964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205815_ok]
  decide +kernel
def t180963 : CertTree := (.advance 8 10 t205814)
theorem t180963_ok : checkTreeNode 11 72 12 [2,3,0,9,1,6,0,11,8,4] [] [] t180963 = true := by
  dsimp only [t180963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205814_ok]
  decide +kernel
def t180962 : CertTree := (.advance 8 10 t205813)
theorem t180962_ok : checkTreeNode 11 72 12 [2,3,0,9,1,6,11,0,8,4] [] [] t180962 = true := by
  dsimp only [t180962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205813_ok]
  decide +kernel
def t180961 : CertTree := (.conflictDup 0 3 3 6)
theorem t180961_ok : checkTreeNode 11 72 12 [2,3,11,9,1,6,0,0,8,4] [] [] t180961 = true := by
  decide +kernel
def t180960 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t180960_ok : checkTreeNode 11 72 12 [2,3,0,9,1,6,0,0,8,4] [11] [] t180960 = true := by
  decide +kernel
def t180959 : CertTree := (.conflictDup 3 6 7 9)
theorem t180959_ok : checkTreeNode 11 72 12 [2,3,0,11,1,6,9,8,10,4] [] [] t180959 = true := by
  decide +kernel
def t180958 : CertTree := (.conflictDup 1 3 8 10)
theorem t180958_ok : checkTreeNode 11 72 12 [2,3,11,0,1,6,9,8,10,4] [] [] t180958 = true := by
  decide +kernel
def t180957 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t180957_ok : checkTreeNode 11 72 12 [2,3,0,0,1,6,9,8,10,4] [11] [] t180957 = true := by
  decide +kernel
def t180956 : CertTree := (.branch false t205810 [(2,t205811),(6,t205812)])
theorem t180956_ok : checkTreeNode 11 72 12 [2,3,0,9,1,6,0,8,11,4] [] [] t180956 = true := by
  dsimp only [t180956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205810_ok,t205811_ok,t205812_ok]
  decide +kernel
def t180955 : CertTree := (.dual 12 [(1,p 0x1529281493894984a4a34618830c2)] [])
theorem t180955_ok : checkTreeNode 11 72 12 [2,3,0,9,1,6,11,8,0,4] [] [] t180955 = true := by
  decide +kernel
def t180954 : CertTree := (.conflictDup 0 3 3 6)
theorem t180954_ok : checkTreeNode 11 72 12 [2,3,11,9,1,6,0,8,0,4] [] [] t180954 = true := by
  decide +kernel
def t180953 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t180953_ok : checkTreeNode 11 72 12 [2,3,0,9,1,6,0,8,0,4] [11] [] t180953 = true := by
  decide +kernel
def t180952 : CertTree := (.advance 1 3 t205809)
theorem t180952_ok : checkTreeNode 11 72 12 [2,3,9,0,1,6,10,8,11,4] [] [] t180952 = true := by
  dsimp only [t180952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205809_ok]
  decide +kernel
def t180951 : CertTree := (.conflictDup 3 6 6 8)
theorem t180951_ok : checkTreeNode 11 72 12 [2,3,9,11,1,6,10,8,0,4] [] [] t180951 = true := by
  decide +kernel
def t180950 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t180950_ok : checkTreeNode 11 72 12 [2,3,9,0,1,6,10,8,0,4] [11] [] t180950 = true := by
  decide +kernel
def t180949 : CertTree := (.conflictDup 3 6 6 8)
theorem t180949_ok : checkTreeNode 11 72 12 [2,3,0,11,1,6,8,10,9,4] [] [] t180949 = true := by
  decide +kernel
def t180948 : CertTree := (.conflictDup 1 3 5 7)
theorem t180948_ok : checkTreeNode 11 72 12 [2,3,11,0,1,6,8,10,9,4] [] [] t180948 = true := by
  decide +kernel
def t180947 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t180947_ok : checkTreeNode 11 72 12 [2,3,0,0,1,6,8,10,9,4] [11] [] t180947 = true := by
  decide +kernel
def t180946 : CertTree := (.branch false t205806 [(2,t205807),(7,t205808)])
theorem t180946_ok : checkTreeNode 11 72 12 [2,3,0,10,1,6,8,0,9,4] [] [] t180946 = true := by
  dsimp only [t180946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205806_ok,t205807_ok,t205808_ok]
  decide +kernel
def t180945 : CertTree := (.branch false t205803 [(3,t205804),(6,t205805)])
theorem t180945_ok : checkTreeNode 11 72 12 [2,3,8,0,1,6,0,9,10,4] [] [] t180945 = true := by
  dsimp only [t180945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205803_ok,t205804_ok,t205805_ok]
  decide +kernel
def t180944 : CertTree := (.branch false t205800 [(3,t205801),(8,t205802)])
theorem t180944_ok : checkTreeNode 11 72 12 [2,3,8,0,1,6,10,9,0,4] [] [] t180944 = true := by
  dsimp only [t180944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205800_ok,t205801_ok,t205802_ok]
  decide +kernel
def t180943 : CertTree := (.branch false t205797 [(3,t205798),(8,t205799)])
theorem t180943_ok : checkTreeNode 11 72 12 [2,3,8,0,1,6,9,10,0,4] [] [] t180943 = true := by
  dsimp only [t180943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205797_ok,t205798_ok,t205799_ok]
  decide +kernel
def t147384 : CertTree := (.advance 8 10 t180994)
theorem t147384_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,6,8,7,4] [] [] t147384 = true := by
  dsimp only [t147384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180994_ok]
  decide +kernel
def t147383 : CertTree := (.advance 8 10 t180993)
theorem t147383_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,6,10,7,4] [] [] t147383 = true := by
  dsimp only [t147383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180993_ok]
  decide +kernel
def t147382 : CertTree := (.conflictDup 3 5 8 10)
theorem t147382_ok : checkTreeNode 11 72 11 [2,3,0,10,1,8,6,0,7,4] [] [] t147382 = true := by
  decide +kernel
def t147381 : CertTree := (.conflictDup 0 3 4 7)
theorem t147381_ok : checkTreeNode 11 72 11 [2,3,10,0,1,8,6,0,7,4] [] [] t147381 = true := by
  decide +kernel
def t147380 : CertTree := (.dual 11 [(1,p 0x15290710830d24418818c2),(2,p 0x890838b1c318818c2)] [])
theorem t147380_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,6,0,7,4] [10] [] t147380 = true := by
  decide +kernel
def t147379 : CertTree := (.advance 8 10 t180992)
theorem t147379_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,6,10,7,4] [] [] t147379 = true := by
  dsimp only [t147379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180992_ok]
  decide +kernel
def t147378 : CertTree := (.conflictDup 4 6 8 10)
theorem t147378_ok : checkTreeNode 11 72 11 [2,3,0,8,1,10,6,0,7,4] [] [] t147378 = true := by
  decide +kernel
def t147377 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t147377_ok : checkTreeNode 11 72 11 [2,3,10,8,1,0,6,0,7,4] [] [] t147377 = true := by
  decide +kernel
def t147376 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147376_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,6,0,7,4] [10] [] t147376 = true := by
  decide +kernel
def t147375 : CertTree := (.branch false t180989 [(2,t180990),(5,t180991)])
theorem t147375_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,6,7,8,4] [] [] t147375 = true := by
  dsimp only [t147375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180989_ok,t180990_ok,t180991_ok]
  decide +kernel
def t147374 : CertTree := (.conflictDup 5 7 8 10)
theorem t147374_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,6,7,10,4] [] [] t147374 = true := by
  decide +kernel
def t147373 : CertTree := (.dual 10000 [(909,p 0x15292814938a498524a34618828c2),(455,p 0x5252)] [])
theorem t147373_ok : checkTreeNode 11 72 11 [2,3,0,10,1,8,6,7,0,4] [] [] t147373 = true := by
  decide +kernel
def t147372 : CertTree := (.conflictDup 1 3 6 8)
theorem t147372_ok : checkTreeNode 11 72 11 [2,3,10,0,1,8,6,7,0,4] [] [] t147372 = true := by
  decide +kernel
def t147371 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147371_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,6,7,0,4] [10] [] t147371 = true := by
  decide +kernel
def t147370 : CertTree := (.branch false t180986 [(2,t180987),(5,t180988)])
theorem t147370_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,6,7,10,4] [] [] t147370 = true := by
  dsimp only [t147370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180986_ok,t180987_ok,t180988_ok]
  decide +kernel
def t147369 : CertTree := (.advance 4 6 t180985)
theorem t147369_ok : checkTreeNode 11 72 11 [2,3,0,8,1,10,6,7,0,4] [] [] t147369 = true := by
  dsimp only [t147369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180985_ok]
  decide +kernel
def t147368 : CertTree := (.conflictDup 1 3 6 8)
theorem t147368_ok : checkTreeNode 11 72 11 [2,3,10,8,1,0,6,7,0,4] [] [] t147368 = true := by
  decide +kernel
def t147367 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t147367_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,6,7,0,4] [10] [] t147367 = true := by
  decide +kernel
def t147366 : CertTree := (.conflictDup 4 7 8 10)
theorem t147366_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,6,9,10,4] [] [] t147366 = true := by
  decide +kernel
def t147365 : CertTree := (.dual 9998 [(769,p 0x15292814938a498524a3c618830c2),(1154,p 0x5252)] [])
theorem t147365_ok : checkTreeNode 11 72 11 [2,3,0,10,1,7,6,9,0,4] [] [] t147365 = true := by
  decide +kernel
def t147364 : CertTree := (.conflictDup 0 3 6 8)
theorem t147364_ok : checkTreeNode 11 72 11 [2,3,10,0,1,7,6,9,0,4] [] [] t147364 = true := by
  decide +kernel
def t147363 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147363_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,6,9,0,4] [10] [] t147363 = true := by
  decide +kernel
def t147362 : CertTree := (.branch false t180982 [(2,t180983),(5,t180984)])
theorem t147362_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,6,10,9,4] [] [] t147362 = true := by
  dsimp only [t147362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180982_ok,t180983_ok,t180984_ok]
  decide +kernel
def t147361 : CertTree := (.advance 4 6 t180981)
theorem t147361_ok : checkTreeNode 11 72 11 [2,3,0,7,1,10,6,0,9,4] [] [] t147361 = true := by
  dsimp only [t147361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180981_ok]
  decide +kernel
def t147360 : CertTree := (.conflictDup 1 3 8 10)
theorem t147360_ok : checkTreeNode 11 72 11 [2,3,10,7,1,0,6,0,9,4] [] [] t147360 = true := by
  decide +kernel
def t147359 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147359_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,6,0,9,4] [10] [] t147359 = true := by
  decide +kernel
def t147358 : CertTree := (.branch false t180978 [(2,t180979),(5,t180980)])
theorem t147358_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,6,9,10,4] [] [] t147358 = true := by
  dsimp only [t147358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180978_ok,t180979_ok,t180980_ok]
  decide +kernel
def t147357 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t147357_ok : checkTreeNode 11 72 11 [2,3,0,7,1,10,6,9,0,4] [] [] t147357 = true := by
  decide +kernel
def t147356 : CertTree := (.conflictDup 0 3 6 8)
theorem t147356_ok : checkTreeNode 11 72 11 [2,3,10,7,1,0,6,9,0,4] [] [] t147356 = true := by
  decide +kernel
def t147355 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t147355_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,6,9,0,4] [10] [] t147355 = true := by
  decide +kernel
def t147354 : CertTree := (.branch false t180974 [(2,t180975),(7,t180976),(8,t180977)])
theorem t147354_ok : checkTreeNode 11 72 11 [2,3,0,7,1,9,6,0,0,4] [] [] t147354 = true := by
  dsimp only [t147354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180974_ok,t180975_ok,t180976_ok,t180977_ok]
  decide +kernel
def t147353 : CertTree := (.branch false t180971 [(3,t180972),(5,t180973)])
theorem t147353_ok : checkTreeNode 11 72 11 [2,3,7,0,1,0,6,8,9,4] [] [] t147353 = true := by
  dsimp only [t147353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180971_ok,t180972_ok,t180973_ok]
  decide +kernel
def t147352 : CertTree := (.conflictDup 4 7 7 9)
theorem t147352_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,10,9,8,4] [] [] t147352 = true := by
  decide +kernel
def t147351 : CertTree := (.conflictDup 3 6 7 9)
theorem t147351_ok : checkTreeNode 11 72 11 [2,3,0,10,1,6,0,9,8,4] [] [] t147351 = true := by
  decide +kernel
def t147350 : CertTree := (.branch false t180968 [(3,t180969),(6,t180970)])
theorem t147350_ok : checkTreeNode 11 72 11 [2,3,10,0,1,6,0,9,8,4] [] [] t147350 = true := by
  dsimp only [t147350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180968_ok,t180969_ok,t180970_ok]
  decide +kernel
def t147349 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t147349_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,0,9,8,4] [10] [] t147349 = true := by
  decide +kernel
def t147348 : CertTree := (.branch false t180965 [(2,t180966),(3,t180967)])
theorem t147348_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,9,10,8,4] [] [] t147348 = true := by
  dsimp only [t147348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180965_ok,t180966_ok,t180967_ok]
  decide +kernel
def t147347 : CertTree := (.advance 3 5 t180964)
theorem t147347_ok : checkTreeNode 11 72 11 [2,3,0,10,1,6,9,0,8,4] [] [] t147347 = true := by
  dsimp only [t147347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180964_ok]
  decide +kernel
def t147346 : CertTree := (.conflictDup 0 3 5 7)
theorem t147346_ok : checkTreeNode 11 72 11 [2,3,10,0,1,6,9,0,8,4] [] [] t147346 = true := by
  decide +kernel
def t147345 : CertTree := (.dual 5 [(1,p 0xa90838b1c318818c2),(1,p 0x842048e18c4)] [])
theorem t147345_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,9,0,8,4] [10] [] t147345 = true := by
  decide +kernel
def t147344 : CertTree := (.branch false t180960 [(2,t180961),(6,t180962),(7,t180963)])
theorem t147344_ok : checkTreeNode 11 72 11 [2,3,0,9,1,6,0,0,8,4] [] [] t147344 = true := by
  dsimp only [t147344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180960_ok,t180961_ok,t180962_ok,t180963_ok]
  decide +kernel
def t147343 : CertTree := (.conflictDup 4 7 7 9)
theorem t147343_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,10,8,9,4] [] [] t147343 = true := by
  decide +kernel
def t147342 : CertTree := (.conflictDup 3 6 7 9)
theorem t147342_ok : checkTreeNode 11 72 11 [2,3,0,10,1,6,0,8,9,4] [] [] t147342 = true := by
  decide +kernel
def t147341 : CertTree := (.conflictDup 1 3 8 10)
theorem t147341_ok : checkTreeNode 11 72 11 [2,3,10,0,1,6,0,8,9,4] [] [] t147341 = true := by
  decide +kernel
def t147340 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t147340_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,0,8,9,4] [10] [] t147340 = true := by
  decide +kernel
def t147339 : CertTree := (.branch false t180957 [(2,t180958),(3,t180959)])
theorem t147339_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,9,8,10,4] [] [] t147339 = true := by
  dsimp only [t147339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180957_ok,t180958_ok,t180959_ok]
  decide +kernel
def t147338 : CertTree := (.conflictDup 3 6 6 8)
theorem t147338_ok : checkTreeNode 11 72 11 [2,3,0,10,1,6,9,8,0,4] [] [] t147338 = true := by
  decide +kernel
def t147337 : CertTree := (.conflictDup 0 3 5 7)
theorem t147337_ok : checkTreeNode 11 72 11 [2,3,10,0,1,6,9,8,0,4] [] [] t147337 = true := by
  decide +kernel
def t147336 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147336_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,9,8,0,4] [10] [] t147336 = true := by
  decide +kernel
def t147335 : CertTree := (.branch false t180953 [(2,t180954),(6,t180955),(8,t180956)])
theorem t147335_ok : checkTreeNode 11 72 11 [2,3,0,9,1,6,0,8,0,4] [] [] t147335 = true := by
  dsimp only [t147335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180953_ok,t180954_ok,t180955_ok,t180956_ok]
  decide +kernel
def t147334 : CertTree := (.conflictDup 0 3 8 10)
theorem t147334_ok : checkTreeNode 11 72 11 [2,3,9,0,1,6,0,8,10,4] [] [] t147334 = true := by
  decide +kernel
def t147333 : CertTree := (.branch false t180950 [(3,t180951),(8,t180952)])
theorem t147333_ok : checkTreeNode 11 72 11 [2,3,9,0,1,6,10,8,0,4] [] [] t147333 = true := by
  dsimp only [t147333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180950_ok,t180951_ok,t180952_ok]
  decide +kernel
def t147332 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t147332_ok : checkTreeNode 11 72 11 [2,3,9,10,1,6,0,8,0,4] [] [] t147332 = true := by
  decide +kernel
def t147331 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t147331_ok : checkTreeNode 11 72 11 [2,3,9,0,1,6,0,8,0,4] [10] [] t147331 = true := by
  decide +kernel
def t147330 : CertTree := (.branch false t180947 [(2,t180948),(3,t180949)])
theorem t147330_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,8,10,9,4] [] [] t147330 = true := by
  dsimp only [t147330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180947_ok,t180948_ok,t180949_ok]
  decide +kernel
def t147329 : CertTree := (.advance 3 5 t180946)
theorem t147329_ok : checkTreeNode 11 72 11 [2,3,0,10,1,6,8,0,9,4] [] [] t147329 = true := by
  dsimp only [t147329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180946_ok]
  decide +kernel
def t147328 : CertTree := (.conflictDup 1 3 8 10)
theorem t147328_ok : checkTreeNode 11 72 11 [2,3,10,0,1,6,8,0,9,4] [] [] t147328 = true := by
  decide +kernel
def t147327 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t147327_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,8,0,9,4] [10] [] t147327 = true := by
  decide +kernel
def t147326 : CertTree := (.conflictDup 5 7 8 10)
theorem t147326_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,8,9,10,4] [] [] t147326 = true := by
  decide +kernel
def t147325 : CertTree := (.conflictDup 3 6 6 8)
theorem t147325_ok : checkTreeNode 11 72 11 [2,3,0,10,1,6,8,9,0,4] [] [] t147325 = true := by
  decide +kernel
def t147324 : CertTree := (.conflictDup 0 3 4 7)
theorem t147324_ok : checkTreeNode 11 72 11 [2,3,10,0,1,6,8,9,0,4] [] [] t147324 = true := by
  decide +kernel
def t147323 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t147323_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,8,9,0,4] [10] [] t147323 = true := by
  decide +kernel
def t147322 : CertTree := (.advance 1 3 t180945)
theorem t147322_ok : checkTreeNode 11 72 11 [2,3,8,0,1,6,0,9,10,4] [] [] t147322 = true := by
  dsimp only [t147322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180945_ok]
  decide +kernel
def t147321 : CertTree := (.advance 1 3 t180944)
theorem t147321_ok : checkTreeNode 11 72 11 [2,3,8,0,1,6,10,9,0,4] [] [] t147321 = true := by
  dsimp only [t147321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180944_ok]
  decide +kernel
def t147320 : CertTree := (.conflictDup 1 3 3 5)
theorem t147320_ok : checkTreeNode 11 72 11 [2,3,8,10,1,6,0,9,0,4] [] [] t147320 = true := by
  decide +kernel
def t147319 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t147319_ok : checkTreeNode 11 72 11 [2,3,8,0,1,6,0,9,0,4] [10] [] t147319 = true := by
  decide +kernel
def t147318 : CertTree := (.dual 2 [(1,p 0x84202908),(1,p 0x4210)] [])
theorem t147318_ok : checkTreeNode 11 72 11 [2,3,8,0,1,6,9,0,10,4] [] [] t147318 = true := by
  decide +kernel
def t147317 : CertTree := (.advance 1 3 t180943)
theorem t147317_ok : checkTreeNode 11 72 11 [2,3,8,0,1,6,9,10,0,4] [] [] t147317 = true := by
  dsimp only [t147317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180943_ok]
  decide +kernel
def t147316 : CertTree := (.conflictDup 1 3 3 5)
theorem t147316_ok : checkTreeNode 11 72 11 [2,3,8,10,1,6,9,0,0,4] [] [] t147316 = true := by
  decide +kernel
def t147315 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t147315_ok : checkTreeNode 11 72 11 [2,3,8,0,1,6,9,0,0,4] [10] [] t147315 = true := by
  decide +kernel
def t108083 : CertTree := (.conflictDup 5 7 7 9)
theorem t108083_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,6,8,7,4] [] [] t108083 = true := by
  decide +kernel
def t108082 : CertTree := (.advance 3 5 t147384)
theorem t108082_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,6,8,7,4] [] [] t108082 = true := by
  dsimp only [t108082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147384_ok]
  decide +kernel
def t108081 : CertTree := (.conflictDup 0 3 6 8)
theorem t108081_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,6,8,7,4] [] [] t108081 = true := by
  decide +kernel
def t108080 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108080_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,6,8,7,4] [9] [] t108080 = true := by
  decide +kernel
def t108079 : CertTree := (.branch false t147380 [(2,t147381),(3,t147382),(7,t147383)])
theorem t108079_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,6,0,7,4] [] [] t108079 = true := by
  dsimp only [t108079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147380_ok,t147381_ok,t147382_ok,t147383_ok]
  decide +kernel
def t108078 : CertTree := (.branch false t147376 [(2,t147377),(5,t147378),(7,t147379)])
theorem t108078_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,6,0,7,4] [] [] t108078 = true := by
  dsimp only [t108078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147376_ok,t147377_ok,t147378_ok,t147379_ok]
  decide +kernel
def t108077 : CertTree := (.conflictDup 5 7 7 9)
theorem t108077_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,6,7,8,4] [] [] t108077 = true := by
  decide +kernel
def t108076 : CertTree := (.advance 3 5 t147375)
theorem t108076_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,6,7,8,4] [] [] t108076 = true := by
  dsimp only [t108076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147375_ok]
  decide +kernel
def t108075 : CertTree := (.conflictDup 1 3 8 10)
theorem t108075_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,6,7,8,4] [] [] t108075 = true := by
  decide +kernel
def t108074 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108074_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,6,7,8,4] [9] [] t108074 = true := by
  decide +kernel
def t108073 : CertTree := (.branch false t147371 [(2,t147372),(3,t147373),(8,t147374)])
theorem t108073_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,6,7,0,4] [] [] t108073 = true := by
  dsimp only [t108073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147371_ok,t147372_ok,t147373_ok,t147374_ok]
  decide +kernel
def t108072 : CertTree := (.branch false t147367 [(2,t147368),(5,t147369),(8,t147370)])
theorem t108072_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,6,7,0,4] [] [] t108072 = true := by
  dsimp only [t108072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147367_ok,t147368_ok,t147369_ok,t147370_ok]
  decide +kernel
def t108071 : CertTree := (.conflictDup 5 7 8 10)
theorem t108071_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,6,0,9,4] [] [] t108071 = true := by
  decide +kernel
def t108070 : CertTree := (.branch false t147363 [(2,t147364),(3,t147365),(8,t147366)])
theorem t108070_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,6,9,0,4] [] [] t108070 = true := by
  dsimp only [t108070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147363_ok,t147364_ok,t147365_ok,t147366_ok]
  decide +kernel
def t108069 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c618830c2),(3,p 0x54842018c6)] [])
theorem t108069_ok : checkTreeNode 11 72 10 [2,3,0,9,1,7,6,0,0,4] [] [] t108069 = true := by
  decide +kernel
def t108068 : CertTree := (.conflictDup 0 3 4 7)
theorem t108068_ok : checkTreeNode 11 72 10 [2,3,9,0,1,7,6,0,0,4] [] [] t108068 = true := by
  decide +kernel
def t108067 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t108067_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,6,0,0,4] [9] [] t108067 = true := by
  decide +kernel
def t108066 : CertTree := (.branch false t147359 [(2,t147360),(5,t147361),(7,t147362)])
theorem t108066_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,6,0,9,4] [] [] t108066 = true := by
  dsimp only [t108066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147359_ok,t147360_ok,t147361_ok,t147362_ok]
  decide +kernel
def t108065 : CertTree := (.branch false t147355 [(2,t147356),(5,t147357),(8,t147358)])
theorem t108065_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,6,9,0,4] [] [] t108065 = true := by
  dsimp only [t108065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147355_ok,t147356_ok,t147357_ok,t147358_ok]
  decide +kernel
def t108064 : CertTree := (.advance 4 6 t147354)
theorem t108064_ok : checkTreeNode 11 72 10 [2,3,0,7,1,9,6,0,0,4] [] [] t108064 = true := by
  dsimp only [t108064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147354_ok]
  decide +kernel
def t108063 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t108063_ok : checkTreeNode 11 72 10 [2,3,9,7,1,0,6,0,0,4] [] [] t108063 = true := by
  decide +kernel
def t108062 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t108062_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,6,0,0,4] [9] [] t108062 = true := by
  decide +kernel
def t108061 : CertTree := (.advance 1 3 t147353)
theorem t108061_ok : checkTreeNode 11 72 10 [2,3,7,0,1,0,6,8,9,4] [] [] t108061 = true := by
  dsimp only [t108061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147353_ok]
  decide +kernel
def t108060 : CertTree := (.conflictDup 1 3 4 6)
theorem t108060_ok : checkTreeNode 11 72 10 [2,3,7,0,1,9,6,8,0,4] [] [] t108060 = true := by
  decide +kernel
def t108059 : CertTree := (.conflictDup 1 3 3 5)
theorem t108059_ok : checkTreeNode 11 72 10 [2,3,7,9,1,0,6,8,0,4] [] [] t108059 = true := by
  decide +kernel
def t108058 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108058_ok : checkTreeNode 11 72 10 [2,3,7,0,1,0,6,8,0,4] [9] [] t108058 = true := by
  decide +kernel
def t108057 : CertTree := (.branch false t147349 [(2,t147350),(3,t147351),(6,t147352)])
theorem t108057_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,0,9,8,4] [] [] t108057 = true := by
  dsimp only [t108057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147349_ok,t147350_ok,t147351_ok,t147352_ok]
  decide +kernel
def t108056 : CertTree := (.branch false t147345 [(2,t147346),(3,t147347),(7,t147348)])
theorem t108056_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,9,0,8,4] [] [] t108056 = true := by
  dsimp only [t108056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147345_ok,t147346_ok,t147347_ok,t147348_ok]
  decide +kernel
def t108055 : CertTree := (.advance 3 5 t147344)
theorem t108055_ok : checkTreeNode 11 72 10 [2,3,0,9,1,6,0,0,8,4] [] [] t108055 = true := by
  dsimp only [t108055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147344_ok]
  decide +kernel
def t108054 : CertTree := (.conflictDup 1 3 8 10)
theorem t108054_ok : checkTreeNode 11 72 10 [2,3,9,0,1,6,0,0,8,4] [] [] t108054 = true := by
  decide +kernel
def t108053 : CertTree := (.dual 9997 [(571,p 0x55528e614728f34618830c2),(858,p 0x54f1ce60e728d1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t108053_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,0,0,8,4] [9] [] t108053 = true := by
  decide +kernel
def t108052 : CertTree := (.branch false t147340 [(2,t147341),(3,t147342),(6,t147343)])
theorem t108052_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,0,8,9,4] [] [] t108052 = true := by
  dsimp only [t108052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147340_ok,t147341_ok,t147342_ok,t147343_ok]
  decide +kernel
def t108051 : CertTree := (.branch false t147336 [(2,t147337),(3,t147338),(8,t147339)])
theorem t108051_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,9,8,0,4] [] [] t108051 = true := by
  dsimp only [t108051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147336_ok,t147337_ok,t147338_ok,t147339_ok]
  decide +kernel
def t108050 : CertTree := (.advance 3 5 t147335)
theorem t108050_ok : checkTreeNode 11 72 10 [2,3,0,9,1,6,0,8,0,4] [] [] t108050 = true := by
  dsimp only [t108050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147335_ok]
  decide +kernel
def t108049 : CertTree := (.branch false t147331 [(3,t147332),(6,t147333),(8,t147334)])
theorem t108049_ok : checkTreeNode 11 72 10 [2,3,9,0,1,6,0,8,0,4] [] [] t108049 = true := by
  dsimp only [t108049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147331_ok,t147332_ok,t147333_ok,t147334_ok]
  decide +kernel
def t108048 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t108048_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,0,8,0,4] [9] [] t108048 = true := by
  decide +kernel
def t108047 : CertTree := (.branch false t147327 [(2,t147328),(3,t147329),(7,t147330)])
theorem t108047_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,8,0,9,4] [] [] t108047 = true := by
  dsimp only [t108047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147327_ok,t147328_ok,t147329_ok,t147330_ok]
  decide +kernel
def t108046 : CertTree := (.branch false t147323 [(2,t147324),(3,t147325),(8,t147326)])
theorem t108046_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,8,9,0,4] [] [] t108046 = true := by
  dsimp only [t108046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147323_ok,t147324_ok,t147325_ok,t147326_ok]
  decide +kernel
def t108045 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c618830c2),(3,p 0x54842018c6)] [])
theorem t108045_ok : checkTreeNode 11 72 10 [2,3,0,9,1,6,8,0,0,4] [] [] t108045 = true := by
  decide +kernel
def t108044 : CertTree := (.conflictDup 0 3 5 7)
theorem t108044_ok : checkTreeNode 11 72 10 [2,3,9,0,1,6,8,0,0,4] [] [] t108044 = true := by
  decide +kernel
def t108043 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t108043_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,8,0,0,4] [9] [] t108043 = true := by
  decide +kernel
def t108042 : CertTree := (.conflictDup 0 3 8 10)
theorem t108042_ok : checkTreeNode 11 72 10 [2,3,8,0,1,6,0,0,9,4] [] [] t108042 = true := by
  decide +kernel
def t108041 : CertTree := (.branch false t147319 [(3,t147320),(6,t147321),(8,t147322)])
theorem t108041_ok : checkTreeNode 11 72 10 [2,3,8,0,1,6,0,9,0,4] [] [] t108041 = true := by
  dsimp only [t108041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147319_ok,t147320_ok,t147321_ok,t147322_ok]
  decide +kernel
def t108040 : CertTree := (.branch false t147315 [(3,t147316),(7,t147317),(8,t147318)])
theorem t108040_ok : checkTreeNode 11 72 10 [2,3,8,0,1,6,9,0,0,4] [] [] t108040 = true := by
  dsimp only [t108040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147315_ok,t147316_ok,t147317_ok,t147318_ok]
  decide +kernel
def t108039 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t108039_ok : checkTreeNode 11 72 10 [2,3,8,9,1,6,0,0,0,4] [] [] t108039 = true := by
  decide +kernel
def t108038 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t108038_ok : checkTreeNode 11 72 10 [2,3,8,0,1,6,0,0,0,4] [9] [] t108038 = true := by
  decide +kernel
def t68608 : CertTree := (.branch false t108080 [(2,t108081),(3,t108082),(5,t108083)])
theorem t68608_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,8,7,4] [] [] t68608 = true := by
  dsimp only [t68608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108080_ok,t108081_ok,t108082_ok,t108083_ok]
  decide +kernel
def t68607 : CertTree := (.advance 4 6 t108079)
theorem t68607_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,6,0,7,4] [] [] t68607 = true := by
  dsimp only [t68607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108079_ok]
  decide +kernel
def t68606 : CertTree := (.advance 3 5 t108078)
theorem t68606_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,6,0,7,4] [] [] t68606 = true := by
  dsimp only [t68606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108078_ok]
  decide +kernel
def t68605 : CertTree := (.conflictDup 1 3 8 10)
theorem t68605_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,6,0,7,4] [] [] t68605 = true := by
  decide +kernel
def t68604 : CertTree := (.dual 20 [(1,p 0x54a41ca90628f34518828c2),(1,p 0x54a41c88e628d2c418820c2),(1,p 0xa42078c628b1c318818c2)] [])
theorem t68604_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,0,7,4] [8] [] t68604 = true := by
  decide +kernel
def t68603 : CertTree := (.branch false t108074 [(2,t108075),(3,t108076),(5,t108077)])
theorem t68603_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,7,8,4] [] [] t68603 = true := by
  dsimp only [t68603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108074_ok,t108075_ok,t108076_ok,t108077_ok]
  decide +kernel
def t68602 : CertTree := (.advance 4 6 t108073)
theorem t68602_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,6,7,0,4] [] [] t68602 = true := by
  dsimp only [t68602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108073_ok]
  decide +kernel
def t68601 : CertTree := (.advance 3 5 t108072)
theorem t68601_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,6,7,0,4] [] [] t68601 = true := by
  dsimp only [t68601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108072_ok]
  decide +kernel
def t68600 : CertTree := (.conflictDup 0 3 6 8)
theorem t68600_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,6,7,0,4] [] [] t68600 = true := by
  decide +kernel
def t68599 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68599_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,7,0,4] [8] [] t68599 = true := by
  decide +kernel
def t68598 : CertTree := (.branch false t108067 [(2,t108068),(3,t108069),(7,t108070),(8,t108071)])
theorem t68598_ok : checkTreeNode 11 72 9 [2,3,0,0,1,7,6,0,0,4] [] [] t68598 = true := by
  dsimp only [t68598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108067_ok,t108068_ok,t108069_ok,t108070_ok,t108071_ok]
  decide +kernel
def t68597 : CertTree := (.branch false t108062 [(2,t108063),(5,t108064),(7,t108065),(8,t108066)])
theorem t68597_ok : checkTreeNode 11 72 9 [2,3,0,7,1,0,6,0,0,4] [] [] t68597 = true := by
  dsimp only [t68597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108062_ok,t108063_ok,t108064_ok,t108065_ok,t108066_ok]
  decide +kernel
def t68596 : CertTree := (.conflictDup 0 3 8 10)
theorem t68596_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,6,0,8,4] [] [] t68596 = true := by
  decide +kernel
def t68595 : CertTree := (.branch false t108058 [(3,t108059),(5,t108060),(8,t108061)])
theorem t68595_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,6,8,0,4] [] [] t68595 = true := by
  dsimp only [t68595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108058_ok,t108059_ok,t108060_ok,t108061_ok]
  decide +kernel
def t68594 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t68594_ok : checkTreeNode 11 72 9 [2,3,7,0,1,8,6,0,0,4] [] [] t68594 = true := by
  decide +kernel
def t68593 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t68593_ok : checkTreeNode 11 72 9 [2,3,7,8,1,0,6,0,0,4] [] [] t68593 = true := by
  decide +kernel
def t68592 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t68592_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,6,0,0,4] [8] [] t68592 = true := by
  decide +kernel
def t68591 : CertTree := (.branch false t108053 [(2,t108054),(3,t108055),(6,t108056),(7,t108057)])
theorem t68591_ok : checkTreeNode 11 72 9 [2,3,0,0,1,6,0,0,8,4] [] [] t68591 = true := by
  dsimp only [t68591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108053_ok,t108054_ok,t108055_ok,t108056_ok,t108057_ok]
  decide +kernel
def t68590 : CertTree := (.branch false t108048 [(2,t108049),(3,t108050),(6,t108051),(8,t108052)])
theorem t68590_ok : checkTreeNode 11 72 9 [2,3,0,0,1,6,0,8,0,4] [] [] t68590 = true := by
  dsimp only [t68590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108048_ok,t108049_ok,t108050_ok,t108051_ok,t108052_ok]
  decide +kernel
def t68589 : CertTree := (.branch false t108043 [(2,t108044),(3,t108045),(7,t108046),(8,t108047)])
theorem t68589_ok : checkTreeNode 11 72 9 [2,3,0,0,1,6,8,0,0,4] [] [] t68589 = true := by
  dsimp only [t68589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108043_ok,t108044_ok,t108045_ok,t108046_ok,t108047_ok]
  decide +kernel
def t68588 : CertTree := (.dual 9999 [(833,p 0xaaa990730839439c834618830c2),(3334,p 0x9a239ce),(833,p 0x264210),(1667,p 0x4a52)] [])
theorem t68588_ok : checkTreeNode 11 72 9 [2,3,0,8,1,6,0,0,0,4] [] [] t68588 = true := by
  decide +kernel
def t68587 : CertTree := (.branch false t108038 [(3,t108039),(6,t108040),(7,t108041),(8,t108042)])
theorem t68587_ok : checkTreeNode 11 72 9 [2,3,8,0,1,6,0,0,0,4] [] [] t68587 = true := by
  dsimp only [t68587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108038_ok,t108039_ok,t108040_ok,t108041_ok,t108042_ok]
  decide +kernel
def t68586 : CertTree := (.dual 9998 [(571,p 0x1555528e614728f34618830c2),(858,p 0x1554f1ce60e728d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t68586_ok : checkTreeNode 11 72 9 [2,3,0,0,1,6,0,0,0,4] [8] [] t68586 = true := by
  decide +kernel
def t36911 : CertTree := (.branch false t68604 [(2,t68605),(3,t68606),(5,t68607),(7,t68608)])
theorem t36911_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,6,0,7,4] [] [] t36911 = true := by
  dsimp only [t36911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68604_ok,t68605_ok,t68606_ok,t68607_ok,t68608_ok]
  decide +kernel
def t36910 : CertTree := (.branch false t68599 [(2,t68600),(3,t68601),(5,t68602),(8,t68603)])
theorem t36910_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,6,7,0,4] [] [] t36910 = true := by
  dsimp only [t36910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68599_ok,t68600_ok,t68601_ok,t68602_ok,t68603_ok]
  decide +kernel
def t36909 : CertTree := (.advance 4 6 t68598)
theorem t36909_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,6,0,0,4] [] [] t36909 = true := by
  dsimp only [t36909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68598_ok]
  decide +kernel
def t36908 : CertTree := (.advance 3 5 t68597)
theorem t36908_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,6,0,0,4] [] [] t36908 = true := by
  dsimp only [t36908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68597_ok]
  decide +kernel
def t36907 : CertTree := (.branch false t68592 [(3,t68593),(5,t68594),(7,t68595),(8,t68596)])
theorem t36907_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,6,0,0,4] [] [] t36907 = true := by
  dsimp only [t36907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68592_ok,t68593_ok,t68594_ok,t68595_ok,t68596_ok]
  decide +kernel
def t36906 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t36906_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,6,0,0,4] [7] [] t36906 = true := by
  decide +kernel
def t36905 : CertTree := (.branch false t68586 [(2,t68587),(3,t68588),(6,t68589),(7,t68590),(8,t68591)])
theorem t36905_ok : checkTreeNode 11 72 8 [2,3,0,0,1,6,0,0,0,4] [] [] t36905 = true := by
  dsimp only [t36905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68586_ok,t68587_ok,t68588_ok,t68589_ok,t68590_ok,t68591_ok]
  decide +kernel
def t17183 : CertTree := (.branch false t36906 [(2,t36907),(3,t36908),(5,t36909),(7,t36910),(8,t36911)])
theorem t17183_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,6,0,0,4] [] [] t17183 = true := by
  dsimp only [t17183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36906_ok,t36907_ok,t36908_ok,t36909_ok,t36910_ok,t36911_ok]
  decide +kernel
def t17182 : CertTree := (.advance 4 6 t36905)
theorem t17182_ok : checkTreeNode 11 72 7 [2,3,0,0,1,6,0,0,0,4] [] [] t17182 = true := by
  dsimp only [t17182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36905_ok]
  decide +kernel
end Pure11L72
