import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208305 : CertTree := (.conflictDup 6 8 8 11)
theorem t208305_ok : checkTreeNode 12 85 16 [1,9,2,0,8,5,15,6,14,4,3] [] [] t208305 = true := by
  decide +kernel
def t208304 : CertTree := (.conflictDup 0 4 7 11)
theorem t208304_ok : checkTreeNode 12 85 16 [1,9,2,15,8,5,0,6,14,4,3] [] [] t208304 = true := by
  decide +kernel
def t208303 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208303_ok : checkTreeNode 12 85 16 [1,9,2,0,8,5,0,6,14,4,3] [15] [] t208303 = true := by
  decide +kernel
def t208302 : CertTree := (.conflictDup 5 7 8 10)
theorem t208302_ok : checkTreeNode 12 85 16 [1,9,2,0,8,5,14,6,15,4,3] [] [] t208302 = true := by
  decide +kernel
def t208301 : CertTree := (.conflictDup 2 5 5 8)
theorem t208301_ok : checkTreeNode 12 85 16 [1,9,2,15,8,5,14,6,0,4,3] [] [] t208301 = true := by
  decide +kernel
def t208300 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208300_ok : checkTreeNode 12 85 16 [1,9,2,0,8,5,14,6,0,4,3] [15] [] t208300 = true := by
  decide +kernel
def t201939 : CertTree := (.branch false t208303 [(3,t208304),(6,t208305)])
theorem t201939_ok : checkTreeNode 12 85 15 [1,9,2,0,8,5,0,6,14,4,3] [] [] t201939 = true := by
  dsimp only [t201939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208303_ok,t208304_ok,t208305_ok]
  decide +kernel
def t201938 : CertTree := (.branch false t208300 [(3,t208301),(8,t208302)])
theorem t201938_ok : checkTreeNode 12 85 15 [1,9,2,0,8,5,14,6,0,4,3] [] [] t201938 = true := by
  dsimp only [t201938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208300_ok,t208301_ok,t208302_ok]
  decide +kernel
def t201937 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t201937_ok : checkTreeNode 12 85 15 [1,9,2,14,8,5,0,6,0,4,3] [] [] t201937 = true := by
  decide +kernel
def t201936 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201936_ok : checkTreeNode 12 85 15 [1,9,2,0,8,5,0,6,0,4,3] [14] [] t201936 = true := by
  decide +kernel
def t201935 : CertTree := (.conflictDup 5 7 8 10)
theorem t201935_ok : checkTreeNode 12 85 15 [1,8,2,0,12,5,13,6,14,4,3] [] [] t201935 = true := by
  decide +kernel
def t201934 : CertTree := (.conflictDup 1 4 5 8)
theorem t201934_ok : checkTreeNode 12 85 15 [1,8,2,14,12,5,13,6,0,4,3] [] [] t201934 = true := by
  decide +kernel
def t201933 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201933_ok : checkTreeNode 12 85 15 [1,8,2,0,12,5,13,6,0,4,3] [14] [] t201933 = true := by
  decide +kernel
def t201932 : CertTree := (.conflictDup 2 5 7 11)
theorem t201932_ok : checkTreeNode 12 85 15 [1,8,2,13,12,5,0,6,14,4,3] [] [] t201932 = true := by
  decide +kernel
def t201931 : CertTree := (.conflictDup 3 5 5 8)
theorem t201931_ok : checkTreeNode 12 85 15 [1,8,2,13,12,5,14,6,0,4,3] [] [] t201931 = true := by
  decide +kernel
def t201930 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201930_ok : checkTreeNode 12 85 15 [1,8,2,13,12,5,0,6,0,4,3] [14] [] t201930 = true := by
  decide +kernel
def t187450 : CertTree := (.branch false t201936 [(3,t201937),(6,t201938),(8,t201939)])
theorem t187450_ok : checkTreeNode 12 85 14 [1,9,2,0,8,5,0,6,0,4,3] [] [] t187450 = true := by
  dsimp only [t187450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201936_ok,t201937_ok,t201938_ok,t201939_ok]
  decide +kernel
def t187449 : CertTree := (.conflictDup 5 7 8 10)
theorem t187449_ok : checkTreeNode 12 85 14 [1,8,2,0,0,5,12,6,13,4,3] [] [] t187449 = true := by
  decide +kernel
def t187448 : CertTree := (.conflictDup 4 6 6 8)
theorem t187448_ok : checkTreeNode 12 85 14 [1,8,2,0,13,5,12,6,0,4,3] [] [] t187448 = true := by
  decide +kernel
def t187447 : CertTree := (.conflictDup 1 4 5 8)
theorem t187447_ok : checkTreeNode 12 85 14 [1,8,2,13,0,5,12,6,0,4,3] [] [] t187447 = true := by
  decide +kernel
def t187446 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t187446_ok : checkTreeNode 12 85 14 [1,8,2,0,0,5,12,6,0,4,3] [13] [] t187446 = true := by
  decide +kernel
def t187445 : CertTree := (.conflictDup 4 6 8 10)
theorem t187445_ok : checkTreeNode 12 85 14 [1,8,2,0,12,5,0,6,13,4,3] [] [] t187445 = true := by
  decide +kernel
def t187444 : CertTree := (.branch false t201933 [(3,t201934),(8,t201935)])
theorem t187444_ok : checkTreeNode 12 85 14 [1,8,2,0,12,5,13,6,0,4,3] [] [] t187444 = true := by
  dsimp only [t187444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201933_ok,t201934_ok,t201935_ok]
  decide +kernel
def t187443 : CertTree := (.branch false t201930 [(6,t201931),(8,t201932)])
theorem t187443_ok : checkTreeNode 12 85 14 [1,8,2,13,12,5,0,6,0,4,3] [] [] t187443 = true := by
  dsimp only [t187443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201930_ok,t201931_ok,t201932_ok]
  decide +kernel
def t187442 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t187442_ok : checkTreeNode 12 85 14 [1,8,2,0,12,5,0,6,0,4,3] [13] [] t187442 = true := by
  decide +kernel
def t159852 : CertTree := (.advance 4 6 t187450)
theorem t159852_ok : checkTreeNode 12 85 13 [1,9,2,0,8,5,0,6,0,4,3] [] [] t159852 = true := by
  dsimp only [t159852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187450_ok]
  decide +kernel
def t159851 : CertTree := (.dual 10000 [(1667,p 0x111ce61a48841842082102),(1666,p 0x4473986922106)] [])
theorem t159851_ok : checkTreeNode 12 85 13 [1,8,2,0,0,5,0,6,12,4,3] [] [] t159851 = true := by
  decide +kernel
def t159850 : CertTree := (.branch false t187446 [(3,t187447),(4,t187448),(8,t187449)])
theorem t159850_ok : checkTreeNode 12 85 13 [1,8,2,0,0,5,12,6,0,4,3] [] [] t159850 = true := by
  dsimp only [t159850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187446_ok,t187447_ok,t187448_ok,t187449_ok]
  decide +kernel
def t159849 : CertTree := (.branch false t187442 [(3,t187443),(6,t187444),(8,t187445)])
theorem t159849_ok : checkTreeNode 12 85 13 [1,8,2,0,12,5,0,6,0,4,3] [] [] t159849 = true := by
  dsimp only [t159849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187442_ok,t187443_ok,t187444_ok,t187445_ok]
  decide +kernel
def t159848 : CertTree := (.dual 10002 [(1667,p 0xb96941120e61a2948),(3333,p 0x739c294a)] [])
theorem t159848_ok : checkTreeNode 12 85 13 [1,8,2,12,0,5,0,6,0,4,3] [] [] t159848 = true := by
  decide +kernel
def t159847 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t159847_ok : checkTreeNode 12 85 13 [1,8,2,0,0,5,0,6,0,4,3] [12] [] t159847 = true := by
  decide +kernel
def t159846 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t159846_ok : checkTreeNode 12 85 13 [1,0,2,8,0,5,6,12,9,4,3] [] [] t159846 = true := by
  decide +kernel
def t159845 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t159845_ok : checkTreeNode 12 85 13 [1,0,2,8,12,5,6,0,9,4,3] [] [] t159845 = true := by
  decide +kernel
def t159844 : CertTree := (.conflictDup 0 2 8 10)
theorem t159844_ok : checkTreeNode 12 85 13 [1,12,2,8,0,5,6,0,9,4,3] [] [] t159844 = true := by
  decide +kernel
def t159843 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t159843_ok : checkTreeNode 12 85 13 [1,0,2,8,0,5,6,0,9,4,3] [12] [] t159843 = true := by
  decide +kernel
def t159842 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t159842_ok : checkTreeNode 12 85 13 [1,0,2,8,0,5,6,9,12,4,3] [] [] t159842 = true := by
  decide +kernel
def t159841 : CertTree := (.conflictDup 3 5 5 8)
theorem t159841_ok : checkTreeNode 12 85 13 [1,0,2,8,12,5,6,9,0,4,3] [] [] t159841 = true := by
  decide +kernel
def t159840 : CertTree := (.conflictDup 0 3 6 8)
theorem t159840_ok : checkTreeNode 12 85 13 [1,12,2,8,0,5,6,9,0,4,3] [] [] t159840 = true := by
  decide +kernel
def t159839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t159839_ok : checkTreeNode 12 85 13 [1,0,2,8,0,5,6,9,0,4,3] [12] [] t159839 = true := by
  decide +kernel
def t121177 : CertTree := (.advance 0 3 t159852)
theorem t121177_ok : checkTreeNode 12 85 12 [1,9,2,0,8,5,0,6,0,4,3] [] [] t121177 = true := by
  dsimp only [t121177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159852_ok]
  decide +kernel
def t121176 : CertTree := (.conflictDup 6 8 8 10)
theorem t121176_ok : checkTreeNode 12 85 12 [1,0,2,8,0,5,9,6,11,4,3] [] [] t121176 = true := by
  decide +kernel
def t121175 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t121175_ok : checkTreeNode 12 85 12 [1,0,2,8,11,5,9,6,0,4,3] [] [] t121175 = true := by
  decide +kernel
def t121174 : CertTree := (.conflictDup 0 3 5 7)
theorem t121174_ok : checkTreeNode 12 85 12 [1,11,2,8,0,5,9,6,0,4,3] [] [] t121174 = true := by
  decide +kernel
def t121173 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t121173_ok : checkTreeNode 12 85 12 [1,0,2,8,0,5,9,6,0,4,3] [11] [] t121173 = true := by
  decide +kernel
def t121172 : CertTree := (.branch false t159847 [(3,t159848),(4,t159849),(6,t159850),(8,t159851)])
theorem t121172_ok : checkTreeNode 12 85 12 [1,8,2,0,0,5,0,6,0,4,3] [] [] t121172 = true := by
  dsimp only [t121172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159847_ok,t159848_ok,t159849_ok,t159850_ok,t159851_ok]
  decide +kernel
def t121171 : CertTree := (.branch false t159843 [(1,t159844),(4,t159845),(7,t159846)])
theorem t121171_ok : checkTreeNode 12 85 12 [1,0,2,8,0,5,6,0,9,4,3] [] [] t121171 = true := by
  dsimp only [t121171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159843_ok,t159844_ok,t159845_ok,t159846_ok]
  decide +kernel
def t121170 : CertTree := (.branch false t159839 [(1,t159840),(4,t159841),(8,t159842)])
theorem t121170_ok : checkTreeNode 12 85 12 [1,0,2,8,0,5,6,9,0,4,3] [] [] t121170 = true := by
  dsimp only [t121170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159839_ok,t159840_ok,t159841_ok,t159842_ok]
  decide +kernel
def t83965 : CertTree := (.conflictDup 6 8 8 10)
theorem t83965_ok : checkTreeNode 12 85 11 [1,0,2,9,0,5,8,6,10,4,3] [] [] t83965 = true := by
  decide +kernel
def t83964 : CertTree := (.conflictDup 3 5 5 8)
theorem t83964_ok : checkTreeNode 12 85 11 [1,0,2,9,10,5,8,6,0,4,3] [] [] t83964 = true := by
  decide +kernel
def t83963 : CertTree := (.conflictDup 0 3 5 7)
theorem t83963_ok : checkTreeNode 12 85 11 [1,10,2,9,0,5,8,6,0,4,3] [] [] t83963 = true := by
  decide +kernel
def t83962 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t83962_ok : checkTreeNode 12 85 11 [1,0,2,9,0,5,8,6,0,4,3] [10] [] t83962 = true := by
  decide +kernel
def t83961 : CertTree := (.conflictDup 5 7 8 10)
theorem t83961_ok : checkTreeNode 12 85 11 [1,0,2,0,8,5,9,6,10,4,3] [] [] t83961 = true := by
  decide +kernel
def t83960 : CertTree := (.conflictDup 2 5 5 8)
theorem t83960_ok : checkTreeNode 12 85 11 [1,0,2,10,8,5,9,6,0,4,3] [] [] t83960 = true := by
  decide +kernel
def t83959 : CertTree := (.conflictDup 0 3 4 6)
theorem t83959_ok : checkTreeNode 12 85 11 [1,10,2,0,8,5,9,6,0,4,3] [] [] t83959 = true := by
  decide +kernel
def t83958 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83958_ok : checkTreeNode 12 85 11 [1,0,2,0,8,5,9,6,0,4,3] [10] [] t83958 = true := by
  decide +kernel
def t83957 : CertTree := (.advance 1 3 t121177)
theorem t83957_ok : checkTreeNode 12 85 11 [1,9,2,0,8,5,0,6,0,4,3] [] [] t83957 = true := by
  dsimp only [t83957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121177_ok]
  decide +kernel
def t83956 : CertTree := (.branch false t121173 [(1,t121174),(4,t121175),(8,t121176)])
theorem t83956_ok : checkTreeNode 12 85 11 [1,0,2,8,0,5,9,6,0,4,3] [] [] t83956 = true := by
  dsimp only [t83956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121173_ok,t121174_ok,t121175_ok,t121176_ok]
  decide +kernel
def t83955 : CertTree := (.advance 0 3 t121172)
theorem t83955_ok : checkTreeNode 12 85 11 [1,8,2,0,0,5,0,6,0,4,3] [] [] t83955 = true := by
  dsimp only [t83955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121172_ok]
  decide +kernel
def t83954 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t83954_ok : checkTreeNode 12 85 11 [1,0,2,0,9,5,6,10,8,4,3] [] [] t83954 = true := by
  decide +kernel
def t83953 : CertTree := (.conflictDup 2 4 8 10)
theorem t83953_ok : checkTreeNode 12 85 11 [1,0,2,10,9,5,6,0,8,4,3] [] [] t83953 = true := by
  decide +kernel
def t83952 : CertTree := (.conflictDup 1 3 8 10)
theorem t83952_ok : checkTreeNode 12 85 11 [1,10,2,0,9,5,6,0,8,4,3] [] [] t83952 = true := by
  decide +kernel
def t83951 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t83951_ok : checkTreeNode 12 85 11 [1,0,2,0,9,5,6,0,8,4,3] [10] [] t83951 = true := by
  decide +kernel
def t83950 : CertTree := (.advance 5 7 t121171)
theorem t83950_ok : checkTreeNode 12 85 11 [1,0,2,8,0,5,6,0,9,4,3] [] [] t83950 = true := by
  dsimp only [t83950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121171_ok]
  decide +kernel
def t83949 : CertTree := (.advance 5 7 t121170)
theorem t83949_ok : checkTreeNode 12 85 11 [1,0,2,8,0,5,6,9,0,4,3] [] [] t83949 = true := by
  dsimp only [t83949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121170_ok]
  decide +kernel
def t83948 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t83948_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,9,10,8,4,3] [] [] t83948 = true := by
  decide +kernel
def t83947 : CertTree := (.conflictDup 2 4 8 10)
theorem t83947_ok : checkTreeNode 12 85 11 [1,0,2,10,6,5,9,0,8,4,3] [] [] t83947 = true := by
  decide +kernel
def t83946 : CertTree := (.conflictDup 1 3 8 10)
theorem t83946_ok : checkTreeNode 12 85 11 [1,10,2,0,6,5,9,0,8,4,3] [] [] t83946 = true := by
  decide +kernel
def t83945 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t83945_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,9,0,8,4,3] [10] [] t83945 = true := by
  decide +kernel
def t83944 : CertTree := (.conflictDup 6 8 8 11)
theorem t83944_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,9,8,10,4,3] [] [] t83944 = true := by
  decide +kernel
def t83943 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t83943_ok : checkTreeNode 12 85 11 [1,0,2,10,6,5,9,8,0,4,3] [] [] t83943 = true := by
  decide +kernel
def t83942 : CertTree := (.conflictDup 0 2 4 6)
theorem t83942_ok : checkTreeNode 12 85 11 [1,10,2,0,6,5,9,8,0,4,3] [] [] t83942 = true := by
  decide +kernel
def t83941 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83941_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,9,8,0,4,3] [10] [] t83941 = true := by
  decide +kernel
def t83940 : CertTree := (.conflictDup 6 8 8 11)
theorem t83940_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,8,9,10,4,3] [] [] t83940 = true := by
  decide +kernel
def t83939 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t83939_ok : checkTreeNode 12 85 11 [1,0,2,10,6,5,8,9,0,4,3] [] [] t83939 = true := by
  decide +kernel
def t83938 : CertTree := (.conflictDup 0 3 5 7)
theorem t83938_ok : checkTreeNode 12 85 11 [1,10,2,0,6,5,8,9,0,4,3] [] [] t83938 = true := by
  decide +kernel
def t83937 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83937_ok : checkTreeNode 12 85 11 [1,0,2,0,6,5,8,9,0,4,3] [10] [] t83937 = true := by
  decide +kernel
def t48067 : CertTree := (.conflictDup 5 7 8 10)
theorem t48067_ok : checkTreeNode 12 85 10 [1,0,2,0,0,5,8,6,9,4,3] [] [] t48067 = true := by
  decide +kernel
def t48066 : CertTree := (.conflictDup 4 6 6 8)
theorem t48066_ok : checkTreeNode 12 85 10 [1,0,2,0,9,5,8,6,0,4,3] [] [] t48066 = true := by
  decide +kernel
def t48065 : CertTree := (.branch false t83962 [(1,t83963),(4,t83964),(8,t83965)])
theorem t48065_ok : checkTreeNode 12 85 10 [1,0,2,9,0,5,8,6,0,4,3] [] [] t48065 = true := by
  dsimp only [t48065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83962_ok,t83963_ok,t83964_ok,t83965_ok]
  decide +kernel
def t48064 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t48064_ok : checkTreeNode 12 85 10 [1,9,2,0,0,5,8,6,0,4,3] [] [] t48064 = true := by
  decide +kernel
def t48063 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48063_ok : checkTreeNode 12 85 10 [1,0,2,0,0,5,8,6,0,4,3] [9] [] t48063 = true := by
  decide +kernel
def t48062 : CertTree := (.conflictDup 4 6 8 10)
theorem t48062_ok : checkTreeNode 12 85 10 [1,0,2,0,8,5,0,6,9,4,3] [] [] t48062 = true := by
  decide +kernel
def t48061 : CertTree := (.branch false t83958 [(1,t83959),(3,t83960),(8,t83961)])
theorem t48061_ok : checkTreeNode 12 85 10 [1,0,2,0,8,5,9,6,0,4,3] [] [] t48061 = true := by
  dsimp only [t48061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83958_ok,t83959_ok,t83960_ok,t83961_ok]
  decide +kernel
def t48060 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t48060_ok : checkTreeNode 12 85 10 [1,0,2,9,8,5,0,6,0,4,3] [] [] t48060 = true := by
  decide +kernel
def t48059 : CertTree := (.advance 0 2 t83957)
theorem t48059_ok : checkTreeNode 12 85 10 [1,9,2,0,8,5,0,6,0,4,3] [] [] t48059 = true := by
  dsimp only [t48059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83957_ok]
  decide +kernel
def t48058 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t48058_ok : checkTreeNode 12 85 10 [1,0,2,0,8,5,0,6,0,4,3] [9] [] t48058 = true := by
  decide +kernel
def t48057 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t48057_ok : checkTreeNode 12 85 10 [1,0,2,8,0,5,0,6,9,4,3] [] [] t48057 = true := by
  decide +kernel
def t48056 : CertTree := (.advance 2 4 t83956)
theorem t48056_ok : checkTreeNode 12 85 10 [1,0,2,8,0,5,9,6,0,4,3] [] [] t48056 = true := by
  dsimp only [t48056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83956_ok]
  decide +kernel
def t48055 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t48055_ok : checkTreeNode 12 85 10 [1,0,2,8,9,5,0,6,0,4,3] [] [] t48055 = true := by
  decide +kernel
def t48054 : CertTree := (.conflictDup 0 2 2 4)
theorem t48054_ok : checkTreeNode 12 85 10 [1,9,2,8,0,5,0,6,0,4,3] [] [] t48054 = true := by
  decide +kernel
def t48053 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t48053_ok : checkTreeNode 12 85 10 [1,0,2,8,0,5,0,6,0,4,3] [9] [] t48053 = true := by
  decide +kernel
def t48052 : CertTree := (.advance 1 3 t83955)
theorem t48052_ok : checkTreeNode 12 85 10 [1,8,2,0,0,5,0,6,0,4,3] [] [] t48052 = true := by
  dsimp only [t48052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83955_ok]
  decide +kernel
def t48051 : CertTree := (.conflictDup 6 8 8 11)
theorem t48051_ok : checkTreeNode 12 85 10 [1,0,2,0,0,5,6,9,8,4,3] [] [] t48051 = true := by
  decide +kernel
def t48050 : CertTree := (.branch false t83951 [(1,t83952),(3,t83953),(7,t83954)])
theorem t48050_ok : checkTreeNode 12 85 10 [1,0,2,0,9,5,6,0,8,4,3] [] [] t48050 = true := by
  dsimp only [t48050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83951_ok,t83952_ok,t83953_ok,t83954_ok]
  decide +kernel
def t48049 : CertTree := (.conflictDup 2 4 5 7)
theorem t48049_ok : checkTreeNode 12 85 10 [1,0,2,9,0,5,6,0,8,4,3] [] [] t48049 = true := by
  decide +kernel
def t48048 : CertTree := (.conflictDup 0 3 8 10)
theorem t48048_ok : checkTreeNode 12 85 10 [1,9,2,0,0,5,6,0,8,4,3] [] [] t48048 = true := by
  decide +kernel
def t48047 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t48047_ok : checkTreeNode 12 85 10 [1,0,2,0,0,5,6,0,8,4,3] [9] [] t48047 = true := by
  decide +kernel
def t48046 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t48046_ok : checkTreeNode 12 85 10 [1,0,2,0,0,5,6,8,9,4,3] [] [] t48046 = true := by
  decide +kernel
def t48045 : CertTree := (.conflictDup 4 6 6 8)
theorem t48045_ok : checkTreeNode 12 85 10 [1,0,2,0,9,5,6,8,0,4,3] [] [] t48045 = true := by
  decide +kernel
def t48044 : CertTree := (.conflictDup 2 4 5 7)
theorem t48044_ok : checkTreeNode 12 85 10 [1,0,2,9,0,5,6,8,0,4,3] [] [] t48044 = true := by
  decide +kernel
def t48043 : CertTree := (.conflictDup 1 3 5 7)
theorem t48043_ok : checkTreeNode 12 85 10 [1,9,2,0,0,5,6,8,0,4,3] [] [] t48043 = true := by
  decide +kernel
def t48042 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48042_ok : checkTreeNode 12 85 10 [1,0,2,0,0,5,6,8,0,4,3] [9] [] t48042 = true := by
  decide +kernel
def t48041 : CertTree := (.conflictDup 4 6 8 10)
theorem t48041_ok : checkTreeNode 12 85 10 [1,0,2,0,8,5,6,0,9,4,3] [] [] t48041 = true := by
  decide +kernel
def t48040 : CertTree := (.dual 10006 [(455,p 0x5cb4a05a4e2d2614929120831a3082),(1136,p 0x16948910830e1882),(227,p 0x12948910830e1882)] [])
theorem t48040_ok : checkTreeNode 12 85 10 [1,0,2,0,8,5,6,9,0,4,3] [] [] t48040 = true := by
  decide +kernel
def t48039 : CertTree := (.conflictDup 2 4 5 7)
theorem t48039_ok : checkTreeNode 12 85 10 [1,0,2,9,8,5,6,0,0,4,3] [] [] t48039 = true := by
  decide +kernel
def t48038 : CertTree := (.conflictDup 1 3 5 7)
theorem t48038_ok : checkTreeNode 12 85 10 [1,9,2,0,8,5,6,0,0,4,3] [] [] t48038 = true := by
  decide +kernel
def t48037 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t48037_ok : checkTreeNode 12 85 10 [1,0,2,0,8,5,6,0,0,4,3] [9] [] t48037 = true := by
  decide +kernel
def t48036 : CertTree := (.advance 2 4 t83950)
theorem t48036_ok : checkTreeNode 12 85 10 [1,0,2,8,0,5,6,0,9,4,3] [] [] t48036 = true := by
  dsimp only [t48036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83950_ok]
  decide +kernel
def t48035 : CertTree := (.advance 2 4 t83949)
theorem t48035_ok : checkTreeNode 12 85 10 [1,0,2,8,0,5,6,9,0,4,3] [] [] t48035 = true := by
  dsimp only [t48035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83949_ok]
  decide +kernel
def t48034 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t48034_ok : checkTreeNode 12 85 10 [1,0,2,8,9,5,6,0,0,4,3] [] [] t48034 = true := by
  decide +kernel
def t48033 : CertTree := (.conflictDup 1 3 5 7)
theorem t48033_ok : checkTreeNode 12 85 10 [1,9,2,8,0,5,6,0,0,4,3] [] [] t48033 = true := by
  decide +kernel
def t48032 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t48032_ok : checkTreeNode 12 85 10 [1,0,2,8,0,5,6,0,0,4,3] [9] [] t48032 = true := by
  decide +kernel
def t48031 : CertTree := (.dual 10001 [(833,p 0x1120e60e728d14830e1882),(625,p 0x1120e60e728b14830e1882),(834,p 0x88e730b14830e1882),(208,p 0x1ce70e1882)] [])
theorem t48031_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,0,9,8,4,3] [] [] t48031 = true := by
  decide +kernel
def t48030 : CertTree := (.branch false t83945 [(1,t83946),(3,t83947),(7,t83948)])
theorem t48030_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,9,0,8,4,3] [] [] t48030 = true := by
  dsimp only [t48030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83945_ok,t83946_ok,t83947_ok,t83948_ok]
  decide +kernel
def t48029 : CertTree := (.conflictDup 3 5 8 11)
theorem t48029_ok : checkTreeNode 12 85 10 [1,0,2,9,6,5,0,0,8,4,3] [] [] t48029 = true := by
  decide +kernel
def t48028 : CertTree := (.conflictDup 0 3 8 10)
theorem t48028_ok : checkTreeNode 12 85 10 [1,9,2,0,6,5,0,0,8,4,3] [] [] t48028 = true := by
  decide +kernel
def t48027 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t48027_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,0,0,8,4,3] [9] [] t48027 = true := by
  decide +kernel
def t48026 : CertTree := (.dual 10001 [(833,p 0x1120e60e728d14830e1882),(625,p 0x1120e60e728b14830e1882),(834,p 0x88e730b14830e1882),(208,p 0x1ce70e1882)] [])
theorem t48026_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,0,8,9,4,3] [] [] t48026 = true := by
  decide +kernel
def t48025 : CertTree := (.branch false t83941 [(1,t83942),(3,t83943),(8,t83944)])
theorem t48025_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,9,8,0,4,3] [] [] t48025 = true := by
  dsimp only [t48025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83941_ok,t83942_ok,t83943_ok,t83944_ok]
  decide +kernel
def t48024 : CertTree := (.conflictDup 2 4 4 6)
theorem t48024_ok : checkTreeNode 12 85 10 [1,0,2,9,6,5,0,8,0,4,3] [] [] t48024 = true := by
  decide +kernel
def t48023 : CertTree := (.conflictDup 1 3 4 6)
theorem t48023_ok : checkTreeNode 12 85 10 [1,9,2,0,6,5,0,8,0,4,3] [] [] t48023 = true := by
  decide +kernel
def t48022 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t48022_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,0,8,0,4,3] [9] [] t48022 = true := by
  decide +kernel
def t48021 : CertTree := (.conflictDup 5 7 8 10)
theorem t48021_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,8,0,9,4,3] [] [] t48021 = true := by
  decide +kernel
def t48020 : CertTree := (.branch false t83937 [(1,t83938),(3,t83939),(8,t83940)])
theorem t48020_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,8,9,0,4,3] [] [] t48020 = true := by
  dsimp only [t48020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83937_ok,t83938_ok,t83939_ok,t83940_ok]
  decide +kernel
def t48019 : CertTree := (.conflictDup 2 4 4 6)
theorem t48019_ok : checkTreeNode 12 85 10 [1,0,2,9,6,5,8,0,0,4,3] [] [] t48019 = true := by
  decide +kernel
def t48018 : CertTree := (.conflictDup 1 3 4 6)
theorem t48018_ok : checkTreeNode 12 85 10 [1,9,2,0,6,5,8,0,0,4,3] [] [] t48018 = true := by
  decide +kernel
def t48017 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t48017_ok : checkTreeNode 12 85 10 [1,0,2,0,6,5,8,0,0,4,3] [9] [] t48017 = true := by
  decide +kernel
def t24611 : CertTree := (.dual 10001 [(143,p 0x2e59cc4cd1883122082),(857,p 0x2641cc3cd1883122082),(1000,p 0x2239cc34910830e1882)] [])
theorem t24611_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,0,8,6,4,3] [] [] t24611 = true := by
  decide +kernel
def t24610 : CertTree := (.conflictDup 5 7 8 11)
theorem t24610_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,8,0,6,4,3] [] [] t24610 = true := by
  decide +kernel
def t24609 : CertTree := (.conflictDup 4 6 8 11)
theorem t24609_ok : checkTreeNode 12 85 9 [1,0,2,0,8,5,0,0,6,4,3] [] [] t24609 = true := by
  decide +kernel
def t24608 : CertTree := (.conflictDup 2 4 8 10)
theorem t24608_ok : checkTreeNode 12 85 9 [1,0,2,8,0,5,0,0,6,4,3] [] [] t24608 = true := by
  decide +kernel
def t24607 : CertTree := (.conflictDup 1 3 8 10)
theorem t24607_ok : checkTreeNode 12 85 9 [1,8,2,0,0,5,0,0,6,4,3] [] [] t24607 = true := by
  decide +kernel
def t24606 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t24606_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,0,0,6,4,3] [8] [] t24606 = true := by
  decide +kernel
def t24605 : CertTree := (.dual 10001 [(143,p 0x2e59cc4cd1883122082),(857,p 0x2641cc3cd1883122082),(1000,p 0x2239cc34910830e1882)] [])
theorem t24605_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,0,6,8,4,3] [] [] t24605 = true := by
  decide +kernel
def t24604 : CertTree := (.branch false t48063 [(1,t48064),(3,t48065),(4,t48066),(8,t48067)])
theorem t24604_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,8,6,0,4,3] [] [] t24604 = true := by
  dsimp only [t24604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48063_ok,t48064_ok,t48065_ok,t48066_ok,t48067_ok]
  decide +kernel
def t24603 : CertTree := (.branch false t48058 [(1,t48059),(3,t48060),(6,t48061),(8,t48062)])
theorem t24603_ok : checkTreeNode 12 85 9 [1,0,2,0,8,5,0,6,0,4,3] [] [] t24603 = true := by
  dsimp only [t24603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48058_ok,t48059_ok,t48060_ok,t48061_ok,t48062_ok]
  decide +kernel
def t24602 : CertTree := (.branch false t48053 [(1,t48054),(4,t48055),(6,t48056),(8,t48057)])
theorem t24602_ok : checkTreeNode 12 85 9 [1,0,2,8,0,5,0,6,0,4,3] [] [] t24602 = true := by
  dsimp only [t24602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48053_ok,t48054_ok,t48055_ok,t48056_ok,t48057_ok]
  decide +kernel
def t24601 : CertTree := (.advance 0 2 t48052)
theorem t24601_ok : checkTreeNode 12 85 9 [1,8,2,0,0,5,0,6,0,4,3] [] [] t24601 = true := by
  dsimp only [t24601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48052_ok]
  decide +kernel
def t24600 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t24600_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,0,6,0,4,3] [8] [] t24600 = true := by
  decide +kernel
def t24599 : CertTree := (.branch false t48047 [(1,t48048),(3,t48049),(4,t48050),(7,t48051)])
theorem t24599_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,6,0,8,4,3] [] [] t24599 = true := by
  dsimp only [t24599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48047_ok,t48048_ok,t48049_ok,t48050_ok,t48051_ok]
  decide +kernel
def t24598 : CertTree := (.branch false t48042 [(1,t48043),(3,t48044),(4,t48045),(8,t48046)])
theorem t24598_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,6,8,0,4,3] [] [] t24598 = true := by
  dsimp only [t24598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48042_ok,t48043_ok,t48044_ok,t48045_ok,t48046_ok]
  decide +kernel
def t24597 : CertTree := (.branch false t48037 [(1,t48038),(3,t48039),(7,t48040),(8,t48041)])
theorem t24597_ok : checkTreeNode 12 85 9 [1,0,2,0,8,5,6,0,0,4,3] [] [] t24597 = true := by
  dsimp only [t24597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48037_ok,t48038_ok,t48039_ok,t48040_ok,t48041_ok]
  decide +kernel
def t24596 : CertTree := (.branch false t48032 [(1,t48033),(4,t48034),(7,t48035),(8,t48036)])
theorem t24596_ok : checkTreeNode 12 85 9 [1,0,2,8,0,5,6,0,0,4,3] [] [] t24596 = true := by
  dsimp only [t24596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48032_ok,t48033_ok,t48034_ok,t48035_ok,t48036_ok]
  decide +kernel
def t24595 : CertTree := (.conflictDup 0 3 5 7)
theorem t24595_ok : checkTreeNode 12 85 9 [1,8,2,0,0,5,6,0,0,4,3] [] [] t24595 = true := by
  decide +kernel
def t24594 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t24594_ok : checkTreeNode 12 85 9 [1,0,2,0,0,5,6,0,0,4,3] [8] [] t24594 = true := by
  decide +kernel
def t24593 : CertTree := (.branch false t48027 [(1,t48028),(3,t48029),(6,t48030),(7,t48031)])
theorem t24593_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,0,0,8,4,3] [] [] t24593 = true := by
  dsimp only [t24593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48027_ok,t48028_ok,t48029_ok,t48030_ok,t48031_ok]
  decide +kernel
def t24592 : CertTree := (.branch false t48022 [(1,t48023),(3,t48024),(6,t48025),(8,t48026)])
theorem t24592_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,0,8,0,4,3] [] [] t24592 = true := by
  dsimp only [t24592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48022_ok,t48023_ok,t48024_ok,t48025_ok,t48026_ok]
  decide +kernel
def t24591 : CertTree := (.branch false t48017 [(1,t48018),(3,t48019),(7,t48020),(8,t48021)])
theorem t24591_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,8,0,0,4,3] [] [] t24591 = true := by
  dsimp only [t24591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48017_ok,t48018_ok,t48019_ok,t48020_ok,t48021_ok]
  decide +kernel
def t24590 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t24590_ok : checkTreeNode 12 85 9 [1,0,2,8,6,5,0,0,0,4,3] [] [] t24590 = true := by
  decide +kernel
def t24589 : CertTree := (.conflictDup 0 3 4 6)
theorem t24589_ok : checkTreeNode 12 85 9 [1,8,2,0,6,5,0,0,0,4,3] [] [] t24589 = true := by
  decide +kernel
def t24588 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t24588_ok : checkTreeNode 12 85 9 [1,0,2,0,6,5,0,0,0,4,3] [8] [] t24588 = true := by
  decide +kernel
def t11968 : CertTree := (.branch false t24606 [(1,t24607),(3,t24608),(4,t24609),(6,t24610),(7,t24611)])
theorem t11968_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,0,0,6,4,3] [] [] t11968 = true := by
  dsimp only [t11968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24606_ok,t24607_ok,t24608_ok,t24609_ok,t24610_ok,t24611_ok]
  decide +kernel
def t11967 : CertTree := (.branch false t24600 [(1,t24601),(3,t24602),(4,t24603),(6,t24604),(8,t24605)])
theorem t11967_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,0,6,0,4,3] [] [] t11967 = true := by
  dsimp only [t11967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24600_ok,t24601_ok,t24602_ok,t24603_ok,t24604_ok,t24605_ok]
  decide +kernel
def t11966 : CertTree := (.branch false t24594 [(1,t24595),(3,t24596),(4,t24597),(7,t24598),(8,t24599)])
theorem t11966_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,6,0,0,4,3] [] [] t11966 = true := by
  dsimp only [t11966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24594_ok,t24595_ok,t24596_ok,t24597_ok,t24598_ok,t24599_ok]
  decide +kernel
def t11965 : CertTree := (.branch false t24588 [(1,t24589),(3,t24590),(6,t24591),(7,t24592),(8,t24593)])
theorem t11965_ok : checkTreeNode 12 85 8 [1,0,2,0,6,5,0,0,0,4,3] [] [] t11965 = true := by
  dsimp only [t11965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24588_ok,t24589_ok,t24590_ok,t24591_ok,t24592_ok,t24593_ok]
  decide +kernel
def t4946 : CertTree := (.advance 9 11 t11968)
theorem t4946_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,0,6,4,3] [] [] t4946 = true := by
  dsimp only [t4946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11968_ok]
  decide +kernel
def t4945 : CertTree := (.advance 9 11 t11967)
theorem t4945_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,6,0,4,3] [] [] t4945 = true := by
  dsimp only [t4945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11967_ok]
  decide +kernel
def t4944 : CertTree := (.advance 9 11 t11966)
theorem t4944_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,6,0,0,4,3] [] [] t4944 = true := by
  dsimp only [t4944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11966_ok]
  decide +kernel
def t4943 : CertTree := (.advance 9 11 t11965)
theorem t4943_ok : checkTreeNode 12 85 7 [1,0,2,0,6,5,0,0,0,4,3] [] [] t4943 = true := by
  dsimp only [t4943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11965_ok]
  decide +kernel
def t4942 : CertTree := (.dual 10002 [(1111,p 0x175d320e61e314818a3122082),(556,p 0x174d120e61a294814a3122082)] [])
theorem t4942_ok : checkTreeNode 12 85 7 [1,0,2,6,0,5,0,0,0,4,3] [] [] t4942 = true := by
  decide +kernel
def t4941 : CertTree := (.conflictDup 0 2 9 11)
theorem t4941_ok : checkTreeNode 12 85 7 [1,6,2,0,0,5,0,0,0,4,3] [] [] t4941 = true := by
  decide +kernel
def t4940 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t4940_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,0,0,0,4,3] [6] [] t4940 = true := by
  decide +kernel
def t1730 : CertTree := (.branch false t4940 [(1,t4941),(3,t4942),(4,t4943),(6,t4944),(7,t4945),(8,t4946)])
theorem t1730_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,0,0,0,4,3] [] [] t1730 = true := by
  dsimp only [t1730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4940_ok,t4941_ok,t4942_ok,t4943_ok,t4944_ok,t4945_ok,t4946_ok]
  decide +kernel
end Pure12L85
