import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189939 : CertTree := (.conflictDup 3 5 8 10)
theorem t189939_ok : checkTreeNode 12 85 14 [1,8,10,12,5,6,0,2,13,4,3] [] [] t189939 = true := by
  decide +kernel
def t189938 : CertTree := (.conflictDup 0 3 5 7)
theorem t189938_ok : checkTreeNode 12 85 14 [1,8,10,12,5,6,13,2,0,4,3] [] [] t189938 = true := by
  decide +kernel
def t189937 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t189937_ok : checkTreeNode 12 85 14 [1,8,10,12,5,6,0,2,0,4,3] [13] [] t189937 = true := by
  decide +kernel
def t189936 : CertTree := (.conflictDup 0 3 7 9)
theorem t189936_ok : checkTreeNode 12 85 14 [1,8,6,0,5,11,10,2,13,4,3] [] [] t189936 = true := by
  decide +kernel
def t189935 : CertTree := (.conflictDup 0 4 4 8)
theorem t189935_ok : checkTreeNode 12 85 14 [1,8,6,13,5,11,10,2,0,4,3] [] [] t189935 = true := by
  decide +kernel
def t189934 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189934_ok : checkTreeNode 12 85 14 [1,8,6,0,5,11,10,2,0,4,3] [13] [] t189934 = true := by
  decide +kernel
def t163890 : CertTree := (.conflictDup 3 6 8 11)
theorem t163890_ok : checkTreeNode 12 85 13 [1,9,0,8,5,6,0,2,12,4,3] [] [] t163890 = true := by
  decide +kernel
def t163889 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t163889_ok : checkTreeNode 12 85 13 [1,9,0,8,5,6,12,2,0,4,3] [] [] t163889 = true := by
  decide +kernel
def t163888 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t163888_ok : checkTreeNode 12 85 13 [1,9,12,8,5,6,0,2,0,4,3] [] [] t163888 = true := by
  decide +kernel
def t163887 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163887_ok : checkTreeNode 12 85 13 [1,9,0,8,5,6,0,2,0,4,3] [12] [] t163887 = true := by
  decide +kernel
def t163886 : CertTree := (.conflictDup 0 3 7 10)
theorem t163886_ok : checkTreeNode 12 85 13 [1,9,8,0,5,6,0,2,12,4,3] [] [] t163886 = true := by
  decide +kernel
def t163885 : CertTree := (.conflictDup 0 3 5 7)
theorem t163885_ok : checkTreeNode 12 85 13 [1,9,8,0,5,6,12,2,0,4,3] [] [] t163885 = true := by
  decide +kernel
def t163884 : CertTree := (.conflictDup 1 3 3 5)
theorem t163884_ok : checkTreeNode 12 85 13 [1,9,8,12,5,6,0,2,0,4,3] [] [] t163884 = true := by
  decide +kernel
def t163883 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163883_ok : checkTreeNode 12 85 13 [1,9,8,0,5,6,0,2,0,4,3] [12] [] t163883 = true := by
  decide +kernel
def t163882 : CertTree := (.conflictDup 3 6 7 11)
theorem t163882_ok : checkTreeNode 12 85 13 [1,8,0,10,5,6,0,2,12,4,3] [] [] t163882 = true := by
  decide +kernel
def t163881 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t163881_ok : checkTreeNode 12 85 13 [1,8,0,10,5,6,12,2,0,4,3] [] [] t163881 = true := by
  decide +kernel
def t163880 : CertTree := (.conflictDup 0 3 3 6)
theorem t163880_ok : checkTreeNode 12 85 13 [1,8,12,10,5,6,0,2,0,4,3] [] [] t163880 = true := by
  decide +kernel
def t163879 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163879_ok : checkTreeNode 12 85 13 [1,8,0,10,5,6,0,2,0,4,3] [12] [] t163879 = true := by
  decide +kernel
def t163878 : CertTree := (.conflictDup 0 3 8 11)
theorem t163878_ok : checkTreeNode 12 85 13 [1,8,10,0,5,6,0,2,12,4,3] [] [] t163878 = true := by
  decide +kernel
def t163877 : CertTree := (.conflictDup 1 3 5 7)
theorem t163877_ok : checkTreeNode 12 85 13 [1,8,10,0,5,6,12,2,0,4,3] [] [] t163877 = true := by
  decide +kernel
def t163876 : CertTree := (.branch false t189937 [(6,t189938),(8,t189939)])
theorem t163876_ok : checkTreeNode 12 85 13 [1,8,10,12,5,6,0,2,0,4,3] [] [] t163876 = true := by
  dsimp only [t163876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189937_ok,t189938_ok,t189939_ok]
  decide +kernel
def t163875 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163875_ok : checkTreeNode 12 85 13 [1,8,10,0,5,6,0,2,0,4,3] [12] [] t163875 = true := by
  decide +kernel
def t163874 : CertTree := (.conflictDup 3 6 8 11)
theorem t163874_ok : checkTreeNode 12 85 13 [1,9,0,6,5,8,0,2,12,4,3] [] [] t163874 = true := by
  decide +kernel
def t163873 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t163873_ok : checkTreeNode 12 85 13 [1,9,0,6,5,8,12,2,0,4,3] [] [] t163873 = true := by
  decide +kernel
def t163872 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t163872_ok : checkTreeNode 12 85 13 [1,9,12,6,5,8,0,2,0,4,3] [] [] t163872 = true := by
  decide +kernel
def t163871 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163871_ok : checkTreeNode 12 85 13 [1,9,0,6,5,8,0,2,0,4,3] [12] [] t163871 = true := by
  decide +kernel
def t163870 : CertTree := (.conflictDup 3 6 7 11)
theorem t163870_ok : checkTreeNode 12 85 13 [1,8,0,6,5,10,0,2,12,4,3] [] [] t163870 = true := by
  decide +kernel
def t163869 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t163869_ok : checkTreeNode 12 85 13 [1,8,0,6,5,10,12,2,0,4,3] [] [] t163869 = true := by
  decide +kernel
def t163868 : CertTree := (.conflictDup 0 3 3 6)
theorem t163868_ok : checkTreeNode 12 85 13 [1,8,12,6,5,10,0,2,0,4,3] [] [] t163868 = true := by
  decide +kernel
def t163867 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163867_ok : checkTreeNode 12 85 13 [1,8,0,6,5,10,0,2,0,4,3] [12] [] t163867 = true := by
  decide +kernel
def t163866 : CertTree := (.branch false t189934 [(3,t189935),(8,t189936)])
theorem t163866_ok : checkTreeNode 12 85 13 [1,8,6,0,5,11,10,2,0,4,3] [] [] t163866 = true := by
  dsimp only [t163866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189934_ok,t189935_ok,t189936_ok]
  decide +kernel
def t126384 : CertTree := (.branch false t163887 [(2,t163888),(6,t163889),(8,t163890)])
theorem t126384_ok : checkTreeNode 12 85 12 [1,9,0,8,5,6,0,2,0,4,3] [] [] t126384 = true := by
  dsimp only [t126384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163887_ok,t163888_ok,t163889_ok,t163890_ok]
  decide +kernel
def t126383 : CertTree := (.branch false t163883 [(3,t163884),(6,t163885),(8,t163886)])
theorem t126383_ok : checkTreeNode 12 85 12 [1,9,8,0,5,6,0,2,0,4,3] [] [] t126383 = true := by
  dsimp only [t126383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163883_ok,t163884_ok,t163885_ok,t163886_ok]
  decide +kernel
def t126382 : CertTree := (.branch false t163879 [(2,t163880),(6,t163881),(8,t163882)])
theorem t126382_ok : checkTreeNode 12 85 12 [1,8,0,10,5,6,0,2,0,4,3] [] [] t126382 = true := by
  dsimp only [t126382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163879_ok,t163880_ok,t163881_ok,t163882_ok]
  decide +kernel
def t126381 : CertTree := (.branch false t163875 [(3,t163876),(6,t163877),(8,t163878)])
theorem t126381_ok : checkTreeNode 12 85 12 [1,8,10,0,5,6,0,2,0,4,3] [] [] t126381 = true := by
  dsimp only [t126381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163875_ok,t163876_ok,t163877_ok,t163878_ok]
  decide +kernel
def t126380 : CertTree := (.branch false t163871 [(2,t163872),(6,t163873),(8,t163874)])
theorem t126380_ok : checkTreeNode 12 85 12 [1,9,0,6,5,8,0,2,0,4,3] [] [] t126380 = true := by
  dsimp only [t126380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163871_ok,t163872_ok,t163873_ok,t163874_ok]
  decide +kernel
def t126379 : CertTree := (.branch false t163867 [(2,t163868),(6,t163869),(8,t163870)])
theorem t126379_ok : checkTreeNode 12 85 12 [1,8,0,6,5,10,0,2,0,4,3] [] [] t126379 = true := by
  dsimp only [t126379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163867_ok,t163868_ok,t163869_ok,t163870_ok]
  decide +kernel
def t126378 : CertTree := (.conflictDup 1 3 8 10)
theorem t126378_ok : checkTreeNode 12 85 12 [1,9,6,0,5,8,0,2,11,4,3] [] [] t126378 = true := by
  decide +kernel
def t126377 : CertTree := (.conflictDup 4 6 6 8)
theorem t126377_ok : checkTreeNode 12 85 12 [1,9,6,0,5,8,11,2,0,4,3] [] [] t126377 = true := by
  decide +kernel
def t126376 : CertTree := (.conflictDup 0 3 3 5)
theorem t126376_ok : checkTreeNode 12 85 12 [1,9,6,11,5,8,0,2,0,4,3] [] [] t126376 = true := by
  decide +kernel
def t126375 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126375_ok : checkTreeNode 12 85 12 [1,9,6,0,5,8,0,2,0,4,3] [11] [] t126375 = true := by
  decide +kernel
def t126374 : CertTree := (.conflictDup 0 3 8 10)
theorem t126374_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,10,2,11,4,3] [] [] t126374 = true := by
  decide +kernel
def t126373 : CertTree := (.advance 6 8 t163866)
theorem t126373_ok : checkTreeNode 12 85 12 [1,8,6,0,5,11,10,2,0,4,3] [] [] t126373 = true := by
  dsimp only [t126373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163866_ok]
  decide +kernel
def t126372 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t126372_ok : checkTreeNode 12 85 12 [1,8,6,11,5,0,10,2,0,4,3] [] [] t126372 = true := by
  decide +kernel
def t126371 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t126371_ok : checkTreeNode 12 85 12 [1,8,6,0,5,0,10,2,0,4,3] [11] [] t126371 = true := by
  decide +kernel
def t89282 : CertTree := (.advance 4 6 t126384)
theorem t89282_ok : checkTreeNode 12 85 11 [1,9,0,8,5,6,0,2,0,4,3] [] [] t89282 = true := by
  dsimp only [t89282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126384_ok]
  decide +kernel
def t89281 : CertTree := (.advance 4 6 t126383)
theorem t89281_ok : checkTreeNode 12 85 11 [1,9,8,0,5,6,0,2,0,4,3] [] [] t89281 = true := by
  dsimp only [t89281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126383_ok]
  decide +kernel
def t89280 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t89280_ok : checkTreeNode 12 85 11 [1,8,0,0,5,6,0,2,10,4,3] [] [] t89280 = true := by
  decide +kernel
def t89279 : CertTree := (.dual 10003 [(1429,p 0x172d2812938d24318818c2),(4285,p 0x1218c6)] [])
theorem t89279_ok : checkTreeNode 12 85 11 [1,8,0,0,5,6,10,2,0,4,3] [] [] t89279 = true := by
  decide +kernel
def t89278 : CertTree := (.advance 4 6 t126382)
theorem t89278_ok : checkTreeNode 12 85 11 [1,8,0,10,5,6,0,2,0,4,3] [] [] t89278 = true := by
  dsimp only [t89278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126382_ok]
  decide +kernel
def t89277 : CertTree := (.advance 4 6 t126381)
theorem t89277_ok : checkTreeNode 12 85 11 [1,8,10,0,5,6,0,2,0,4,3] [] [] t89277 = true := by
  dsimp only [t89277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126381_ok]
  decide +kernel
def t89276 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t89276_ok : checkTreeNode 12 85 11 [1,8,0,0,5,6,0,2,0,4,3] [10] [] t89276 = true := by
  decide +kernel
def t89275 : CertTree := (.advance 3 5 t126380)
theorem t89275_ok : checkTreeNode 12 85 11 [1,9,0,6,5,8,0,2,0,4,3] [] [] t89275 = true := by
  dsimp only [t89275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126380_ok]
  decide +kernel
def t89274 : CertTree := (.dual 10002 [(1429,p 0x13446314318824418820c2),(1428,p 0x1134631418c6)] [])
theorem t89274_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,0,2,10,4,3] [] [] t89274 = true := by
  decide +kernel
def t89273 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t89273_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,10,2,0,4,3] [] [] t89273 = true := by
  decide +kernel
def t89272 : CertTree := (.advance 3 5 t126379)
theorem t89272_ok : checkTreeNode 12 85 11 [1,8,0,6,5,10,0,2,0,4,3] [] [] t89272 = true := by
  dsimp only [t89272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126379_ok]
  decide +kernel
def t89271 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t89271_ok : checkTreeNode 12 85 11 [1,8,10,6,5,0,0,2,0,4,3] [] [] t89271 = true := by
  decide +kernel
def t89270 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t89270_ok : checkTreeNode 12 85 11 [1,8,0,6,5,0,0,2,0,4,3] [10] [] t89270 = true := by
  decide +kernel
def t89269 : CertTree := (.conflictDup 5 7 8 11)
theorem t89269_ok : checkTreeNode 12 85 11 [1,0,6,0,5,8,9,2,10,4,3] [] [] t89269 = true := by
  decide +kernel
def t89268 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t89268_ok : checkTreeNode 12 85 11 [1,0,6,10,5,8,9,2,0,4,3] [] [] t89268 = true := by
  decide +kernel
def t89267 : CertTree := (.conflictDup 0 2 6 8)
theorem t89267_ok : checkTreeNode 12 85 11 [1,10,6,0,5,8,9,2,0,4,3] [] [] t89267 = true := by
  decide +kernel
def t89266 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t89266_ok : checkTreeNode 12 85 11 [1,0,6,0,5,8,9,2,0,4,3] [10] [] t89266 = true := by
  decide +kernel
def t89265 : CertTree := (.branch false t126375 [(3,t126376),(6,t126377),(8,t126378)])
theorem t89265_ok : checkTreeNode 12 85 11 [1,9,6,0,5,8,0,2,0,4,3] [] [] t89265 = true := by
  dsimp only [t89265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126375_ok,t126376_ok,t126377_ok,t126378_ok]
  decide +kernel
def t89264 : CertTree := (.conflictDup 1 3 8 10)
theorem t89264_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,0,2,10,4,3] [] [] t89264 = true := by
  decide +kernel
def t89263 : CertTree := (.branch false t126371 [(3,t126372),(5,t126373),(8,t126374)])
theorem t89263_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,10,2,0,4,3] [] [] t89263 = true := by
  dsimp only [t89263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126371_ok,t126372_ok,t126373_ok,t126374_ok]
  decide +kernel
def t89262 : CertTree := (.conflictDup 0 3 4 6)
theorem t89262_ok : checkTreeNode 12 85 11 [1,8,6,0,5,10,0,2,0,4,3] [] [] t89262 = true := by
  decide +kernel
def t89261 : CertTree := (.conflictDup 0 3 3 5)
theorem t89261_ok : checkTreeNode 12 85 11 [1,8,6,10,5,0,0,2,0,4,3] [] [] t89261 = true := by
  decide +kernel
def t89260 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t89260_ok : checkTreeNode 12 85 11 [1,8,6,0,5,0,0,2,0,4,3] [10] [] t89260 = true := by
  decide +kernel
def t53214 : CertTree := (.conflictDup 3 5 8 10)
theorem t53214_ok : checkTreeNode 12 85 10 [1,0,0,8,5,6,0,2,9,4,3] [] [] t53214 = true := by
  decide +kernel
def t53213 : CertTree := (.conflictDup 4 6 6 8)
theorem t53213_ok : checkTreeNode 12 85 10 [1,0,0,8,5,6,9,2,0,4,3] [] [] t53213 = true := by
  decide +kernel
def t53212 : CertTree := (.dual 10004 [(455,p 0x2e5a505c939841ca1ce4162882),(909,p 0x172d282241cc1ce5122082),(454,p 0x1ce70a1082)] [])
theorem t53212_ok : checkTreeNode 12 85 10 [1,0,9,8,5,6,0,2,0,4,3] [] [] t53212 = true := by
  decide +kernel
def t53211 : CertTree := (.advance 0 2 t89282)
theorem t53211_ok : checkTreeNode 12 85 10 [1,9,0,8,5,6,0,2,0,4,3] [] [] t53211 = true := by
  dsimp only [t53211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89282_ok]
  decide +kernel
def t53210 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t53210_ok : checkTreeNode 12 85 10 [1,0,0,8,5,6,0,2,0,4,3] [9] [] t53210 = true := by
  decide +kernel
def t53209 : CertTree := (.conflictDup 4 6 7 9)
theorem t53209_ok : checkTreeNode 12 85 10 [1,0,8,0,5,6,0,2,9,4,3] [] [] t53209 = true := by
  decide +kernel
def t53208 : CertTree := (.conflictDup 4 6 6 8)
theorem t53208_ok : checkTreeNode 12 85 10 [1,0,8,0,5,6,9,2,0,4,3] [] [] t53208 = true := by
  decide +kernel
def t53207 : CertTree := (.dual 10002 [(833,p 0x172d282241cc20e5122082),(834,p 0x172d282241cc20e50e1882)] [])
theorem t53207_ok : checkTreeNode 12 85 10 [1,0,8,9,5,6,0,2,0,4,3] [] [] t53207 = true := by
  decide +kernel
def t53206 : CertTree := (.advance 0 2 t89281)
theorem t53206_ok : checkTreeNode 12 85 10 [1,9,8,0,5,6,0,2,0,4,3] [] [] t53206 = true := by
  dsimp only [t53206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89281_ok]
  decide +kernel
def t53205 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53205_ok : checkTreeNode 12 85 10 [1,0,8,0,5,6,0,2,0,4,3] [9] [] t53205 = true := by
  decide +kernel
def t53204 : CertTree := (.branch false t89276 [(2,t89277),(3,t89278),(6,t89279),(8,t89280)])
theorem t53204_ok : checkTreeNode 12 85 10 [1,8,0,0,5,6,0,2,0,4,3] [] [] t53204 = true := by
  dsimp only [t53204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89276_ok,t89277_ok,t89278_ok,t89279_ok,t89280_ok]
  decide +kernel
def t53203 : CertTree := (.conflictDup 4 6 8 10)
theorem t53203_ok : checkTreeNode 12 85 10 [1,0,0,6,5,8,0,2,9,4,3] [] [] t53203 = true := by
  decide +kernel
def t53202 : CertTree := (.conflictDup 3 5 6 8)
theorem t53202_ok : checkTreeNode 12 85 10 [1,0,0,6,5,8,9,2,0,4,3] [] [] t53202 = true := by
  decide +kernel
def t53201 : CertTree := (.dual 10004 [(455,p 0x2e5a505c939841ca1ce4162882),(909,p 0x172d282241cc1ce5122082),(454,p 0x1ce70a1082)] [])
theorem t53201_ok : checkTreeNode 12 85 10 [1,0,9,6,5,8,0,2,0,4,3] [] [] t53201 = true := by
  decide +kernel
def t53200 : CertTree := (.advance 0 2 t89275)
theorem t53200_ok : checkTreeNode 12 85 10 [1,9,0,6,5,8,0,2,0,4,3] [] [] t53200 = true := by
  dsimp only [t53200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89275_ok]
  decide +kernel
def t53199 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t53199_ok : checkTreeNode 12 85 10 [1,0,0,6,5,8,0,2,0,4,3] [9] [] t53199 = true := by
  decide +kernel
def t53198 : CertTree := (.branch false t89270 [(2,t89271),(5,t89272),(6,t89273),(8,t89274)])
theorem t53198_ok : checkTreeNode 12 85 10 [1,8,0,6,5,0,0,2,0,4,3] [] [] t53198 = true := by
  dsimp only [t53198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89270_ok,t89271_ok,t89272_ok,t89273_ok,t89274_ok]
  decide +kernel
def t53197 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t53197_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,8,2,9,4,3] [] [] t53197 = true := by
  decide +kernel
def t53196 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t53196_ok : checkTreeNode 12 85 10 [1,0,6,0,5,9,8,2,0,4,3] [] [] t53196 = true := by
  decide +kernel
def t53195 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t53195_ok : checkTreeNode 12 85 10 [1,0,6,9,5,0,8,2,0,4,3] [] [] t53195 = true := by
  decide +kernel
def t53194 : CertTree := (.conflictDup 0 2 6 8)
theorem t53194_ok : checkTreeNode 12 85 10 [1,9,6,0,5,0,8,2,0,4,3] [] [] t53194 = true := by
  decide +kernel
def t53193 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t53193_ok : checkTreeNode 12 85 10 [1,0,6,0,5,0,8,2,0,4,3] [9] [] t53193 = true := by
  decide +kernel
def t53192 : CertTree := (.conflictDup 4 6 8 10)
theorem t53192_ok : checkTreeNode 12 85 10 [1,0,6,0,5,8,0,2,9,4,3] [] [] t53192 = true := by
  decide +kernel
def t53191 : CertTree := (.branch false t89266 [(1,t89267),(3,t89268),(8,t89269)])
theorem t53191_ok : checkTreeNode 12 85 10 [1,0,6,0,5,8,9,2,0,4,3] [] [] t53191 = true := by
  dsimp only [t53191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89266_ok,t89267_ok,t89268_ok,t89269_ok]
  decide +kernel
def t53190 : CertTree := (.dual 10004 [(455,p 0x2e5a505c939841ca1ce4162882),(909,p 0x172d282241cc1ce5122082),(454,p 0x1ce70a1082)] [])
theorem t53190_ok : checkTreeNode 12 85 10 [1,0,6,9,5,8,0,2,0,4,3] [] [] t53190 = true := by
  decide +kernel
def t53189 : CertTree := (.advance 0 2 t89265)
theorem t53189_ok : checkTreeNode 12 85 10 [1,9,6,0,5,8,0,2,0,4,3] [] [] t53189 = true := by
  dsimp only [t53189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89265_ok]
  decide +kernel
def t53188 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t53188_ok : checkTreeNode 12 85 10 [1,0,6,0,5,8,0,2,0,4,3] [9] [] t53188 = true := by
  decide +kernel
def t53187 : CertTree := (.branch false t89260 [(3,t89261),(5,t89262),(6,t89263),(8,t89264)])
theorem t53187_ok : checkTreeNode 12 85 10 [1,8,6,0,5,0,0,2,0,4,3] [] [] t53187 = true := by
  dsimp only [t53187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89260_ok,t89261_ok,t89262_ok,t89263_ok,t89264_ok]
  decide +kernel
def t28226 : CertTree := (.dual 10001 [(234,p 0x2e59cc1ce51e6922082),(351,p 0x2a39cc1ce51a5922082),(351,p 0x2639cc1ce51a58e1882),(204,p 0x2639cc1ce51a48e1882),(410,p 0xf1ce61648e1882),(146,p 0xf1ce61648a1082),(29,p 0xf1ce61638a1082),(1140,p 0x1ce71238a1082)] [])
theorem t28226_ok : checkTreeNode 12 85 9 [1,0,0,0,5,6,0,2,8,4,3] [] [] t28226 = true := by
  decide +kernel
def t28225 : CertTree := (.dual 10005 [(429,p 0xb96940b49c5a4c2d252289a3082),(238,p 0xb96940b49c5a4c2d25226962882),(285,p 0x1238a1082),(1334,p 0x38a1082),(285,p 0xa1082)] [])
theorem t28225_ok : checkTreeNode 12 85 9 [1,0,0,0,5,6,8,2,0,4,3] [] [] t28225 = true := by
  decide +kernel
def t28224 : CertTree := (.branch false t53210 [(1,t53211),(2,t53212),(6,t53213),(8,t53214)])
theorem t28224_ok : checkTreeNode 12 85 9 [1,0,0,8,5,6,0,2,0,4,3] [] [] t28224 = true := by
  dsimp only [t28224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53210_ok,t53211_ok,t53212_ok,t53213_ok,t53214_ok]
  decide +kernel
def t28223 : CertTree := (.branch false t53205 [(1,t53206),(3,t53207),(6,t53208),(8,t53209)])
theorem t28223_ok : checkTreeNode 12 85 9 [1,0,8,0,5,6,0,2,0,4,3] [] [] t28223 = true := by
  dsimp only [t28223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53205_ok,t53206_ok,t53207_ok,t53208_ok,t53209_ok]
  decide +kernel
def t28222 : CertTree := (.advance 0 2 t53204)
theorem t28222_ok : checkTreeNode 12 85 9 [1,8,0,0,5,6,0,2,0,4,3] [] [] t28222 = true := by
  dsimp only [t28222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53204_ok]
  decide +kernel
def t28221 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t28221_ok : checkTreeNode 12 85 9 [1,0,0,0,5,6,0,2,0,4,3] [8] [] t28221 = true := by
  decide +kernel
def t28220 : CertTree := (.dual 10001 [(234,p 0x2eb8e62873106922082),(351,p 0x2a78e62863105922082),(351,p 0x2678e628631058e1882),(204,p 0x2678e628631048e1882),(410,p 0xf3c631448e1882),(146,p 0xf3c631448a1082),(29,p 0xf3c631438a1082),(1140,p 0x3c631838a1082)] [])
theorem t28220_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,0,2,8,4,3] [] [] t28220 = true := by
  decide +kernel
def t28219 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t28219_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,8,2,0,4,3] [] [] t28219 = true := by
  decide +kernel
def t28218 : CertTree := (.branch false t53199 [(1,t53200),(2,t53201),(6,t53202),(8,t53203)])
theorem t28218_ok : checkTreeNode 12 85 9 [1,0,0,6,5,8,0,2,0,4,3] [] [] t28218 = true := by
  dsimp only [t28218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53199_ok,t53200_ok,t53201_ok,t53202_ok,t53203_ok]
  decide +kernel
def t28217 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t28217_ok : checkTreeNode 12 85 9 [1,0,8,6,5,0,0,2,0,4,3] [] [] t28217 = true := by
  decide +kernel
def t28216 : CertTree := (.advance 0 2 t53198)
theorem t28216_ok : checkTreeNode 12 85 9 [1,8,0,6,5,0,0,2,0,4,3] [] [] t28216 = true := by
  dsimp only [t28216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53198_ok]
  decide +kernel
def t28215 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t28215_ok : checkTreeNode 12 85 9 [1,0,0,6,5,0,0,2,0,4,3] [8] [] t28215 = true := by
  decide +kernel
def t28214 : CertTree := (.dual 10001 [(263,p 0x2e990628f1883162882),(790,p 0x2688e628d1483122082),(789,p 0x89e318a14840e1882)] [])
theorem t28214_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,0,2,8,4,3] [] [] t28214 = true := by
  decide +kernel
def t28213 : CertTree := (.branch false t53193 [(1,t53194),(3,t53195),(5,t53196),(8,t53197)])
theorem t28213_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,8,2,0,4,3] [] [] t28213 = true := by
  dsimp only [t28213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53193_ok,t53194_ok,t53195_ok,t53196_ok,t53197_ok]
  decide +kernel
def t28212 : CertTree := (.branch false t53188 [(1,t53189),(3,t53190),(6,t53191),(8,t53192)])
theorem t28212_ok : checkTreeNode 12 85 9 [1,0,6,0,5,8,0,2,0,4,3] [] [] t28212 = true := by
  dsimp only [t28212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53188_ok,t53189_ok,t53190_ok,t53191_ok,t53192_ok]
  decide +kernel
def t28211 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t28211_ok : checkTreeNode 12 85 9 [1,0,6,8,5,0,0,2,0,4,3] [] [] t28211 = true := by
  decide +kernel
def t28210 : CertTree := (.advance 0 2 t53187)
theorem t28210_ok : checkTreeNode 12 85 9 [1,8,6,0,5,0,0,2,0,4,3] [] [] t28210 = true := by
  dsimp only [t28210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53187_ok]
  decide +kernel
def t28209 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t28209_ok : checkTreeNode 12 85 9 [1,0,6,0,5,0,0,2,0,4,3] [8] [] t28209 = true := by
  decide +kernel
def t14257 : CertTree := (.branch false t28221 [(1,t28222),(2,t28223),(3,t28224),(6,t28225),(8,t28226)])
theorem t14257_ok : checkTreeNode 12 85 8 [1,0,0,0,5,6,0,2,0,4,3] [] [] t14257 = true := by
  dsimp only [t14257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28221_ok,t28222_ok,t28223_ok,t28224_ok,t28225_ok,t28226_ok]
  decide +kernel
def t14256 : CertTree := (.branch false t28215 [(1,t28216),(2,t28217),(5,t28218),(6,t28219),(8,t28220)])
theorem t14256_ok : checkTreeNode 12 85 8 [1,0,0,6,5,0,0,2,0,4,3] [] [] t14256 = true := by
  dsimp only [t14256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28215_ok,t28216_ok,t28217_ok,t28218_ok,t28219_ok,t28220_ok]
  decide +kernel
def t14255 : CertTree := (.branch false t28209 [(1,t28210),(3,t28211),(5,t28212),(6,t28213),(8,t28214)])
theorem t14255_ok : checkTreeNode 12 85 8 [1,0,6,0,5,0,0,2,0,4,3] [] [] t14255 = true := by
  dsimp only [t14255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28209_ok,t28210_ok,t28211_ok,t28212_ok,t28213_ok,t28214_ok]
  decide +kernel
def t6555 : CertTree := (.dual 48 [(2,p 0x5d320c51e6962882),(1,p 0x4d11cc51a5922082),(2,p 0x4511cc51a4922082),(3,p 0x44f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6555_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,0,2,6,4,3] [] [] t6555 = true := by
  decide +kernel
def t6554 : CertTree := (.dual 10003 [(526,p 0x172d2816939320c51e6962882),(527,p 0x172d2816939120c51a5922082),(526,p 0x18c61238a1082),(526,p 0x631838a1082),(263,p 0xa1082)] [])
theorem t6554_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,6,2,0,4,3] [] [] t6554 = true := by
  decide +kernel
def t6553 : CertTree := (.advance 9 11 t14257)
theorem t6553_ok : checkTreeNode 12 85 7 [1,0,0,0,5,6,0,2,0,4,3] [] [] t6553 = true := by
  dsimp only [t6553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14257_ok]
  decide +kernel
def t6552 : CertTree := (.advance 9 11 t14256)
theorem t6552_ok : checkTreeNode 12 85 7 [1,0,0,6,5,0,0,2,0,4,3] [] [] t6552 = true := by
  dsimp only [t6552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14256_ok]
  decide +kernel
def t6551 : CertTree := (.advance 9 11 t14255)
theorem t6551_ok : checkTreeNode 12 85 7 [1,0,6,0,5,0,0,2,0,4,3] [] [] t6551 = true := by
  dsimp only [t6551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14255_ok]
  decide +kernel
def t6550 : CertTree := (.conflictDup 0 2 9 11)
theorem t6550_ok : checkTreeNode 12 85 7 [1,6,0,0,5,0,0,2,0,4,3] [] [] t6550 = true := by
  decide +kernel
def t6549 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6549_ok : checkTreeNode 12 85 7 [1,0,0,0,5,0,0,2,0,4,3] [6] [] t6549 = true := by
  decide +kernel
def t2460 : CertTree := (.branch false t6549 [(1,t6550),(2,t6551),(3,t6552),(5,t6553),(6,t6554),(8,t6555)])
theorem t2460_ok : checkTreeNode 12 85 6 [1,0,0,0,5,0,0,2,0,4,3] [] [] t2460 = true := by
  dsimp only [t2460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6549_ok,t6550_ok,t6551_ok,t6552_ok,t6553_ok,t6554_ok,t6555_ok]
  decide +kernel
end Pure12L85
