import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208299 : CertTree := (.conflictDup 5 7 7 9)
theorem t208299_ok : checkTreeNode 12 85 16 [1,9,2,0,5,13,8,6,15,4,3] [] [] t208299 = true := by
  decide +kernel
def t208298 : CertTree := (.conflictDup 0 4 5 8)
theorem t208298_ok : checkTreeNode 12 85 16 [1,9,2,15,5,13,8,6,0,4,3] [] [] t208298 = true := by
  decide +kernel
def t208297 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208297_ok : checkTreeNode 12 85 16 [1,9,2,0,5,13,8,6,0,4,3] [15] [] t208297 = true := by
  decide +kernel
def t208296 : CertTree := (.conflictDup 6 8 8 11)
theorem t208296_ok : checkTreeNode 12 85 16 [1,9,2,0,5,8,15,6,14,4,3] [] [] t208296 = true := by
  decide +kernel
def t208295 : CertTree := (.conflictDup 0 4 7 11)
theorem t208295_ok : checkTreeNode 12 85 16 [1,9,2,15,5,8,0,6,14,4,3] [] [] t208295 = true := by
  decide +kernel
def t208294 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208294_ok : checkTreeNode 12 85 16 [1,9,2,0,5,8,0,6,14,4,3] [15] [] t208294 = true := by
  decide +kernel
def t208293 : CertTree := (.conflictDup 5 7 8 11)
theorem t208293_ok : checkTreeNode 12 85 16 [1,9,2,0,5,8,14,6,15,4,3] [] [] t208293 = true := by
  decide +kernel
def t208292 : CertTree := (.conflictDup 3 5 6 8)
theorem t208292_ok : checkTreeNode 12 85 16 [1,9,2,15,5,8,14,6,0,4,3] [] [] t208292 = true := by
  decide +kernel
def t208291 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208291_ok : checkTreeNode 12 85 16 [1,9,2,0,5,8,14,6,0,4,3] [15] [] t208291 = true := by
  decide +kernel
def t208290 : CertTree := (.conflictDup 3 5 7 9)
theorem t208290_ok : checkTreeNode 12 85 16 [1,8,2,15,5,12,13,6,14,4,3] [] [] t208290 = true := by
  decide +kernel
def t208289 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208289_ok : checkTreeNode 12 85 16 [1,8,2,0,5,12,13,6,14,4,3] [15] [] t208289 = true := by
  decide +kernel
def t208288 : CertTree := (.conflictDup 4 6 8 11)
theorem t208288_ok : checkTreeNode 12 85 16 [1,9,2,0,5,15,6,8,13,4,3] [] [] t208288 = true := by
  decide +kernel
def t208287 : CertTree := (.conflictDup 3 5 8 11)
theorem t208287_ok : checkTreeNode 12 85 16 [1,9,2,15,5,0,6,8,13,4,3] [] [] t208287 = true := by
  decide +kernel
def t208286 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208286_ok : checkTreeNode 12 85 16 [1,9,2,0,5,0,6,8,13,4,3] [15] [] t208286 = true := by
  decide +kernel
def t208285 : CertTree := (.conflictDup 5 7 8 10)
theorem t208285_ok : checkTreeNode 12 85 16 [1,9,2,0,5,13,6,8,15,4,3] [] [] t208285 = true := by
  decide +kernel
def t208284 : CertTree := (.conflictDup 0 4 5 8)
theorem t208284_ok : checkTreeNode 12 85 16 [1,9,2,15,5,13,6,8,0,4,3] [] [] t208284 = true := by
  decide +kernel
def t208283 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208283_ok : checkTreeNode 12 85 16 [1,9,2,0,5,13,6,8,0,4,3] [15] [] t208283 = true := by
  decide +kernel
def t201929 : CertTree := (.branch false t208297 [(3,t208298),(8,t208299)])
theorem t201929_ok : checkTreeNode 12 85 15 [1,9,2,0,5,13,8,6,0,4,3] [] [] t201929 = true := by
  dsimp only [t201929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208297_ok,t208298_ok,t208299_ok]
  decide +kernel
def t201928 : CertTree := (.branch false t208294 [(3,t208295),(6,t208296)])
theorem t201928_ok : checkTreeNode 12 85 15 [1,9,2,0,5,8,0,6,14,4,3] [] [] t201928 = true := by
  dsimp only [t201928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208294_ok,t208295_ok,t208296_ok]
  decide +kernel
def t201927 : CertTree := (.branch false t208291 [(3,t208292),(8,t208293)])
theorem t201927_ok : checkTreeNode 12 85 15 [1,9,2,0,5,8,14,6,0,4,3] [] [] t201927 = true := by
  dsimp only [t201927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208291_ok,t208292_ok,t208293_ok]
  decide +kernel
def t201926 : CertTree := (.dual 7 [(1,p 0x5cb4a0890730839439c8)] [])
theorem t201926_ok : checkTreeNode 12 85 15 [1,9,2,14,5,8,0,6,0,4,3] [] [] t201926 = true := by
  decide +kernel
def t201925 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201925_ok : checkTreeNode 12 85 15 [1,9,2,0,5,8,0,6,0,4,3] [14] [] t201925 = true := by
  decide +kernel
def t201924 : CertTree := (.branch false t208289 [(3,t208290)])
theorem t201924_ok : checkTreeNode 12 85 15 [1,8,2,0,5,12,13,6,14,4,3] [] [] t201924 = true := by
  dsimp only [t201924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208289_ok,t208290_ok]
  decide +kernel
def t201923 : CertTree := (.conflictDup 3 5 6 8)
theorem t201923_ok : checkTreeNode 12 85 15 [1,8,2,14,5,12,13,6,0,4,3] [] [] t201923 = true := by
  decide +kernel
def t201922 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201922_ok : checkTreeNode 12 85 15 [1,8,2,0,5,12,13,6,0,4,3] [14] [] t201922 = true := by
  decide +kernel
def t201921 : CertTree := (.branch false t208286 [(3,t208287),(5,t208288)])
theorem t201921_ok : checkTreeNode 12 85 15 [1,9,2,0,5,0,6,8,13,4,3] [] [] t201921 = true := by
  dsimp only [t201921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208286_ok,t208287_ok,t208288_ok]
  decide +kernel
def t201920 : CertTree := (.branch false t208283 [(3,t208284),(8,t208285)])
theorem t201920_ok : checkTreeNode 12 85 15 [1,9,2,0,5,13,6,8,0,4,3] [] [] t201920 = true := by
  dsimp only [t201920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208283_ok,t208284_ok,t208285_ok]
  decide +kernel
def t201919 : CertTree := (.conflictDup 5 7 8 11)
theorem t201919_ok : checkTreeNode 12 85 15 [1,8,2,0,5,14,6,12,13,4,3] [] [] t201919 = true := by
  decide +kernel
def t201918 : CertTree := (.conflictDup 1 5 7 10)
theorem t201918_ok : checkTreeNode 12 85 15 [1,8,2,14,5,0,6,12,13,4,3] [] [] t201918 = true := by
  decide +kernel
def t201917 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201917_ok : checkTreeNode 12 85 15 [1,8,2,0,5,0,6,12,13,4,3] [14] [] t201917 = true := by
  decide +kernel
def t187441 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t187441_ok : checkTreeNode 12 85 14 [1,9,2,0,5,0,8,6,13,4,3] [] [] t187441 = true := by
  decide +kernel
def t187440 : CertTree := (.advance 6 8 t201929)
theorem t187440_ok : checkTreeNode 12 85 14 [1,9,2,0,5,13,8,6,0,4,3] [] [] t187440 = true := by
  dsimp only [t187440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201929_ok]
  decide +kernel
def t187439 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t187439_ok : checkTreeNode 12 85 14 [1,9,2,13,5,0,8,6,0,4,3] [] [] t187439 = true := by
  decide +kernel
def t187438 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187438_ok : checkTreeNode 12 85 14 [1,9,2,0,5,0,8,6,0,4,3] [13] [] t187438 = true := by
  decide +kernel
def t187437 : CertTree := (.branch false t201925 [(3,t201926),(6,t201927),(8,t201928)])
theorem t187437_ok : checkTreeNode 12 85 14 [1,9,2,0,5,8,0,6,0,4,3] [] [] t187437 = true := by
  dsimp only [t187437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201925_ok,t201926_ok,t201927_ok,t201928_ok]
  decide +kernel
def t187436 : CertTree := (.dual 6 [(1,p 0x3c631458a41842082102)] [])
theorem t187436_ok : checkTreeNode 12 85 14 [1,8,2,0,5,0,12,6,13,4,3] [] [] t187436 = true := by
  decide +kernel
def t187435 : CertTree := (.conflictDup 4 6 6 8)
theorem t187435_ok : checkTreeNode 12 85 14 [1,8,2,0,5,13,12,6,0,4,3] [] [] t187435 = true := by
  decide +kernel
def t187434 : CertTree := (.conflictDup 3 5 6 8)
theorem t187434_ok : checkTreeNode 12 85 14 [1,8,2,13,5,0,12,6,0,4,3] [] [] t187434 = true := by
  decide +kernel
def t187433 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187433_ok : checkTreeNode 12 85 14 [1,8,2,0,5,0,12,6,0,4,3] [13] [] t187433 = true := by
  decide +kernel
def t187432 : CertTree := (.conflictDup 4 6 8 10)
theorem t187432_ok : checkTreeNode 12 85 14 [1,8,2,0,5,12,0,6,13,4,3] [] [] t187432 = true := by
  decide +kernel
def t187431 : CertTree := (.branch false t201922 [(3,t201923),(8,t201924)])
theorem t187431_ok : checkTreeNode 12 85 14 [1,8,2,0,5,12,13,6,0,4,3] [] [] t187431 = true := by
  dsimp only [t187431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201922_ok,t201923_ok,t201924_ok]
  decide +kernel
def t187430 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t187430_ok : checkTreeNode 12 85 14 [1,8,2,13,5,12,0,6,0,4,3] [] [] t187430 = true := by
  decide +kernel
def t187429 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t187429_ok : checkTreeNode 12 85 14 [1,8,2,0,5,12,0,6,0,4,3] [13] [] t187429 = true := by
  decide +kernel
def t187428 : CertTree := (.advance 6 8 t201921)
theorem t187428_ok : checkTreeNode 12 85 14 [1,9,2,0,5,0,6,8,13,4,3] [] [] t187428 = true := by
  dsimp only [t187428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201921_ok]
  decide +kernel
def t187427 : CertTree := (.advance 6 8 t201920)
theorem t187427_ok : checkTreeNode 12 85 14 [1,9,2,0,5,13,6,8,0,4,3] [] [] t187427 = true := by
  dsimp only [t187427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201920_ok]
  decide +kernel
def t187426 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t187426_ok : checkTreeNode 12 85 14 [1,9,2,13,5,0,6,8,0,4,3] [] [] t187426 = true := by
  decide +kernel
def t187425 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187425_ok : checkTreeNode 12 85 14 [1,9,2,0,5,0,6,8,0,4,3] [13] [] t187425 = true := by
  decide +kernel
def t187424 : CertTree := (.conflictDup 6 8 8 11)
theorem t187424_ok : checkTreeNode 12 85 14 [1,8,2,0,5,0,6,13,12,4,3] [] [] t187424 = true := by
  decide +kernel
def t187423 : CertTree := (.conflictDup 5 7 8 11)
theorem t187423_ok : checkTreeNode 12 85 14 [1,8,2,0,5,13,6,0,12,4,3] [] [] t187423 = true := by
  decide +kernel
def t187422 : CertTree := (.dual 10 [(1,p 0x2e520e3c73143988),(1,p 0x1321071e398a)] [])
theorem t187422_ok : checkTreeNode 12 85 14 [1,8,2,13,5,0,6,0,12,4,3] [] [] t187422 = true := by
  decide +kernel
def t187421 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t187421_ok : checkTreeNode 12 85 14 [1,8,2,0,5,0,6,0,12,4,3] [13] [] t187421 = true := by
  decide +kernel
def t187420 : CertTree := (.branch false t201917 [(3,t201918),(5,t201919)])
theorem t187420_ok : checkTreeNode 12 85 14 [1,8,2,0,5,0,6,12,13,4,3] [] [] t187420 = true := by
  dsimp only [t187420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201917_ok,t201918_ok,t201919_ok]
  decide +kernel
def t187419 : CertTree := (.conflictDup 4 6 6 8)
theorem t187419_ok : checkTreeNode 12 85 14 [1,8,2,0,5,13,6,12,0,4,3] [] [] t187419 = true := by
  decide +kernel
def t187418 : CertTree := (.conflictDup 3 5 6 8)
theorem t187418_ok : checkTreeNode 12 85 14 [1,8,2,13,5,0,6,12,0,4,3] [] [] t187418 = true := by
  decide +kernel
def t187417 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187417_ok : checkTreeNode 12 85 14 [1,8,2,0,5,0,6,12,0,4,3] [13] [] t187417 = true := by
  decide +kernel
def t159838 : CertTree := (.branch false t187438 [(3,t187439),(5,t187440),(8,t187441)])
theorem t159838_ok : checkTreeNode 12 85 13 [1,9,2,0,5,0,8,6,0,4,3] [] [] t159838 = true := by
  dsimp only [t159838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187438_ok,t187439_ok,t187440_ok,t187441_ok]
  decide +kernel
def t159837 : CertTree := (.advance 4 6 t187437)
theorem t159837_ok : checkTreeNode 12 85 13 [1,9,2,0,5,8,0,6,0,4,3] [] [] t159837 = true := by
  dsimp only [t159837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187437_ok]
  decide +kernel
def t159836 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(2,p 0x1e318c)] [])
theorem t159836_ok : checkTreeNode 12 85 13 [1,8,2,0,5,0,0,6,12,4,3] [] [] t159836 = true := by
  decide +kernel
def t159835 : CertTree := (.branch false t187433 [(3,t187434),(5,t187435),(8,t187436)])
theorem t159835_ok : checkTreeNode 12 85 13 [1,8,2,0,5,0,12,6,0,4,3] [] [] t159835 = true := by
  dsimp only [t159835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187433_ok,t187434_ok,t187435_ok,t187436_ok]
  decide +kernel
def t159834 : CertTree := (.branch false t187429 [(3,t187430),(6,t187431),(8,t187432)])
theorem t159834_ok : checkTreeNode 12 85 13 [1,8,2,0,5,12,0,6,0,4,3] [] [] t159834 = true := by
  dsimp only [t159834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187429_ok,t187430_ok,t187431_ok,t187432_ok]
  decide +kernel
def t159833 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t159833_ok : checkTreeNode 12 85 13 [1,8,2,12,5,0,0,6,0,4,3] [] [] t159833 = true := by
  decide +kernel
def t159832 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t159832_ok : checkTreeNode 12 85 13 [1,8,2,0,5,0,0,6,0,4,3] [12] [] t159832 = true := by
  decide +kernel
def t159831 : CertTree := (.branch false t187425 [(3,t187426),(5,t187427),(8,t187428)])
theorem t159831_ok : checkTreeNode 12 85 13 [1,9,2,0,5,0,6,8,0,4,3] [] [] t159831 = true := by
  dsimp only [t159831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187425_ok,t187426_ok,t187427_ok,t187428_ok]
  decide +kernel
def t159830 : CertTree := (.branch false t187421 [(3,t187422),(5,t187423),(7,t187424)])
theorem t159830_ok : checkTreeNode 12 85 13 [1,8,2,0,5,0,6,0,12,4,3] [] [] t159830 = true := by
  dsimp only [t159830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187421_ok,t187422_ok,t187423_ok,t187424_ok]
  decide +kernel
def t159829 : CertTree := (.branch false t187417 [(3,t187418),(5,t187419),(8,t187420)])
theorem t159829_ok : checkTreeNode 12 85 13 [1,8,2,0,5,0,6,12,0,4,3] [] [] t159829 = true := by
  dsimp only [t159829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187417_ok,t187418_ok,t187419_ok,t187420_ok]
  decide +kernel
def t159828 : CertTree := (.dual 4 [(1,p 0x5d12107162906),(1,p 0x264210)] [])
theorem t159828_ok : checkTreeNode 12 85 13 [1,8,2,0,5,12,6,0,0,4,3] [] [] t159828 = true := by
  decide +kernel
def t159827 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t159827_ok : checkTreeNode 12 85 13 [1,8,2,12,5,0,6,0,0,4,3] [] [] t159827 = true := by
  decide +kernel
def t159826 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t159826_ok : checkTreeNode 12 85 13 [1,8,2,0,5,0,6,0,0,4,3] [12] [] t159826 = true := by
  decide +kernel
def t121169 : CertTree := (.advance 0 3 t159838)
theorem t121169_ok : checkTreeNode 12 85 12 [1,9,2,0,5,0,8,6,0,4,3] [] [] t121169 = true := by
  dsimp only [t121169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159838_ok]
  decide +kernel
def t121168 : CertTree := (.advance 0 3 t159837)
theorem t121168_ok : checkTreeNode 12 85 12 [1,9,2,0,5,8,0,6,0,4,3] [] [] t121168 = true := by
  dsimp only [t121168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159837_ok]
  decide +kernel
def t121167 : CertTree := (.branch false t159832 [(3,t159833),(5,t159834),(6,t159835),(8,t159836)])
theorem t121167_ok : checkTreeNode 12 85 12 [1,8,2,0,5,0,0,6,0,4,3] [] [] t121167 = true := by
  dsimp only [t121167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159832_ok,t159833_ok,t159834_ok,t159835_ok,t159836_ok]
  decide +kernel
def t121166 : CertTree := (.advance 0 3 t159831)
theorem t121166_ok : checkTreeNode 12 85 12 [1,9,2,0,5,0,6,8,0,4,3] [] [] t121166 = true := by
  dsimp only [t121166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159831_ok]
  decide +kernel
def t121165 : CertTree := (.branch false t159826 [(3,t159827),(5,t159828),(7,t159829),(8,t159830)])
theorem t121165_ok : checkTreeNode 12 85 12 [1,8,2,0,5,0,6,0,0,4,3] [] [] t121165 = true := by
  dsimp only [t121165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159826_ok,t159827_ok,t159828_ok,t159829_ok,t159830_ok]
  decide +kernel
def t83936 : CertTree := (.advance 1 3 t121169)
theorem t83936_ok : checkTreeNode 12 85 11 [1,9,2,0,5,0,8,6,0,4,3] [] [] t83936 = true := by
  dsimp only [t83936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121169_ok]
  decide +kernel
def t83935 : CertTree := (.conflictDup 5 7 8 11)
theorem t83935_ok : checkTreeNode 12 85 11 [1,0,2,0,5,8,9,6,10,4,3] [] [] t83935 = true := by
  decide +kernel
def t83934 : CertTree := (.conflictDup 3 5 6 8)
theorem t83934_ok : checkTreeNode 12 85 11 [1,0,2,10,5,8,9,6,0,4,3] [] [] t83934 = true := by
  decide +kernel
def t83933 : CertTree := (.conflictDup 0 3 4 6)
theorem t83933_ok : checkTreeNode 12 85 11 [1,10,2,0,5,8,9,6,0,4,3] [] [] t83933 = true := by
  decide +kernel
def t83932 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83932_ok : checkTreeNode 12 85 11 [1,0,2,0,5,8,9,6,0,4,3] [10] [] t83932 = true := by
  decide +kernel
def t83931 : CertTree := (.advance 1 3 t121168)
theorem t83931_ok : checkTreeNode 12 85 11 [1,9,2,0,5,8,0,6,0,4,3] [] [] t83931 = true := by
  dsimp only [t83931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121168_ok]
  decide +kernel
def t83930 : CertTree := (.advance 0 3 t121167)
theorem t83930_ok : checkTreeNode 12 85 11 [1,8,2,0,5,0,0,6,0,4,3] [] [] t83930 = true := by
  dsimp only [t83930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121167_ok]
  decide +kernel
def t83929 : CertTree := (.advance 1 3 t121166)
theorem t83929_ok : checkTreeNode 12 85 11 [1,9,2,0,5,0,6,8,0,4,3] [] [] t83929 = true := by
  dsimp only [t83929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121166_ok]
  decide +kernel
def t83928 : CertTree := (.conflictDup 5 7 8 10)
theorem t83928_ok : checkTreeNode 12 85 11 [1,0,2,0,5,8,6,9,10,4,3] [] [] t83928 = true := by
  decide +kernel
def t83927 : CertTree := (.conflictDup 3 5 6 8)
theorem t83927_ok : checkTreeNode 12 85 11 [1,0,2,10,5,8,6,9,0,4,3] [] [] t83927 = true := by
  decide +kernel
def t83926 : CertTree := (.conflictDup 0 3 4 6)
theorem t83926_ok : checkTreeNode 12 85 11 [1,10,2,0,5,8,6,9,0,4,3] [] [] t83926 = true := by
  decide +kernel
def t83925 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83925_ok : checkTreeNode 12 85 11 [1,0,2,0,5,8,6,9,0,4,3] [10] [] t83925 = true := by
  decide +kernel
def t83924 : CertTree := (.advance 0 3 t121165)
theorem t83924_ok : checkTreeNode 12 85 11 [1,8,2,0,5,0,6,0,0,4,3] [] [] t83924 = true := by
  dsimp only [t83924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121165_ok]
  decide +kernel
def t83923 : CertTree := (.conflictDup 6 8 8 11)
theorem t83923_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,9,8,10,4,3] [] [] t83923 = true := by
  decide +kernel
def t83922 : CertTree := (.conflictDup 2 5 6 8)
theorem t83922_ok : checkTreeNode 12 85 11 [1,0,2,10,5,6,9,8,0,4,3] [] [] t83922 = true := by
  decide +kernel
def t83921 : CertTree := (.conflictDup 0 2 4 6)
theorem t83921_ok : checkTreeNode 12 85 11 [1,10,2,0,5,6,9,8,0,4,3] [] [] t83921 = true := by
  decide +kernel
def t83920 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83920_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,9,8,0,4,3] [10] [] t83920 = true := by
  decide +kernel
def t83919 : CertTree := (.conflictDup 4 7 7 9)
theorem t83919_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,8,10,9,4,3] [] [] t83919 = true := by
  decide +kernel
def t83918 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t83918_ok : checkTreeNode 12 85 11 [1,0,2,10,5,6,8,0,9,4,3] [] [] t83918 = true := by
  decide +kernel
def t83917 : CertTree := (.conflictDup 0 3 8 10)
theorem t83917_ok : checkTreeNode 12 85 11 [1,10,2,0,5,6,8,0,9,4,3] [] [] t83917 = true := by
  decide +kernel
def t83916 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t83916_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,8,0,9,4,3] [10] [] t83916 = true := by
  decide +kernel
def t83915 : CertTree := (.conflictDup 6 8 8 11)
theorem t83915_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,8,9,10,4,3] [] [] t83915 = true := by
  decide +kernel
def t83914 : CertTree := (.conflictDup 2 5 6 8)
theorem t83914_ok : checkTreeNode 12 85 11 [1,0,2,10,5,6,8,9,0,4,3] [] [] t83914 = true := by
  decide +kernel
def t83913 : CertTree := (.conflictDup 0 2 4 6)
theorem t83913_ok : checkTreeNode 12 85 11 [1,10,2,0,5,6,8,9,0,4,3] [] [] t83913 = true := by
  decide +kernel
def t83912 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83912_ok : checkTreeNode 12 85 11 [1,0,2,0,5,6,8,9,0,4,3] [10] [] t83912 = true := by
  decide +kernel
def t48016 : CertTree := (.dual 10003 [(357,p 0x990628d1483122082),(1072,p 0x88e628d1483122082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t48016_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,8,6,9,4,3] [] [] t48016 = true := by
  decide +kernel
def t48015 : CertTree := (.conflictDup 4 6 6 8)
theorem t48015_ok : checkTreeNode 12 85 10 [1,0,2,0,5,9,8,6,0,4,3] [] [] t48015 = true := by
  decide +kernel
def t48014 : CertTree := (.conflictDup 3 5 6 8)
theorem t48014_ok : checkTreeNode 12 85 10 [1,0,2,9,5,0,8,6,0,4,3] [] [] t48014 = true := by
  decide +kernel
def t48013 : CertTree := (.advance 0 2 t83936)
theorem t48013_ok : checkTreeNode 12 85 10 [1,9,2,0,5,0,8,6,0,4,3] [] [] t48013 = true := by
  dsimp only [t48013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83936_ok]
  decide +kernel
def t48012 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t48012_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,8,6,0,4,3] [9] [] t48012 = true := by
  decide +kernel
def t48011 : CertTree := (.conflictDup 4 6 8 10)
theorem t48011_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,0,6,9,4,3] [] [] t48011 = true := by
  decide +kernel
def t48010 : CertTree := (.branch false t83932 [(1,t83933),(3,t83934),(8,t83935)])
theorem t48010_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,9,6,0,4,3] [] [] t48010 = true := by
  dsimp only [t48010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83932_ok,t83933_ok,t83934_ok,t83935_ok]
  decide +kernel
def t48009 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t48009_ok : checkTreeNode 12 85 10 [1,0,2,9,5,8,0,6,0,4,3] [] [] t48009 = true := by
  decide +kernel
def t48008 : CertTree := (.advance 0 2 t83931)
theorem t48008_ok : checkTreeNode 12 85 10 [1,9,2,0,5,8,0,6,0,4,3] [] [] t48008 = true := by
  dsimp only [t48008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83931_ok]
  decide +kernel
def t48007 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t48007_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,0,6,0,4,3] [9] [] t48007 = true := by
  decide +kernel
def t48006 : CertTree := (.advance 1 3 t83930)
theorem t48006_ok : checkTreeNode 12 85 10 [1,8,2,0,5,0,0,6,0,4,3] [] [] t48006 = true := by
  dsimp only [t48006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83930_ok]
  decide +kernel
def t48005 : CertTree := (.conflictDup 6 8 8 11)
theorem t48005_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,6,9,8,4,3] [] [] t48005 = true := by
  decide +kernel
def t48004 : CertTree := (.conflictDup 5 7 8 11)
theorem t48004_ok : checkTreeNode 12 85 10 [1,0,2,0,5,9,6,0,8,4,3] [] [] t48004 = true := by
  decide +kernel
def t48003 : CertTree := (.dual 10000 [(117,p 0x2e5a0e4c831439881cc3162882),(430,p 0x2e5a0e4c8314398818c3162882),(117,p 0x2e5a0e448314398818c3162882),(78,p 0xb9683911cc5122082),(860,p 0x890838f18c50e1882),(195,p 0x22420e1cc60e1882)] [])
theorem t48003_ok : checkTreeNode 12 85 10 [1,0,2,9,5,0,6,0,8,4,3] [] [] t48003 = true := by
  decide +kernel
def t48002 : CertTree := (.conflictDup 0 3 8 10)
theorem t48002_ok : checkTreeNode 12 85 10 [1,9,2,0,5,0,6,0,8,4,3] [] [] t48002 = true := by
  decide +kernel
def t48001 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t48001_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,6,0,8,4,3] [9] [] t48001 = true := by
  decide +kernel
def t48000 : CertTree := (.dual 10002 [(311,p 0x990628f1883162882),(709,p 0x88e628d1483122082),(112,p 0x78e628b1483122082),(74,p 0x78e628b14830e1882),(249,p 0x78e628910830e1882),(75,p 0x78c628910830e1882),(174,p 0xf18c50e1882),(75,p 0xd18c50e1882)] [])
theorem t48000_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,6,8,9,4,3] [] [] t48000 = true := by
  decide +kernel
def t47999 : CertTree := (.conflictDup 4 6 6 8)
theorem t47999_ok : checkTreeNode 12 85 10 [1,0,2,0,5,9,6,8,0,4,3] [] [] t47999 = true := by
  decide +kernel
def t47998 : CertTree := (.conflictDup 3 5 6 8)
theorem t47998_ok : checkTreeNode 12 85 10 [1,0,2,9,5,0,6,8,0,4,3] [] [] t47998 = true := by
  decide +kernel
def t47997 : CertTree := (.advance 0 2 t83929)
theorem t47997_ok : checkTreeNode 12 85 10 [1,9,2,0,5,0,6,8,0,4,3] [] [] t47997 = true := by
  dsimp only [t47997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83929_ok]
  decide +kernel
def t47996 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47996_ok : checkTreeNode 12 85 10 [1,0,2,0,5,0,6,8,0,4,3] [9] [] t47996 = true := by
  decide +kernel
def t47995 : CertTree := (.conflictDup 4 6 8 10)
theorem t47995_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,6,0,9,4,3] [] [] t47995 = true := by
  decide +kernel
def t47994 : CertTree := (.branch false t83925 [(1,t83926),(3,t83927),(8,t83928)])
theorem t47994_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,6,9,0,4,3] [] [] t47994 = true := by
  dsimp only [t47994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83925_ok,t83926_ok,t83927_ok,t83928_ok]
  decide +kernel
def t47993 : CertTree := (.conflictDup 3 5 5 7)
theorem t47993_ok : checkTreeNode 12 85 10 [1,0,2,9,5,8,6,0,0,4,3] [] [] t47993 = true := by
  decide +kernel
def t47992 : CertTree := (.dual 5 [(1,p 0x5d12107162906),(1,p 0x4c84202108),(1,p 0x264210),(1,p 0x4210)] [])
theorem t47992_ok : checkTreeNode 12 85 10 [1,9,2,0,5,8,6,0,0,4,3] [] [] t47992 = true := by
  decide +kernel
def t47991 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t47991_ok : checkTreeNode 12 85 10 [1,0,2,0,5,8,6,0,0,4,3] [9] [] t47991 = true := by
  decide +kernel
def t47990 : CertTree := (.advance 1 3 t83924)
theorem t47990_ok : checkTreeNode 12 85 10 [1,8,2,0,5,0,6,0,0,4,3] [] [] t47990 = true := by
  dsimp only [t47990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83924_ok]
  decide +kernel
def t47989 : CertTree := (.dual 10001 [(833,p 0x1120e60e728d14830e1882),(625,p 0x1120e60e728b14830e1882),(834,p 0x88e730b14830e1882),(208,p 0x1ce70e1882)] [])
theorem t47989_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,0,9,8,4,3] [] [] t47989 = true := by
  decide +kernel
def t47988 : CertTree := (.conflictDup 5 7 8 11)
theorem t47988_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,9,0,8,4,3] [] [] t47988 = true := by
  decide +kernel
def t47987 : CertTree := (.conflictDup 2 4 4 6)
theorem t47987_ok : checkTreeNode 12 85 10 [1,0,2,9,5,6,0,0,8,4,3] [] [] t47987 = true := by
  decide +kernel
def t47986 : CertTree := (.conflictDup 0 3 8 10)
theorem t47986_ok : checkTreeNode 12 85 10 [1,9,2,0,5,6,0,0,8,4,3] [] [] t47986 = true := by
  decide +kernel
def t47985 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t47985_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,0,0,8,4,3] [9] [] t47985 = true := by
  decide +kernel
def t47984 : CertTree := (.dual 10001 [(833,p 0x1120e60e728d14830e1882),(625,p 0x1120e60e728b14830e1882),(834,p 0x88e730b14830e1882),(208,p 0x1ce70e1882)] [])
theorem t47984_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,0,8,9,4,3] [] [] t47984 = true := by
  decide +kernel
def t47983 : CertTree := (.branch false t83920 [(1,t83921),(3,t83922),(8,t83923)])
theorem t47983_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,9,8,0,4,3] [] [] t47983 = true := by
  dsimp only [t47983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83920_ok,t83921_ok,t83922_ok,t83923_ok]
  decide +kernel
def t47982 : CertTree := (.conflictDup 2 4 4 6)
theorem t47982_ok : checkTreeNode 12 85 10 [1,0,2,9,5,6,0,8,0,4,3] [] [] t47982 = true := by
  decide +kernel
def t47981 : CertTree := (.conflictDup 1 3 4 6)
theorem t47981_ok : checkTreeNode 12 85 10 [1,9,2,0,5,6,0,8,0,4,3] [] [] t47981 = true := by
  decide +kernel
def t47980 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t47980_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,0,8,0,4,3] [9] [] t47980 = true := by
  decide +kernel
def t47979 : CertTree := (.branch false t83916 [(1,t83917),(3,t83918),(7,t83919)])
theorem t47979_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,8,0,9,4,3] [] [] t47979 = true := by
  dsimp only [t47979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83916_ok,t83917_ok,t83918_ok,t83919_ok]
  decide +kernel
def t47978 : CertTree := (.branch false t83912 [(1,t83913),(3,t83914),(8,t83915)])
theorem t47978_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,8,9,0,4,3] [] [] t47978 = true := by
  dsimp only [t47978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83912_ok,t83913_ok,t83914_ok,t83915_ok]
  decide +kernel
def t47977 : CertTree := (.conflictDup 3 5 5 7)
theorem t47977_ok : checkTreeNode 12 85 10 [1,0,2,9,5,6,8,0,0,4,3] [] [] t47977 = true := by
  decide +kernel
def t47976 : CertTree := (.conflictDup 1 3 4 6)
theorem t47976_ok : checkTreeNode 12 85 10 [1,9,2,0,5,6,8,0,0,4,3] [] [] t47976 = true := by
  decide +kernel
def t47975 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t47975_ok : checkTreeNode 12 85 10 [1,0,2,0,5,6,8,0,0,4,3] [9] [] t47975 = true := by
  decide +kernel
def t24587 : CertTree := (.dual 10000 [(833,p 0x2688e628b14830e1882),(1667,p 0x2278c628b14830e1882)] [])
theorem t24587_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,0,6,8,4,3] [] [] t24587 = true := by
  decide +kernel
def t24586 : CertTree := (.branch false t48012 [(1,t48013),(3,t48014),(5,t48015),(8,t48016)])
theorem t24586_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,8,6,0,4,3] [] [] t24586 = true := by
  dsimp only [t24586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48012_ok,t48013_ok,t48014_ok,t48015_ok,t48016_ok]
  decide +kernel
def t24585 : CertTree := (.branch false t48007 [(1,t48008),(3,t48009),(6,t48010),(8,t48011)])
theorem t24585_ok : checkTreeNode 12 85 9 [1,0,2,0,5,8,0,6,0,4,3] [] [] t24585 = true := by
  dsimp only [t24585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48007_ok,t48008_ok,t48009_ok,t48010_ok,t48011_ok]
  decide +kernel
def t24584 : CertTree := (.dual 10000 [(588,p 0xb9694174c8314398818c3162882),(294,p 0xb969415448314318818c3162882),(147,p 0x5a5244f1cc50e1882),(368,p 0x5a523cd18c50e1882),(221,p 0x4a523cd18c50e1882)] [])
theorem t24584_ok : checkTreeNode 12 85 9 [1,0,2,8,5,0,0,6,0,4,3] [] [] t24584 = true := by
  decide +kernel
def t24583 : CertTree := (.advance 0 2 t48006)
theorem t24583_ok : checkTreeNode 12 85 9 [1,8,2,0,5,0,0,6,0,4,3] [] [] t24583 = true := by
  dsimp only [t24583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48006_ok]
  decide +kernel
def t24582 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t24582_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,0,6,0,4,3] [8] [] t24582 = true := by
  decide +kernel
def t24581 : CertTree := (.branch false t48001 [(1,t48002),(3,t48003),(5,t48004),(7,t48005)])
theorem t24581_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,6,0,8,4,3] [] [] t24581 = true := by
  dsimp only [t24581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48001_ok,t48002_ok,t48003_ok,t48004_ok,t48005_ok]
  decide +kernel
def t24580 : CertTree := (.branch false t47996 [(1,t47997),(3,t47998),(5,t47999),(8,t48000)])
theorem t24580_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,6,8,0,4,3] [] [] t24580 = true := by
  dsimp only [t24580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47996_ok,t47997_ok,t47998_ok,t47999_ok,t48000_ok]
  decide +kernel
def t24579 : CertTree := (.branch false t47991 [(1,t47992),(3,t47993),(7,t47994),(8,t47995)])
theorem t24579_ok : checkTreeNode 12 85 9 [1,0,2,0,5,8,6,0,0,4,3] [] [] t24579 = true := by
  dsimp only [t24579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47991_ok,t47992_ok,t47993_ok,t47994_ok,t47995_ok]
  decide +kernel
def t24578 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t24578_ok : checkTreeNode 12 85 9 [1,0,2,8,5,0,6,0,0,4,3] [] [] t24578 = true := by
  decide +kernel
def t24577 : CertTree := (.advance 0 2 t47990)
theorem t24577_ok : checkTreeNode 12 85 9 [1,8,2,0,5,0,6,0,0,4,3] [] [] t24577 = true := by
  dsimp only [t24577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47990_ok]
  decide +kernel
def t24576 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t24576_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,6,0,0,4,3] [8] [] t24576 = true := by
  decide +kernel
def t24575 : CertTree := (.branch false t47985 [(1,t47986),(3,t47987),(6,t47988),(7,t47989)])
theorem t24575_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,0,0,8,4,3] [] [] t24575 = true := by
  dsimp only [t24575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47985_ok,t47986_ok,t47987_ok,t47988_ok,t47989_ok]
  decide +kernel
def t24574 : CertTree := (.branch false t47980 [(1,t47981),(3,t47982),(6,t47983),(8,t47984)])
theorem t24574_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,0,8,0,4,3] [] [] t24574 = true := by
  dsimp only [t24574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47980_ok,t47981_ok,t47982_ok,t47983_ok,t47984_ok]
  decide +kernel
def t24573 : CertTree := (.branch false t47975 [(1,t47976),(3,t47977),(7,t47978),(8,t47979)])
theorem t24573_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,8,0,0,4,3] [] [] t24573 = true := by
  dsimp only [t24573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47975_ok,t47976_ok,t47977_ok,t47978_ok,t47979_ok]
  decide +kernel
def t24572 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t24572_ok : checkTreeNode 12 85 9 [1,0,2,8,5,6,0,0,0,4,3] [] [] t24572 = true := by
  decide +kernel
def t24571 : CertTree := (.conflictDup 0 3 4 6)
theorem t24571_ok : checkTreeNode 12 85 9 [1,8,2,0,5,6,0,0,0,4,3] [] [] t24571 = true := by
  decide +kernel
def t24570 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t24570_ok : checkTreeNode 12 85 9 [1,0,2,0,5,6,0,0,0,4,3] [8] [] t24570 = true := by
  decide +kernel
def t11964 : CertTree := (.branch false t24582 [(1,t24583),(3,t24584),(5,t24585),(6,t24586),(8,t24587)])
theorem t11964_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,0,6,0,4,3] [] [] t11964 = true := by
  dsimp only [t11964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24582_ok,t24583_ok,t24584_ok,t24585_ok,t24586_ok,t24587_ok]
  decide +kernel
def t11963 : CertTree := (.branch false t24576 [(1,t24577),(3,t24578),(5,t24579),(7,t24580),(8,t24581)])
theorem t11963_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,6,0,0,4,3] [] [] t11963 = true := by
  dsimp only [t11963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24576_ok,t24577_ok,t24578_ok,t24579_ok,t24580_ok,t24581_ok]
  decide +kernel
def t11962 : CertTree := (.branch false t24570 [(1,t24571),(3,t24572),(6,t24573),(7,t24574),(8,t24575)])
theorem t11962_ok : checkTreeNode 12 85 8 [1,0,2,0,5,6,0,0,0,4,3] [] [] t11962 = true := by
  dsimp only [t11962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24570_ok,t24571_ok,t24572_ok,t24573_ok,t24574_ok,t24575_ok]
  decide +kernel
def t4939 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t4939_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,0,6,4,3] [] [] t4939 = true := by
  decide +kernel
def t4938 : CertTree := (.advance 9 11 t11964)
theorem t4938_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,6,0,4,3] [] [] t4938 = true := by
  dsimp only [t4938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11964_ok]
  decide +kernel
def t4937 : CertTree := (.advance 9 11 t11963)
theorem t4937_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,6,0,0,4,3] [] [] t4937 = true := by
  dsimp only [t4937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11963_ok]
  decide +kernel
def t4936 : CertTree := (.advance 9 11 t11962)
theorem t4936_ok : checkTreeNode 12 85 7 [1,0,2,0,5,6,0,0,0,4,3] [] [] t4936 = true := by
  dsimp only [t4936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11962_ok]
  decide +kernel
def t4935 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t4935_ok : checkTreeNode 12 85 7 [1,0,2,6,5,0,0,0,0,4,3] [] [] t4935 = true := by
  decide +kernel
def t4934 : CertTree := (.conflictDup 0 2 9 11)
theorem t4934_ok : checkTreeNode 12 85 7 [1,6,2,0,5,0,0,0,0,4,3] [] [] t4934 = true := by
  decide +kernel
def t4933 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t4933_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,0,0,0,4,3] [6] [] t4933 = true := by
  decide +kernel
def t1729 : CertTree := (.branch false t4933 [(1,t4934),(3,t4935),(5,t4936),(6,t4937),(7,t4938),(8,t4939)])
theorem t1729_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,0,0,0,4,3] [] [] t1729 = true := by
  dsimp only [t1729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4933_ok,t4934_ok,t4935_ok,t4936_ok,t4937_ok,t4938_ok,t4939_ok]
  decide +kernel
end Pure12L85
