import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209677 : CertTree := (.conflictDup 0 4 7 11)
theorem t209677_ok : checkTreeNode 12 85 16 [1,10,8,6,0,4,9,3,15,5,2] [] [] t209677 = true := by
  decide +kernel
def t209676 : CertTree := (.conflictDup 0 3 4 6)
theorem t209676_ok : checkTreeNode 12 85 16 [1,10,8,6,15,4,9,3,0,5,2] [] [] t209676 = true := by
  decide +kernel
def t209675 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209675_ok : checkTreeNode 12 85 16 [1,10,8,6,0,4,9,3,0,5,2] [15] [] t209675 = true := by
  decide +kernel
def t206078 : CertTree := (.branch false t209675 [(4,t209676),(8,t209677)])
theorem t206078_ok : checkTreeNode 12 85 15 [1,10,8,6,0,4,9,3,0,5,2] [] [] t206078 = true := by
  dsimp only [t206078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209675_ok,t209676_ok,t209677_ok]
  decide +kernel
def t196466 : CertTree := (.conflictDup 3 6 7 10)
theorem t196466_ok : checkTreeNode 12 85 14 [1,8,0,11,6,4,12,3,13,5,2] [] [] t196466 = true := by
  decide +kernel
def t196465 : CertTree := (.conflictDup 0 3 4 7)
theorem t196465_ok : checkTreeNode 12 85 14 [1,8,13,11,6,4,12,3,0,5,2] [] [] t196465 = true := by
  decide +kernel
def t196464 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196464_ok : checkTreeNode 12 85 14 [1,8,0,11,6,4,12,3,0,5,2] [13] [] t196464 = true := by
  decide +kernel
def t196463 : CertTree := (.conflictDup 0 3 8 11)
theorem t196463_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,0,3,13,5,2] [] [] t196463 = true := by
  decide +kernel
def t196462 : CertTree := (.conflictDup 0 3 5 8)
theorem t196462_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,13,3,0,5,2] [] [] t196462 = true := by
  decide +kernel
def t196461 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196461_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,0,3,0,5,2] [13] [] t196461 = true := by
  decide +kernel
def t196460 : CertTree := (.advance 2 4 t206078)
theorem t196460_ok : checkTreeNode 12 85 14 [1,10,8,6,0,4,9,3,0,5,2] [] [] t196460 = true := by
  dsimp only [t196460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206078_ok]
  decide +kernel
def t176324 : CertTree := (.conflictDup 5 7 7 9)
theorem t176324_ok : checkTreeNode 12 85 13 [1,8,0,0,6,4,11,3,12,5,2] [] [] t176324 = true := by
  decide +kernel
def t176323 : CertTree := (.conflictDup 3 5 5 8)
theorem t176323_ok : checkTreeNode 12 85 13 [1,8,0,12,6,4,11,3,0,5,2] [] [] t176323 = true := by
  decide +kernel
def t176322 : CertTree := (.conflictDup 0 3 4 7)
theorem t176322_ok : checkTreeNode 12 85 13 [1,8,12,0,6,4,11,3,0,5,2] [] [] t176322 = true := by
  decide +kernel
def t176321 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176321_ok : checkTreeNode 12 85 13 [1,8,0,0,6,4,11,3,0,5,2] [12] [] t176321 = true := by
  decide +kernel
def t176320 : CertTree := (.conflictDup 3 5 8 10)
theorem t176320_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,0,3,12,5,2] [] [] t176320 = true := by
  decide +kernel
def t176319 : CertTree := (.branch false t196464 [(2,t196465),(8,t196466)])
theorem t176319_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,12,3,0,5,2] [] [] t176319 = true := by
  dsimp only [t176319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196464_ok,t196465_ok,t196466_ok]
  decide +kernel
def t176318 : CertTree := (.conflictDup 0 3 3 6)
theorem t176318_ok : checkTreeNode 12 85 13 [1,8,12,11,6,4,0,3,0,5,2] [] [] t176318 = true := by
  decide +kernel
def t176317 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176317_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,0,3,0,5,2] [12] [] t176317 = true := by
  decide +kernel
def t176316 : CertTree := (.conflictDup 1 3 8 11)
theorem t176316_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,0,3,12,5,2] [] [] t176316 = true := by
  decide +kernel
def t176315 : CertTree := (.conflictDup 1 3 5 8)
theorem t176315_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,12,3,0,5,2] [] [] t176315 = true := by
  decide +kernel
def t176314 : CertTree := (.branch false t196461 [(6,t196462),(8,t196463)])
theorem t176314_ok : checkTreeNode 12 85 13 [1,8,11,12,6,4,0,3,0,5,2] [] [] t176314 = true := by
  dsimp only [t176314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196461_ok,t196462_ok,t196463_ok]
  decide +kernel
def t176313 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176313_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,0,3,0,5,2] [12] [] t176313 = true := by
  decide +kernel
def t176312 : CertTree := (.advance 5 7 t196460)
theorem t176312_ok : checkTreeNode 12 85 13 [1,10,8,6,0,4,9,3,0,5,2] [] [] t176312 = true := by
  dsimp only [t176312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196460_ok]
  decide +kernel
def t176311 : CertTree := (.conflictDup 0 3 8 11)
theorem t176311_ok : checkTreeNode 12 85 13 [1,8,10,6,11,4,0,3,12,5,2] [] [] t176311 = true := by
  decide +kernel
def t176310 : CertTree := (.conflictDup 4 6 6 8)
theorem t176310_ok : checkTreeNode 12 85 13 [1,8,10,6,11,4,12,3,0,5,2] [] [] t176310 = true := by
  decide +kernel
def t176309 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176309_ok : checkTreeNode 12 85 13 [1,8,10,6,11,4,0,3,0,5,2] [12] [] t176309 = true := by
  decide +kernel
def t142922 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t142922_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,0,3,11,5,2] [] [] t142922 = true := by
  decide +kernel
def t142921 : CertTree := (.branch false t176321 [(2,t176322),(3,t176323),(8,t176324)])
theorem t142921_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,11,3,0,5,2] [] [] t142921 = true := by
  dsimp only [t142921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176321_ok,t176322_ok,t176323_ok,t176324_ok]
  decide +kernel
def t142920 : CertTree := (.branch false t176317 [(2,t176318),(6,t176319),(8,t176320)])
theorem t142920_ok : checkTreeNode 12 85 12 [1,8,0,11,6,4,0,3,0,5,2] [] [] t142920 = true := by
  dsimp only [t142920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176317_ok,t176318_ok,t176319_ok,t176320_ok]
  decide +kernel
def t142919 : CertTree := (.branch false t176313 [(3,t176314),(6,t176315),(8,t176316)])
theorem t142919_ok : checkTreeNode 12 85 12 [1,8,11,0,6,4,0,3,0,5,2] [] [] t142919 = true := by
  dsimp only [t142919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176313_ok,t176314_ok,t176315_ok,t176316_ok]
  decide +kernel
def t142918 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t142918_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,0,3,0,5,2] [11] [] t142918 = true := by
  decide +kernel
def t142917 : CertTree := (.conflictDup 3 6 8 11)
theorem t142917_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,0,3,11,5,2] [] [] t142917 = true := by
  decide +kernel
def t142916 : CertTree := (.conflictDup 3 5 6 8)
theorem t142916_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,11,3,0,5,2] [] [] t142916 = true := by
  decide +kernel
def t142915 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142915_ok : checkTreeNode 12 85 12 [1,9,11,6,8,4,0,3,0,5,2] [] [] t142915 = true := by
  decide +kernel
def t142914 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142914_ok : checkTreeNode 12 85 12 [1,9,0,6,8,4,0,3,0,5,2] [11] [] t142914 = true := by
  decide +kernel
def t142913 : CertTree := (.advance 6 8 t176312)
theorem t142913_ok : checkTreeNode 12 85 12 [1,10,8,6,0,4,9,3,0,5,2] [] [] t142913 = true := by
  dsimp only [t142913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176312_ok]
  decide +kernel
def t142912 : CertTree := (.conflictDup 0 3 8 11)
theorem t142912_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,0,3,11,5,2] [] [] t142912 = true := by
  decide +kernel
def t142911 : CertTree := (.conflictDup 2 4 6 8)
theorem t142911_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,11,3,0,5,2] [] [] t142911 = true := by
  decide +kernel
def t142910 : CertTree := (.conflictDup 1 3 3 5)
theorem t142910_ok : checkTreeNode 12 85 12 [1,9,8,6,11,4,0,3,0,5,2] [] [] t142910 = true := by
  decide +kernel
def t142909 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142909_ok : checkTreeNode 12 85 12 [1,9,8,6,0,4,0,3,0,5,2] [11] [] t142909 = true := by
  decide +kernel
def t142908 : CertTree := (.conflictDup 5 7 7 9)
theorem t142908_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,10,3,11,5,2] [] [] t142908 = true := by
  decide +kernel
def t142907 : CertTree := (.conflictDup 3 5 5 8)
theorem t142907_ok : checkTreeNode 12 85 12 [1,8,0,6,11,4,10,3,0,5,2] [] [] t142907 = true := by
  decide +kernel
def t142906 : CertTree := (.conflictDup 2 4 5 8)
theorem t142906_ok : checkTreeNode 12 85 12 [1,8,11,6,0,4,10,3,0,5,2] [] [] t142906 = true := by
  decide +kernel
def t142905 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142905_ok : checkTreeNode 12 85 12 [1,8,0,6,0,4,10,3,0,5,2] [11] [] t142905 = true := by
  decide +kernel
def t142904 : CertTree := (.conflictDup 3 5 8 10)
theorem t142904_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,0,3,11,5,2] [] [] t142904 = true := by
  decide +kernel
def t142903 : CertTree := (.conflictDup 4 6 6 8)
theorem t142903_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,11,3,0,5,2] [] [] t142903 = true := by
  decide +kernel
def t142902 : CertTree := (.conflictDup 0 3 3 6)
theorem t142902_ok : checkTreeNode 12 85 12 [1,8,11,6,10,4,0,3,0,5,2] [] [] t142902 = true := by
  decide +kernel
def t142901 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142901_ok : checkTreeNode 12 85 12 [1,8,0,6,10,4,0,3,0,5,2] [11] [] t142901 = true := by
  decide +kernel
def t142900 : CertTree := (.conflictDup 1 3 8 11)
theorem t142900_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,0,3,11,5,2] [] [] t142900 = true := by
  decide +kernel
def t142899 : CertTree := (.conflictDup 1 3 5 8)
theorem t142899_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,11,3,0,5,2] [] [] t142899 = true := by
  decide +kernel
def t142898 : CertTree := (.branch false t176309 [(6,t176310),(8,t176311)])
theorem t142898_ok : checkTreeNode 12 85 12 [1,8,10,6,11,4,0,3,0,5,2] [] [] t142898 = true := by
  dsimp only [t142898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176309_ok,t176310_ok,t176311_ok]
  decide +kernel
def t142897 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142897_ok : checkTreeNode 12 85 12 [1,8,10,6,0,4,0,3,0,5,2] [11] [] t142897 = true := by
  decide +kernel
def t142896 : CertTree := (.conflictDup 0 3 8 10)
theorem t142896_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,0,3,11,5,2] [] [] t142896 = true := by
  decide +kernel
def t142895 : CertTree := (.conflictDup 1 3 5 7)
theorem t142895_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,11,3,0,5,2] [] [] t142895 = true := by
  decide +kernel
def t142894 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t142894_ok : checkTreeNode 12 85 12 [1,9,6,11,8,4,0,3,0,5,2] [] [] t142894 = true := by
  decide +kernel
def t142893 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142893_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,0,3,0,5,2] [11] [] t142893 = true := by
  decide +kernel
def t142892 : CertTree := (.conflictDup 0 3 8 10)
theorem t142892_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,0,3,11,5,2] [] [] t142892 = true := by
  decide +kernel
def t142891 : CertTree := (.conflictDup 2 4 6 8)
theorem t142891_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,11,3,0,5,2] [] [] t142891 = true := by
  decide +kernel
def t142890 : CertTree := (.conflictDup 1 3 4 6)
theorem t142890_ok : checkTreeNode 12 85 12 [1,9,6,8,11,4,0,3,0,5,2] [] [] t142890 = true := by
  decide +kernel
def t142889 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142889_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,0,3,0,5,2] [11] [] t142889 = true := by
  decide +kernel
def t142888 : CertTree := (.conflictDup 2 4 8 10)
theorem t142888_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,0,3,11,5,2] [] [] t142888 = true := by
  decide +kernel
def t142887 : CertTree := (.conflictDup 1 3 6 8)
theorem t142887_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,11,3,0,5,2] [] [] t142887 = true := by
  decide +kernel
def t142886 : CertTree := (.conflictDup 0 3 4 6)
theorem t142886_ok : checkTreeNode 12 85 12 [1,8,6,10,11,4,0,3,0,5,2] [] [] t142886 = true := by
  decide +kernel
def t142885 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142885_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,0,3,0,5,2] [11] [] t142885 = true := by
  decide +kernel
def t103769 : CertTree := (.branch false t142918 [(2,t142919),(3,t142920),(6,t142921),(8,t142922)])
theorem t103769_ok : checkTreeNode 12 85 11 [1,8,0,0,6,4,0,3,0,5,2] [] [] t103769 = true := by
  dsimp only [t103769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142918_ok,t142919_ok,t142920_ok,t142921_ok,t142922_ok]
  decide +kernel
def t103768 : CertTree := (.branch false t142914 [(2,t142915),(6,t142916),(8,t142917)])
theorem t103768_ok : checkTreeNode 12 85 11 [1,9,0,6,8,4,0,3,0,5,2] [] [] t103768 = true := by
  dsimp only [t103768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142914_ok,t142915_ok,t142916_ok,t142917_ok]
  decide +kernel
def t103767 : CertTree := (.conflictDup 5 7 7 9)
theorem t103767_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,9,3,10,5,2] [] [] t103767 = true := by
  decide +kernel
def t103766 : CertTree := (.conflictDup 3 5 5 8)
theorem t103766_ok : checkTreeNode 12 85 11 [1,0,8,6,10,4,9,3,0,5,2] [] [] t103766 = true := by
  decide +kernel
def t103765 : CertTree := (.advance 0 2 t142913)
theorem t103765_ok : checkTreeNode 12 85 11 [1,10,8,6,0,4,9,3,0,5,2] [] [] t103765 = true := by
  dsimp only [t103765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142913_ok]
  decide +kernel
def t103764 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103764_ok : checkTreeNode 12 85 11 [1,0,8,6,0,4,9,3,0,5,2] [10] [] t103764 = true := by
  decide +kernel
def t103763 : CertTree := (.branch false t142909 [(4,t142910),(6,t142911),(8,t142912)])
theorem t103763_ok : checkTreeNode 12 85 11 [1,9,8,6,0,4,0,3,0,5,2] [] [] t103763 = true := by
  dsimp only [t103763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142909_ok,t142910_ok,t142911_ok,t142912_ok]
  decide +kernel
def t103762 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t103762_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,0,3,10,5,2] [] [] t103762 = true := by
  decide +kernel
def t103761 : CertTree := (.branch false t142905 [(2,t142906),(4,t142907),(8,t142908)])
theorem t103761_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,10,3,0,5,2] [] [] t103761 = true := by
  dsimp only [t103761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142905_ok,t142906_ok,t142907_ok,t142908_ok]
  decide +kernel
def t103760 : CertTree := (.branch false t142901 [(2,t142902),(6,t142903),(8,t142904)])
theorem t103760_ok : checkTreeNode 12 85 11 [1,8,0,6,10,4,0,3,0,5,2] [] [] t103760 = true := by
  dsimp only [t103760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142901_ok,t142902_ok,t142903_ok,t142904_ok]
  decide +kernel
def t103759 : CertTree := (.branch false t142897 [(4,t142898),(6,t142899),(8,t142900)])
theorem t103759_ok : checkTreeNode 12 85 11 [1,8,10,6,0,4,0,3,0,5,2] [] [] t103759 = true := by
  dsimp only [t103759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142897_ok,t142898_ok,t142899_ok,t142900_ok]
  decide +kernel
def t103758 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103758_ok : checkTreeNode 12 85 11 [1,8,0,6,0,4,0,3,0,5,2] [10] [] t103758 = true := by
  decide +kernel
def t103757 : CertTree := (.branch false t142893 [(3,t142894),(6,t142895),(8,t142896)])
theorem t103757_ok : checkTreeNode 12 85 11 [1,9,6,0,8,4,0,3,0,5,2] [] [] t103757 = true := by
  dsimp only [t103757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142893_ok,t142894_ok,t142895_ok,t142896_ok]
  decide +kernel
def t103756 : CertTree := (.conflictDup 5 7 7 9)
theorem t103756_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,9,3,10,5,2] [] [] t103756 = true := by
  decide +kernel
def t103755 : CertTree := (.conflictDup 2 4 4 6)
theorem t103755_ok : checkTreeNode 12 85 11 [1,0,6,8,10,4,9,3,0,5,2] [] [] t103755 = true := by
  decide +kernel
def t103754 : CertTree := (.conflictDup 1 3 5 8)
theorem t103754_ok : checkTreeNode 12 85 11 [1,10,6,8,0,4,9,3,0,5,2] [] [] t103754 = true := by
  decide +kernel
def t103753 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103753_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,9,3,0,5,2] [10] [] t103753 = true := by
  decide +kernel
def t103752 : CertTree := (.branch false t142889 [(4,t142890),(6,t142891),(8,t142892)])
theorem t103752_ok : checkTreeNode 12 85 11 [1,9,6,8,0,4,0,3,0,5,2] [] [] t103752 = true := by
  dsimp only [t103752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142889_ok,t142890_ok,t142891_ok,t142892_ok]
  decide +kernel
def t103751 : CertTree := (.conflictDup 0 3 8 10)
theorem t103751_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,0,3,10,5,2] [] [] t103751 = true := by
  decide +kernel
def t103750 : CertTree := (.conflictDup 1 3 5 7)
theorem t103750_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,10,3,0,5,2] [] [] t103750 = true := by
  decide +kernel
def t103749 : CertTree := (.conflictDup 1 3 4 6)
theorem t103749_ok : checkTreeNode 12 85 11 [1,8,6,0,10,4,0,3,0,5,2] [] [] t103749 = true := by
  decide +kernel
def t103748 : CertTree := (.branch false t142885 [(4,t142886),(6,t142887),(8,t142888)])
theorem t103748_ok : checkTreeNode 12 85 11 [1,8,6,10,0,4,0,3,0,5,2] [] [] t103748 = true := by
  dsimp only [t103748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142885_ok,t142886_ok,t142887_ok,t142888_ok]
  decide +kernel
def t103747 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103747_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,0,3,0,5,2] [10] [] t103747 = true := by
  decide +kernel
def t65882 : CertTree := (.conflictDup 3 5 8 10)
theorem t65882_ok : checkTreeNode 12 85 10 [1,0,0,8,6,4,0,3,9,5,2] [] [] t65882 = true := by
  decide +kernel
def t65881 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t65881_ok : checkTreeNode 12 85 10 [1,0,0,8,6,4,9,3,0,5,2] [] [] t65881 = true := by
  decide +kernel
def t65880 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65880_ok : checkTreeNode 12 85 10 [1,0,9,8,6,4,0,3,0,5,2] [] [] t65880 = true := by
  decide +kernel
def t65879 : CertTree := (.conflictDup 0 2 4 6)
theorem t65879_ok : checkTreeNode 12 85 10 [1,9,0,8,6,4,0,3,0,5,2] [] [] t65879 = true := by
  decide +kernel
def t65878 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t65878_ok : checkTreeNode 12 85 10 [1,0,0,8,6,4,0,3,0,5,2] [9] [] t65878 = true := by
  decide +kernel
def t65877 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t65877_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,0,3,9,5,2] [] [] t65877 = true := by
  decide +kernel
def t65876 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t65876_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,9,3,0,5,2] [] [] t65876 = true := by
  decide +kernel
def t65875 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65875_ok : checkTreeNode 12 85 10 [1,0,8,9,6,4,0,3,0,5,2] [] [] t65875 = true := by
  decide +kernel
def t65874 : CertTree := (.conflictDup 0 2 4 6)
theorem t65874_ok : checkTreeNode 12 85 10 [1,9,8,0,6,4,0,3,0,5,2] [] [] t65874 = true := by
  decide +kernel
def t65873 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65873_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,0,3,0,5,2] [9] [] t65873 = true := by
  decide +kernel
def t65872 : CertTree := (.advance 4 6 t103769)
theorem t65872_ok : checkTreeNode 12 85 10 [1,8,0,0,6,4,0,3,0,5,2] [] [] t65872 = true := by
  dsimp only [t65872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103769_ok]
  decide +kernel
def t65871 : CertTree := (.conflictDup 3 5 8 10)
theorem t65871_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,0,3,9,5,2] [] [] t65871 = true := by
  decide +kernel
def t65870 : CertTree := (.conflictDup 4 6 6 8)
theorem t65870_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,9,3,0,5,2] [] [] t65870 = true := by
  decide +kernel
def t65869 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65869_ok : checkTreeNode 12 85 10 [1,0,9,6,8,4,0,3,0,5,2] [] [] t65869 = true := by
  decide +kernel
def t65868 : CertTree := (.advance 0 2 t103768)
theorem t65868_ok : checkTreeNode 12 85 10 [1,9,0,6,8,4,0,3,0,5,2] [] [] t65868 = true := by
  dsimp only [t65868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103768_ok]
  decide +kernel
def t65867 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t65867_ok : checkTreeNode 12 85 10 [1,0,0,6,8,4,0,3,0,5,2] [9] [] t65867 = true := by
  decide +kernel
def t65866 : CertTree := (.conflictDup 2 4 8 10)
theorem t65866_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,0,3,9,5,2] [] [] t65866 = true := by
  decide +kernel
def t65865 : CertTree := (.branch false t103764 [(1,t103765),(4,t103766),(8,t103767)])
theorem t65865_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,9,3,0,5,2] [] [] t65865 = true := by
  dsimp only [t65865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103764_ok,t103765_ok,t103766_ok,t103767_ok]
  decide +kernel
def t65864 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65864_ok : checkTreeNode 12 85 10 [1,0,8,6,9,4,0,3,0,5,2] [] [] t65864 = true := by
  decide +kernel
def t65863 : CertTree := (.advance 0 2 t103763)
theorem t65863_ok : checkTreeNode 12 85 10 [1,9,8,6,0,4,0,3,0,5,2] [] [] t65863 = true := by
  dsimp only [t65863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103763_ok]
  decide +kernel
def t65862 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65862_ok : checkTreeNode 12 85 10 [1,0,8,6,0,4,0,3,0,5,2] [9] [] t65862 = true := by
  decide +kernel
def t65861 : CertTree := (.branch false t103758 [(2,t103759),(4,t103760),(6,t103761),(8,t103762)])
theorem t65861_ok : checkTreeNode 12 85 10 [1,8,0,6,0,4,0,3,0,5,2] [] [] t65861 = true := by
  dsimp only [t65861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103758_ok,t103759_ok,t103760_ok,t103761_ok,t103762_ok]
  decide +kernel
def t65860 : CertTree := (.conflictDup 5 7 7 9)
theorem t65860_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,8,3,9,5,2] [] [] t65860 = true := by
  decide +kernel
def t65859 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t65859_ok : checkTreeNode 12 85 10 [1,0,6,0,9,4,8,3,0,5,2] [] [] t65859 = true := by
  decide +kernel
def t65858 : CertTree := (.conflictDup 2 4 5 8)
theorem t65858_ok : checkTreeNode 12 85 10 [1,0,6,9,0,4,8,3,0,5,2] [] [] t65858 = true := by
  decide +kernel
def t65857 : CertTree := (.conflictDup 1 3 5 8)
theorem t65857_ok : checkTreeNode 12 85 10 [1,9,6,0,0,4,8,3,0,5,2] [] [] t65857 = true := by
  decide +kernel
def t65856 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t65856_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,8,3,0,5,2] [9] [] t65856 = true := by
  decide +kernel
def t65855 : CertTree := (.conflictDup 4 6 7 9)
theorem t65855_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,0,3,9,5,2] [] [] t65855 = true := by
  decide +kernel
def t65854 : CertTree := (.conflictDup 4 6 6 8)
theorem t65854_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,9,3,0,5,2] [] [] t65854 = true := by
  decide +kernel
def t65853 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65853_ok : checkTreeNode 12 85 10 [1,0,6,9,8,4,0,3,0,5,2] [] [] t65853 = true := by
  decide +kernel
def t65852 : CertTree := (.advance 0 2 t103757)
theorem t65852_ok : checkTreeNode 12 85 10 [1,9,6,0,8,4,0,3,0,5,2] [] [] t65852 = true := by
  dsimp only [t65852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103757_ok]
  decide +kernel
def t65851 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65851_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,0,3,0,5,2] [9] [] t65851 = true := by
  decide +kernel
def t65850 : CertTree := (.conflictDup 2 4 8 10)
theorem t65850_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,0,3,9,5,2] [] [] t65850 = true := by
  decide +kernel
def t65849 : CertTree := (.branch false t103753 [(1,t103754),(4,t103755),(8,t103756)])
theorem t65849_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,9,3,0,5,2] [] [] t65849 = true := by
  dsimp only [t65849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103753_ok,t103754_ok,t103755_ok,t103756_ok]
  decide +kernel
def t65848 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65848_ok : checkTreeNode 12 85 10 [1,0,6,8,9,4,0,3,0,5,2] [] [] t65848 = true := by
  decide +kernel
def t65847 : CertTree := (.advance 0 2 t103752)
theorem t65847_ok : checkTreeNode 12 85 10 [1,9,6,8,0,4,0,3,0,5,2] [] [] t65847 = true := by
  dsimp only [t65847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103752_ok]
  decide +kernel
def t65846 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65846_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,0,3,0,5,2] [9] [] t65846 = true := by
  decide +kernel
def t65845 : CertTree := (.branch false t103747 [(3,t103748),(4,t103749),(6,t103750),(8,t103751)])
theorem t65845_ok : checkTreeNode 12 85 10 [1,8,6,0,0,4,0,3,0,5,2] [] [] t65845 = true := by
  dsimp only [t65845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103747_ok,t103748_ok,t103749_ok,t103750_ok,t103751_ok]
  decide +kernel
def t35378 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t35378_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,0,3,8,5,2] [] [] t35378 = true := by
  decide +kernel
def t35377 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t35377_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,8,3,0,5,2] [] [] t35377 = true := by
  decide +kernel
def t35376 : CertTree := (.branch false t65878 [(1,t65879),(2,t65880),(6,t65881),(8,t65882)])
theorem t35376_ok : checkTreeNode 12 85 9 [1,0,0,8,6,4,0,3,0,5,2] [] [] t35376 = true := by
  dsimp only [t35376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65878_ok,t65879_ok,t65880_ok,t65881_ok,t65882_ok]
  decide +kernel
def t35375 : CertTree := (.branch false t65873 [(1,t65874),(3,t65875),(6,t65876),(8,t65877)])
theorem t35375_ok : checkTreeNode 12 85 9 [1,0,8,0,6,4,0,3,0,5,2] [] [] t35375 = true := by
  dsimp only [t35375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65873_ok,t65874_ok,t65875_ok,t65876_ok,t65877_ok]
  decide +kernel
def t35374 : CertTree := (.advance 0 2 t65872)
theorem t35374_ok : checkTreeNode 12 85 9 [1,8,0,0,6,4,0,3,0,5,2] [] [] t35374 = true := by
  dsimp only [t35374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65872_ok]
  decide +kernel
def t35373 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t35373_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,0,3,0,5,2] [8] [] t35373 = true := by
  decide +kernel
def t35372 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t35372_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,3,8,5,2] [] [] t35372 = true := by
  decide +kernel
def t35371 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t35371_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,8,3,0,5,2] [] [] t35371 = true := by
  decide +kernel
def t35370 : CertTree := (.branch false t65867 [(1,t65868),(2,t65869),(6,t65870),(8,t65871)])
theorem t35370_ok : checkTreeNode 12 85 9 [1,0,0,6,8,4,0,3,0,5,2] [] [] t35370 = true := by
  dsimp only [t35370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65867_ok,t65868_ok,t65869_ok,t65870_ok,t65871_ok]
  decide +kernel
def t35369 : CertTree := (.branch false t65862 [(1,t65863),(4,t65864),(6,t65865),(8,t65866)])
theorem t35369_ok : checkTreeNode 12 85 9 [1,0,8,6,0,4,0,3,0,5,2] [] [] t35369 = true := by
  dsimp only [t35369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65862_ok,t65863_ok,t65864_ok,t65865_ok,t65866_ok]
  decide +kernel
def t35368 : CertTree := (.advance 0 2 t65861)
theorem t35368_ok : checkTreeNode 12 85 9 [1,8,0,6,0,4,0,3,0,5,2] [] [] t35368 = true := by
  dsimp only [t35368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65861_ok]
  decide +kernel
def t35367 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35367_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,3,0,5,2] [8] [] t35367 = true := by
  decide +kernel
def t35366 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t35366_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,3,8,5,2] [] [] t35366 = true := by
  decide +kernel
def t35365 : CertTree := (.branch false t65856 [(1,t65857),(3,t65858),(4,t65859),(8,t65860)])
theorem t35365_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,8,3,0,5,2] [] [] t35365 = true := by
  dsimp only [t35365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65856_ok,t65857_ok,t65858_ok,t65859_ok,t65860_ok]
  decide +kernel
def t35364 : CertTree := (.branch false t65851 [(1,t65852),(3,t65853),(6,t65854),(8,t65855)])
theorem t35364_ok : checkTreeNode 12 85 9 [1,0,6,0,8,4,0,3,0,5,2] [] [] t35364 = true := by
  dsimp only [t35364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65851_ok,t65852_ok,t65853_ok,t65854_ok,t65855_ok]
  decide +kernel
def t35363 : CertTree := (.branch false t65846 [(1,t65847),(4,t65848),(6,t65849),(8,t65850)])
theorem t35363_ok : checkTreeNode 12 85 9 [1,0,6,8,0,4,0,3,0,5,2] [] [] t35363 = true := by
  dsimp only [t35363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65846_ok,t65847_ok,t65848_ok,t65849_ok,t65850_ok]
  decide +kernel
def t35362 : CertTree := (.advance 0 2 t65845)
theorem t35362_ok : checkTreeNode 12 85 9 [1,8,6,0,0,4,0,3,0,5,2] [] [] t35362 = true := by
  dsimp only [t35362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65845_ok]
  decide +kernel
def t35361 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t35361_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,3,0,5,2] [8] [] t35361 = true := by
  decide +kernel
def t17922 : CertTree := (.branch false t35373 [(1,t35374),(2,t35375),(3,t35376),(6,t35377),(8,t35378)])
theorem t17922_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,3,0,5,2] [] [] t17922 = true := by
  dsimp only [t17922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35373_ok,t35374_ok,t35375_ok,t35376_ok,t35377_ok,t35378_ok]
  decide +kernel
def t17921 : CertTree := (.branch false t35367 [(1,t35368),(2,t35369),(4,t35370),(6,t35371),(8,t35372)])
theorem t17921_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,3,0,5,2] [] [] t17921 = true := by
  dsimp only [t17921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35367_ok,t35368_ok,t35369_ok,t35370_ok,t35371_ok,t35372_ok]
  decide +kernel
def t17920 : CertTree := (.branch false t35361 [(1,t35362),(3,t35363),(4,t35364),(6,t35365),(8,t35366)])
theorem t17920_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,3,0,5,2] [] [] t17920 = true := by
  dsimp only [t17920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35361_ok,t35362_ok,t35363_ok,t35364_ok,t35365_ok,t35366_ok]
  decide +kernel
def t8395 : CertTree := (.dual 10002 [(76,p 0x5cb3989a26922082),(833,p 0x4c839879a5922082),(303,p 0x44739869a48e1882),(682,p 0x44739869638e1882),(303,p 0x44739869638a1082)] [])
theorem t8395_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,3,6,5,2] [] [] t8395 = true := by
  decide +kernel
def t8394 : CertTree := (.dual 10005 [(127,p 0x172d2816938b4989a289a3082),(696,p 0x172d2816938b49889e5922082),(2278,p 0x59238a1082)] [])
theorem t8394_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,6,3,0,5,2] [] [] t8394 = true := by
  decide +kernel
def t8393 : CertTree := (.advance 9 11 t17922)
theorem t8393_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,0,3,0,5,2] [] [] t8393 = true := by
  dsimp only [t8393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17922_ok]
  decide +kernel
def t8392 : CertTree := (.advance 9 11 t17921)
theorem t8392_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,0,3,0,5,2] [] [] t8392 = true := by
  dsimp only [t8392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17921_ok]
  decide +kernel
def t8391 : CertTree := (.advance 9 11 t17920)
theorem t8391_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,0,3,0,5,2] [] [] t8391 = true := by
  dsimp only [t8391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17920_ok]
  decide +kernel
def t8390 : CertTree := (.conflictDup 0 2 9 11)
theorem t8390_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,0,3,0,5,2] [] [] t8390 = true := by
  decide +kernel
def t8389 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t8389_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,3,0,5,2] [6] [] t8389 = true := by
  decide +kernel
def t3157 : CertTree := (.dual 48 [(2,p 0xbae5a502d272689e6962882),(1,p 0xbae5a5025272279a5922082),(2,p 0x5d72d282279a4922082),(3,p 0x172d291e69638e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t3157_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,3,0,0,2] [5] [] t3157 = true := by
  decide +kernel
def t3156 : CertTree := (.branch false t8389 [(1,t8390),(2,t8391),(3,t8392),(4,t8393),(6,t8394),(8,t8395)])
theorem t3156_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,3,0,5,2] [] [] t3156 = true := by
  dsimp only [t3156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8389_ok,t8390_ok,t8391_ok,t8392_ok,t8393_ok,t8394_ok,t8395_ok]
  decide +kernel
end Pure12L85
